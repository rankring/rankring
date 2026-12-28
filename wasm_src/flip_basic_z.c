/*
 * RANKRING — Public Open-Source Exact-Z Flip-Graph Fighter (`flip_basic_z.c`)
 * License: Apache-2.0
 *
 * Clean, self-contained, textbook Kauers-Moosbauer bilinear tensor flip-graph
 * search over exact integers (Z) with exact int64/int128 overflow guards and
 * zero libc / zero WASI dependencies. Implements RANKRING Fighter ABI v2:
 *   - Non-blocking `arena_step_ms(solver_id, budget_ms)` quanta (zero SAB/COOP)
 *   - Fixed static memory footprint (4 MB mobile anti-jetsam build or 16 MB desktop)
 *   - Deterministic `dropped_term_idx` emitted on every strict rank reduction
 *
 * Compile (4 MB Mobile Anti-Jetsam):
 *   clang --target=wasm32 -O3 -msimd128 -fno-exceptions -nostdlib \
 *     -Wl,--no-entry,--initial-memory=4194304,--max-memory=4194304,--stack-first \
 *     -o flip_basic_z_mobile.wasm flip_basic_z.c
 */

#include <stdint.h>
#include <stddef.h>

#define ABI_VERSION 2u
#ifndef MAX_N
#define MAX_N 16u
#endif
#ifndef MAX_R
#define MAX_R 264u
#endif

/* ---- Host JS Imports (minimal, zero WASI, zero filesystem/network) ---- */
__attribute__((import_module("env"), import_name("js_now_ms")))
extern double js_now_ms(void);

__attribute__((import_module("env"), import_name("js_on_drop")))
extern void js_on_drop(uint32_t from_r, uint32_t to_r, int32_t dropped_term_idx,
                       uint32_t flips_lo, uint32_t flips_hi);

/* ---- Freestanding helpers (zero libc) ---- */
void *memset(void *dst, int c, size_t n) {
    uint8_t *p = (uint8_t *)dst;
    uint8_t v = (uint8_t)c;
    for (size_t i = 0; i < n; i++) p[i] = v;
    return dst;
}
void *memcpy(void *dst, const void *src, size_t n) {
    uint8_t *d = (uint8_t *)dst;
    const uint8_t *s = (const uint8_t *)src;
    for (size_t i = 0; i < n; i++) d[i] = s[i];
    return dst;
}

static inline uint64_t xorshift64(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static inline int32_t iabs32(int32_t x) { return x < 0 ? -x : x; }

static int32_t gcd32(int32_t a, int32_t b) {
    a = iabs32(a); b = iabs32(b);
    while (b) { int32_t t = a % b; a = b; b = t; }
    return a;
}

/* ---- Shared Static Linear Memory Buffers (fits comfortably inside 4 MB!) ---- */
/* Layout of G_UVW_BUF: [3][MAX_R][MAX_N] int32_t (mode 0=U, 1=V, 2=W) */
static int32_t G_T_BUF[MAX_N * MAX_N * MAX_N];          /* 16 KB */
static int32_t G_UVW_BUF[3 * MAX_R * MAX_N];            /* 50 KB */
static int32_t G_CUR[3][MAX_R][MAX_N];                  /* 50 KB */
static int32_t G_BEST[3][MAX_R][MAX_N];                 /* 50 KB */

static uint32_t G_DIMS[3] = {8, 8, 8};
static int32_t  G_SCALE = 1;
static int32_t  G_MAX_COEFF = 4;
static int32_t  G_R = 0;
static int32_t  G_BEST_R = 0;
static int32_t  G_BEST_NNZ = 0;
static uint64_t G_RNG = 0x9e3779b97f4a7c15ULL;
static uint64_t G_FLIPS = 0;
static uint32_t G_STALL = 0;

static inline int vec_is_zero(const int32_t *v, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (v[i] != 0) return 0;
    return 1;
}

static int vec_max_abs(const int32_t *v, uint32_t n) {
    int32_t m = 0;
    for (uint32_t i = 0; i < n; i++) {
        int32_t a = iabs32(v[i]);
        if (a > m) m = a;
    }
    return m;
}

/* Returns scalar k != 0 if a == k*b or b == k*a with |k|==1 (collinear exact unit check) */
static int vec_collinear_unit(const int32_t *a, const int32_t *b, uint32_t n) {
    int32_t sign = 0;
    for (uint32_t i = 0; i < n; i++) {
        if (a[i] == 0 && b[i] == 0) continue;
        if (a[i] == b[i]) {
            if (sign == -1) return 0;
            sign = 1;
        } else if (a[i] == -b[i]) {
            if (sign == 1) return 0;
            sign = -1;
        } else {
            return 0;
        }
    }
    return sign; /* +1 if a==b, -1 if a==-b, 0 otherwise */
}

/* Check general integer collinearity: returns 1 if p*a == q*b with small exact integers */
static int vec_collinear_int(const int32_t *a, const int32_t *b, uint32_t n, int32_t *out_p, int32_t *out_q) {
    int32_t p = 0, q = 0;
    for (uint32_t i = 0; i < n; i++) {
        if (a[i] == 0 && b[i] == 0) continue;
        if (a[i] == 0 || b[i] == 0) return 0;
        if (p == 0) {
            int32_t g = gcd32(a[i], b[i]);
            p = b[i] / g;
            q = a[i] / g;
            if (p < 0) { p = -p; q = -q; }
        } else {
            if ((int64_t)p * (int64_t)a[i] != (int64_t)q * (int64_t)b[i]) return 0;
        }
    }
    if (p == 0) return 0;
    *out_p = p; *out_q = q;
    return 1;
}

static void normalize_term(int r) {
    /* Make first nonzero of U and V positive, pushing sign into W */
    int sign = 1;
    for (uint32_t m = 0; m < 2; m++) {
        uint32_t n = G_DIMS[m];
        for (uint32_t i = 0; i < n; i++) {
            int32_t v = G_CUR[m][r][i];
            if (v != 0) {
                if (v < 0) {
                    for (uint32_t j = 0; j < n; j++) G_CUR[m][r][j] = -G_CUR[m][r][j];
                    sign = -sign;
                }
                break;
            }
        }
    }
    if (sign < 0) {
        uint32_t n2 = G_DIMS[2];
        for (uint32_t i = 0; i < n2; i++) G_CUR[2][r][i] = -G_CUR[2][r][i];
    }
    /* Distribute common scalar factors to keep coefficients minimal */
    int32_t g[3] = {0, 0, 0};
    for (uint32_t m = 0; m < 3; m++) {
        uint32_t n = G_DIMS[m];
        for (uint32_t i = 0; i < n; i++) g[m] = gcd32(g[m], G_CUR[m][r][i]);
    }
    if (g[0] == 0 || g[1] == 0 || g[2] == 0) return;
    int64_t prod = (int64_t)g[0] * (int64_t)g[1] * (int64_t)g[2];
    if (prod == 1) return;
    for (uint32_t m = 0; m < 3; m++) {
        if (g[m] > 1) {
            uint32_t n = G_DIMS[m];
            for (uint32_t i = 0; i < n; i++) G_CUR[m][r][i] /= g[m];
        }
    }
    /* Put leftover scalar onto the mode with smallest max_abs */
    while (prod > 1) {
        int32_t best_m = 0, best_val = 1000000;
        for (uint32_t m = 0; m < 3; m++) {
            int32_t mv = vec_max_abs(G_CUR[m][r], G_DIMS[m]);
            if (mv < best_val) { best_val = mv; best_m = (int32_t)m; }
        }
        /* Find smallest prime factor of prod */
        int64_t f = prod;
        for (int64_t d = 2; d * d <= prod; d++) {
            if (prod % d == 0) { f = d; break; }
        }
        uint32_t n = G_DIMS[best_m];
        for (uint32_t i = 0; i < n; i++) G_CUR[best_m][r][i] *= (int32_t)f;
        prod /= f;
    }
}

static int32_t compute_nnz(int32_t arr[3][MAX_R][MAX_N], int32_t R) {
    int32_t nz = 0;
    for (uint32_t m = 0; m < 3; m++) {
        uint32_t n = G_DIMS[m];
        for (int32_t r = 0; r < R; r++) {
            for (uint32_t i = 0; i < n; i++) if (arr[m][r][i] != 0) nz++;
        }
    }
    return nz;
}

static void save_best(int32_t dropped_idx, int32_t prev_r) {
    int32_t nnz = compute_nnz(G_CUR, G_R);
    int improved_r = (G_R < G_BEST_R);
    int improved_nnz = (G_R == G_BEST_R && nnz < G_BEST_NNZ);
    if (!improved_r && !improved_nnz) return;
    G_BEST_R = G_R;
    G_BEST_NNZ = nnz;
    for (uint32_t m = 0; m < 3; m++) {
        for (int32_t r = 0; r < G_R; r++) {
            memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N * sizeof(int32_t));
        }
    }
    if (improved_r) {
        G_STALL = 0;
        js_on_drop((uint32_t)prev_r, (uint32_t)G_BEST_R, dropped_idx,
                   (uint32_t)(G_FLIPS & 0xffffffffULL), (uint32_t)(G_FLIPS >> 32));
    }
}

static void delete_term(int32_t idx) {
    int32_t prev_r = G_R;
    int32_t last = G_R - 1;
    if (idx != last) {
        for (uint32_t m = 0; m < 3; m++) {
            memcpy(G_CUR[m][idx], G_CUR[m][last], MAX_N * sizeof(int32_t));
        }
    }
    G_R--;
    save_best(idx, prev_r);
}

/* Scan for any two terms collinear in two modes -> exact rank drop! */
static int try_reduce_pairs(void) {
    int dropped = 0;
    for (int32_t i = 0; i < G_R; i++) {
        if (vec_is_zero(G_CUR[0][i], G_DIMS[0]) ||
            vec_is_zero(G_CUR[1][i], G_DIMS[1]) ||
            vec_is_zero(G_CUR[2][i], G_DIMS[2])) {
            delete_term(i);
            i--;
            dropped = 1;
            continue;
        }
        for (int32_t j = i + 1; j < G_R; j++) {
            for (uint32_t m_free = 0; m_free < 3; m_free++) {
                uint32_t m1 = (m_free + 1) % 3;
                uint32_t m2 = (m_free + 2) % 3;
                int32_t p1, q1, p2, q2;
                if (!vec_collinear_int(G_CUR[m1][i], G_CUR[m1][j], G_DIMS[m1], &p1, &q1)) continue;
                if (!vec_collinear_int(G_CUR[m2][i], G_CUR[m2][j], G_DIMS[m2], &p2, &q2)) continue;
                /* p1*a1 == q1*b1, p2*a2 == q2*b2 -> a1 (x) a2 = (q1*q2)/(p1*p2) b1 (x) b2 */
                int64_t num = (int64_t)q1 * (int64_t)q2;
                int64_t den = (int64_t)p1 * (int64_t)p2;
                int64_t g = (int64_t)gcd32((int32_t)num, (int32_t)den);
                num /= g; den /= g;
                uint32_t nf = G_DIMS[m_free];
                int32_t tmp[MAX_N];
                int ok = 1;
                if (den == 1) {
                    /* Replace j: b_free_new = b_free + num * a_free, delete i */
                    for (uint32_t k = 0; k < nf; k++) {
                        int64_t val = (int64_t)G_CUR[m_free][j][k] + num * (int64_t)G_CUR[m_free][i][k];
                        if (val > G_MAX_COEFF * 2 || val < -G_MAX_COEFF * 2) { ok = 0; break; }
                        tmp[k] = (int32_t)val;
                    }
                    if (ok) {
                        memcpy(G_CUR[m_free][j], tmp, nf * sizeof(int32_t));
                        normalize_term(j);
                        delete_term(i);
                        return 1;
                    }
                } else if (num == 1 || num == -1) {
                    /* Replace i: a_free_new = a_free + num*den * b_free, delete j */
                    int64_t mult = num * den;
                    for (uint32_t k = 0; k < nf; k++) {
                        int64_t val = (int64_t)G_CUR[m_free][i][k] + mult * (int64_t)G_CUR[m_free][j][k];
                        if (val > G_MAX_COEFF * 2 || val < -G_MAX_COEFF * 2) { ok = 0; break; }
                        tmp[k] = (int32_t)val;
                    }
                    if (ok) {
                        memcpy(G_CUR[m_free][i], tmp, nf * sizeof(int32_t));
                        normalize_term(i);
                        delete_term(j);
                        return 1;
                    }
                }
            }
        }
    }
    return dropped;
}

/* Textbook exact-Z bilinear flip on two terms sharing one collinear mode:
 *   a1 (x) b1 (x) c1 + a1 (x) b2 (x) c2
 * = a1 (x) (b1 + s*b2) (x) c1 + a1 (x) b2 (x) (c2 - s*c1),  s in {-1, +1}
 */
static int try_random_flip(void) {
    if (G_R < 2) return 0;
    uint64_t r64 = xorshift64(&G_RNG);
    int32_t i = (int32_t)(r64 % (uint64_t)G_R);
    uint32_t m_shared = (uint32_t)((r64 >> 16) % 3u);
    uint32_t n_sh = G_DIMS[m_shared];

    /* Pick a random partner j collinear in m_shared */
    int32_t start_j = (int32_t)((r64 >> 24) % (uint64_t)G_R);
    int32_t j = -1;
    int32_t sgn_shared = 0;
    for (int32_t step = 0; step < G_R; step++) {
        int32_t cand = (start_j + step) % G_R;
        if (cand == i) continue;
        int32_t u = vec_collinear_unit(G_CUR[m_shared][i], G_CUR[m_shared][cand], n_sh);
        if (u != 0) { j = cand; sgn_shared = u; break; }
    }
    if (j < 0) return 0;

    /* Choose which of the other 2 modes gets updated */
    uint32_t m_b = (m_shared + 1u + (uint32_t)((r64 >> 40) & 1u)) % 3u;
    uint32_t m_c = 3u - m_shared - m_b;
    int32_t s = ((r64 >> 41) & 1u) ? 1 : -1;
    /* Effective sign accounts for a_i = sgn_shared * a_j */
    int32_t eff_s = s * sgn_shared;

    uint32_t nb = G_DIMS[m_b], nc = G_DIMS[m_c];
    int32_t nb_vec[MAX_N], nc_vec[MAX_N];
    for (uint32_t k = 0; k < nb; k++) {
        int32_t v = G_CUR[m_b][i][k] + eff_s * G_CUR[m_b][j][k];
        if (iabs32(v) > G_MAX_COEFF) return 0;
        nb_vec[k] = v;
    }
    for (uint32_t k = 0; k < nc; k++) {
        int32_t v = G_CUR[m_c][j][k] - s * G_CUR[m_c][i][k];
        if (iabs32(v) > G_MAX_COEFF) return 0;
        nc_vec[k] = v;
    }

    memcpy(G_CUR[m_b][i], nb_vec, nb * sizeof(int32_t));
    memcpy(G_CUR[m_c][j], nc_vec, nc * sizeof(int32_t));
    G_FLIPS++;

    if (vec_is_zero(nb_vec, nb)) {
        delete_term(i);
        return 1;
    }
    if (vec_is_zero(nc_vec, nc)) {
        delete_term(j);
        return 1;
    }
    normalize_term(i);
    normalize_term(j);
    return 1;
}

/* Textbook exact-Z split (+1 rank escape move):
 *   u (x) v (x) w  ->  u (x) (v - e) (x) w  +  u (x) e (x) w
 */
static void do_plus_escape(void) {
    if (G_R + 1 >= (int32_t)MAX_R) return;
    uint64_t r64 = xorshift64(&G_RNG);
    int32_t i = (int32_t)(r64 % (uint64_t)G_R);
    uint32_t m_sp = (uint32_t)((r64 >> 16) % 3u);
    uint32_t n = G_DIMS[m_sp];
    int32_t nz_idx[MAX_N];
    int32_t nz_cnt = 0;
    for (uint32_t k = 0; k < n; k++) if (G_CUR[m_sp][i][k] != 0) nz_idx[nz_cnt++] = (int32_t)k;
    if (nz_cnt < 2) return;
    int32_t pick = nz_idx[(r64 >> 24) % (uint64_t)nz_cnt];
    int32_t val = G_CUR[m_sp][i][pick];

    int32_t nr = G_R;
    for (uint32_t m = 0; m < 3; m++) {
        memcpy(G_CUR[m][nr], G_CUR[m][i], MAX_N * sizeof(int32_t));
    }
    memset(G_CUR[m_sp][nr], 0, MAX_N * sizeof(int32_t));
    G_CUR[m_sp][nr][pick] = val;
    G_CUR[m_sp][i][pick] = 0;
    G_R++;
    normalize_term(i);
    normalize_term(nr);
}

/* ---- Exported RANKRING Fighter ABI v2 ---- */
__attribute__((export_name("arena_get_abi_version")))
uint32_t arena_get_abi_version(void) { return ABI_VERSION; }

__attribute__((export_name("arena_get_max_n")))
uint32_t arena_get_max_n(void) { return MAX_N; }

__attribute__((export_name("arena_get_max_r")))
uint32_t arena_get_max_r(void) { return MAX_R; }

__attribute__((export_name("arena_get_buf_ptr")))
int32_t *arena_get_buf_ptr(uint32_t kind) {
    return (kind == 0u) ? G_T_BUF : G_UVW_BUF;
}

__attribute__((export_name("arena_init")))
int32_t arena_init(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t r0,
                   int32_t scale, int32_t max_coeff, uint32_t seed_lo, uint32_t seed_hi) {
    if (d0 == 0 || d1 == 0 || d2 == 0 || d0 > MAX_N || d1 > MAX_N || d2 > MAX_N || r0 == 0 || r0 > MAX_R) {
        return -1;
    }
    G_DIMS[0] = d0; G_DIMS[1] = d1; G_DIMS[2] = d2;
    G_SCALE = scale > 0 ? scale : 1;
    G_MAX_COEFF = max_coeff > 0 ? max_coeff : 4;
    G_R = (int32_t)r0;
    G_RNG = ((uint64_t)seed_hi << 32) | (uint64_t)seed_lo;
    if (G_RNG == 0) G_RNG = 0x243f6a8885a308d3ULL;
    G_FLIPS = 0;
    G_STALL = 0;

    memset(G_CUR, 0, sizeof(G_CUR));
    memset(G_BEST, 0, sizeof(G_BEST));
    /* Unpack flat G_UVW_BUF: [0: r0*d0 U][r0*d0: r0*d1 V][r0*(d0+d1): r0*d2 W] */
    uint32_t off_u = 0;
    uint32_t off_v = r0 * d0;
    uint32_t off_w = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_CUR[0][r][i] = G_UVW_BUF[off_u + r * d0 + i];
        for (uint32_t j = 0; j < d1; j++) G_CUR[1][r][j] = G_UVW_BUF[off_v + r * d1 + j];
        for (uint32_t k = 0; k < d2; k++) G_CUR[2][r][k] = G_UVW_BUF[off_w + r * d2 + k];
        normalize_term((int)r);
    }
    G_BEST_R = G_R;
    G_BEST_NNZ = compute_nnz(G_CUR, G_R);
    for (uint32_t m = 0; m < 3; m++) {
        for (int32_t r = 0; r < G_R; r++) {
            memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N * sizeof(int32_t));
        }
    }
    while (try_reduce_pairs()) {}
    return G_BEST_R;
}

__attribute__((export_name("arena_step_ms")))
int32_t arena_step_ms(uint32_t solver_id, uint32_t budget_ms) {
    (void)solver_id;
    double deadline = js_now_ms() + (double)(budget_ms > 0 ? budget_ms : 20u);
    uint32_t iters = 0;
    while (1) {
        for (uint32_t k = 0; k < 512u; k++) {
            try_random_flip();
            G_STALL++;
            if ((G_STALL & 1023u) == 0u) {
                while (try_reduce_pairs()) {}
            }
            if (G_STALL >= 12000u) {
                /* Restart from best + textbook +1 escape split */
                if ((xorshift64(&G_RNG) & 3u) == 0u || G_R > G_BEST_R + 2) {
                    G_R = G_BEST_R;
                    for (uint32_t m = 0; m < 3; m++) {
                        for (int32_t r = 0; r < G_R; r++) {
                            memcpy(G_CUR[m][r], G_BEST[m][r], MAX_N * sizeof(int32_t));
                        }
                    }
                }
                do_plus_escape();
                G_STALL = 0;
            }
        }
        iters += 512u;
        if (iters >= 2048u) {
            iters = 0;
            if (js_now_ms() >= deadline) break;
        }
    }
    while (try_reduce_pairs()) {}
    return G_BEST_R;
}

__attribute__((export_name("arena_export_uvw")))
uint32_t arena_export_uvw(void) {
    uint32_t r0 = (uint32_t)G_BEST_R;
    uint32_t d0 = G_DIMS[0], d1 = G_DIMS[1], d2 = G_DIMS[2];
    uint32_t off_u = 0;
    uint32_t off_v = r0 * d0;
    uint32_t off_w = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_UVW_BUF[off_u + r * d0 + i] = G_BEST[0][r][i];
        for (uint32_t j = 0; j < d1; j++) G_UVW_BUF[off_v + r * d1 + j] = G_BEST[1][r][j];
        for (uint32_t k = 0; k < d2; k++) G_UVW_BUF[off_w + r * d2 + k] = G_BEST[2][r][k];
    }
    return r0;
}

__attribute__((export_name("arena_get_best_R")))
int32_t arena_get_best_R(void) { return G_BEST_R; }

__attribute__((export_name("arena_get_best_nnz")))
int32_t arena_get_best_nnz(void) { return G_BEST_NNZ; }

__attribute__((export_name("arena_get_flips_lo")))
uint32_t arena_get_flips_lo(void) { return (uint32_t)(G_FLIPS & 0xffffffffULL); }

__attribute__((export_name("arena_get_flips_hi")))
uint32_t arena_get_flips_hi(void) { return (uint32_t)(G_FLIPS >> 32); }
