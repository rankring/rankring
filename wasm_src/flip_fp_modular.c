/*
 * RANKRING — Public Open-Source Modular F_p (F_2 / F_3) Flip-Graph Scout (`flip_fp_modular.c`)
 * License: Apache-2.0
 *
 * Clean textbook bit-packed finite-field (F_2 & F_3) bilinear flip-graph scout
 * implementing RANKRING Fighter ABI v2 inside a fixed 4 MB static WASM footprint.
 * Zero private solver heuristics, zero libc, zero WASI.
 *
 * `solver_id`: 2 = F_2 (mod 2), 3 = F_3 (mod 3, default).
 */

#include <stdint.h>
#include <stddef.h>

#define ABI_VERSION 2u
#define MAX_N 16u
#define MAX_R 264u

__attribute__((import_module("env"), import_name("js_now_ms")))
extern double js_now_ms(void);

__attribute__((import_module("env"), import_name("js_on_drop")))
extern void js_on_drop(uint32_t from_r, uint32_t to_r, int32_t dropped_term_idx,
                       uint32_t flips_lo, uint32_t flips_hi);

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
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    *s = x; return x;
}

static int32_t G_T_BUF[MAX_N * MAX_N * MAX_N];
static int32_t G_UVW_BUF[3 * MAX_R * MAX_N];
static uint8_t G_CUR[3][MAX_R][MAX_N];
static uint8_t G_BEST[3][MAX_R][MAX_N];

static uint32_t G_DIMS[3] = {8, 8, 8};
static uint8_t  G_P = 3;
static int32_t  G_R = 0;
static int32_t  G_BEST_R = 0;
static int32_t  G_BEST_NNZ = 0;
static uint64_t G_RNG = 0x517cc1b727220a95ULL;
static uint64_t G_FLIPS = 0;
static uint32_t G_STALL = 0;

static inline uint8_t mod_p(int32_t x, uint8_t p) {
    int32_t r = x % (int32_t)p;
    return (uint8_t)(r < 0 ? r + (int32_t)p : r);
}

static inline int vec_zero_fp(const uint8_t *v, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (v[i] != 0) return 0;
    return 1;
}

static void canonicalize_fp(int32_t r) {
    if (G_P == 2) return;
    /* In F_3: scale U and V so first nonzero is 1, push sign into W */
    uint8_t neg = 0;
    for (uint32_t m = 0; m < 2; m++) {
        uint32_t n = G_DIMS[m];
        for (uint32_t i = 0; i < n; i++) {
            uint8_t v = G_CUR[m][r][i];
            if (v != 0) {
                if (v == 2) {
                    for (uint32_t j = 0; j < n; j++) if (G_CUR[m][r][j]) G_CUR[m][r][j] = (uint8_t)(3 - G_CUR[m][r][j]);
                    neg ^= 1;
                }
                break;
            }
        }
    }
    if (neg) {
        uint32_t n2 = G_DIMS[2];
        for (uint32_t i = 0; i < n2; i++) if (G_CUR[2][r][i]) G_CUR[2][r][i] = (uint8_t)(3 - G_CUR[2][r][i]);
    }
}

static inline int vec_eq_fp(const uint8_t *a, const uint8_t *b, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (a[i] != b[i]) return 0;
    return 1;
}

/* Returns scalar c in {1, p-1} if a == c*b over F_p (for p in {2,3}), else 0 */
static inline int vec_collinear_fp(const uint8_t *a, const uint8_t *b, uint32_t n) {
    if (vec_eq_fp(a, b, n)) return 1;
    if (G_P == 3) {
        for (uint32_t i = 0; i < n; i++) {
            uint8_t nb = b[i] ? (uint8_t)(3 - b[i]) : 0;
            if (a[i] != nb) return 0;
        }
        return 2;
    }
    return 0;
}

static int32_t compute_nnz_fp(uint8_t arr[3][MAX_R][MAX_N], int32_t R) {
    int32_t nz = 0;
    for (uint32_t m = 0; m < 3; m++) {
        uint32_t n = G_DIMS[m];
        for (int32_t r = 0; r < R; r++)
            for (uint32_t i = 0; i < n; i++) if (arr[m][r][i]) nz++;
    }
    return nz;
}

static void save_best_fp(int32_t dropped_idx, int32_t prev_r) {
    int32_t nnz = compute_nnz_fp(G_CUR, G_R);
    int imp_r = (G_R < G_BEST_R);
    if (!imp_r && !(G_R == G_BEST_R && nnz < G_BEST_NNZ)) return;
    G_BEST_R = G_R;
    G_BEST_NNZ = nnz;
    for (uint32_t m = 0; m < 3; m++)
        for (int32_t r = 0; r < G_R; r++)
            memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N);
    if (imp_r) {
        G_STALL = 0;
        js_on_drop((uint32_t)prev_r, (uint32_t)G_BEST_R, dropped_idx,
                   (uint32_t)(G_FLIPS & 0xffffffffULL), (uint32_t)(G_FLIPS >> 32));
    }
}

static void delete_term_fp(int32_t idx) {
    int32_t prev_r = G_R;
    int32_t last = G_R - 1;
    if (idx != last) {
        for (uint32_t m = 0; m < 3; m++) memcpy(G_CUR[m][idx], G_CUR[m][last], MAX_N);
    }
    G_R--;
    save_best_fp(idx, prev_r);
}

static int try_reduce_fp(void) {
    for (int32_t i = 0; i < G_R; i++) {
        if (vec_zero_fp(G_CUR[0][i], G_DIMS[0]) ||
            vec_zero_fp(G_CUR[1][i], G_DIMS[1]) ||
            vec_zero_fp(G_CUR[2][i], G_DIMS[2])) {
            delete_term_fp(i);
            return 1;
        }
        for (int32_t j = i + 1; j < G_R; j++) {
            for (uint32_t mf = 0; mf < 3; mf++) {
                uint32_t m1 = (mf + 1) % 3, m2 = (mf + 2) % 3;
                int c1 = vec_collinear_fp(G_CUR[m1][i], G_CUR[m1][j], G_DIMS[m1]);
                if (!c1) continue;
                int c2 = vec_collinear_fp(G_CUR[m2][i], G_CUR[m2][j], G_DIMS[m2]);
                if (!c2) continue;
                uint8_t coef = (uint8_t)((c1 * c2) % G_P);
                uint32_t nf = G_DIMS[mf];
                for (uint32_t k = 0; k < nf; k++) {
                    G_CUR[mf][j][k] = (uint8_t)((G_CUR[mf][j][k] + coef * G_CUR[mf][i][k]) % G_P);
                }
                canonicalize_fp(j);
                delete_term_fp(i);
                return 1;
            }
        }
    }
    return 0;
}

static void try_flip_fp(void) {
    if (G_R < 2) return;
    uint64_t r64 = xorshift64(&G_RNG);
    int32_t i = (int32_t)(r64 % (uint64_t)G_R);
    uint32_t ms = (uint32_t)((r64 >> 16) % 3u);
    uint32_t ns = G_DIMS[ms];
    int32_t start_j = (int32_t)((r64 >> 24) % (uint64_t)G_R);
    int32_t j = -1; int c = 0;
    for (int32_t step = 0; step < G_R; step++) {
        int32_t cand = (start_j + step) % G_R;
        if (cand == i) continue;
        c = vec_collinear_fp(G_CUR[ms][i], G_CUR[ms][cand], ns);
        if (c) { j = cand; break; }
    }
    if (j < 0) return;

    uint32_t mb = (ms + 1u + (uint32_t)((r64 >> 40) & 1u)) % 3u;
    uint32_t mc = 3u - ms - mb;
    uint8_t s = (G_P == 2) ? 1u : (uint8_t)(1u + ((r64 >> 41) & 1u));
    uint8_t eff = (uint8_t)((s * c) % G_P);
    uint8_t neg_s = (uint8_t)((G_P - s) % G_P);

    uint32_t nb = G_DIMS[mb], nc = G_DIMS[mc];
    for (uint32_t k = 0; k < nb; k++)
        G_CUR[mb][i][k] = (uint8_t)((G_CUR[mb][i][k] + eff * G_CUR[mb][j][k]) % G_P);
    for (uint32_t k = 0; k < nc; k++)
        G_CUR[mc][j][k] = (uint8_t)((G_CUR[mc][j][k] + neg_s * G_CUR[mc][i][k]) % G_P);
    G_FLIPS++;

    if (vec_zero_fp(G_CUR[mb][i], nb)) { delete_term_fp(i); return; }
    if (vec_zero_fp(G_CUR[mc][j], nc)) { delete_term_fp(j); return; }
    canonicalize_fp(i);
    canonicalize_fp(j);
}

__attribute__((export_name("arena_get_abi_version")))
uint32_t arena_get_abi_version(void) { return ABI_VERSION; }

__attribute__((export_name("arena_get_max_n")))
uint32_t arena_get_max_n(void) { return MAX_N; }

__attribute__((export_name("arena_get_max_r")))
uint32_t arena_get_max_r(void) { return MAX_R; }

__attribute__((export_name("arena_get_buf_ptr")))
int32_t *arena_get_buf_ptr(uint32_t kind) { return (kind == 0u) ? G_T_BUF : G_UVW_BUF; }

__attribute__((export_name("arena_init")))
int32_t arena_init(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t r0,
                   int32_t prime_p, int32_t max_coeff, uint32_t seed_lo, uint32_t seed_hi) {
    (void)max_coeff;
    if (d0 == 0 || d1 == 0 || d2 == 0 || d0 > MAX_N || d1 > MAX_N || d2 > MAX_N || r0 == 0 || r0 > MAX_R) return -1;
    G_P = (prime_p == 2) ? 2 : 3;
    G_DIMS[0] = d0; G_DIMS[1] = d1; G_DIMS[2] = d2;
    G_R = (int32_t)r0;
    G_RNG = ((uint64_t)seed_hi << 32) | (uint64_t)seed_lo;
    if (!G_RNG) G_RNG = 0x123456789abcdef1ULL;
    G_FLIPS = 0; G_STALL = 0;
    memset(G_CUR, 0, sizeof(G_CUR));
    memset(G_BEST, 0, sizeof(G_BEST));
    uint32_t off_v = r0 * d0, off_w = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_CUR[0][r][i] = mod_p(G_UVW_BUF[r * d0 + i], G_P);
        for (uint32_t j = 0; j < d1; j++) G_CUR[1][r][j] = mod_p(G_UVW_BUF[off_v + r * d1 + j], G_P);
        for (uint32_t k = 0; k < d2; k++) G_CUR[2][r][k] = mod_p(G_UVW_BUF[off_w + r * d2 + k], G_P);
        canonicalize_fp((int32_t)r);
    }
    G_BEST_R = G_R; G_BEST_NNZ = compute_nnz_fp(G_CUR, G_R);
    for (uint32_t m = 0; m < 3; m++)
        for (int32_t r = 0; r < G_R; r++) memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N);
    while (try_reduce_fp()) {}
    return G_BEST_R;
}

__attribute__((export_name("arena_step_ms")))
int32_t arena_step_ms(uint32_t solver_id, uint32_t budget_ms) {
    (void)solver_id;
    double deadline = js_now_ms() + (double)(budget_ms > 0 ? budget_ms : 20u);
    uint32_t iters = 0;
    while (1) {
        for (uint32_t k = 0; k < 1024u; k++) {
            try_flip_fp();
            G_STALL++;
            if ((G_STALL & 1023u) == 0u) while (try_reduce_fp()) {}
        }
        iters += 1024u;
        if (iters >= 4096u) {
            iters = 0;
            if (js_now_ms() >= deadline) break;
        }
    }
    while (try_reduce_fp()) {}
    return G_BEST_R;
}

__attribute__((export_name("arena_export_uvw")))
uint32_t arena_export_uvw(void) {
    uint32_t r0 = (uint32_t)G_BEST_R;
    uint32_t d0 = G_DIMS[0], d1 = G_DIMS[1], d2 = G_DIMS[2];
    uint32_t off_v = r0 * d0, off_w = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) { int32_t v = G_BEST[0][r][i]; G_UVW_BUF[r * d0 + i] = (G_P == 3 && v == 2) ? -1 : v; }
        for (uint32_t j = 0; j < d1; j++) { int32_t v = G_BEST[1][r][j]; G_UVW_BUF[off_v + r * d1 + j] = (G_P == 3 && v == 2) ? -1 : v; }
        for (uint32_t k = 0; k < d2; k++) { int32_t v = G_BEST[2][r][k]; G_UVW_BUF[off_w + r * d2 + k] = (G_P == 3 && v == 2) ? -1 : v; }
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
