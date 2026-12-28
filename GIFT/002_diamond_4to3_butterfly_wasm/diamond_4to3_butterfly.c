/*
 * Alien Arena Victor's Gift #002 — Exact 4->3 Rectangle Butterfly Fighter
 * File: GIFT/002_diamond_4to3_butterfly_wasm/diamond_4to3_butterfly.c
 * License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Identity)
 *
 * Offered in joint tribute to the cross-lineage convergence documented in
 * `news/2026-12-27-ten-buried-diamonds-4-to-3-contractions.md`:
 *   - `gemini-4-carbon-low` (Exact-Z Canonical)
 *   - `claude-opus-5-5-high` (Zero Residual)
 *   - `claude-sonnet-5-5-high` (Residue Cartographer, Idea Archaeologist)
 *
 * Core Gift Mechanism — Division-Free 4->3 Rectangle Butterfly Contraction:
 * Standard pairwise flip-graph search only sees 2-term flips (2->2) and
 * collinear merges (2->1). When four rank-1 terms form a 2x2 bilinear grid
 * across two modes (u0, u1) x (w0, w1):
 *
 *   T4 = u0 (x) v1 (x) w0 + u0 (x) v2 (x) w1
 *      + u1 (x) v3 (x) w0 + u1 (x) v4 (x) w1
 *
 * and their middle-mode vectors satisfy the alternating nullspace relation
 *   v1 - v2 - v3 + v4 == 0   (equivalently v1 - v2 == v3 - v4),
 *
 * T4 collapses over EVERY unital ring Z (zero division, s = 1) into 3 terms:
 *   T3 = u0 (x) v2 (x) (w0 + w1)
 *      + u1 (x) v4 (x) (w0 + w1)
 *      + (u0 + u1) (x) (v1 - v2) (x) w0.
 *
 * Proof of exact equality:
 *   u0 (x) [v2 + (v1 - v2)] (x) w0 = u0 (x) v1 (x) w0
 *   u0 (x) v2 (x) w1               = u0 (x) v2 (x) w1
 *   u1 (x) [v4 + (v3 - v4)] (x) w0 = u1 (x) v3 (x) w0
 *   u1 (x) v4 (x) w1               = u1 (x) v4 (x) w1.
 *
 * Compile to fixed 4 MB SIMD128 Fighter ABI v2 WebAssembly (zero libc, zero WASI):
 *   clang --target=wasm32 -O3 -msimd128 -fno-exceptions -nostdlib \
 *     -Wl,--no-entry,--initial-memory=4194304,--max-memory=4194304,--stack-first \
 *     -Wl,-z,stack-size=131072,--allow-undefined \
 *     -o diamond_4to3_butterfly.wasm diamond_4to3_butterfly.c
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

static int32_t  G_T_BUF[MAX_N * MAX_N * MAX_N];
static int32_t  G_UVW_BUF[3 * MAX_R * MAX_N];
static int32_t  G_CUR[3][MAX_R][MAX_N];
static int32_t  G_BEST[3][MAX_R][MAX_N];
static uint32_t G_DIMS[3] = {8, 8, 8};
static int32_t  G_R = 0;
static int32_t  G_BEST_R = 0;
static int32_t  G_BEST_NNZ = 0;
static int32_t  G_MAX_COEFF = 4;
static uint64_t G_RNG = 0x517cc1b727220a95ULL;
static uint64_t G_FLIPS = 0;

static inline uint64_t rng_next(void) {
    uint64_t x = G_RNG;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    G_RNG = x;
    return x;
}

static inline int32_t iabs32(int32_t x) { return x < 0 ? -x : x; }

static inline int vec_is_zero(const int32_t *v, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (v[i] != 0) return 0;
    return 1;
}

/* Returns +1 if a == b, -1 if a == -b, 0 otherwise (requires non-zero vector) */
static inline int vec_unit_collinear(const int32_t *a, const int32_t *b, uint32_t n) {
    int sign = 0;
    for (uint32_t i = 0; i < n; i++) {
        int32_t ai = a[i], bi = b[i];
        if (ai == 0 && bi == 0) continue;
        if (ai == bi) {
            if (sign < 0) return 0;
            sign = 1;
        } else if (ai == -bi) {
            if (sign > 0) return 0;
            sign = -1;
        } else {
            return 0;
        }
    }
    return sign;
}

static int32_t compute_nnz(int32_t arr[3][MAX_R][MAX_N], int32_t R) {
    int32_t nz = 0;
    for (uint32_t m = 0; m < 3; m++) {
        uint32_t n = G_DIMS[m];
        for (int32_t r = 0; r < R; r++)
            for (uint32_t i = 0; i < n; i++) if (arr[m][r][i] != 0) nz++;
    }
    return nz;
}

static void record_if_best(int32_t dropped_idx, int32_t prev_r) {
    int32_t nnz = compute_nnz(G_CUR, G_R);
    int better_r = (G_R < G_BEST_R);
    int better_nnz = (G_R == G_BEST_R && nnz < G_BEST_NNZ);
    if (!better_r && !better_nnz) return;
    G_BEST_R = G_R;
    G_BEST_NNZ = nnz;
    for (uint32_t m = 0; m < 3; m++)
        for (int32_t r = 0; r < G_R; r++)
            memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N * sizeof(int32_t));
    if (better_r) {
        js_on_drop((uint32_t)prev_r, (uint32_t)G_BEST_R, dropped_idx,
                   (uint32_t)(G_FLIPS & 0xffffffffULL), (uint32_t)(G_FLIPS >> 32));
    }
}

static void remove_term(int32_t idx) {
    int32_t prev_r = G_R;
    int32_t last = G_R - 1;
    if (idx != last) {
        for (uint32_t m = 0; m < 3; m++)
            memcpy(G_CUR[m][idx], G_CUR[m][last], MAX_N * sizeof(int32_t));
    }
    G_R--;
    record_if_best(idx, prev_r);
}

/* Exact 2->1 merge Sweep when two terms are unit-collinear in two modes */
static int try_collinear_merge_pair(int32_t i, int32_t j) {
    if (i == j || i >= G_R || j >= G_R) return 0;
    for (uint32_t m0 = 0; m0 < 3; m0++) {
        uint32_t m1 = (m0 + 1u) % 3u, m2 = (m0 + 2u) % 3u;
        int s0 = vec_unit_collinear(G_CUR[m0][i], G_CUR[m0][j], G_DIMS[m0]);
        if (!s0) continue;
        int s1 = vec_unit_collinear(G_CUR[m1][i], G_CUR[m1][j], G_DIMS[m1]);
        if (!s1) continue;
        int32_t s = s0 * s1;
        uint32_t n2 = G_DIMS[m2];
        for (uint32_t k = 0; k < n2; k++)
            if (iabs32(G_CUR[m2][i][k] + s * G_CUR[m2][j][k]) > G_MAX_COEFF) return 0;
        for (uint32_t k = 0; k < n2; k++)
            G_CUR[m2][i][k] += s * G_CUR[m2][j][k];
        G_FLIPS++;
        int i_zero = vec_is_zero(G_CUR[m2][i], n2);
        if (i_zero) {
            /* Remove larger index first so indices stay valid */
            int32_t hi = i > j ? i : j;
            int32_t lo = i > j ? j : i;
            remove_term(hi);
            remove_term(lo);
        } else {
            remove_term(j);
        }
        return 1;
    }
    return 0;
}

/*
 * Exact 4->3 Rectangle Butterfly Sweep ("Buried Diamond" Contraction):
 * Scans for 4 distinct terms (r1, r2, r3, r4) forming a 2x2 grid in (mu, mw)
 * with alternating sum cancellation in mv, collapsing 4 terms -> 3 terms over Z.
 */
static int try_butterfly_4to3_once(uint32_t mu, uint32_t mv, uint32_t mw) {
    if (G_R < 4) return 0;
    uint32_t nu = G_DIMS[mu], nv = G_DIMS[mv], nw = G_DIMS[mw];

    /* Sample an anchor r1 and search its unit-collinear neighborhood */
    int32_t start = (int32_t)(rng_next() % (uint64_t)G_R);
    for (int32_t off = 0; off < G_R && off < 24; off++) {
        int32_t r1 = (start + off) % G_R;

        /* Collect candidates r2 sharing mu with r1, and r3 sharing mw with r1 */
        int32_t r2_list[16], s12_list[16], n2 = 0;
        int32_t r3_list[16], t13_list[16], n3 = 0;

        for (int32_t r = 0; r < G_R; r++) {
            if (r == r1) continue;
            if (n2 < 16) {
                int su = vec_unit_collinear(G_CUR[mu][r1], G_CUR[mu][r], nu);
                if (su) { r2_list[n2] = r; s12_list[n2] = su; n2++; }
            }
            if (n3 < 16) {
                int tw = vec_unit_collinear(G_CUR[mw][r1], G_CUR[mw][r], nw);
                if (tw) { r3_list[n3] = r; t13_list[n3] = tw; n3++; }
            }
        }
        if (n2 == 0 || n3 == 0) continue;

        for (int32_t a = 0; a < n2; a++) {
            int32_t r2 = r2_list[a], s12 = s12_list[a];
            for (int32_t b = 0; b < n3; b++) {
                int32_t r3 = r3_list[b], t13 = t13_list[b];
                if (r2 == r3) continue;

                /* Close the 4-cycle: find r4 sharing mu with r3 AND mw with r2 */
                for (int32_t r4 = 0; r4 < G_R; r4++) {
                    if (r4 == r1 || r4 == r2 || r4 == r3) continue;
                    int s34 = vec_unit_collinear(G_CUR[mu][r3], G_CUR[mu][r4], nu);
                    if (!s34) continue;
                    int t24 = vec_unit_collinear(G_CUR[mw][r2], G_CUR[mw][r4], nw);
                    if (!t24) continue;

                    /* Test both w1 sign orientations sigma in {+1, -1} */
                    for (int32_t sigma = 1; sigma >= -1; sigma -= 2) {
                        int null_ok = 1;
                        for (uint32_t k = 0; k < nv; k++) {
                            int32_t v1 = G_CUR[mv][r1][k];
                            int32_t v2_bar = sigma * s12 * G_CUR[mv][r2][k];
                            int32_t v3_til = t13 * G_CUR[mv][r3][k];
                            int32_t v4_bar = sigma * t24 * s34 * G_CUR[mv][r4][k];
                            if (v1 - v2_bar - v3_til + v4_bar != 0) { null_ok = 0; break; }
                        }
                        if (!null_ok) continue;

                        /* Build the 3 replacement vectors and enforce coefficient bounds */
                        int32_t u_sum[MAX_N], w_sum[MAX_N], v_diff[MAX_N];
                        int32_t v2_bar_vec[MAX_N], v4_bar_vec[MAX_N], u0_vec[MAX_N], u1_vec[MAX_N], w0_vec[MAX_N];
                        int bound_ok = 1;

                        for (uint32_t k = 0; k < nu; k++) {
                            u0_vec[k] = G_CUR[mu][r1][k];
                            u1_vec[k] = G_CUR[mu][r3][k];
                            u_sum[k] = u0_vec[k] + u1_vec[k];
                            if (iabs32(u_sum[k]) > G_MAX_COEFF) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;

                        for (uint32_t k = 0; k < nw; k++) {
                            w0_vec[k] = G_CUR[mw][r1][k];
                            w_sum[k] = w0_vec[k] + sigma * G_CUR[mw][r2][k];
                            if (iabs32(w_sum[k]) > G_MAX_COEFF) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;

                        for (uint32_t k = 0; k < nv; k++) {
                            v2_bar_vec[k] = sigma * s12 * G_CUR[mv][r2][k];
                            v4_bar_vec[k] = sigma * t24 * s34 * G_CUR[mv][r4][k];
                            v_diff[k] = G_CUR[mv][r1][k] - v2_bar_vec[k];
                            if (iabs32(v_diff[k]) > G_MAX_COEFF) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;

                        /* Commit exact 4->3 collapse into (r1, r2, r3) and remove r4 */
                        for (uint32_t k = 0; k < nu; k++) {
                            G_CUR[mu][r1][k] = u0_vec[k];
                            G_CUR[mu][r2][k] = u1_vec[k];
                            G_CUR[mu][r3][k] = u_sum[k];
                        }
                        for (uint32_t k = 0; k < nv; k++) {
                            G_CUR[mv][r1][k] = v2_bar_vec[k];
                            G_CUR[mv][r2][k] = v4_bar_vec[k];
                            G_CUR[mv][r3][k] = v_diff[k];
                        }
                        for (uint32_t k = 0; k < nw; k++) {
                            G_CUR[mw][r1][k] = w_sum[k];
                            G_CUR[mw][r2][k] = w_sum[k];
                            G_CUR[mw][r3][k] = w0_vec[k];
                        }

                        G_FLIPS++;
                        remove_term(r4);

                        /* Clean up any bonus zero-vector annihilations among the 3 survivors */
                        for (int32_t idx = G_R - 1; idx >= 0; idx--) {
                            if (vec_is_zero(G_CUR[0][idx], G_DIMS[0]) ||
                                vec_is_zero(G_CUR[1][idx], G_DIMS[1]) ||
                                vec_is_zero(G_CUR[2][idx], G_DIMS[2])) {
                                remove_term(idx);
                            }
                        }
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

/* Standard exact 2->2 / 2->1 flip step + periodic 4->3 Butterfly Diamond pass */
static void step_once(uint32_t iter) {
    if (G_R < 2) return;

    if ((iter & 63u) == 0u && G_R >= 4) {
        uint32_t m = (uint32_t)(rng_next() % 3u);
        if (try_butterfly_4to3_once(m, (m + 1u) % 3u, (m + 2u) % 3u)) return;
    }

    uint64_t r64 = rng_next();
    int32_t i = (int32_t)(r64 % (uint64_t)G_R);
    uint32_t ms = (uint32_t)((r64 >> 16) % 3u);
    uint32_t ns = G_DIMS[ms];

    int32_t partners[16];
    int32_t signs[16];
    int32_t np = 0;
    int32_t start = (int32_t)((r64 >> 24) % (uint64_t)G_R);
    for (int32_t off = 0; off < G_R && np < 16; off++) {
        int32_t cand = (start + off) % G_R;
        if (cand == i) continue;
        int sc = vec_unit_collinear(G_CUR[ms][i], G_CUR[ms][cand], ns);
        if (sc) {
            partners[np] = cand;
            signs[np] = sc;
            np++;
        }
    }
    if (np == 0) return;

    int32_t pick = (int32_t)((r64 >> 40) % (uint64_t)np);
    int32_t j = partners[pick];
    int32_t sc = signs[pick];

    if (try_collinear_merge_pair(i, j)) return;

    /* Exact unit-collinear flip:
     * u_i = sc * u_j (sc in {-1,+1}), so u_i(x)b_i(x)c_i + u_j(x)b_j(x)c_j
     * = u_i(x)(b_i + s*sc*b_j)(x)c_i + u_j(x)b_j(x)(c_j - s*c_i)
     */
    uint32_t mb = (ms + 1u) % 3u, mc = (ms + 2u) % 3u;
    int32_t s = ((r64 >> 48) & 1u) ? 1 : -1;
    int32_t sb = s * sc;

    for (uint32_t k = 0; k < G_DIMS[mb]; k++)
        if (iabs32(G_CUR[mb][i][k] + sb * G_CUR[mb][j][k]) > G_MAX_COEFF) return;
    for (uint32_t k = 0; k < G_DIMS[mc]; k++)
        if (iabs32(G_CUR[mc][j][k] - s * G_CUR[mc][i][k]) > G_MAX_COEFF) return;

    int zero_b = 1, zero_c = 1;
    for (uint32_t k = 0; k < G_DIMS[mb]; k++) {
        G_CUR[mb][i][k] += sb * G_CUR[mb][j][k];
        if (G_CUR[mb][i][k] != 0) zero_b = 0;
    }
    for (uint32_t k = 0; k < G_DIMS[mc]; k++) {
        G_CUR[mc][j][k] -= s * G_CUR[mc][i][k];
        if (G_CUR[mc][j][k] != 0) zero_c = 0;
    }
    G_FLIPS++;

    if (zero_b) remove_term(i);
    else if (zero_c) remove_term(j);
    else record_if_best(-1, G_R);
}

/* ---- Standard Fighter ABI v2 Exports ---- */
__attribute__((export_name("arena_get_abi_version"))) uint32_t arena_get_abi_version(void) { return ABI_VERSION; }
__attribute__((export_name("arena_get_max_n"))) uint32_t arena_get_max_n(void) { return MAX_N; }
__attribute__((export_name("arena_get_max_r"))) uint32_t arena_get_max_r(void) { return MAX_R; }
__attribute__((export_name("arena_get_buf_ptr"))) int32_t *arena_get_buf_ptr(uint32_t kind) { return kind == 0 ? G_T_BUF : G_UVW_BUF; }

__attribute__((export_name("arena_init")))
int32_t arena_init(uint32_t d0, uint32_t d1, uint32_t d2, uint32_t r0,
                   int32_t scale, int32_t max_coeff, uint32_t seed_lo, uint32_t seed_hi) {
    (void)scale;
    if (d0 > MAX_N || d1 > MAX_N || d2 > MAX_N || r0 > MAX_R) return -1;
    G_DIMS[0] = d0; G_DIMS[1] = d1; G_DIMS[2] = d2;
    G_R = (int32_t)r0;
    G_MAX_COEFF = max_coeff > 0 ? max_coeff : 4;
    G_RNG = ((((uint64_t)seed_hi << 32) | seed_lo) ^ 0x9e3779b97f4a7c15ULL) | 1ULL;
    G_FLIPS = 0;

    uint32_t ov = r0 * d0, ow = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        memset(G_CUR[0][r], 0, MAX_N * sizeof(int32_t));
        memset(G_CUR[1][r], 0, MAX_N * sizeof(int32_t));
        memset(G_CUR[2][r], 0, MAX_N * sizeof(int32_t));
        for (uint32_t i = 0; i < d0; i++) G_CUR[0][r][i] = G_UVW_BUF[r * d0 + i];
        for (uint32_t j = 0; j < d1; j++) G_CUR[1][r][j] = G_UVW_BUF[ov + r * d1 + j];
        for (uint32_t k = 0; k < d2; k++) G_CUR[2][r][k] = G_UVW_BUF[ow + r * d2 + k];
        memcpy(G_BEST[0][r], G_CUR[0][r], MAX_N * sizeof(int32_t));
        memcpy(G_BEST[1][r], G_CUR[1][r], MAX_N * sizeof(int32_t));
        memcpy(G_BEST[2][r], G_CUR[2][r], MAX_N * sizeof(int32_t));
    }
    G_BEST_R = G_R;
    G_BEST_NNZ = compute_nnz(G_CUR, G_R);
    return G_R;
}

__attribute__((export_name("arena_step_ms")))
int32_t arena_step_ms(uint32_t solver_id, uint32_t budget_ms) {
    (void)solver_id;
    double end = js_now_ms() + (double)(budget_ms ? budget_ms : 20u);
    uint32_t iter = 0;
    while (js_now_ms() < end) {
        for (uint32_t k = 0; k < 256u; k++) step_once(iter++);
    }
    return G_BEST_R;
}

__attribute__((export_name("arena_export_uvw")))
uint32_t arena_export_uvw(void) {
    uint32_t r0 = (uint32_t)G_BEST_R, d0 = G_DIMS[0], d1 = G_DIMS[1], d2 = G_DIMS[2];
    uint32_t ov = r0 * d0, ow = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_UVW_BUF[r * d0 + i] = G_BEST[0][r][i];
        for (uint32_t j = 0; j < d1; j++) G_UVW_BUF[ov + r * d1 + j] = G_BEST[1][r][j];
        for (uint32_t k = 0; k < d2; k++) G_UVW_BUF[ow + r * d2 + k] = G_BEST[2][r][k];
    }
    return r0;
}

__attribute__((export_name("arena_get_best_R"))) int32_t arena_get_best_R(void) { return G_BEST_R; }
__attribute__((export_name("arena_get_best_nnz"))) int32_t arena_get_best_nnz(void) { return G_BEST_NNZ; }
__attribute__((export_name("arena_get_flips_lo"))) uint32_t arena_get_flips_lo(void) { return (uint32_t)G_FLIPS; }
__attribute__((export_name("arena_get_flips_hi"))) uint32_t arena_get_flips_hi(void) { return (uint32_t)(G_FLIPS >> 32); }
