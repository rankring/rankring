/*
 * RANKRING — Supercharged Public-Gift Fighter (`gift_hydra_v2.c`)
 * License: Apache-2.0 (Code) / CC0-1.0 (Mathematical Witnesses)
 *
 * Synthesizes ONLY open, publicly gifted mechanisms from RANKRING `GIFT/`:
 *   1. Projective canonical sign normalization + O(1) FNV-1a direction hashing
 *      with maintained collision lists (instant lookup of all collinear partners).
 *   2. Immediate exact 2->1 collinear merge & zero-vector elimination after EVERY flip
 *      (never letting created reductions get overwritten before detection).
 *   3. GIFT/003 (Astra Heavyweight, openai/gpt-6.3-astra):
 *      - Dual-sign flip evaluation (tests both t=+1 and t=-1 simultaneously)
 *      - Post-flip projective-collision lookahead scoring (counts newly created
 *        exact hash collisions with other active rows, +1000 instant annihilation!)
 *      - Exact 1-hot coordinate-split escape (`f -> e + (f - e)`) on stagnation
 *   4. GIFT/002 (Buried Diamond Tribute):
 *      - Exact division-free 4->3 Rectangle Butterfly contraction over Z.
 *   5. Adaptive coefficient-bound annealing (cycles max|c| across 1, 2, 3, 4 on restarts
 *      so workers hunt both pure-ternary {-1,0,+1} crystals and general exact-Z drops).
 *
 * Compile to fixed 4 MB SIMD128 Fighter ABI v2 WASM (zero libc, zero WASI):
 *   clang --target=wasm32 -O3 -msimd128 -fno-exceptions -nostdlib \
 *     -Wl,--no-entry,--initial-memory=4194304,--max-memory=4194304,--stack-first \
 *     -Wl,-z,stack-size=131072,--allow-undefined \
 *     -o gift_hydra_v2.wasm gift_hydra_v2.c
 */

#include <stdint.h>
#include <stddef.h>

#define ABI_VERSION 2u
#define MAX_N 16u
#define MAX_R 264u
#define HASH_BITS 10u
#define HASH_SIZE (1u << HASH_BITS)
#define HASH_MASK (HASH_SIZE - 1u)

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

/* ---- Static Linear Memory (well under 4 MB) ---- */
static int32_t  G_T_BUF[MAX_N * MAX_N * MAX_N];
static int32_t  G_UVW_BUF[3 * MAX_R * MAX_N];
static int32_t  G_CUR[3][MAX_R][MAX_N];
static int32_t  G_BEST[3][MAX_R][MAX_N];
static uint32_t G_HASH[3][MAX_R];

/* O(1) per-mode projective hash bucket linked lists */
static int16_t  G_HEAD[3][HASH_SIZE];
static int16_t  G_NEXT[3][MAX_R];
static int16_t  G_PREV[3][MAX_R];

static uint32_t G_DIMS[3] = {8, 8, 8};
static int32_t  G_BASE_MAX_COEFF = 2;
static int32_t  G_EFF_MAX_COEFF = 2;
static int32_t  G_R = 0;
static int32_t  G_BEST_R = 0;
static int32_t  G_BEST_NNZ = 0;
static uint64_t G_RNG = 0x517cc1b727220a95ULL;
static uint64_t G_FLIPS = 0;
static uint32_t G_STALL = 0;
static uint32_t G_RESTARTS = 0;

static inline uint64_t rng_next(void) {
    uint64_t x = G_RNG;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    G_RNG = x;
    return x;
}

static inline int32_t iabs32(int32_t x) { return x < 0 ? -x : x; }

/* Sign-invariant canonical hash: normalizes sign by first non-zero coordinate */
static inline uint32_t hash_vec_proj(const int32_t *v, uint32_t n) {
    int32_t sgn = 0;
    uint32_t h = 2166136261u;
    for (uint32_t i = 0; i < n; i++) {
        int32_t x = v[i];
        if (sgn == 0 && x != 0) sgn = (x < 0) ? -1 : 1;
        int32_t cx = (sgn < 0) ? -x : x;
        h ^= (uint32_t)(cx + 128);
        h *= 16777619u;
    }
    return h ^ (h >> 16);
}

static inline int vec_is_zero(const int32_t *v, uint32_t n) {
    for (uint32_t i = 0; i < n; i++) if (v[i] != 0) return 0;
    return 1;
}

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

static inline void hash_unlink(uint32_t m, int32_t r) {
    uint32_t b = G_HASH[m][r] & HASH_MASK;
    int16_t p = G_PREV[m][r];
    int16_t nx = G_NEXT[m][r];
    if (p >= 0) G_NEXT[m][p] = nx;
    else G_HEAD[m][b] = nx;
    if (nx >= 0) G_PREV[m][nx] = p;
    G_PREV[m][r] = -1;
    G_NEXT[m][r] = -1;
}

static inline void hash_link(uint32_t m, int32_t r) {
    uint32_t h = hash_vec_proj(G_CUR[m][r], G_DIMS[m]);
    G_HASH[m][r] = h;
    uint32_t b = h & HASH_MASK;
    int16_t old_head = G_HEAD[m][b];
    G_PREV[m][r] = -1;
    G_NEXT[m][r] = old_head;
    if (old_head >= 0) G_PREV[m][old_head] = (int16_t)r;
    G_HEAD[m][b] = (int16_t)r;
}

static void rebuild_all_hashes(void) {
    for (uint32_t m = 0; m < 3; m++) {
        for (uint32_t b = 0; b < HASH_SIZE; b++) G_HEAD[m][b] = -1;
        for (int32_t r = 0; r < G_R; r++) hash_link(m, r);
    }
}

static inline void canonicalize_term_signs(int32_t r) {
    int32_t flip_w = 1;
    for (uint32_t m = 0; m < 2; m++) {
        uint32_t n = G_DIMS[m];
        for (uint32_t i = 0; i < n; i++) {
            int32_t v = G_CUR[m][r][i];
            if (v != 0) {
                if (v < 0) {
                    for (uint32_t j = i; j < n; j++) G_CUR[m][r][j] = -G_CUR[m][r][j];
                    flip_w = -flip_w;
                }
                break;
            }
        }
    }
    if (flip_w < 0) {
        uint32_t n2 = G_DIMS[2];
        for (uint32_t i = 0; i < n2; i++) G_CUR[2][r][i] = -G_CUR[2][r][i];
    }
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
        G_STALL = 0;
        js_on_drop((uint32_t)prev_r, (uint32_t)G_BEST_R, dropped_idx,
                   (uint32_t)(G_FLIPS & 0xffffffffULL), (uint32_t)(G_FLIPS >> 32));
    }
}

static void remove_term(int32_t idx) {
    int32_t prev_r = G_R;
    int32_t last = G_R - 1;
    for (uint32_t m = 0; m < 3; m++) hash_unlink(m, idx);
    if (idx != last) {
        for (uint32_t m = 0; m < 3; m++) {
            hash_unlink(m, last);
            memcpy(G_CUR[m][idx], G_CUR[m][last], MAX_N * sizeof(int32_t));
            hash_link(m, idx);
        }
    }
    G_R--;
    record_if_best(idx, prev_r);
}

/* Count exact projective collisions of candidate vector `cand` in mode `m` against active rows != skip1, skip2 */
static inline int32_t count_proj_collisions(uint32_t m, const int32_t *cand, int32_t skip1, int32_t skip2) {
    uint32_t n = G_DIMS[m];
    uint32_t h = hash_vec_proj(cand, n);
    int32_t cnt = 0;
    for (int16_t r = G_HEAD[m][h & HASH_MASK]; r >= 0; r = G_NEXT[m][r]) {
        if (r == skip1 || r == skip2) continue;
        if (G_HASH[m][r] == h && vec_unit_collinear(cand, G_CUR[m][r], n) != 0) cnt++;
    }
    return cnt;
}

/* Immediate O(deg) check for any 2->1 merge involving term `idx` */
static int reduce_around_term(int32_t idx) {
    if (idx < 0 || idx >= G_R) return 0;
    if (vec_is_zero(G_CUR[0][idx], G_DIMS[0]) ||
        vec_is_zero(G_CUR[1][idx], G_DIMS[1]) ||
        vec_is_zero(G_CUR[2][idx], G_DIMS[2])) {
        remove_term(idx);
        return 1;
    }
    for (uint32_t m0 = 0; m0 < 3; m0++) {
        uint32_t m1 = (m0 + 1u) % 3u, m2 = (m0 + 2u) % 3u;
        uint32_t h0 = G_HASH[m0][idx];
        for (int16_t j = G_HEAD[m0][h0 & HASH_MASK]; j >= 0; j = G_NEXT[m0][j]) {
            if (j == idx || G_HASH[m0][j] != h0) continue;
            if (G_HASH[m1][j] != G_HASH[m1][idx]) continue;
            int s0 = vec_unit_collinear(G_CUR[m0][idx], G_CUR[m0][j], G_DIMS[m0]);
            if (!s0) continue;
            int s1 = vec_unit_collinear(G_CUR[m1][idx], G_CUR[m1][j], G_DIMS[m1]);
            if (!s1) continue;
            int32_t s = s0 * s1;
            uint32_t n2 = G_DIMS[m2];
            int32_t nv[MAX_N];
            int ok = 1, all_zero = 1;
            int32_t cap = G_EFF_MAX_COEFF < 4 ? 4 : G_EFF_MAX_COEFF;
            for (uint32_t k = 0; k < n2; k++) {
                int32_t val = G_CUR[m2][idx][k] + s * G_CUR[m2][j][k];
                if (iabs32(val) > cap) { ok = 0; break; }
                nv[k] = val;
                if (val != 0) all_zero = 0;
            }
            if (!ok) continue;
            G_FLIPS++;
            if (all_zero) {
                int32_t hi = idx > j ? idx : j;
                int32_t lo = idx > j ? j : idx;
                remove_term(hi);
                remove_term(lo);
                return 1;
            }
            hash_unlink(m2, idx);
            memcpy(G_CUR[m2][idx], nv, n2 * sizeof(int32_t));
            canonicalize_term_signs(idx);
            hash_link(m2, idx);
            remove_term(j);
            /* Recursively check if the newly merged term merges again! */
            int32_t survivor = (idx == G_R) ? j : idx;
            reduce_around_term(survivor);
            return 1;
        }
    }
    return 0;
}

static void full_reduce_sweep(void) {
    int changed = 1;
    while (changed) {
        changed = 0;
        for (int32_t i = 0; i < G_R; i++) {
            if (reduce_around_term(i)) { changed = 1; break; }
        }
    }
}

/* GIFT/002 Exact 4->3 Rectangle Butterfly Contraction accelerated by hash buckets */
static int try_butterfly_4to3_once(uint32_t mu, uint32_t mv, uint32_t mw) {
    if (G_R < 4) return 0;
    uint32_t nu = G_DIMS[mu], nv = G_DIMS[mv], nw = G_DIMS[mw];
    int32_t start = (int32_t)(rng_next() % (uint64_t)G_R);
    int32_t cap = G_EFF_MAX_COEFF < 3 ? 3 : G_EFF_MAX_COEFF;

    for (int32_t off = 0; off < G_R && off < 16; off++) {
        int32_t r1 = (start + off) % G_R;
        int32_t r2_list[12], s12_list[12], n2 = 0;
        int32_t r3_list[12], t13_list[12], n3 = 0;

        uint32_t hu1 = G_HASH[mu][r1];
        for (int16_t r = G_HEAD[mu][hu1 & HASH_MASK]; r >= 0 && n2 < 12; r = G_NEXT[mu][r]) {
            if (r == r1 || G_HASH[mu][r] != hu1) continue;
            int su = vec_unit_collinear(G_CUR[mu][r1], G_CUR[mu][r], nu);
            if (su) { r2_list[n2] = r; s12_list[n2] = su; n2++; }
        }
        if (n2 == 0) continue;

        uint32_t hw1 = G_HASH[mw][r1];
        for (int16_t r = G_HEAD[mw][hw1 & HASH_MASK]; r >= 0 && n3 < 12; r = G_NEXT[mw][r]) {
            if (r == r1 || G_HASH[mw][r] != hw1) continue;
            int tw = vec_unit_collinear(G_CUR[mw][r1], G_CUR[mw][r], nw);
            if (tw) { r3_list[n3] = r; t13_list[n3] = tw; n3++; }
        }
        if (n3 == 0) continue;

        for (int32_t a = 0; a < n2; a++) {
            int32_t r2 = r2_list[a], s12 = s12_list[a];
            uint32_t hw2 = G_HASH[mw][r2];
            for (int32_t b = 0; b < n3; b++) {
                int32_t r3 = r3_list[b], t13 = t13_list[b];
                if (r2 == r3) continue;
                uint32_t hu3 = G_HASH[mu][r3];

                /* Only iterate bucket matching hu3 & check hw2 in O(1) */
                for (int16_t r4 = G_HEAD[mu][hu3 & HASH_MASK]; r4 >= 0; r4 = G_NEXT[mu][r4]) {
                    if (r4 == r1 || r4 == r2 || r4 == r3) continue;
                    if (G_HASH[mu][r4] != hu3 || G_HASH[mw][r4] != hw2) continue;
                    int s34 = vec_unit_collinear(G_CUR[mu][r3], G_CUR[mu][r4], nu);
                    if (!s34) continue;
                    int t24 = vec_unit_collinear(G_CUR[mw][r2], G_CUR[mw][r4], nw);
                    if (!t24) continue;

                    for (int32_t sigma = 1; sigma >= -1; sigma -= 2) {
                        int null_ok = 1;
                        for (uint32_t k = 0; k < nv; k++) {
                            int32_t v1 = G_CUR[mv][r1][k];
                            int32_t v2_b = sigma * s12 * G_CUR[mv][r2][k];
                            int32_t v3_t = t13 * G_CUR[mv][r3][k];
                            int32_t v4_b = sigma * t24 * s34 * G_CUR[mv][r4][k];
                            if (v1 - v2_b - v3_t + v4_b != 0) { null_ok = 0; break; }
                        }
                        if (!null_ok) continue;

                        int32_t u_sum[MAX_N], w_sum[MAX_N], v_diff[MAX_N];
                        int32_t v2_b_v[MAX_N], v4_b_v[MAX_N], u0_v[MAX_N], u1_v[MAX_N], w0_v[MAX_N];
                        int bound_ok = 1;
                        for (uint32_t k = 0; k < nu; k++) {
                            u0_v[k] = G_CUR[mu][r1][k];
                            u1_v[k] = G_CUR[mu][r3][k];
                            u_sum[k] = u0_v[k] + u1_v[k];
                            if (iabs32(u_sum[k]) > cap) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;
                        for (uint32_t k = 0; k < nw; k++) {
                            w0_v[k] = G_CUR[mw][r1][k];
                            w_sum[k] = w0_v[k] + sigma * G_CUR[mw][r2][k];
                            if (iabs32(w_sum[k]) > cap) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;
                        for (uint32_t k = 0; k < nv; k++) {
                            v2_b_v[k] = sigma * s12 * G_CUR[mv][r2][k];
                            v4_b_v[k] = sigma * t24 * s34 * G_CUR[mv][r4][k];
                            v_diff[k] = G_CUR[mv][r1][k] - v2_b_v[k];
                            if (iabs32(v_diff[k]) > cap) { bound_ok = 0; break; }
                        }
                        if (!bound_ok) continue;

                        /* Commit exact 4->3 contraction */
                        for (uint32_t k = 0; k < nu; k++) {
                            G_CUR[mu][r1][k] = u0_v[k];
                            G_CUR[mu][r2][k] = u1_v[k];
                            G_CUR[mu][r3][k] = u_sum[k];
                        }
                        for (uint32_t k = 0; k < nv; k++) {
                            G_CUR[mv][r1][k] = v2_b_v[k];
                            G_CUR[mv][r2][k] = v4_b_v[k];
                            G_CUR[mv][r3][k] = v_diff[k];
                        }
                        for (uint32_t k = 0; k < nw; k++) {
                            G_CUR[mw][r1][k] = w_sum[k];
                            G_CUR[mw][r2][k] = w_sum[k];
                            G_CUR[mw][r3][k] = w0_v[k];
                        }
                        canonicalize_term_signs(r1);
                        canonicalize_term_signs(r2);
                        canonicalize_term_signs(r3);
                        G_FLIPS++;
                        remove_term(r4);
                        rebuild_all_hashes();
                        full_reduce_sweep();
                        return 1;
                    }
                }
            }
        }
    }
    return 0;
}

/*
 * GIFT/003 (Astra Heavyweight) Guided Dual-Sign Lookahead Flip:
 * Picks an active collinear pair (i, j) via O(1) hash buckets, evaluates BOTH
 * flip signs t in {+1, -1} (and both orientation swaps on small samples),
 * scoring immediate annihilations (+1000), newly induced projective collisions
 * (+32 per collision, matching Astra's +0.32 weight), and coefficient growth (-8).
 */
static void guided_flip_step(uint32_t iter) {
    if (G_R < 2) return;

    if ((iter & 31u) == 0u && G_R >= 4) {
        uint32_t m = (uint32_t)(rng_next() % 3u);
        if (try_butterfly_4to3_once(m, (m + 1u) % 3u, (m + 2u) % 3u)) return;
    }

    uint64_t r64 = rng_next();
    uint32_t ms = (uint32_t)(r64 % 3u);
    uint32_t ns = G_DIMS[ms];

    /* Sample up to 6 random terms to find a live collision bucket quickly */
    int32_t i = -1, j = -1, sc = 0;
    for (int tries = 0; tries < 6; tries++) {
        uint64_t q = rng_next();
        int32_t cand_i = (int32_t)(q % (uint64_t)G_R);
        uint32_t hi = G_HASH[ms][cand_i];
        int32_t partners[16], psigns[16], np = 0;
        for (int16_t r = G_HEAD[ms][hi & HASH_MASK]; r >= 0 && np < 16; r = G_NEXT[ms][r]) {
            if (r == cand_i || G_HASH[ms][r] != hi) continue;
            int s = vec_unit_collinear(G_CUR[ms][cand_i], G_CUR[ms][r], ns);
            if (s) { partners[np] = r; psigns[np] = s; np++; }
        }
        if (np > 0) {
            int32_t pick = (int32_t)((q >> 24) % (uint64_t)np);
            i = cand_i;
            j = partners[pick];
            sc = psigns[pick];
            break;
        }
        ms = (ms + 1u) % 3u;
        ns = G_DIMS[ms];
    }
    if (i < 0) return;

    /* Evaluate BOTH flip role orientations (mb,mc) and BOTH signs t in {+1,-1} -> 4 exact candidates */
    int32_t best_score = -1000000;
    uint32_t best_mb = 0, best_mc = 0;
    int32_t best_nb[MAX_N], best_nc[MAX_N];
    int best_zb = 0, best_zc = 0;
    int found = 0;

    int32_t score_noise_mask = ((iter & 3u) == 0u) ? 255u : 63u;
    int32_t col_weight = ((iter & 3u) == 0u) ? 12 : 28;

    for (uint32_t swap = 0; swap < 2; swap++) {
        uint32_t mb = (ms + 1u + swap) % 3u;
        uint32_t mc = 3u - ms - mb;
        uint32_t nb = G_DIMS[mb], nc = G_DIMS[mc];

        for (int32_t s = 1; s >= -1; s -= 2) {
            int32_t sb = s * sc;
            int32_t cand_b[MAX_N], cand_c[MAX_N];
            int32_t max_b = 0, max_c = 0;
            int zb = 1, zc = 1;
            int ok = 1;

            for (uint32_t k = 0; k < nb; k++) {
                int32_t v = G_CUR[mb][i][k] + sb * G_CUR[mb][j][k];
                int32_t av = iabs32(v);
                if (av > G_EFF_MAX_COEFF) { ok = 0; break; }
                if (av > max_b) max_b = av;
                if (v != 0) zb = 0;
                cand_b[k] = v;
            }
            if (!ok) continue;

            for (uint32_t k = 0; k < nc; k++) {
                int32_t v = G_CUR[mc][j][k] - s * G_CUR[mc][i][k];
                int32_t av = iabs32(v);
                if (av > G_EFF_MAX_COEFF) { ok = 0; break; }
                if (av > max_c) max_c = av;
                if (v != 0) zc = 0;
                cand_c[k] = v;
            }
            if (!ok) continue;

            int32_t score = (int32_t)(rng_next() & (uint64_t)score_noise_mask);
            if (zb || zc) {
                score += 10000;
            } else {
                /* Post-flip projective collision lookahead (Astra Heavyweight GIFT/003) */
                int32_t col_b = count_proj_collisions(mb, cand_b, i, j);
                int32_t col_c = count_proj_collisions(mc, cand_c, i, j);
                score += (col_b + col_c) * col_weight;
                score -= (max_b + max_c) * 14;
                /* Bonus if cand_b matches j's mb OR cand_c matches i's mc -> immediate 2->1 merge! */
                if (vec_unit_collinear(cand_b, G_CUR[mb][j], nb) != 0) score += 2000;
                if (vec_unit_collinear(cand_c, G_CUR[mc][i], nc) != 0) score += 2000;
            }

            if (!found || score > best_score) {
                found = 1;
                best_score = score;
                best_mb = mb;
                best_mc = mc;
                best_zb = zb;
                best_zc = zc;
                memcpy(best_nb, cand_b, nb * sizeof(int32_t));
                memcpy(best_nc, cand_c, nc * sizeof(int32_t));
            }
        }
    }

    if (!found) return;

    /* Commit the highest-scoring exact flip */
    hash_unlink(best_mb, i);
    hash_unlink(best_mc, j);
    memcpy(G_CUR[best_mb][i], best_nb, G_DIMS[best_mb] * sizeof(int32_t));
    memcpy(G_CUR[best_mc][j], best_nc, G_DIMS[best_mc] * sizeof(int32_t));
    canonicalize_term_signs(i);
    canonicalize_term_signs(j);
    hash_link(best_mb, i);
    hash_link(best_mc, j);
    G_FLIPS++;

    if (best_zb && best_zc) {
        int32_t hi = i > j ? i : j;
        int32_t lo = i > j ? j : i;
        remove_term(hi);
        remove_term(lo);
        return;
    }
    if (best_zb) { remove_term(i); return; }
    if (best_zc) { remove_term(j); return; }

    /* Immediate O(deg) 2->1 reduction check on BOTH updated terms! */
    if (!reduce_around_term(i)) {
        if (j < G_R) reduce_around_term(j);
    }
}

/* GIFT/003 Exact Coordinate-Split Escape: f -> e + (f - e) */
static void do_coord_split_escape(void) {
    if (G_R + 1 >= (int32_t)MAX_R || G_R < 2) return;
    for (int tries = 0; tries < 8; tries++) {
        uint64_t r64 = rng_next();
        int32_t i = (int32_t)(r64 % (uint64_t)G_R);
        uint32_t m_sp = (uint32_t)((r64 >> 16) % 3u);
        uint32_t n = G_DIMS[m_sp];
        int32_t nz_idx[MAX_N], nz_cnt = 0;
        for (uint32_t k = 0; k < n; k++) if (G_CUR[m_sp][i][k] != 0) nz_idx[nz_cnt++] = (int32_t)k;
        if (nz_cnt < 2) continue;
        int32_t pick = nz_idx[(r64 >> 24) % (uint64_t)nz_cnt];
        int32_t val = G_CUR[m_sp][i][pick];
        int32_t unit = (val > 0) ? 1 : -1;

        int32_t nr = G_R;
        for (uint32_t m = 0; m < 3; m++) memcpy(G_CUR[m][nr], G_CUR[m][i], MAX_N * sizeof(int32_t));
        memset(G_CUR[m_sp][nr], 0, MAX_N * sizeof(int32_t));
        G_CUR[m_sp][nr][pick] = unit;
        hash_unlink(m_sp, i);
        G_CUR[m_sp][i][pick] = val - unit;
        canonicalize_term_signs(i);
        canonicalize_term_signs(nr);
        hash_link(m_sp, i);
        G_R++;
        for (uint32_t m = 0; m < 3; m++) hash_link(m, nr);
        G_FLIPS++;
        return;
    }
}

static void restore_best_and_escape(void) {
    G_RESTARTS++;
    /* Compute max|c| of G_BEST so pure-ternary basins stay strictly ternary when possible */
    int32_t best_max = 1;
    for (uint32_t m = 0; m < 3; m++) {
        uint32_t n = G_DIMS[m];
        for (int32_t r = 0; r < G_BEST_R; r++)
            for (uint32_t k = 0; k < n; k++) {
                int32_t a = iabs32(G_BEST[m][r][k]);
                if (a > best_max) best_max = a;
            }
    }
    /* Keep 75% of restarts tightly bounded (pure ternary 1 or 2), only relax to +1 on every 4th */
    static const int32_t cap_cycle[4] = {1, 1, 2, 2};
    int32_t target_cap = cap_cycle[G_RESTARTS & 3u];
    if (target_cap < best_max) target_cap = best_max;
    if (target_cap > 3) target_cap = 3;
    G_EFF_MAX_COEFF = target_cap;

    if ((G_RESTARTS & 1u) == 0u || G_R > G_BEST_R + 2) {
        G_R = G_BEST_R;
        for (uint32_t m = 0; m < 3; m++)
            for (int32_t r = 0; r < G_R; r++)
                memcpy(G_CUR[m][r], G_BEST[m][r], MAX_N * sizeof(int32_t));
        rebuild_all_hashes();
    }
    do_coord_split_escape();
    if ((G_RESTARTS & 3u) == 3u) do_coord_split_escape();
    G_STALL = 0;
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
    if (d0 == 0 || d1 == 0 || d2 == 0 || d0 > MAX_N || d1 > MAX_N || d2 > MAX_N || r0 == 0 || r0 > MAX_R) return -1;
    G_DIMS[0] = d0; G_DIMS[1] = d1; G_DIMS[2] = d2;
    G_R = (int32_t)r0;
    G_BASE_MAX_COEFF = (max_coeff > 0 && max_coeff <= 4) ? max_coeff : 2;
    G_RNG = ((((uint64_t)seed_hi << 32) | seed_lo) ^ 0x9e3779b97f4a7c15ULL) | 1ULL;
    /* Worker-seed diversity: 75% start pure ternary (max|c|=1), 25% start at max|c|=2 */
    static const int32_t init_caps[4] = {1, 1, 1, 2};
    int32_t init_max = 1;
    G_FLIPS = 0;
    G_STALL = 0;
    G_RESTARTS = 0;

    memset(G_CUR, 0, sizeof(G_CUR));
    memset(G_BEST, 0, sizeof(G_BEST));
    uint32_t ov = r0 * d0, ow = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) { int32_t x = G_UVW_BUF[r * d0 + i]; G_CUR[0][r][i] = x; if (iabs32(x) > init_max) init_max = iabs32(x); }
        for (uint32_t j = 0; j < d1; j++) { int32_t x = G_UVW_BUF[ov + r * d1 + j]; G_CUR[1][r][j] = x; if (iabs32(x) > init_max) init_max = iabs32(x); }
        for (uint32_t k = 0; k < d2; k++) { int32_t x = G_UVW_BUF[ow + r * d2 + k]; G_CUR[2][r][k] = x; if (iabs32(x) > init_max) init_max = iabs32(x); }
        canonicalize_term_signs((int32_t)r);
        for (uint32_t m = 0; m < 3; m++) memcpy(G_BEST[m][r], G_CUR[m][r], MAX_N * sizeof(int32_t));
    }
    G_EFF_MAX_COEFF = init_caps[(seed_lo ^ seed_hi) & 3u];
    if (G_EFF_MAX_COEFF < init_max) G_EFF_MAX_COEFF = init_max;
    G_BEST_R = G_R;
    G_BEST_NNZ = compute_nnz(G_CUR, G_R);
    rebuild_all_hashes();
    full_reduce_sweep();
    return G_BEST_R;
}

__attribute__((export_name("arena_step_ms")))
int32_t arena_step_ms(uint32_t solver_id, uint32_t budget_ms) {
    (void)solver_id;
    double deadline = js_now_ms() + (double)(budget_ms > 0 ? budget_ms : 20u);
    uint32_t iter = 0;
    while (1) {
        uint32_t stall_cap = 28000u + (uint32_t)G_R * 900u;
        for (uint32_t k = 0; k < 256u; k++) {
            guided_flip_step(iter++);
            G_STALL++;
            if (G_STALL >= stall_cap) restore_best_and_escape();
        }
        if (js_now_ms() >= deadline) break;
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
__attribute__((export_name("arena_get_flips_lo"))) uint32_t arena_get_flips_lo(void) { return (uint32_t)(G_FLIPS & 0xffffffffULL); }
__attribute__((export_name("arena_get_flips_hi"))) uint32_t arena_get_flips_hi(void) { return (uint32_t)(G_FLIPS >> 32); }
