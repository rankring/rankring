/*
 * RANKRING — Starter Fighter Template (`starter_fighter.c`)
 * License: Apache-2.0
 *
 * A minimal, clean C99 template implementing RANKRING Fighter ABI v2.
 * Modify `step_once()` with your own algebraic moves (or let an LLM evolve it!),
 * compile to zero-dependency WebAssembly, and test locally in the browser Arena:
 *
 *   clang --target=wasm32 -O3 -msimd128 -fno-exceptions -nostdlib \
 *     -Wl,--no-entry,--initial-memory=4194304,--max-memory=4194304,--stack-first \
 *     -o ../docs/wasm/my_fighter.wasm starter_fighter.c
 */

#include <stdint.h>
#include <stddef.h>

#define ABI_VERSION 2u
#define MAX_N 16u
#define MAX_R 264u

/* Host JS imports (polled periodically; zero WASI / zero network / zero FS) */
__attribute__((import_module("env"), import_name("js_now_ms")))
extern double js_now_ms(void);

__attribute__((import_module("env"), import_name("js_on_drop")))
extern void js_on_drop(uint32_t from_r, uint32_t to_r, int32_t dropped_term_idx,
                       uint32_t flips_lo, uint32_t flips_hi);

static int32_t  G_T_BUF[MAX_N * MAX_N * MAX_N];
static int32_t  G_UVW_BUF[3 * MAX_R * MAX_N];
static int32_t  G_CUR[3][MAX_R][MAX_N];
static uint32_t G_DIMS[3] = {8, 8, 8};
static int32_t  G_R = 0;
static int32_t  G_MAX_COEFF = 4;
static uint64_t G_RNG = 1;
static uint64_t G_FLIPS = 0;

static inline uint64_t rng_next(void) {
    uint64_t x = G_RNG;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    return G_RNG = x;
}

static inline int32_t iabs32(int32_t x) { return x < 0 ? -x : x; }

/* ---- REPLACE THIS FUNCTION WITH YOUR OWN ALGEBRAIC SEARCH STRATEGY ---- */
static void step_once(void) {
    if (G_R < 2) return;
    uint64_t r64 = rng_next();
    int32_t i = (int32_t)(r64 % (uint64_t)G_R);
    uint32_t ms = (uint32_t)((r64 >> 16) % 3u);
    uint32_t ns = G_DIMS[ms];

    /* Find a partner term j identical in mode ms */
    int32_t j = -1;
    for (int32_t cand = 0; cand < G_R; cand++) {
        if (cand == i) continue;
        int eq = 1;
        for (uint32_t k = 0; k < ns; k++) if (G_CUR[ms][i][k] != G_CUR[ms][cand][k]) { eq = 0; break; }
        if (eq) { j = cand; break; }
    }
    if (j < 0) return;

    /* Apply an exact bilinear flip: a(x)b1(x)c1 + a(x)b2(x)c2 = a(x)(b1+s*b2)(x)c1 + a(x)b2(x)(c2-s*c1) */
    uint32_t mb = (ms + 1u) % 3u, mc = (ms + 2u) % 3u;
    int32_t s = ((r64 >> 32) & 1u) ? 1 : -1;
    for (uint32_t k = 0; k < G_DIMS[mb]; k++)
        if (iabs32(G_CUR[mb][i][k] + s * G_CUR[mb][j][k]) > G_MAX_COEFF) return;
    for (uint32_t k = 0; k < G_DIMS[mc]; k++)
        if (iabs32(G_CUR[mc][j][k] - s * G_CUR[mc][i][k]) > G_MAX_COEFF) return;

    int zero_b = 1, zero_c = 1;
    for (uint32_t k = 0; k < G_DIMS[mb]; k++) {
        G_CUR[mb][i][k] += s * G_CUR[mb][j][k];
        if (G_CUR[mb][i][k] != 0) zero_b = 0;
    }
    for (uint32_t k = 0; k < G_DIMS[mc]; k++) {
        G_CUR[mc][j][k] -= s * G_CUR[mc][i][k];
        if (G_CUR[mc][j][k] != 0) zero_c = 0;
    }
    G_FLIPS++;

    int32_t drop_idx = zero_b ? i : (zero_c ? j : -1);
    if (drop_idx >= 0) {
        int32_t prev_r = G_R;
        int32_t last = G_R - 1;
        if (drop_idx != last) {
            for (uint32_t m = 0; m < 3; m++)
                for (uint32_t k = 0; k < MAX_N; k++) G_CUR[m][drop_idx][k] = G_CUR[m][last][k];
        }
        G_R--;
        js_on_drop((uint32_t)prev_r, (uint32_t)G_R, drop_idx,
                   (uint32_t)(G_FLIPS & 0xffffffffULL), (uint32_t)(G_FLIPS >> 32));
    }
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
    G_DIMS[0] = d0; G_DIMS[1] = d1; G_DIMS[2] = d2; G_R = (int32_t)r0;
    G_MAX_COEFF = max_coeff > 0 ? max_coeff : 4;
    G_RNG = (((uint64_t)seed_hi << 32) | seed_lo) | 1ULL;
    G_FLIPS = 0;
    uint32_t ov = r0 * d0, ow = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_CUR[0][r][i] = G_UVW_BUF[r * d0 + i];
        for (uint32_t j = 0; j < d1; j++) G_CUR[1][r][j] = G_UVW_BUF[ov + r * d1 + j];
        for (uint32_t k = 0; k < d2; k++) G_CUR[2][r][k] = G_UVW_BUF[ow + r * d2 + k];
    }
    return G_R;
}

__attribute__((export_name("arena_step_ms")))
int32_t arena_step_ms(uint32_t solver_id, uint32_t budget_ms) {
    (void)solver_id;
    double end = js_now_ms() + (double)(budget_ms ? budget_ms : 20u);
    while (js_now_ms() < end) {
        for (uint32_t k = 0; k < 512u; k++) step_once();
    }
    return G_R;
}

__attribute__((export_name("arena_export_uvw")))
uint32_t arena_export_uvw(void) {
    uint32_t r0 = (uint32_t)G_R, d0 = G_DIMS[0], d1 = G_DIMS[1], d2 = G_DIMS[2];
    uint32_t ov = r0 * d0, ow = r0 * (d0 + d1);
    for (uint32_t r = 0; r < r0; r++) {
        for (uint32_t i = 0; i < d0; i++) G_UVW_BUF[r * d0 + i] = G_CUR[0][r][i];
        for (uint32_t j = 0; j < d1; j++) G_UVW_BUF[ov + r * d1 + j] = G_CUR[1][r][j];
        for (uint32_t k = 0; k < d2; k++) G_UVW_BUF[ow + r * d2 + k] = G_CUR[2][r][k];
    }
    return r0;
}

__attribute__((export_name("arena_get_best_R"))) int32_t arena_get_best_R(void) { return G_R; }
__attribute__((export_name("arena_get_best_nnz"))) int32_t arena_get_best_nnz(void) { return 0; }
__attribute__((export_name("arena_get_flips_lo"))) uint32_t arena_get_flips_lo(void) { return (uint32_t)G_FLIPS; }
__attribute__((export_name("arena_get_flips_hi"))) uint32_t arena_get_flips_hi(void) { return (uint32_t)(G_FLIPS >> 32); }
