#!/usr/bin/env node
// RANKRING — Automated Fighter ABI v2 + Exact BigInt Verification Gate (Apache-2.0)
// Usage:
//   node tests/verify_wasm_abi.mjs                                 (test all 4 public WASMs)
//   node tests/verify_wasm_abi.mjs --wasm my.wasm --mode z         (test a custom Fighter ABI v2 binary)
//   node tests/verify_wasm_abi.mjs --wasm my.wasm --mode z --json  (machine-readable scorecard)
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";
import { verifyWitnessExact } from "../docs/verifier.js";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const targets = JSON.parse(fs.readFileSync(path.join(ROOT, "docs/targets.json"), "utf8"));
const list = Array.isArray(targets) ? targets : targets.targets;

function assert(cond, msg) {
  if (!cond) throw new Error("ASSERTION FAILED: " + msg);
}

function parseArgs(argv) {
  const out = { wasm: null, mode: "z", asJson: false, targetId: null };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--wasm" && argv[i + 1]) out.wasm = argv[++i];
    else if (a === "--mode" && argv[i + 1]) out.mode = argv[++i];
    else if (a === "--target" && argv[i + 1]) out.targetId = argv[++i];
    else if (a === "--json") out.asJson = true;
  }
  return out;
}

function auditWasmBinary(wasmPath) {
  const buf = fs.readFileSync(wasmPath);
  const mod = new WebAssembly.Module(buf);
  const imports = WebAssembly.Module.imports(mod);
  const exports = WebAssembly.Module.exports(mod).map((e) => e.name);
  assert(
    imports.every((i) => i.module === "env" && (i.name === "js_now_ms" || i.name === "js_on_drop")),
    `${path.basename(wasmPath)} unexpected imports: ${JSON.stringify(imports)}`
  );
  for (const req of [
    "memory", "arena_get_abi_version", "arena_get_max_n", "arena_get_max_r",
    "arena_get_buf_ptr", "arena_init", "arena_step_ms", "arena_export_uvw",
    "arena_get_best_R", "arena_get_best_nnz", "arena_get_flips_lo", "arena_get_flips_hi",
  ]) {
    assert(exports.includes(req), `${path.basename(wasmPath)} missing export ${req}`);
  }
  return { mod, bytes: buf.length, imports: imports.map((i) => `${i.module}.${i.name}`) };
}

async function testWasm(wasmPath, mode, opts = {}) {
  const { mod, bytes, imports } = auditWasmBinary(wasmPath);
  const testTargets = opts.targetId
    ? list.filter((t) => t.id === opts.targetId)
    : list.filter((t) => t.dims[0] <= 10).slice(0, 4);
  assert(testTargets.length > 0, `No matching targets for filter ${opts.targetId}`);

  const runs = [];
  for (const t of testTargets) {
    let drops = 0;
    const inst = new WebAssembly.Instance(mod, {
      env: {
        js_now_ms: () => performance.now(),
        js_on_drop: () => { drops++; },
      },
    });
    const ex = inst.exports;
    assert(ex.arena_get_abi_version() === 2, "ABI version must be 2");
    assert(ex.memory.buffer.byteLength === 4194304, `Expected exact 4 MB memory, got ${ex.memory.buffer.byteLength}`);

    const [d0, d1, d2] = t.dims;
    const r0 = t.init_R;
    const uvwPtr = ex.arena_get_buf_ptr(1) >> 2;
    const mem = new Int32Array(ex.memory.buffer);
    let o = uvwPtr;
    for (let i = 0; i < t.U.length; i++) mem[o++] = t.U[i];
    for (let i = 0; i < t.V.length; i++) mem[o++] = t.V[i];
    for (let i = 0; i < t.W.length; i++) mem[o++] = t.W[i];

    const param = mode === "fp" ? 3 : t.scale;
    const initR = ex.arena_init(d0, d1, d2, r0, param, t.max_coeff || 4, 4242, 999);
    assert(initR > 0 && initR <= r0, `Bad initR ${initR}`);

    let curR = initR;
    for (let q = 0; q < 6; q++) {
      curR = ex.arena_step_ms(mode === "fp" ? 3 : 0, 25);
    }
    const outR = ex.arena_export_uvw();
    assert(outR === curR, "Export R mismatch");

    const outU = Array.from(mem.slice(uvwPtr, uvwPtr + outR * d0));
    const outV = Array.from(mem.slice(uvwPtr + outR * d0, uvwPtr + outR * (d0 + d1)));
    const outW = Array.from(mem.slice(uvwPtr + outR * (d0 + d1), uvwPtr + outR * (d0 + d1 + d2)));
    const verdict = verifyWitnessExact(
      t,
      { targetId: t.id, dims: t.dims, scale: mode === "fp" ? 1 : t.scale, R: outR, U: outU, V: outV, W: outW, mode, modP: mode === "fp" ? 3 : 0 },
      { mode, modP: mode === "fp" ? 3 : 0 }
    );
    const flips = Number(BigInt(ex.arena_get_flips_lo() >>> 0) + (BigInt(ex.arena_get_flips_hi() >>> 0) << 32n));
    assert(verdict.ok && verdict.errs === 0, `${path.basename(wasmPath)} on ${t.id} had ${verdict.errs} BigInt errors!`);
    runs.push({ targetId: t.id, initR: r0, outR, drops, flips, errs: verdict.errs, nnz: verdict.nnz });
    if (!opts.asJson) {
      console.log(`  [PASS] ${path.basename(wasmPath)} (${bytes}B, 4MB fixed) | ${t.id}: R ${r0} -> ${outR} (${drops} drops, ${flips.toLocaleString()} flips, errs=0)`);
    }
  }
  return { wasm: path.basename(wasmPath), bytes, memoryBytes: 4194304, imports, mode, ok: true, runs };
}

const args = parseArgs(process.argv.slice(2));
try {
  const report = [];
  if (args.wasm) {
    const abs = path.resolve(process.cwd(), args.wasm);
    report.push(await testWasm(abs, args.mode, args));
  } else {
    report.push(await testWasm(path.join(ROOT, "docs/wasm/gift_hydra_v2.wasm"), "z", args));
    report.push(await testWasm(path.join(ROOT, "docs/wasm/flip_basic_z_mobile.wasm"), "z", args));
    report.push(await testWasm(path.join(ROOT, "docs/wasm/flip_fp_mobile.wasm"), "fp", args));
    report.push(await testWasm(path.join(ROOT, "docs/wasm/starter_fighter.wasm"), "z", args));
  }
  if (args.asJson) {
    console.log(JSON.stringify({ ok: true, results: report }, null, 2));
  } else {
    console.log("ALL_WASM_ABI_V2_CHECKS_PASSED");
  }
} catch (err) {
  if (args.asJson) {
    console.log(JSON.stringify({ ok: false, error: err.message }));
  } else {
    console.error(err.message);
  }
  process.exit(1);
}
