// RANKRING — Pluggable Fighter ABI v2 WebWorker (Apache-2.0)
// Supports non-blocking 25ms `arena_step_ms` quanta, thermal duty-cycling (ECO/NORMAL/TURBO/MAX),
// indirect thermal-throttle drift detection, and zero COOP/COEP / zero SharedArrayBuffer.

let cachedUrl = null;
let cachedModule = null;
let stopRequested = false;

async function getModule(wasmUrl) {
  if (cachedModule && cachedUrl === wasmUrl) return cachedModule;
  const resp = await fetch(wasmUrl);
  if (!resp.ok) throw new Error(`Failed to fetch WASM (${resp.status}): ${wasmUrl}`);
  const bytes = await resp.arrayBuffer();
  cachedModule = await WebAssembly.compile(bytes);
  cachedUrl = wasmUrl;
  return cachedModule;
}

const sleep = (ms) => new Promise((r) => setTimeout(r, ms));

self.onmessage = async (ev) => {
  const msg = ev.data;
  if (msg.cmd === "stop") {
    stopRequested = true;
    return;
  }
  if (msg.cmd !== "fight") return;
  stopRequested = false;

  const {
    workerId,
    wasmUrl,
    mode = "z",        // "z" (exact-Z) or "fp" (modular F_3)
    dims,
    scale,
    init_R,
    max_coeff,
    time_ms = 4000,
    work_ms = 25,
    sleep_ms = 0,
    seedLo,
    seedHi,
    U,
    V,
    W,
  } = msg;

  try {
    const mod = await getModule(wasmUrl);
    const drops = [];
    const tStart = performance.now();

    const instance = await WebAssembly.instantiate(mod, {
      env: {
        js_now_ms: () => performance.now(),
        js_on_drop: (fromR, toR, termIndex, flo, fhi) => {
          const evObj = {
            tms: Math.round(performance.now() - tStart),
            fromR,
            R: toR,
            termIndex,
            workerId,
            flips: Number(BigInt(flo >>> 0) + (BigInt(fhi >>> 0) << 32n)),
          };
          drops.push(evObj);
          self.postMessage({ type: "drop", ...evObj });
        },
      },
    });

    const ex = instance.exports;
    const abi = ex.arena_get_abi_version ? ex.arena_get_abi_version() : 1;
    if (abi !== 2) throw new Error(`Unsupported WASM ABI v${abi}`);

    const [d0, d1, d2] = dims;
    const mem = new Int32Array(ex.memory.buffer);
    const uvwPtr = ex.arena_get_buf_ptr(1) >> 2;
    let o = uvwPtr;
    for (let i = 0; i < U.length; i++) mem[o++] = U[i];
    for (let i = 0; i < V.length; i++) mem[o++] = V[i];
    for (let i = 0; i < W.length; i++) mem[o++] = W[i];

    const initParam = mode === "fp" ? 3 : scale;
    let bestR = ex.arena_init(d0, d1, d2, init_R, initParam, max_coeff || 4, seedLo | 0, seedHi | 0);
    if (bestR <= 0) {
      self.postMessage({ type: "error", workerId, error: `WASM init failed (${bestR})` });
      return;
    }

    const deadline = tStart + time_ms;
    let lastFlips = 0;
    let baselineFps = 0;
    let slowQuanta = 0;
    let quanta = 0;
    let lastTele = tStart;

    while (!stopRequested && performance.now() < deadline) {
      const q0 = performance.now();
      bestR = ex.arena_step_ms(mode === "fp" ? 3 : 0, work_ms);
      const qDt = Math.max(1, performance.now() - q0);
      const curFlips = Number(
        BigInt(ex.arena_get_flips_lo() >>> 0) + (BigInt(ex.arena_get_flips_hi() >>> 0) << 32n)
      );
      const qFps = (curFlips - lastFlips) / (qDt * 0.001);
      lastFlips = curFlips;
      quanta++;

      // Thermal throttling indirect drift detector (since browsers hide CPU die temp)
      if (quanta === 10 && qFps > 1000) {
        baselineFps = qFps;
      } else if (baselineFps > 0 && qFps > 0) {
        if (qFps < baselineFps / 2.5) {
          slowQuanta++;
          if (slowQuanta >= 3) {
            self.postMessage({ type: "throttle_drop_eco", workerId, qFps, baselineFps });
            slowQuanta = 0;
          }
        } else {
          slowQuanta = 0;
        }
      }

      const now = performance.now();
      if (now - lastTele >= 250) {
        lastTele = now;
        self.postMessage({
          type: "tick",
          workerId,
          bestR,
          flips: curFlips,
          elapsedMs: Math.round(now - tStart),
        });
      }

      if (sleep_ms > 0 && !stopRequested && now < deadline) {
        await sleep(sleep_ms);
      }
    }

    const outR = ex.arena_export_uvw();
    const outU = new Int32Array(mem.slice(uvwPtr, uvwPtr + outR * d0));
    const outV = new Int32Array(mem.slice(uvwPtr + outR * d0, uvwPtr + outR * (d0 + d1)));
    const outW = new Int32Array(mem.slice(uvwPtr + outR * (d0 + d1), uvwPtr + outR * (d0 + d1 + d2)));
    const flips = Number(
      BigInt(ex.arena_get_flips_lo() >>> 0) + (BigInt(ex.arena_get_flips_hi() >>> 0) << 32n)
    );
    const bestNnz = ex.arena_get_best_nnz();
    const elapsedMs = Math.max(1, Math.round(performance.now() - tStart));

    self.postMessage(
      {
        type: "done",
        workerId,
        mode,
        bestR: outR,
        bestNnz,
        elapsedMs,
        flips,
        drops,
        U: outU,
        V: outV,
        W: outW,
      },
      [outU.buffer, outV.buffer, outW.buffer]
    );
  } catch (err) {
    self.postMessage({ type: "error", workerId, error: String(err && err.message ? err.message : err) });
  }
};
