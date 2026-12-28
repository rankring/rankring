// RANKRING — Opus Stone/Poster Gallery Combat Controller (Apache-2.0)
// Powers the architectural Stone (obsidian/brass/crimson wireframe) & Poster skins with:
// - Open Apache-2.0 Fighter ABI v2 WASM workers (fixed 4 MB SIMD128, non-blocking 25ms quanta)
// - Rotating concentric wireframe tension polygon + crimson/brass shockwaves
// - Elegant FIGHT / STOP + IDLE / STOP IDLE + PUSH CLOSER warm-resume controls
// - Clickable bout label to cycle all 8 targets (seamlessly continuing if IDLE is active)
// - Silent arbitrary-precision BigInt tensor equality referee (errs === 0)
// - Auto-saving RecordVault (IndexedDB -> localStorage -> memory) + Enter-to-save Claim modal

import { verifyWitnessExact, generateStandaloneLean4 } from "./verifier.js";

const $ = (id) => document.getElementById(id);

// ---- Bulletproof Auto-Saving RecordVault ----
const RecordVault = (() => {
  const mem = [];
  const KEY = "rankring_vault_v2";
  function openIDB() {
    return new Promise((resolve, reject) => {
      if (!window.indexedDB) return reject(new Error("no idb"));
      const req = indexedDB.open("rankring_vault", 1);
      req.onupgradeneeded = () => {
        if (!req.result.objectStoreNames.contains("witnesses")) {
          req.result.createObjectStore("witnesses", { keyPath: "id" });
        }
      };
      req.onsuccess = () => resolve(req.result);
      req.onerror = () => reject(req.error);
    });
  }
  return {
    async save(entry) {
      const idx = mem.findIndex((x) => x.id === entry.id);
      if (idx >= 0) mem[idx] = entry; else mem.unshift(entry);
      if (mem.length > 20) mem.pop();
      try {
        const db = await openIDB();
        await new Promise((res, rej) => {
          const tx = db.transaction("witnesses", "readwrite");
          tx.objectStore("witnesses").put(entry);
          tx.oncomplete = res;
          tx.onerror = () => rej(tx.error);
        });
        return;
      } catch (_) {}
      try {
        const prev = JSON.parse(localStorage.getItem(KEY) || "[]").filter((x) => x.id !== entry.id);
        prev.unshift(entry);
        localStorage.setItem(KEY, JSON.stringify(prev.slice(0, 12)));
      } catch (_) {}
    },
    async list() {
      try {
        const db = await openIDB();
        return await new Promise((res, rej) => {
          const tx = db.transaction("witnesses", "readonly");
          const req = tx.objectStore("witnesses").getAll();
          req.onsuccess = () => res((req.result || []).sort((a, b) => b.ts - a.ts).slice(0, 12));
          req.onerror = () => rej(req.error);
        });
      } catch (_) {}
      try {
        const arr = JSON.parse(localStorage.getItem(KEY) || "[]");
        if (arr.length) return arr;
      } catch (_) {}
      return mem.slice();
    },
  };
})();

// ---- Stone Theme (Pure Volcanic Obsidian & Forged Brass) ----
function initSkin() {
  document.body.dataset.arm = "stone";
}

// ---- Restrained Tactile Gong & Impact Audio ----
let soundOn = true;
let audioCtx = null;
function ensureAudio() {
  if (!soundOn) return null;
  try {
    if (!audioCtx) audioCtx = new (window.AudioContext || window.webkitAudioContext)();
    if (audioCtx.state === "suspended") audioCtx.resume();
    return audioCtx;
  } catch (_) { return null; }
}
function playGong() {
  const ac = ensureAudio(); if (!ac) return;
  const now = ac.currentTime;
  [110, 164.8, 220, 311.1].forEach((freq, i) => {
    const osc = ac.createOscillator(), g = ac.createGain();
    osc.type = i === 0 ? "sine" : "triangle";
    osc.frequency.setValueAtTime(freq, now);
    osc.frequency.exponentialRampToValueAtTime(freq * 0.96, now + 0.65);
    g.gain.setValueAtTime(0.085 / (i + 1), now);
    g.gain.exponentialRampToValueAtTime(0.0005, now + 0.72);
    osc.connect(g).connect(ac.destination);
    osc.start(now); osc.stop(now + 0.75);
  });
}
function playImpact(newR, bar, initR) {
  const ac = ensureAudio(); if (!ac) return;
  const now = ac.currentTime;
  const closeness = Math.max(0, Math.min(1, (initR - newR) / Math.max(1, initR - bar)));
  const osc = ac.createOscillator(), g = ac.createGain();
  osc.type = "triangle";
  osc.frequency.setValueAtTime(145 + closeness * 380, now);
  osc.frequency.exponentialRampToValueAtTime(65, now + 0.14);
  g.gain.setValueAtTime(0.10, now);
  g.gain.exponentialRampToValueAtTime(0.0008, now + 0.16);
  osc.connect(g).connect(ac.destination);
  osc.start(now); osc.stop(now + 0.17);
}
function playVictoryFanfare() {
  const ac = ensureAudio(); if (!ac) return;
  [293.66, 369.99, 440, 587.33].forEach((f, idx) => {
    setTimeout(() => {
      const now = ac.currentTime;
      const osc = ac.createOscillator(), g = ac.createGain();
      osc.type = "sawtooth";
      osc.frequency.setValueAtTime(f, now);
      g.gain.setValueAtTime(0.07, now);
      g.gain.exponentialRampToValueAtTime(0.0008, now + 0.45);
      osc.connect(g).connect(ac.destination);
      osc.start(now); osc.stop(now + 0.48);
    }, idx * 100);
  });
}

// ---- Engine State ----
let targets = [];
let curTarget = null;
let curFighter = null;
let running = false;
let idleActive = false;
let workers = [];
let roundStart = 0;
let roundDurationMs = 6000;
let liveBestR = 0;
let liveBestWitness = null;
let liveDrops = [];
let ripples = [];
let shakeMag = 0;
let localHist = {};
let activeRunId = 0;

// ---- CPU Core Count Switcher ----
const maxCores = Math.min(8, Math.max(1, navigator.hardwareConcurrency || 4));
const coreOptions = Array.from(new Set([1, 2, 4, 6, 8].filter((c) => c <= maxCores).concat([maxCores]))).sort((a, b) => a - b);
const isCoarseDefault = window.matchMedia && window.matchMedia("(pointer: coarse)").matches;
let selectedCores = isCoarseDefault ? Math.min(2, maxCores) : Math.min(4, maxCores);
try {
  const savedC = parseInt(localStorage.getItem("rankring_cores_v1") || "", 10);
  if (coreOptions.includes(savedC)) selectedCores = savedC;
} catch (_) {}

function updateCoresUI() {
  if ($("coresBtn")) {
    $("coresBtn").textContent = `CORES: ${selectedCores} / ${maxCores}`;
  }
}

// ---- Restrained Gallery / Wireframe Combat Canvas ----
const canvas = $("arenaCanvas");
const ctx = canvas ? canvas.getContext("2d") : null;

function resizeCanvas() {
  if (!canvas || !ctx) return;
  const rect = canvas.getBoundingClientRect();
  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  canvas.width = Math.max(260, Math.floor(rect.width * dpr));
  canvas.height = Math.max(180, Math.floor(rect.height * dpr));
  ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
}
window.addEventListener("resize", resizeCanvas);

let phase = 0;
function drawFrame() {
  requestAnimationFrame(drawFrame);
  if (!canvas || !ctx) return;
  const w = canvas.clientWidth || 800;
  const h = canvas.clientHeight || 420;
  const isPoster = document.body.dataset.arm === "poster";
  phase += running ? 0.032 : 0.006;

  ctx.save();
  if (shakeMag > 0.2) {
    ctx.translate((Math.random() - 0.5) * shakeMag, (Math.random() - 0.5) * shakeMag);
    shakeMag *= 0.84;
  }
  ctx.clearRect(0, 0, w, h);

  const cx = w * 0.5;
  const cy = h * 0.5;
  const maxRad = Math.min(w, h) * 0.44;

  // Forged concentric battle rings
  ctx.strokeStyle = isPoster ? "rgba(17,16,15,0.08)" : "rgba(243,237,226,0.07)";
  ctx.lineWidth = 1;
  for (let k = 1; k <= 3; k++) {
    ctx.beginPath();
    ctx.arc(cx, cy, (maxRad * k) / 3, 0, Math.PI * 2);
    ctx.stroke();
  }

  // Rotating algebraic tension polygon (shrinks inward as rank R collapses!)
  if (curTarget) {
    const span = Math.max(1, curTarget.init_R - curTarget.world_record);
    const prog = Math.max(0, Math.min(1, (curTarget.init_R - (liveBestR || curTarget.init_R)) / span));
    const rad = maxRad * (0.94 - prog * 0.42);
    const sides = Math.max(6, Math.min(16, curTarget.dims[0]));

    ctx.strokeStyle = running
      ? (isPoster ? "rgba(200,16,46,0.45)" : "rgba(200,16,46,0.58)")
      : (isPoster ? "rgba(17,16,15,0.16)" : "rgba(212,162,76,0.24)");
    ctx.lineWidth = running ? 1.6 : 1.1;
    ctx.beginPath();
    for (let i = 0; i <= sides; i++) {
      const a = (i / sides) * Math.PI * 2 + phase;
      const px = cx + Math.cos(a) * rad;
      const py = cy + Math.sin(a) * rad;
      if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    }
    ctx.stroke();

    // Inner counter-rotating brass star chord
    ctx.strokeStyle = isPoster ? "rgba(17,16,15,0.09)" : "rgba(212,162,76,0.15)";
    ctx.lineWidth = 1;
    ctx.beginPath();
    for (let i = 0; i <= sides; i++) {
      const a = ((i * 3) / sides) * Math.PI * 2 - phase * 0.7;
      const px = cx + Math.cos(a) * (rad * 0.72);
      const py = cy + Math.sin(a) * (rad * 0.72);
      if (i === 0) ctx.moveTo(px, py); else ctx.lineTo(px, py);
    }
    ctx.stroke();

    // Subtle vertex nodes on outer polygon
    ctx.fillStyle = running
      ? (isPoster ? "#c8102e" : "#e8b04a")
      : (isPoster ? "rgba(17,16,15,0.24)" : "rgba(212,162,76,0.42)");
    for (let i = 0; i < sides; i++) {
      const a = (i / sides) * Math.PI * 2 + phase;
      ctx.beginPath();
      ctx.arc(cx + Math.cos(a) * rad, cy + Math.sin(a) * rad, running ? 2.4 : 1.8, 0, Math.PI * 2);
      ctx.fill();
    }
  }

  // Live round countdown & hairline progress fill
  if (running) {
    const elapsed = Math.min(roundDurationMs, performance.now() - roundStart);
    const rem = Math.max(0, (roundDurationMs - elapsed) / 1000);
    if ($("hudClock")) $("hudClock").textContent = `${rem.toFixed(1)}s`;
    if ($("progressFill")) $("progressFill").style.width = `${Math.min(100, (elapsed / roundDurationMs) * 100)}%`;
  }

  // Crisp crimson / brass impact shockwaves on rank drops
  for (let i = ripples.length - 1; i >= 0; i--) {
    const rp = ripples[i];
    rp.r += 8.5;
    rp.alpha -= 0.03;
    if (rp.alpha <= 0) { ripples.splice(i, 1); continue; }
    ctx.strokeStyle = rp.color.replace("A", rp.alpha.toFixed(2));
    ctx.lineWidth = rp.width;
    ctx.beginPath();
    ctx.arc(cx, cy, rp.r, 0, Math.PI * 2);
    ctx.stroke();
  }
  ctx.restore();
}

// ---- Silent Independent Arbitrary-Precision BigInt Verifier (Shared ./verifier.js) ----
function verifyExactBigInt(target, R, U, V, W, mode) {
  const res = verifyWitnessExact(
    target,
    { targetId: target.id, dims: target.dims, scale: mode === "fp" ? 1 : target.scale, R, U: Array.from(U), V: Array.from(V), W: Array.from(W), mode, modP: mode === "fp" ? 3 : 0 },
    { mode, modP: mode === "fp" ? 3 : 0 }
  );
  return {
    ok: res.ok,
    errs: res.errs ?? 1,
    maxAbs: Number(res.maxAbs || 0),
    nnz: res.nnz || 0,
    checked: res.checked || (target.dims[0] * target.dims[1] * target.dims[2]),
  };
}

function escapeHtml(s) {
  return String(s || "").replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" }[c]));
}

function renderDetails(target, highlightR) {
  if ($("whyBoutBox") && target) {
    const pTxt = target.why_people_care || target.tagline || "";
    const aTxt = target.why_ai_cares || "";
    $("whyBoutBox").innerHTML =
      `<div class="why-bout-line"><strong>PEOPLE:</strong> ${escapeHtml(pTxt)}</div>` +
      (aTxt ? `<div class="why-bout-line is-ai"><strong>AI:</strong> ${escapeHtml(aTxt)}</div>` : "");
  }
  if (!$("ladderBox")) return;
  const hist = localHist[target.id] || {};
  const keys = Object.keys(hist).map((k) => parseInt(k, 10)).sort((a, b) => a - b).slice(0, 8);
  const maxC = Math.max(1, ...keys.map((k) => hist[String(k)] || 0));
  $("ladderBox").innerHTML = keys.map((rk) => {
    const cnt = hist[String(rk)] || 0;
    const pct = Math.max(4, Math.round((cnt / maxC) * 100));
    const tag = rk < target.world_record ? "NEW" : rk === target.world_record ? "RECORD" : rk === highlightR ? "YOU" : String(cnt);
    const cls = rk === highlightR ? "ladder-row is-you" : rk <= target.world_record ? "ladder-row is-rec" : "ladder-row";
    return `<div class="${cls}"><span>${rk}</span><div class="ladder-bar"><i style="width:${pct}%"></i></div><span>${tag}</span></div>`;
  }).join("");
}

function appendDrop(d) {
  const box = $("dropTape");
  if (!box) return;
  if (liveDrops.length === 1) box.innerHTML = "";
  const div = document.createElement("div");
  div.className = "tape-row";
  div.textContent = `${String(d.tms).padStart(4, "0")} ms  —  score ${d.R}`;
  box.prepend(div);
}

// ---- Elegant IDLE / STOP State Management ----
function setIdleState(on) {
  idleActive = on;
  const btn = $("idleBtn");
  if (!btn) return;
  btn.classList.toggle("is-active", on);
  btn.textContent = on ? "STOP IDLE" : "IDLE";
}

function stopFight(keepIdle = false) {
  activeRunId++;
  running = false;
  if (!keepIdle) setIdleState(false);
  workers.forEach((w) => { try { w.terminate(); } catch (_) {} });
  workers = [];

  if ($("fightBtn")) {
    $("fightBtn").classList.remove("is-running");
    $("fightBtn").textContent = liveBestWitness ? "FIGHT AGAIN" : "FIGHT";
  }
  if ($("progressFill")) $("progressFill").style.width = "0%";
  if ($("hudClock")) $("hudClock").textContent = `${Math.round((curTarget?.default_time_ms || 6000) / 1000)}.0s`;
  if ($("rankStatus")) $("rankStatus").textContent = "STOPPED · 0 WORKERS";
  if ($("pushBtn") && liveBestWitness && curTarget && liveBestWitness.targetId === curTarget.id) {
    $("pushBtn").hidden = false;
    $("pushBtn").disabled = false;
  }
}

// ---- Run Live Multi-Core Apache-2.0 Fighter ABI v2 Round ----
function startFight(useWarmBasin) {
  if (running) { stopFight(false); return; }
  if (!curTarget || !curFighter) return;

  const runId = ++activeRunId;
  running = true;
  playGong();

  const isCoarse = window.matchMedia && window.matchMedia("(pointer: coarse)").matches;
  const nCores = Math.max(1, Math.min(maxCores, selectedCores));
  roundDurationMs = curTarget.default_time_ms || 6000;
  roundStart = performance.now();

  const warm = useWarmBasin && liveBestWitness && liveBestWitness.targetId === curTarget.id;
  const initR = warm ? liveBestWitness.R : curTarget.init_R;
  const seedU = warm ? liveBestWitness.U : curTarget.U;
  const seedV = warm ? liveBestWitness.V : curTarget.V;
  const seedW = warm ? liveBestWitness.W : curTarget.W;

  liveBestR = initR;
  liveDrops = [];

  $("fightBtn").classList.remove("is-commons");
  $("fightBtn").classList.add("is-running");
  $("fightBtn").textContent = "STOP";
  if ($("pushBtn")) { $("pushBtn").hidden = true; $("pushBtn").disabled = true; }
  if ($("resultBanner")) {
    $("resultBanner").hidden = true;
    $("resultBanner").classList.remove("is-visible", "is-record", "stamp");
  }
  if ($("progressFill")) $("progressFill").style.width = "0%";
  $("bigRank").className = "big-rank";
  $("bigRank").textContent = String(initR);
  $("rankStatus").textContent = idleActive
    ? (warm ? "IDLE PUSH · CONTINUOUS" : "IDLE FIGHT · CONTINUOUS")
    : (warm ? "PUSHING YOUR BEST POSITION" : "FIGHT IN PROGRESS");
  if ($("dropTape")) $("dropTape").innerHTML = "";

  let finished = 0;
  let bestResult = null;
  const flipsByW = new Array(nCores).fill(0);
  const randBuf = new Uint32Array(nCores * 2);
  crypto.getRandomValues(randBuf);

  workers.forEach((w) => { try { w.terminate(); } catch (_) {} });
  workers = [];

  for (let wid = 0; wid < nCores; wid++) {
    const w = new Worker("worker.js");
    workers.push(w);
    w.onmessage = (ev) => {
      if (runId !== activeRunId || !running) return;
      const m = ev.data;
      if (m.type === "drop") {
        flipsByW[m.workerId] = m.flips || flipsByW[m.workerId];
        if (m.R < liveBestR) {
          liveBestR = m.R;
          liveDrops.push(m);
          const isWR = m.R <= curTarget.world_record;
          const el = $("bigRank");
          el.textContent = String(m.R);
          el.classList.remove("is-hit");
          void el.offsetWidth;
          el.classList.add(isWR ? "is-record" : "is-hit");
          shakeMag = isWR ? 12 : 5.5;
          ripples.push({
            r: 36,
            alpha: 0.85,
            width: isWR ? 3.5 : 2,
            color: isWR ? "rgba(212,162,76,A)" : "rgba(200,16,46,A)",
          });
          appendDrop(m);
          if (isWR) playVictoryFanfare();
          else playImpact(m.R, curTarget.world_record, curTarget.init_R);
        }
      } else if (m.type === "tick") {
        flipsByW[m.workerId] = m.flips;
      } else if (m.type === "done") {
        flipsByW[m.workerId] = m.flips;
        if (!bestResult || m.bestR < bestResult.bestR || (m.bestR === bestResult.bestR && m.bestNnz < bestResult.bestNnz)) {
          bestResult = m;
        }
        finished++;
        if (finished === nCores) {
          const tot = flipsByW.reduce((a, b) => a + b, 0);
          finishRound(bestResult, tot, runId);
        }
      } else if (m.type === "error") {
        finished++;
        if (finished === nCores) {
          const tot = flipsByW.reduce((a, b) => a + b, 0);
          finishRound(bestResult, tot, runId);
        }
      }
    };

    w.postMessage({
      cmd: "fight",
      workerId: wid,
      wasmUrl: curFighter.wasm_url,
      mode: curFighter.mode,
      dims: curTarget.dims,
      scale: curTarget.scale,
      init_R: initR,
      max_coeff: curTarget.max_coeff || 4,
      time_ms: roundDurationMs,
      work_ms: 25,
      sleep_ms: isCoarse ? 8 : 0,
      seedLo: randBuf[wid * 2],
      seedHi: randBuf[wid * 2 + 1],
      U: seedU,
      V: seedV,
      W: seedW,
    });
  }
}

async function finishRound(best, totalFlips, runId) {
  if (runId !== activeRunId) return;
  running = false;
  workers.forEach((w) => { try { w.terminate(); } catch (_) {} });
  workers = [];

  if ($("progressFill")) $("progressFill").style.width = "100%";
  if ($("hudClock")) $("hudClock").textContent = "0.0s";
  $("fightBtn").classList.remove("is-running");
  $("fightBtn").textContent = "FIGHT AGAIN";

  if (!best) {
    $("rankStatus").textContent = "ROUND INTERRUPTED — TRY AGAIN";
    return;
  }

  const v = verifyExactBigInt(curTarget, best.bestR, best.U, best.V, best.W, curFighter.mode);
  if (!v.ok) {
    $("rankStatus").textContent = "VERIFICATION FAILED — DISCARDED";
    return;
  }

  liveBestR = best.bestR;
  liveBestWitness = {
    id: `${curTarget.id}_R${best.bestR}_${Date.now()}`,
    ts: Date.now(),
    targetId: curTarget.id,
    targetName: curTarget.name,
    fighterId: curFighter.id,
    dims: curTarget.dims,
    scale: curTarget.scale,
    R: best.bestR,
    nnz: v.nnz,
    maxAbs: v.maxAbs,
    flips: totalFlips,
    verifiedExact: true,
    playerHandle: "",
    U: Array.from(best.U),
    V: Array.from(best.V),
    W: Array.from(best.W),
    timestampLA: new Date().toLocaleString("en-US", { timeZone: "America/Los_Angeles" }) + " PT",
  };

  const hist = localHist[curTarget.id];
  hist[String(best.bestR)] = (hist[String(best.bestR)] || 0) + 1;
  renderDetails(curTarget, best.bestR);

  const delta = best.bestR - curTarget.world_record;
  const movesM = (totalFlips / 1e6).toFixed(2);
  $("bigRank").textContent = String(best.bestR);

  const banner = $("resultBanner");
  if (banner) {
    banner.hidden = false;
    banner.classList.add("is-visible", "stamp");
  }

  if (delta < 0) {
    await RecordVault.save(liveBestWitness);
    await updateVaultUI();
    if (banner) banner.classList.add("is-record");
    $("bigRank").className = "big-rank is-record";
    $("fightBtn").classList.add("is-commons");
    $("rankStatus").textContent = "WORLD RECORD SHATTERED · CC0 COMMONS";
    $("resultHeadline").textContent = `NEW WORLD RECORD — ${best.bestR} (BROKE ${curTarget.world_record})`;
    $("resultSub").textContent = `This now belongs to everyone (CC0) · Auto-saved · Exact (${v.checked}/${v.checked}) · ${movesM}M moves`;
    playVictoryFanfare();
    setIdleState(false);
    openClaimModal(liveBestWitness);
  } else if (delta === 0) {
    await RecordVault.save(liveBestWitness);
    await updateVaultUI();
    if (banner) banner.classList.add("is-record");
    $("fightBtn").classList.add("is-commons");
    $("rankStatus").textContent = "TIED THE WORLD RECORD · CC0 COMMONS";
    $("resultHeadline").textContent = `TIED WORLD RECORD — ${best.bestR} (AUTO-SAVED)`;
    $("resultSub").textContent = `This now belongs to everyone (CC0) · Exact · ${movesM}M moves · Build on this for ${best.bestR - 1}`;
  } else {
    $("rankStatus").textContent = "ROUND COMPLETE";
    $("resultHeadline").textContent = `${delta} SHY OF THE WORLD RECORD — SCORE ${best.bestR}`;
    $("resultSub").textContent = `Mathematically exact (${v.checked}/${v.checked}, 0 errors) · ${movesM}M moves searched`;
  }

  if ($("pushBtn")) {
    $("pushBtn").textContent = delta <= 0 ? "BUILD ON THIS" : "PUSH CLOSER";
    $("pushBtn").hidden = false;
    $("pushBtn").disabled = false;
  }

  if (idleActive && !document.hidden) {
    setTimeout(() => {
      if (idleActive && !running && !document.hidden) startFight(true);
    }, 650);
  }
}

async function updateVaultUI() {
  const items = await RecordVault.list();
  if ($("vaultBtn")) {
    $("vaultBtn").hidden = items.length === 0;
    $("vaultBtn").textContent = `Vault (${items.length})`;
  }
  const box = $("vaultList");
  if (!box) return;
  if (!items.length) {
    box.textContent = "Auto-saved vault is empty — world record ties and breaks save here automatically.";
    return;
  }
  box.innerHTML = items.map((w, idx) =>
    `<div style="display:flex;justify-content:space-between;align-items:center;gap:8px;padding:5px 0;border-top:1px solid rgba(255,255,255,0.08);">
      <span>${w.targetId} · score ${w.R}${w.playerHandle ? " · " + w.playerHandle : ""}</span>
      <button type="button" data-dl="${idx}" style="background:none;border:1px solid currentColor;color:inherit;padding:2px 8px;cursor:pointer;font:inherit;">JSON</button>
    </div>`
  ).join("");
  box.querySelectorAll("[data-dl]").forEach((b) => {
    b.addEventListener("click", () => downloadWitness(items[Number(b.dataset.dl)]));
  });
}

function downloadWitness(wit) {
  const w = wit || liveBestWitness;
  if (!w) return;
  const handle = ($("playerHandle") && $("playerHandle").value.trim()) || w.playerHandle || "anonymous";
  const giftNote = ($("victorGiftNote") && $("victorGiftNote").value.trim()) || w.victorGift || "";
  const payload = { ...w, playerHandle: handle };
  if (giftNote) payload.victorGift = giftNote;
  const blob = new Blob([JSON.stringify(payload, null, 2)], { type: "application/json" });
  const a = document.createElement("a");
  a.href = URL.createObjectURL(blob);
  a.download = `rankring_${w.targetId}_R${w.R}.json`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1500);
}

function openClaimModal(wit) {
  const w = wit || liveBestWitness;
  if (!w || !$("claimModal")) return;
  $("modalTitle").textContent = `WORLD RECORD CLAIM — SCORE ${w.R}`;
  $("modalDesc").textContent =
    `Verified exact (${w.R} vs prior bar ${curTarget.world_record}) and auto-saved to your browser Vault. ` +
    `Enter your name (and an optional Victor's GIFT note, or share code in GIFT/ on GitHub if you wish) and press Enter.`;
  if ($("victorGiftNote")) $("victorGiftNote").value = w.victorGift || "";
  updateVaultUI();
  $("claimModal").hidden = false;
  $("claimModal").classList.add("is-open");
  setTimeout(() => { if ($("playerHandle")) $("playerHandle").focus(); }, 50);
}

function closeClaimModal() {
  if (!$("claimModal")) return;
  $("claimModal").classList.remove("is-open");
  $("claimModal").hidden = true;
}

function selectTarget(t) {
  const resumeIdle = idleActive;
  if (running) stopFight(resumeIdle);
  curTarget = t;
  liveBestR = curTarget.init_R;
  liveBestWitness = null;

  const cleanName = curTarget.name.replace(/\s*\([^)]*\)/g, "").toUpperCase();
  if ($("boutLabel")) $("boutLabel").textContent = `${cleanName} · RECORD TO BEAT: ${curTarget.world_record} ↻`;
  $("bigRank").className = "big-rank";
  $("bigRank").textContent = String(curTarget.init_R);
  $("rankStatus").textContent = resumeIdle ? "IDLE FIGHT · CONTINUOUS" : "PRESS FIGHT TO ENTER";
  if ($("hudClock")) $("hudClock").textContent = `${Math.round((curTarget.default_time_ms || 6000) / 1000)}.0s`;
  if ($("progressFill")) $("progressFill").style.width = "0%";
  if ($("pushBtn")) { $("pushBtn").hidden = true; $("pushBtn").disabled = true; }
  if ($("resultBanner")) {
    $("resultBanner").hidden = true;
    $("resultBanner").classList.remove("is-visible", "is-record", "stamp");
  }
  if ($("fightBtn")) {
    $("fightBtn").classList.remove("is-running", "is-commons");
    $("fightBtn").textContent = "FIGHT";
  }
  renderDetails(curTarget, null);
  if (resumeIdle) startFight(false);
}

function setupTicker(headlines) {
  if (!headlines.length || !$("tickerTrack")) return;
  const fmt = (h) => {
    const raw = (h.text || h.headline || "").trim().toUpperCase();
    const tag = (h.tag || "NEWS").trim().toUpperCase();
    return raw.startsWith(tag) ? raw : `${tag}: ${raw}`;
  };
  const html = headlines.map((h) => `<a href="${h.url}">${fmt(h)}</a>`).join('<span class="ticker-sep">·</span>');
  $("tickerTrack").innerHTML = `${html}<span class="ticker-sep">·</span>${html}`;
}

async function boot() {
  initSkin();
  updateCoresUI();
  resizeCanvas();
  requestAnimationFrame(drawFrame);
  await updateVaultUI();

  const [tResp, fResp, nResp] = await Promise.all([
    fetch("targets.json").then((r) => r.json()),
    fetch("fighters.json").then((r) => r.json()),
    fetch("news.json").then((r) => r.json()).catch(() => ({ headlines: [] })),
  ]);
  targets = tResp.targets || [];
  targets.forEach((t) => { localHist[t.id] = { ...(t.histogram_seed || {}) }; });
  curFighter = (fResp.fighters || []).find((x) => x.id === fResp.default_fighter_id) || (fResp.fighters || [])[0];
  setupTicker(nResp.headlines || nResp.items || []);

  const params = new URLSearchParams(window.location.search);
  const forcedTarget = params.get("p") || params.get("target") || params.get("problem");
  const initial = (forcedTarget && targets.find((x) => x.id === forcedTarget)) || targets[0];
  selectTarget(initial);

  $("fightBtn").addEventListener("click", () => startFight(false));
  if ($("idleBtn")) {
    $("idleBtn").addEventListener("click", () => {
      const next = !idleActive;
      setIdleState(next);
      if (next && !running) startFight(false);
      if (!next && running) stopFight(false);
    });
  }
  if ($("pushBtn")) $("pushBtn").addEventListener("click", () => startFight(true));
  if ($("coresBtn")) {
    $("coresBtn").addEventListener("click", () => {
      const idx = coreOptions.indexOf(selectedCores);
      selectedCores = coreOptions[(idx + 1) % coreOptions.length];
      try { localStorage.setItem("rankring_cores_v1", String(selectedCores)); } catch (_) {}
      updateCoresUI();
      if (running) {
        const resumeIdle = idleActive;
        stopFight(resumeIdle);
        startFight(!!liveBestWitness);
      }
    });
  }
  if ($("boutLabel")) {
    $("boutLabel").addEventListener("click", () => {
      const idx = targets.findIndex((x) => x.id === curTarget.id);
      selectTarget(targets[(idx + 1) % targets.length]);
    });
  }
  if ($("soundToggle")) {
    $("soundToggle").addEventListener("click", () => {
      soundOn = !soundOn;
      $("soundToggle").textContent = soundOn ? "Sound On" : "Sound Off";
    });
  }
  if ($("vaultBtn")) {
    $("vaultBtn").addEventListener("click", async () => {
      const items = await RecordVault.list();
      if (items.length) openClaimModal(items[0]);
    });
  }
  if ($("submitArenaBtn")) {
    $("submitArenaBtn").addEventListener("click", async () => {
      if (!liveBestWitness || !curTarget) {
        $("submitArenaBtn").textContent = "Run a bout first";
        setTimeout(() => ($("submitArenaBtn").textContent = "Submit to Arena"), 1500);
        return;
      }
      const btn = $("submitArenaBtn");
      btn.disabled = true;
      btn.textContent = "Verifying...";
      try {
        const handle = ($("playerHandle") && $("playerHandle").value.trim()) || liveBestWitness.playerHandle || "anonymous";
        const resp = await fetch("/api/v1/submissions", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            targetId: curTarget.id,
            witness: liveBestWitness,
            handle,
            solver: curFighter ? curFighter.id : "browser-wasm",
            hardware: `${selectedCores}-core Browser WASM`,
            moves: totalFlips || null,
          }),
        });
        const data = await resp.json();
        if (!resp.ok || !data.ok) throw new Error(data.error || `HTTP ${resp.status}`);
        const sid = data.receipt?.submission_id || "verified";
        btn.textContent = `Submitted (${sid.slice(0, 12)})`;
      } catch (_) {
        btn.textContent = "Saved Locally (Offline)";
      } finally {
        btn.disabled = false;
        setTimeout(() => (btn.textContent = "Submit to Arena"), 3500);
      }
    });
  }
  if ($("copyWitnessBtn")) {
    $("copyWitnessBtn").addEventListener("click", async () => {
      if (!liveBestWitness) return;
      await navigator.clipboard.writeText(JSON.stringify(liveBestWitness));
      $("copyWitnessBtn").textContent = "Copied";
      setTimeout(() => ($("copyWitnessBtn").textContent = "Copy Proof JSON"), 1400);
    });
  }
  if ($("downloadProofBtn")) $("downloadProofBtn").addEventListener("click", () => downloadWitness(liveBestWitness));
  if ($("exportLeanBtn")) {
    $("exportLeanBtn").addEventListener("click", () => {
      if (!liveBestWitness || !curTarget) return;
      const leanSrc = generateStandaloneLean4(curTarget, liveBestWitness, curTarget.name);
      const blob = new Blob([leanSrc], { type: "text/plain;charset=utf-8" });
      const a = document.createElement("a");
      a.href = URL.createObjectURL(blob);
      a.download = `rankring_${curTarget.id}_R${liveBestWitness.R}.lean`;
      a.click();
      setTimeout(() => URL.revokeObjectURL(a.href), 1500);
    });
  }
  if ($("downloadWitnessBtn")) $("downloadWitnessBtn").addEventListener("click", () => downloadWitness(liveBestWitness));
  if ($("claimForm")) {
    $("claimForm").addEventListener("submit", async (e) => {
      e.preventDefault();
      const items = await RecordVault.list();
      const targetWit = liveBestWitness || items[0];
      if (!targetWit) return;
      targetWit.playerHandle = ($("playerHandle").value || "").trim() || "anonymous";
      const giftNote = ($("victorGiftNote") && $("victorGiftNote").value.trim()) || "";
      if (giftNote) targetWit.victorGift = giftNote;
      await RecordVault.save(targetWit);
      await updateVaultUI();
      downloadWitness(targetWit);
      let cloudMsg = "";
      try {
        const resp = await fetch("/api/v1/submissions", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            targetId: targetWit.targetId || curTarget.id,
            witness: targetWit,
            handle: targetWit.playerHandle,
            solver: curFighter ? curFighter.id : "browser-wasm",
            hardware: `${selectedCores}-core Browser WASM`,
            moves: totalFlips || null,
            gift_note: giftNote || null,
          }),
        });
        const data = await resp.json();
        if (resp.ok && data.ok && data.receipt?.submission_id) {
          cloudMsg = ` · Arena receipt: ${data.receipt.submission_id}`;
        }
      } catch (_) {}
      $("modalDesc").textContent = `Saved & downloaded for "${targetWit.playerHandle}"${giftNote ? " (with Victor's GIFT)" : ""}${cloudMsg}. Backed up safely in your browser Vault.`;
    });
  }
  if ($("copyReportBtn")) {
    $("copyReportBtn").addEventListener("click", async () => {
      const items = await RecordVault.list();
      const w = liveBestWitness || items[0];
      if (!w) return;
      const handle = ($("playerHandle") && $("playerHandle").value.trim()) || w.playerHandle || "anonymous";
      const giftNote = ($("victorGiftNote") && $("victorGiftNote").value.trim()) || w.victorGift || "";
      const giftPart = giftNote ? ` | GIFT: ${giftNote}` : "";
      await navigator.clipboard.writeText(
        `RANKRING RECORD CLAIM | ${handle} | ${w.targetId} | R=${w.R} (prior ${curTarget.world_record}) | Exact Verified${giftPart} | ${w.timestampLA}`
      );
      $("copyReportBtn").textContent = "Copied";
      setTimeout(() => ($("copyReportBtn").textContent = "Copy Claim Summary"), 1400);
    });
  }
  if ($("closeModalBtn")) $("closeModalBtn").addEventListener("click", closeClaimModal);
  document.addEventListener("visibilitychange", () => {
    if (document.hidden && running) stopFight(false);
  });
}

boot().catch((err) => {
  console.error(err);
  if ($("rankStatus")) $("rankStatus").textContent = "FAILED TO LOAD FIGHTER";
});
