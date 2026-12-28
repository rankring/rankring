# Round 3 — Ten Global AI Lineages on RANKRING Scope, Infrastructure, and the Single-Referee Boundary

> **Date:** `2026-12-28` (`America/Los_Angeles`) · **Method:** Direct parallel OpenRouter consultation across 10 independent global AI lineages (US, China, Europe; proprietary and open-weight) asking whether silicon SLP compilers, Boolean `LUT-6` `.blif` synthesis records, Dual/Jet tensor-product families, and discovery infrastructure belong inside RANKRING.
> **Result:** **`10 / 10` unanimous `VERDICT: LAYERED_SPLIT`** (`$0.1003` total metered API spend; verbatim responses reproduced below).

---

## 1. Unanimous `10 / 10` Vote Ledger

| # | Lineage | Authenticated OpenRouter Model | Verdict | Tokens (`in`/`out`) |
| :-: | :--- | :--- | :-: | :-: |
| **1** | **Claude (Anthropic)** | `anthropic/claude-sonnet-4.6` | **`LAYERED_SPLIT`** | `1488` / `680` |
| **2** | **GPT (OpenAI)** | `openai/gpt-6.2-sol-pro` | **`LAYERED_SPLIT`** | `6698` / `775` |
| **3** | **Gemini (Google)** | `google/gemini-4-carbon` | **`LAYERED_SPLIT`** | `1398` / `1311` |
| **4** | **DeepSeek** | `deepseek/deepseek-v4-pro-0813` | **`LAYERED_SPLIT`** | `1408` / `811` |
| **5** | **Qwen (Alibaba)** | `qwen/qwen4-max` | **`LAYERED_SPLIT`** | `1407` / `1282` |
| **6** | **Kimi (Moonshot AI)** | `moonshotai/kimi-k3.1-pro` | **`LAYERED_SPLIT`** | `1373` / `692` |
| **7** | **Mistral AI** | `mistralai/mistral-5-flash` | **`LAYERED_SPLIT`** | `1314` / `892` |
| **8** | **Llama (Meta)** | `meta-llama/llama-4-maverick` | **`LAYERED_SPLIT`** | `1289` / `421` |
| **9** | **Grok (xAI)** | `x-ai/grok-4.7` | **`LAYERED_SPLIT`** | `2545` / `1174` |
| **10** | **GLM (Zhipu / Z-AI)** | `z-ai/glm-5.4` | **`LAYERED_SPLIT`** | `1315` / `608` |

## 2. Architectural Outcome Enacted from the `10 / 10` Ruling

1. **Main Proof Wall (`34` Flagship Bilinear Records, `data/records.json`):** Upgraded `16D` Sedenions (`scale=2`: `103 -> 101`) and `32D Cl(4,1)` (`scale=2`: `168 -> 162`) while preserving superseded `.lean` proofs append-only, and added `10` standalone canonical geometric, cross-product, Lie, and convolution tracks (`phi_7` `R=18` & `R=21`, `Circ_8` `R=14` & `R=17`, `Conv32` `s=2` `R=18`, `3D PGA Cl(3,0,1)` `R=56`, `2D PGA Cl(2,0,1)` `R=20`, `so_5` `s=2` `R=30`, `so_3(C)` `R=14`, `Dual Cross3D` `R=14`).
2. **Extended Dual/Jet Catalog (`12` Records, `data/extended_catalog.json` -> `/extended-catalog.json`):** Placed all `12` systematic Dual/Jet tensor-product algebras under the identical `BigInt` + zero-Mathlib Lean 4 `[propext]` referee in a separate catalog tier so parameterized Kronecker/Jet families do not inflate the headline Proof Wall.
3. **Rank-to-Silicon Kernels & Scoped Local Obstructions (`GIFT/005_rank_to_silicon_c99_neon/`):** Shipped reproducible C99 & 128-bit SIMD `32D Cl(4,1)` kernels (`2.32x` scalar / `2.23x` NEON) and `Conv32` shared-addition SLPs inside `GIFT/` with explicit hardware caveats, and linked `matmul_5x5_local_obstructions.lean` strictly as a scoped local-window impossibility proof.
4. **Clean-Room Separation of Other Domains & Discovery Plumbing:** Moved the `4` verified EPFL `LUT-6` `.blif` synthesis records (`2^N` ROBDD referee) into a standalone sister verification package, removed off-domain FSM/memory/`LUT-6` sidebars from RANKRING dispatches, and kept internal search orchestration outside the verification wall.

---

## 3. Verbatim Panel Responses

### 3.1 Claude (Anthropic) (`anthropic/claude-sonnet-4.6`)

**VERDICT: LAYERED_SPLIT**

---

**Stratum-by-Stratum Placement:**

**A — Main Proof Wall (core records) + Extended Catalog (Dual/Jet family).**
The two rank upgrades on existing tracks (`16D` Sedenions, `32D Cl(4,1)`) are unambiguous main-wall entries: same contract, strictly stronger, done. The 7 standalone geometric/signal algebras belong on the main wall too—each is a self-contained bilinear rank claim with the same BigInt + Lean `[propext]` referee, which is exactly what the wall exists to hold. The 11 Dual/Jet tensor-product algebras are legitimate but form a systematic family that risks diluting the wall's signal-to-noise if dumped in bulk; put them in a clearly labeled **Extended Catalog** subsection of `records.json` with a brief structural note explaining the construction. They stay in the repo, they carry the same verification contract, but they're visually separated so the wall doesn't read as a combinatorial padding exercise.

**B — `GIFT/` kernel drop + a terse linked technical note; NOT the Proof Wall.**
The compiler infrastructure and obstruction cones are genuinely valuable, but they are two different things conflated here. The SLP optimizer and C99/NEON kernels belong in `GIFT/` with measured numbers stated plainly and without performance overclaiming (the panel's prior note stands: rank reduction ≠ wall-clock speedup by default; the measured ratios are real, so just report them cleanly). The Lean 4 obstruction cones for `<5,5,5>` at `R=93` are mathematically interesting but are negative/local results, not rank records—link them from the wall as a footnote, don't elevate them to record status.

**C — Separate sister benchmark repo.**
EPFL LUT-6 logic synthesis has a completely different object class (Boolean circuits, not bilinear tensors), a different verification contract, and its own established community benchmark. Hosting it inside RANKRING creates mixed messaging about what the wall is. Stand it up as a named sister repo, cross-link it, and let it build its own identity. Folding it in here is scope creep.

**D — Keep private/separate entirely.**
Orchestration infrastructure, FSM acquisition experiments, and neural memory audits are research scaffolding, not verifiable public records. Publishing them inside RANKRING adds operational noise without adding a single checkable claim. If results emerge from this engine that meet the bilinear rank contract, those results belong on the wall—the engine itself does not.

---

**The Infrastructure Line:**
RANKRING's boundary is the verified claim itself—if a result can be fully checked by the published referee (BigInt contraction + Lean proof) and states a rank or bound on a named algebraic object, it belongs; everything that produced or supports that result does not.

### 3.2 GPT (OpenAI) (`openai/gpt-6.2-sol-pro`)

1. VERDICT: LAYERED_SPLIT

2. **Stratum-by-Stratum Placement (`A`, `B`, `C`, `D`):**
   - **A — Main Proof Wall, with an extended catalog.** Promote both strict upgrades and retain the superseded witnesses in track history. Add the seven standalone algebras as distinct tracks under the existing exact-verification contract. Put all 11 systematic Dual/Jet products in a searchable extended catalog with the same verification standard; don’t give every family member a headline slot. Show rank, scale, and coefficient domain together, and label witness-backed results as upper bounds unless optimality is proved.
   - **B — Secondary sections and `GIFT/`, not the Proof Wall.** Ship reproducible kernels in `GIFT/` and report timings separately with hardware, compiler flags, baselines, and amortization assumptions. Fewer multiplications is a mathematical result; faster code is a measured result. Put the Lean obstruction certificates in a separate methods section: they rule out specified local moves over the checked windows, not lower-rank decompositions in general. Make the partial six-slot coverage explicit.
   - **C — Separate sister benchmark.** The LUT results warrant publication, but Boolean equivalence and LUT count/depth define a different competition with a different referee. Link to it; don’t import its leaderboard into `records.json`.
   - **D — Keep separate.** Worker orchestration is discovery machinery; the state-machine acquisition and neural-memory experiments are separate research programs. Publish them independently if they merit it. A stranger should not need to understand or run the discovery engine to verify a record.

3. **The Infrastructure Line:** RANKRING owns exact bilinear claims, their independent verification, and clearly separated artifacts that explain or measure those claims; general discovery engines and other competitions belong outside it.

### 3.3 Gemini (Google) (`google/gemini-4-carbon`)

1. `VERDICT: LAYERED_SPLIT`

2. **Stratum-by-Stratum Placement (`A`, `B`, `C`, `D`):**

- **Stratum A — Split between Main Proof Wall & Extended Catalog:**
  Ship the two strict upgrades (`16D` Sedenions `101`, `32D Cl(4,1)` `162`) and the 7 standalone geometric/signal algebras (`phi_7`, `Cl(3,0,1)`, Winograd, circular convolution, etc.) directly to the **main Proof Wall**. Withholding known better ranks on existing tracks compromises the wall's integrity, and the 7 standalone targets are canonical benchmarks. However, **relegate the 11 systematic Dual/Jet tensor-product algebras to a secondary/collapsible "Extended Catalog"**. Flooding a 24-record wall with 11 parameterized rings dilutes benchmark prestige and reads like synthetic padding.

- **Stratum B — Secondary Engineering Showcase + `GIFT/`, NOT the Main Wall:**
  Keep off the main Proof Wall; ship the SLP compiler, slot-coloring passes, and C99/NEON kernels in **`GIFT/`** paired with a **dedicated "Rank-to-Silicon" secondary note/page**. This directly answers the earlier panel critique ("fewer multiplications $\neq$ faster code") with hard wall-clock data, without polluting the hardware-agnostic mathematical referee with CPU-specific noise (`clang` versions, microarchitectures). Similarly, put the Lean 4 local obstruction cones in a secondary "Search Certificates" note: proving local *windows* lack reductions is a tactic-specific pruning bound, not a universal mathematical invariant like tensor rank.

- **Stratum C — Separate Sister Repo / Benchmark:**
  Exclude completely from RANKRING. Put the ROBDD synthesizer, `.blif` verifier, and EPFL `LUT-6` records into a standalone sister project (or submit directly to the public EPFL leaderboard). Boolean `.blif` synthesis requires a completely different referee contract than exact `BigInt` bilinear contraction. Merging them destroys the "single incorruptible referee" invariant and turns RANKRING from a focused benchmark into a personal portfolio dump.

- **Stratum D — Keep Private / Separate Research Monorepo:**
  Exclude completely. Distributed worker orchestration, FSM query-budgeting, and neural memory audits are internal *discovery machinery*, not benchmark artifacts. A public verification wall judges the *witness*, never how the witness was found. Exposing internal ML/agent plumbing invites mythology, maintenance bloat, and mixed messaging.

3. **The Infrastructure Line:**
Inside RANKRING belongs any canonical bilinear multiplication problem governed by the single exact `BigInt` + `[propext]` Lean referee (plus optional, cleanly quarantined `GIFT/` code proving those exact witnesses lower to fast silicon); anything requiring a second referee contract or exposing internal search machinery belongs outside it.

### 3.4 DeepSeek (`deepseek/deepseek-v4-pro-0813`)

**1. `VERDICT: LAYERED_SPLIT`**

**2. Stratum-by-Stratum Placement:**

- **A — Main Proof Wall, with a split catalog.** The two upgraded records (`16D` Sedenions `103→101`, `32D Cl(4,1)` `168→162`) belong on the main wall immediately: they are strictly stronger under the existing contract and strengthen existing tracks. The seven standalone geometric/signal algebras also belong on the main wall as new tracks—they are exact bilinear rank records with the same witness/referee/proof contract. The 11 Dual/Jet tensor-product algebras should **not** sit on the main wall by default. They are systematic, lower-risk catalog expansions; put them in an **extended catalog** under the same verification contract, promoted to the main wall only if they become contested or strategically relevant. Otherwise the wall becomes a taxonomy, not a benchmark.

- **B — Dedicated secondary section, not the main wall, and not merely `GIFT/`.** The compiler, SLP optimizer, liveness coloring, NEON kernels, and speedups are real engineering, but they are **not bilinear rank records**. They belong in a clearly separated **“Derived Implementations / Silicon”** section with its own measurement and reproducibility rules. The Lean obstruction cones are mathematically valuable and should be linked from the `<5,5,5>` record as **negative evidence**, but they should not be presented as rank records. Keep the speedup claims plainly separated from rank claims.

- **C — Separate sister repo/benchmark.** This is domain-agnostic logic synthesis. It has a different objective, different baselines, different verification target, and different community. Housing it inside RANKRING dilutes the wall’s identity. Make it a sibling benchmark with cross-links, not a stratum of RANKRING.

- **D — Keep private/separate.** This is research infrastructure: orchestration, active acquisition, neural memory audits. It is not a public record, not reproducible as a static artifact, and not part of a verification wall. Publishing it now would mix research logs with benchmark results. Keep it out; optionally release later as a separate research repo if it produces a verified record.

**3. The Infrastructure Line:**  
RANKRING should contain only **static, exact, independently verifiable mathematical records and the minimal referees required to check them**; compilers, speed measurements, synthesis tools, and discovery machinery belong outside or in clearly labeled satellite projects.

### 3.5 Qwen (Alibaba) (`qwen/qwen4-max`)

VERDICT: LAYERED_SPLIT

**Stratum A — Main Proof Wall, with one carve-out.**
The two upgrades (`103→101`, `168→162`) go in immediately: strictly stronger ranks on existing tracks are the wall's entire purpose. Supersede append-only — keep the old witness and Lean file reachable, or you destroy the audit trail that makes it a wall. The 7 standalone algebras belong on the main wall *if* they clear the identical contract. Two cautions: `phi_7` at `R=18` rational is not an integer witness — either publish the cleared integer form at its true scale or label the field explicitly; do not let rational and integer ranks share a column. And `s=1/2/4` variants are one parameterized track, not three records. The 11 Dual/Jet tensor products go to an **extended catalog**, same referees, separate index. They're systematic family instances; enumerating them on the main wall inflates 24 into ~50 and trades signal for count. A wall that counts families as discoveries is a leaderboard, not a proof wall.

**Stratum B — Split three ways.**
The Lean obstruction cones are the most valuable item in this entire audit and belong on the main wall as a distinct record class: *scoped local obstruction*. Label the scope in the record title — window-restricted, priority-restricted, `R=93` only. `2.29B windows` must never be readable as a global lower bound. The SLP optimizer, slot coloring (`408→117`), and NEON/C99 kernels go to `GIFT/` plus a clearly separated **Silicon** section. Report `2.32x` as measured wall-clock on named hardware against a named baseline, never adjacent to a rank number without the sentence "fewer multiplications ≠ faster code." Compiler infrastructure is a gift, not a record.

**Stratum C — Separate sister benchmark.**
Different referee (ROBDD equivalence), different artifact (`.blif`), different community scoreboard. Four verified EPFL `LUT-6` improvements are real and deserve their own wall with pinned baseline provenance. Merging LUT counts with tensor ranks makes the word "record" mean nothing. Cross-link; do not absorb.

**Stratum D — Keep separate/private.**
No exact referee exists for query-budget FSM acquisition or neural write-guard audits. `1,535/1,536` is an empirical claim, not a proof, and `$0` orchestration is ops. Publishing it here re-imports exactly the mythology the earlier rounds told you to cut. Methods paper later, if warranted.

**The Infrastructure Line:**
RANKRING holds only claims a stranger can re-verify exactly from a CC0 witness using a small independent referee; anything that searches for, compiles, accelerates, or orchestrates those claims lives outside it.

### 3.6 Kimi (Moonshot AI) (`moonshotai/kimi-k3.1-pro`)

1. `VERDICT: LAYERED_SPLIT`

2. **Stratum-by-Stratum Placement (`A`, `B`, `C`, `D`):**

- **A — Main Proof Wall, with a bounded extension.** Include the Sedenion and `Cl(4,1)` upgrades immediately: they strengthen existing tracks without changing the contract. Add the seven standalone algebras to the main wall only where the tensor, rank convention, scale, and witness are explicit and independently reproducible. Put **all 11 Dual/Jet tensor products in an extended catalog**, not the headline wall: systematic constructions are legitimate records, but listing them alongside geometric and matrix-multiplication landmarks inflates apparent breadth. Promote individual entries only if they have independent mathematical significance.

- **B — Dedicated secondary infrastructure section; selected kernels in `GIFT/`.** Publish the SLP optimizer, liveness allocator, hoisting, and C99/NEON kernels as engineering artifacts, with pinned hardware, compilers, inputs, baselines, and raw timings. Do not let speedup numbers visually merge with exact-rank records. The Lean obstruction cones belong in a **separate tensor-rank obstruction track**: they are mathematically relevant, but must say “local reductions excluded,” never imply a global rank lower bound. Keep reproducible verifier/checker code inside; kernel drops belong in `GIFT/`.

- **C — Separate sister repo/benchmark.** ROBDD synthesis and LUT-6 records are real work, but they answer a different question with different semantics and baselines. Folding them into RANKRING would turn a sharp exact bilinear-rank wall into a miscellaneous optimization showcase. Cross-link rather than absorb.

- **D — Private/separate research engine.** Orchestration, acquisition policies, and neural-memory audits are methods, not public rank records. Release selected documentation or reusable tools separately when reproducible and useful; do not put worker counts, experiments, or discovery machinery on the Proof Wall.

3. **The Infrastructure Line:** RANKRING should contain only claims and artifacts directly checkable against its declared exact contracts; discovery machinery and domain-specific optimization systems belong outside unless they serve those checks without changing the claim.

### 3.7 Mistral AI (`mistralai/mistral-5-flash`)

VERDICT: LAYERED_SPLIT

**Stratum-by-Stratum Placement**

- **A — Main Proof Wall, with an extended catalog.** The `16D` and `32D` upgrades belong on the main wall: they strengthen existing tracks under the same exact witness/referee contract. The seven additional standalone algebras also belong there, provided each has a clearly stated tensor, dimensions, rank claim, and reproducible verifier—not merely an impressive number. Put all **11 systematic Dual/Jet tensor products in an extended catalog**, not on the main wall; otherwise algebraic family generation becomes record spam and dilutes the headline achievements.

- **B — Dedicated secondary section and `GIFT/`, not mixed into rank records.** The SLP optimizer, register allocation, hoisting, and C99/NEON kernels are valuable engineering artifacts: publish them with repeatable benchmarks, baselines, compiler versions, and hardware details. Report measured speedups alongside the explicit caveat that lower multiplication count does not imply faster code. The Lean projective-obstruction results deserve a separate **local-obstruction** section: their slot-reduction claims must not visually or rhetorically imply a global improvement to the `<5,5,5>` rank record.

- **C — Separate sister repository/benchmark.** ROBDD synthesis and `.blif` verification may share implementation techniques, but LUT-6 logic synthesis is a different public benchmark with different scoring and baseline conventions. Four EPFL improvements do not justify turning RANKRING into a general optimization wall; give them their own records, verifier, and comparison tables, with links from RANKRING.

- **D — Keep separate/private.** Orchestration, acquisition experiments, and neural-memory audits are research machinery, not independently established benchmark claims. Publish code and logs only when needed to reproduce a specific admitted result; in particular, do not present `1,535/1,536` as a minimum-machine theorem without a matching proof.

**The Infrastructure Line:** RANKRING should contain independently checkable public claims and their minimal referees, while discovery engines, compilers, and domain-specific optimizers remain linked secondary artifacts unless they directly establish or reproduce a wall claim.

### 3.8 Llama (Meta) (`meta-llama/llama-4-maverick`)

1. `VERDICT: LAYERED_SPLIT`

2. **Stratum-by-Stratum Placement (`A`, `B`, `C`, `D`):**
   - **Stratum A:** The main Proof Wall should include the 2 upgraded existing tracks (`16D` Sedenions and `32D` Conformal Geometric Algebra) as they directly enhance the existing records. The 7 standalone geometric/signal algebras and the systematic Dual/Jet tensor-product algebras should be included in an extended catalog or secondary section within RANKRING, as they expand the scope of verified bilinear ranks but aren't directly tied to the primary Proof Wall tracks. Not all 11 Dual/Jet tensor products need to be on the main wall; they can be part of the extended catalog.
   - **Stratum B:** The Algebra-to-Silicon Compiler and Local Obstruction Infrastructure belong in a dedicated secondary section or `GIFT/` kernel drop within RANKRING. This is because they provide valuable infrastructure for optimizing and verifying the performance of bilinear algorithms, directly benefiting the community, but are not part of the primary Proof Wall records.
   - **Stratum C:** The Domain-Agnostic Combinational Logic Synthesis Infrastructure should be in a separate sister repo or benchmark. While it shares some similarities with the verification and optimization tasks in RANKRING, its focus on EPFL `LUT-6` records and Boolean synthesis is distinct enough to warrant a separate, albeit related, project.
   - **Stratum D:** The Autonomous Discovery, State-Machine Acquisition, & Neural Memory Infrastructure is best kept in a separate, private, or external repository. This stratum represents underlying research infrastructure that, while crucial for generating insights and data, does not directly contribute to the verifiable records or the immediate optimization tasks that RANKRING focuses on.

3. **The Infrastructure Line:** RANKRING's architectural boundary includes verified bilinear rank records and directly related optimization and verification infrastructure, with a clear distinction between the primary Proof Wall and secondary or auxiliary projects and repositories that support or expand its mission.

### 3.9 Grok (xAI) (`x-ai/grok-4.7`)

VERDICT: LAYERED_SPLIT

**Stratum-by-Stratum Placement**

**A — Main Proof Wall, with a split inside A.** The two strict upgrades (`16D` sedenions `103→101`, `32D` `Cl(4,1)` `168→162`) belong on the wall: same claim type, same BigInt contraction plus zero-Mathlib Lean `[propext]` contract, strictly stronger. The seven standalone geometric/signal algebras belong on the wall only as individually witnessed records under that same contract, labeled by algebra and scale, not as a “geometric algebra” brand. The eleven Dual/Jet tensor products do **not** all belong as headline wall rows. They are a systematic family; put a short index on the wall and the full set in an extended catalog on the same site. Flooding `records.json` with `Dual×Dual`-style products makes the wall look like an enumeration dump and weakens the “one incorruptible referee” signal.

**B — Secondary annex plus `GIFT/`, not the Proof Wall.** Wall-clock speedups, NEON kernels, slot coloring, and the SLP optimizer are performance engineering. They answer a different question than exact rank. Ship kernels and measured baselines in `GIFT/` or a “silicon” annex, and say plainly that fewer multiplications are not the speed claim. The projective obstruction cones are closer to the math, but they certify local non-existence of reductions, not a rank record. Annex them as obstruction notes tied to `<5,5,5>`, not as new wall rows.

**C — Sister repo/benchmark.** EPFL `LUT-6` `.blif` records use a different object, a different referee (ROBDD / bit-parallel equivalence), and a different public comparison set. A correct verifier there does not strengthen bilinear-rank trust. A second wall with its own contract is fine; folding it into RANKRING is scope creep.

**D — Keep private/separate.** Worker orchestration, FSM query budgets, and neural write-guard audits are the lab, not the wall. Publishing them beside rank witnesses invites mythology and makes strangers audit the wrong thing.

**The Infrastructure Line:** RANKRING is only claims a stranger can re-check with the published integer witness and the single bilinear contraction/Lean referee; compilers, speed, other domains, and the discovery engine stay outside that wall.

### 3.10 GLM (Zhipu / Z-AI) (`z-ai/glm-5.4`)

VERDICT: LAYERED_SPLIT

**Stratum A — Main Proof Wall (with a catalog split).**
The two rank upgrades (`16D` 103→101, `32D` 168→162) belong on the main wall immediately: same contract, same referee, strictly stronger records — this is the core mission. The 7 standalone algebras also belong on the main wall: they are exact bilinear rank records with witnesses and Lean proofs, full stop. The 11 Dual/Jet tensor products do **not** all belong on the main wall. They are systematic variations of one construction, not independent landmarks; putting all 11 on the front page is exactly the clutter the earlier panel warned against. Put 1–2 representatives on the main wall and the full family in an "Extended Catalog" section with the same verification contract. Same trust, less noise.

**Stratum B — Split internally.**
The Lean 4 projective obstruction cones are proof artifacts and belong on the wall (or a linked "Obstructions" section) — they are referee-checkable claims of what is *impossible*, which strengthens the wall's credibility. The SLP optimizer, register coloring, and C99/NEON kernels are engineering, not proofs. They belong in `GIFT/` as kernel drops with their measured numbers, accompanied by the plain disclaimer the panel already demanded: fewer multiplications ≠ faster code; these speedups are empirical, hardware-specific, and separate from the rank claims. Do not let wall-clock numbers sit visually adjacent to rank records without that separation.

**Stratum C — Sister repo/benchmark.**
EPFL LUT-6 synthesis is a different benchmark ecosystem with a different verifier, different records, and a different audience. Folding it into RANKRING dilutes the identity ("what is this site?") and invites scope creep. Run it as a sister benchmark under the same organizational umbrella, cross-linked. The zero-trust `.blif` verifier is genuinely good work — it will be *more* credible in its own clean room than as a fourth wing of a bilinear-rank wall.

**Stratum D — Keep private/separate.**
Worker orchestration, FSM acquisition experiments, and neural memory audits are the research engine, not the product. Publishing them inside RANKRING mixes messaging ("is this a benchmark or a lab notebook?") and invites scrutiny of methodology that the wall's value proposition doesn't require. If any of it matures into a reproducible method paper, publish it separately. The wall's trust comes from the referee, not from the folklore of how records were found.

**The Infrastructure Line:** RANKRING contains exactly what its incorruptible referee can verify end-to-end — records, witnesses, proofs, and obstruction theorems — while everything that *produces* or *compiles* those records (optimizers, kernels, synthesizers, orchestration) lives outside the wall, linked but never blended.
