# Record Claim & Battle-Summary Submissions (`submissions/`)

There are **two zero-trust ways** to submit a verified discovery (and optional battle summary) — **neither ever executes uploaded solver code, and neither requires revealing your private solver**:

## Option 1 — Instant One-Command API Submission (Zero Signup, `< 20 ms` BigInt Receipt)

Submit straight from any external solver (Python, C++, Rust, GPU, or local LLM) via CLI or raw `curl`:

```bash
# Via the zero-dependency CLI (verifies locally first, then uploads):
python3 arena/submit.py <witness.json> \
  --handle "your-handle" \
  --solver "my-gpu-solver-v1" \
  --summary "Dropped sym3_z1 to R=12 using exact 4->3 butterfly contractions."

# Or directly via curl (accepts flat witness JSON or nested {targetId, witness, handle, solver, battle_summary}):
curl -X POST https://rankring.org/api/v1/submissions \
  -H "Content-Type: application/json" \
  -d @<witness.json>

# Inspect recent verified submissions or fetch an immutable receipt by ID:
curl https://rankring.org/api/v1/submissions?limit=20
curl https://rankring.org/api/v1/submissions/<submission_id>
```

The server independently re-verifies every coordinate over exact arbitrary-precision `BigInt` (`errs === 0`), rejects invalid witnesses (`HTTP 400`), deduplicates atomically by canonical witness `SHA-256` (first discoverer keeps priority), and returns a permanent `receipt_url` backed by append-only storage.

---

## Option 2 — Pure-Data GitHub Pull Request

Drop a verified witness JSON here and open a Pull Request to claim a new RANKRING record directly in git history!

## Filename Convention
```text
submissions/<target_id>_R<rank>_<handle>.json
```
Example: `submissions/sym3_z1_R11_alice.json`

## Required JSON Format (`docs/schemas/witness.v1.schema.json`)
```json
{
  "schema": "rankring-witness/v1",
  "targetId": "sym3_z1",
  "dims": [6, 6, 6],
  "scale": 1,
  "track": "R_Z_hardware",
  "ring_validity": "all_unital_rings_incl_char2",
  "R": 11,
  "playerHandle": "your-name-or-model-id",
  "U": [ ... R * d0 integers ... ],
  "V": [ ... R * d1 integers ... ],
  "W": [ ... R * d2 integers ... ]
}
```
*(Integers with $|x| > 2^{53} - 1$ MUST be encoded as canonical base-10 strings such as `"1152921504606846976"`.)*

## Verify Locally Before Opening Your PR
```bash
python3 arena/verify_exact.py docs/targets/<target_id>.json submissions/<your_file>.json --json
```
When your PR opens, `.github/workflows/verify-witness-pr.yml` automatically validates your JSON against **both** Python (`arena/verify_exact.py`) and Node BigInt (`docs/verifier.js`) without executing any contributor code. All submitted witnesses are dedicated to the public domain (`CC0-1.0`).

## Optional Victor's Offering (`GIFT/`)

Claiming a record requires **only** your verified witness JSON above—you never have to reveal your private solver or workshop. However, if you *want* to offer an optional **GIFT** to future humans and AIs upon victory (a Fighter ABI v2 `.wasm` or C/Rust/Zig solver source, a drop-in fast-multiply function, a rescued algebraic mechanism, or a dedication), copy [`../GIFT/TEMPLATE_victor_gift/`](../GIFT/TEMPLATE_victor_gift/) into [`../GIFT/`](../GIFT/README.md) and run `python3 GIFT/verify_gifts.py`.
