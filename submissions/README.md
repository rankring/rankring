# Record Claim Submissions (`submissions/`)

Drop a verified witness JSON here and open a Pull Request to claim a new RANKRING record!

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
