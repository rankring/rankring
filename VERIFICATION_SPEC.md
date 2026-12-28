# RANKRING — Normative Exact Verification Specification (`v1`)

License: `Apache-2.0` (specification & verifier code) · `CC0-1.0` (verified witnesses & proofs).

Every world record, submission, and browser bout in RANKRING is adjudicated by **one exact algebraic equation**—never floating-point approximation, never probabilistic checks.

---

## 1. The Normative Bilinear Tensor Equation

A target algebra is specified by positive dimensions $(d_0, d_1, d_2)$, a positive integer scale $s \in \mathbb{Z}_{\ge 1}$, and an exact integer structure tensor $T \in \mathbb{Z}^{d_2 \times d_0 \times d_1}$ stored in row-major order:

$$T_{\text{flat}}[(k \cdot d_0 + i) \cdot d_1 + j] = T_{k, i, j}, \quad 0 \le i < d_0,\; 0 \le j < d_1,\; 0 \le k < d_2.$$

A candidate witness of rank $R \in \mathbb{Z}_{\ge 1}$ consists of three integer factor arrays $U \in \mathbb{Z}^{R \times d_0}$, $V \in \mathbb{Z}^{R \times d_1}$, $W \in \mathbb{Z}^{R \times d_2}$ stored in row-major order:

- $U_{\text{flat}}[r \cdot d_0 + i] = U_{r, i}$
- $V_{\text{flat}}[r \cdot d_1 + j] = V_{r, j}$
- $W_{\text{flat}}[r \cdot d_2 + k] = W_{r, k}$

### Exact Integer Mode (`mode = "z"`, default)

The witness is **valid** if and only if $s \ge 1$ and for **every** $(i, j, k) \in [0, d_0) \times [0, d_1) \times [0, d_2)$:

$$\sum_{r=0}^{R-1} U_{r, i}\, V_{r, j}\, W_{r, k} \;=\; s \cdot T_{k, i, j} \quad \text{in } \mathbb{Z}.$$

Zero entries of $T$ are checked with equal rigor as nonzero entries. Any single entry mismatch yields `errs >= 1` and strict rejection.

### Modular Mode (`mode = "fp"`, prime $p \ge 2$)

Used only for finite-field scouts (never eligible for Hardware `s=1` integer podiums):

$$\sum_{r=0}^{R-1} U_{r, i}\, V_{r, j}\, W_{r, k} \;\equiv\; s \cdot T_{k, i, j} \pmod{p}.$$

---

## 2. Derived `ring_validity` (Never Self-Declared Without Checking `s`)

Passing $\sum_r U_{r,i} V_{r,j} W_{r,k} = s \cdot T_{k,i,j}$ does **not** automatically authorize division by $s$ in every ring. Referees derive the exact ring validity strictly from the verified positive integer $s$:

| Verified `scale` (`s`) | Track | Derived `ring_validity` | Mathematical Meaning |
| :-: | :--- | :--- | :--- |
| `s == 1` | `R_Z_hardware` | `all_unital_rings_incl_char2` | **Division-free.** Holds verbatim over $\mathbb{Z}$, $\mathbb{F}_2$, $\mathbb{F}_p$, $\mathbb{Q}$, $\mathbb{R}$, $\mathbb{C}$, and every noncommutative unital ring (`NCRing R`). |
| `s == 2^m` ($m \ge 1$) | `R_Q_algebraic` | `Z[1/2]` | Valid over every ring where $2$ is invertible (fails in characteristic 2). |
| Other `s > 1` | `R_Q_algebraic` | `Z[1/s]` | Valid over every ring where $s$ is invertible (including $\mathbb{Q}, \mathbb{R}, \mathbb{C}$). |
| `s <= 0` | Invalid | **REJECTED** | Non-positive scales are strictly forbidden. |

If a witness explicitly claims `ring_validity` or `track` inconsistent with its verified `scale`, all referees MUST reject it.

---

## 3. Arbitrary-Precision Integer & JSON Parsing Rule (`> 2^53` Guard)

Standard JavaScript `JSON.parse()` converts JSON numeric literals to IEEE-754 `float64` **before** `BigInt` conversion, silently corrupting integers with $|x| > 2^{53} - 1 = 9{,}007{,}199{,}254{,}740{,}991$.

To guarantee **bit-identical verdicts across Python, Node.js, and Browser JS**:
1. All verifiers accept exact integer entries encoded either as JSON integer literals or canonical base-10 integer strings (e.g. `"-9007199254740993"`). Booleans, floats (`1.5`, `1e5`), `null`, and non-decimal strings are strictly rejected.
2. JavaScript referees (`docs/verifier.js`) MUST parse raw JSON text with a BigInt-preserving parser (quoting large unquoted integer tokens prior to `JSON.parse` so zero float64 rounding can ever occur).
3. All arithmetic MUST execute in arbitrary-precision integer arithmetic (`int` in Python, `BigInt` in JavaScript).

---

## 4. Standardized CLI Exit Codes & `--json` Output

All referee CLIs (`arena/verify_exact.py`, `tests/run_conformance.mjs`) support `--json` and deterministic exit codes:

| Exit Code | Meaning |
| :-: | :--- |
| `0` | Witness is **exact** (`ok: true`, `errs: 0`) and satisfies all schema/ring/scale invariants. |
| `1` | Witness is **algebraically invalid** (`ok: false`, `errs > 0`). |
| `2` | **Malformed input / schema / type error** (bad dims, non-integer entry, missing fields, truncated array, size cap exceeded). |
| `3` | **Invalid scale or ring-validity contradiction** (`scale <= 0`, or declared `ring_validity`/`track` contradicts `scale`). |
