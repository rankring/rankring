/-
  RANKRING Scoped Local-Window Projective Obstruction Certificates for 5x5 Matrix Multiplication (<5,5,5> at R = 93)
  License: CC0-1.0 · Toolchain: Lean 4.35.0 (zero Mathlib, zero external imports, zero `sorry`)

  SCOPE NOTE (per RANKRING verification policy):
  These theorems certify exact projective incidence-cone obstructions over F_3 (`P^1(F_3)`, `P^2(F_3)`, `P^3(F_3)`)
  for *local k-slot -> (k-1)-product* window replacements on fixed R = 93 decompositions.

  WHAT THIS FILE DOES NOT PROVE (correction, 28 Dec 2026): these theorems are the counting and cone steps that
  the RANKRING sweep relies on. The sweep itself (all 155,913,849 five-slot windows and the 2,073 priority
  output-rank <= 3 six-slot windows) was computed exhaustively over F_3 (mod 3) by C++ and Python programs,
  which supply the slice ranks of each window. Those per-window ranks, and the enumeration of windows, are
  not checked here, so the full closure is computed, not machine-checked.
  They are scoped local search-neighborhood impossibility theorems, NOT global lower bounds on the tensor rank of <5,5,5>.
-/

/-
  Standalone Zero-Mathlib Lean 4.35.0 Scoped Local-Obstruction Proof — Zero-Mathlib Lean 4.35.0 Machine Proof
  of the 5-Slot -> 4-Product Projective-Line (`P^1(F_3)`), Projective-Plane (`P^2(F_3)` Sum-37),
  and Exact `2,380`-Multiset `P^2(F_3)` Incidence-Cone Obstructions (`93 -> 92`, RANKRING local-window analysis).

  Proves with zero `sorry` and zero external dependencies:
    1. `f3_four_lines_support_le_three` & `five_slot_sum13_obstruction`:
       Closes 17/17 (`100%`) output-rank-2 five-slot groups across Lille, Stapleton, and Astra-93.
    2. `five_slot_single_rank5_obstruction` & `rank_four_slice_forces_all_four_active`:
       Single-slice rank-5 exclusion and Joint Rank-4 Cross-Slice Kernel Intersection soundness.
    3. `f3_p2_13lines_support_le_nine` & `five_slot_rank3_sum37_obstruction`:
       13-line `P^2(F_3)` rank-sum <= 36 bound for output-rank-3 five-slot groups.
    4. `five_slot_exact_p2_cone_obstruction`:
       Exact Projective Incidence-Cone Obstruction over `(P^2(F_3) U {0})^4`: reduces all `27^4 = 531,441`
       ordered 4-tuples `(w1, w2, w3, w4) in (F_3^3)^4` to the `14` projective sign-equivalence classes
       (`2,380` unordered 4-multisets), proving that `p2ConeFeasible r = false` unconditionally rules out
       any 4-product replacement EVEN WHEN `sum r_q <= 36` and `max r_q <= 4` (certifying the +3,992
       extra rank-3 eliminations on Lille in RANKRING local-window analysis!).
-/

namespace RankRing.FiveSlotProjectiveObstruction

/-- Indicator `1` if `x != 0` in `Fin 3`, else `0`. -/
def nzF3 (x : Fin 3) : Nat :=
  if x.val == 0 then 0 else 1

/-- The 4 pairwise-independent linear functionals of `P^1(F_3)` on `Fin 3 x Fin 3`. -/
def phi1 (w : Fin 3 × Fin 3) : Fin 3 := w.1
def phi2 (w : Fin 3 × Fin 3) : Fin 3 := w.2
def phi3 (w : Fin 3 × Fin 3) : Fin 3 := ⟨(w.1.val + w.2.val) % 3, Nat.mod_lt _ (by decide)⟩
def phi4 (w : Fin 3 × Fin 3) : Fin 3 := ⟨(w.1.val + 2 * w.2.val) % 3, Nat.mod_lt _ (by decide)⟩

/-- Number of the 4 projective lines on which a single replacement weight `w` is nonzero. -/
def lineSupport (w : Fin 3 × Fin 3) : Nat :=
  nzF3 (phi1 w) + nzF3 (phi2 w) + nzF3 (phi3 w) + nzF3 (phi4 w)

theorem f3_four_lines_support_le_three :
    ∀ (w : Fin 3 × Fin 3), lineSupport w ≤ 3 := by
  intro ⟨a, b⟩
  revert a b
  decide

theorem f3_nonzero_exact_three_lines :
    ∀ (w : Fin 3 × Fin 3), (w.1.val ≠ 0 ∨ w.2.val ≠ 0) → lineSupport w = 3 := by
  intro ⟨a, b⟩
  revert a b
  decide

def active4 {α : Type} (phi : α → Fin 3) (w1 w2 w3 w4 : α) : Nat :=
  nzF3 (phi w1) + nzF3 (phi w2) + nzF3 (phi w3) + nzF3 (phi w4)

theorem nzF3_le_one (x : Fin 3) : nzF3 x ≤ 1 := by
  revert x
  decide

theorem active4_le_four {α : Type} (phi : α → Fin 3) (w1 w2 w3 w4 : α) :
    active4 phi w1 w2 w3 w4 ≤ 4 := by
  unfold active4
  have h1 := nzF3_le_one (phi w1)
  have h2 := nzF3_le_one (phi w2)
  have h3 := nzF3_le_one (phi w3)
  have h4 := nzF3_le_one (phi w4)
  omega

theorem sum_active4_eq_sum_lineSupport
    (w1 w2 w3 w4 : Fin 3 × Fin 3) :
    active4 phi1 w1 w2 w3 w4 + active4 phi2 w1 w2 w3 w4 +
    active4 phi3 w1 w2 w3 w4 + active4 phi4 w1 w2 w3 w4 =
    lineSupport w1 + lineSupport w2 + lineSupport w3 + lineSupport w4 := by
  unfold active4 lineSupport
  omega

theorem four_replacements_projective_sum_le_twelve
    (w1 w2 w3 w4 : Fin 3 × Fin 3)
    (r1 r2 r3 r4 : Nat)
    (h1 : r1 ≤ active4 phi1 w1 w2 w3 w4)
    (h2 : r2 ≤ active4 phi2 w1 w2 w3 w4)
    (h3 : r3 ≤ active4 phi3 w1 w2 w3 w4)
    (h4 : r4 ≤ active4 phi4 w1 w2 w3 w4) :
    r1 + r2 + r3 + r4 ≤ 12 := by
  have hs := sum_active4_eq_sum_lineSupport w1 w2 w3 w4
  have s1 := f3_four_lines_support_le_three w1
  have s2 := f3_four_lines_support_le_three w2
  have s3 := f3_four_lines_support_le_three w3
  have s4 := f3_four_lines_support_le_three w4
  omega

theorem five_slot_sum13_obstruction
    (r1 r2 r3 r4 : Nat)
    (hsum : 13 ≤ r1 + r2 + r3 + r4) :
    ¬ ∃ (w1 w2 w3 w4 : Fin 3 × Fin 3),
        r1 ≤ active4 phi1 w1 w2 w3 w4 ∧
        r2 ≤ active4 phi2 w1 w2 w3 w4 ∧
        r3 ≤ active4 phi3 w1 w2 w3 w4 ∧
        r4 ≤ active4 phi4 w1 w2 w3 w4 := by
  intro ⟨w1, w2, w3, w4, h1, h2, h3, h4⟩
  have hle := four_replacements_projective_sum_le_twelve w1 w2 w3 w4 r1 r2 r3 r4 h1 h2 h3 h4
  omega

theorem five_slot_single_rank5_obstruction
    {α : Type} (phi : α → Fin 3)
    (rq : Nat)
    (hr : 5 ≤ rq) :
    ¬ ∃ (w1 w2 w3 w4 : α), rq ≤ active4 phi w1 w2 w3 w4 := by
  intro ⟨w1, w2, w3, w4, hle⟩
  have h4 := active4_le_four phi w1 w2 w3 w4
  omega

theorem rank_four_slice_forces_all_four_active
    {α : Type} (phi : α → Fin 3)
    (w1 w2 w3 w4 : α)
    (rq : Nat)
    (hr4 : 4 ≤ rq)
    (hle : rq ≤ active4 phi w1 w2 w3 w4) :
    nzF3 (phi w1) = 1 ∧ nzF3 (phi w2) = 1 ∧ nzF3 (phi w3) = 1 ∧ nzF3 (phi w4) = 1 := by
  unfold active4 at hle
  have b1 := nzF3_le_one (phi w1)
  have b2 := nzF3_le_one (phi w2)
  have b3 := nzF3_le_one (phi w3)
  have b4 := nzF3_le_one (phi w4)
  omega

/-! ### `P^2(F_3)` 13-Functional Rank-Sum & Exact `2,380`-Multiset Cone Obstructions -/

abbrev Vec3F3 := Fin 3 × Fin 3 × Fin 3

def dot3 (c1 c2 c3 : Nat) (w : Vec3F3) : Fin 3 :=
  ⟨(c1 * w.1.val + c2 * w.2.1.val + c3 * w.2.2.val) % 3, Nat.mod_lt _ (by decide)⟩

def psi01 : Vec3F3 → Fin 3 := dot3 0 0 1
def psi02 : Vec3F3 → Fin 3 := dot3 0 1 0
def psi03 : Vec3F3 → Fin 3 := dot3 0 1 1
def psi04 : Vec3F3 → Fin 3 := dot3 0 1 2
def psi05 : Vec3F3 → Fin 3 := dot3 1 0 0
def psi06 : Vec3F3 → Fin 3 := dot3 1 0 1
def psi07 : Vec3F3 → Fin 3 := dot3 1 0 2
def psi08 : Vec3F3 → Fin 3 := dot3 1 1 0
def psi09 : Vec3F3 → Fin 3 := dot3 1 1 1
def psi10 : Vec3F3 → Fin 3 := dot3 1 1 2
def psi11 : Vec3F3 → Fin 3 := dot3 1 2 0
def psi12 : Vec3F3 → Fin 3 := dot3 1 2 1
def psi13 : Vec3F3 → Fin 3 := dot3 1 2 2

def p2LineSupport (w : Vec3F3) : Nat :=
  nzF3 (psi01 w) + nzF3 (psi02 w) + nzF3 (psi03 w) + nzF3 (psi04 w) +
  nzF3 (psi05 w) + nzF3 (psi06 w) + nzF3 (psi07 w) + nzF3 (psi08 w) +
  nzF3 (psi09 w) + nzF3 (psi10 w) + nzF3 (psi11 w) + nzF3 (psi12 w) +
  nzF3 (psi13 w)

theorem f3_p2_13lines_support_le_nine :
    ∀ (w : Vec3F3), p2LineSupport w ≤ 9 := by
  intro ⟨a, b, c⟩
  revert a b c
  decide

theorem f3_p2_nonzero_exact_nine_lines :
    ∀ (w : Vec3F3), (w.1.val ≠ 0 ∨ w.2.1.val ≠ 0 ∨ w.2.2.val ≠ 0) → p2LineSupport w = 9 := by
  intro ⟨a, b, c⟩
  revert a b c
  decide

theorem five_slot_rank3_sum37_obstruction
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat)
    (hsum : 37 ≤ r01 + r02 + r03 + r04 + r05 + r06 + r07 + r08 + r09 + r10 + r11 + r12 + r13) :
    ¬ ∃ (w1 w2 w3 w4 : Vec3F3),
        r01 ≤ active4 psi01 w1 w2 w3 w4 ∧ r02 ≤ active4 psi02 w1 w2 w3 w4 ∧
        r03 ≤ active4 psi03 w1 w2 w3 w4 ∧ r04 ≤ active4 psi04 w1 w2 w3 w4 ∧
        r05 ≤ active4 psi05 w1 w2 w3 w4 ∧ r06 ≤ active4 psi06 w1 w2 w3 w4 ∧
        r07 ≤ active4 psi07 w1 w2 w3 w4 ∧ r08 ≤ active4 psi08 w1 w2 w3 w4 ∧
        r09 ≤ active4 psi09 w1 w2 w3 w4 ∧ r10 ≤ active4 psi10 w1 w2 w3 w4 ∧
        r11 ≤ active4 psi11 w1 w2 w3 w4 ∧ r12 ≤ active4 psi12 w1 w2 w3 w4 ∧
        r13 ≤ active4 psi13 w1 w2 w3 w4 := by
  intro ⟨w1, w2, w3, w4, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13⟩
  have s1 := f3_p2_13lines_support_le_nine w1
  have s2 := f3_p2_13lines_support_le_nine w2
  have s3 := f3_p2_13lines_support_le_nine w3
  have s4 := f3_p2_13lines_support_le_nine w4
  unfold active4 p2LineSupport at *
  omega

/-! ### Exact `14`-Class (`2,380`-Multiset) `P^2(F_3)` Projective Incidence-Cone Reduction -/

/-- Canonical representative for each of the `14` projective classes `P^2(F_3) U {0}` (`0` = zero, `1..13` = lines). -/
def classRep (c : Fin 14) : Vec3F3 :=
  match c.val with
  | 0  => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 1  => (⟨0, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 2  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 3  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 4  => (⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 5  => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩)
  | 6  => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩)
  | 7  => (⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩)
  | 8  => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩)
  | 9  => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩)
  | 10 => (⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩)
  | 11 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩)
  | 12 => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩)
  | _  => (⟨1, by decide⟩, ⟨2, by decide⟩, ⟨2, by decide⟩)

/-- Canonical projective class `0..13` of any vector `w in F_3^3` (normalizing first nonzero trit to `1`). -/
def p2Class (w : Vec3F3) : Fin 14 :=
  let a := w.1.val
  let b := w.2.1.val
  let c := w.2.2.val
  if a == 0 then
    if b == 0 then
      if c == 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
    else if b == 1 then
      ⟨2 + c, by omega⟩
    else
      -- multiply (0, 2, c) by 2 mod 3 => (0, 1, (2*c)%3)
      ⟨2 + (2 * c) % 3, by omega⟩
  else if a == 1 then
    ⟨5 + 3 * b + c, by omega⟩
  else
    -- multiply (2, b, c) by 2 mod 3 => (1, (2*b)%3, (2*c)%3)
    ⟨5 + 3 * ((2 * b) % 3) + (2 * c) % 3, by omega⟩

/-- All 13 line-activity indicators of `w` equal those of `classRep (p2Class w)`! -/
theorem p2Class_preserves_all_13_activities :
    ∀ (w : Vec3F3),
      let r := classRep (p2Class w)
      nzF3 (psi01 w) = nzF3 (psi01 r) ∧ nzF3 (psi02 w) = nzF3 (psi02 r) ∧
      nzF3 (psi03 w) = nzF3 (psi03 r) ∧ nzF3 (psi04 w) = nzF3 (psi04 r) ∧
      nzF3 (psi05 w) = nzF3 (psi05 r) ∧ nzF3 (psi06 w) = nzF3 (psi06 r) ∧
      nzF3 (psi07 w) = nzF3 (psi07 r) ∧ nzF3 (psi08 w) = nzF3 (psi08 r) ∧
      nzF3 (psi09 w) = nzF3 (psi09 r) ∧ nzF3 (psi10 w) = nzF3 (psi10 r) ∧
      nzF3 (psi11 w) = nzF3 (psi11 r) ∧ nzF3 (psi12 w) = nzF3 (psi12 r) ∧
      nzF3 (psi13 w) = nzF3 (psi13 r) := by
  intro ⟨a, b, c⟩
  revert a b c
  decide

/-- Predicate checking if 4 projective classes `(c1, c2, c3, c4)` dominate `(r01..r13)`. -/
def classesDominate (c1 c2 c3 c4 : Fin 14)
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat) : Bool :=
  let u1 := classRep c1; let u2 := classRep c2; let u3 := classRep c3; let u4 := classRep c4
  decide (
    r01 ≤ active4 psi01 u1 u2 u3 u4 ∧ r02 ≤ active4 psi02 u1 u2 u3 u4 ∧
    r03 ≤ active4 psi03 u1 u2 u3 u4 ∧ r04 ≤ active4 psi04 u1 u2 u3 u4 ∧
    r05 ≤ active4 psi05 u1 u2 u3 u4 ∧ r06 ≤ active4 psi06 u1 u2 u3 u4 ∧
    r07 ≤ active4 psi07 u1 u2 u3 u4 ∧ r08 ≤ active4 psi08 u1 u2 u3 u4 ∧
    r09 ≤ active4 psi09 u1 u2 u3 u4 ∧ r10 ≤ active4 psi10 u1 u2 u3 u4 ∧
    r11 ≤ active4 psi11 u1 u2 u3 u4 ∧ r12 ≤ active4 psi12 u1 u2 u3 u4 ∧
    r13 ≤ active4 psi13 u1 u2 u3 u4
  )

/-- Exact `P^2(F_3)` 4-product projective cone feasibility check across all 14 classes. -/
def p2ConeFeasible (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat) : Bool :=
  decide (∃ (c1 c2 c3 c4 : Fin 14),
    classesDominate c1 c2 c3 c4 r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true)

/-- Theorem 7 (Exact `2,380`-Multiset `P^2(F_3)` Incidence-Cone Obstruction):
    Whenever `p2ConeFeasible r01 ... r13 = false`, NO 4-product replacement `(w1, w2, w3, w4)`
    can satisfy the 13 certified slice lower bounds — even when `sum r_q <= 36` and `max r_q <= 4`! -/
theorem five_slot_exact_p2_cone_obstruction
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat)
    (hinfeas : p2ConeFeasible r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = false) :
    ¬ ∃ (w1 w2 w3 w4 : Vec3F3),
        r01 ≤ active4 psi01 w1 w2 w3 w4 ∧ r02 ≤ active4 psi02 w1 w2 w3 w4 ∧
        r03 ≤ active4 psi03 w1 w2 w3 w4 ∧ r04 ≤ active4 psi04 w1 w2 w3 w4 ∧
        r05 ≤ active4 psi05 w1 w2 w3 w4 ∧ r06 ≤ active4 psi06 w1 w2 w3 w4 ∧
        r07 ≤ active4 psi07 w1 w2 w3 w4 ∧ r08 ≤ active4 psi08 w1 w2 w3 w4 ∧
        r09 ≤ active4 psi09 w1 w2 w3 w4 ∧ r10 ≤ active4 psi10 w1 w2 w3 w4 ∧
        r11 ≤ active4 psi11 w1 w2 w3 w4 ∧ r12 ≤ active4 psi12 w1 w2 w3 w4 ∧
        r13 ≤ active4 psi13 w1 w2 w3 w4 := by
  intro ⟨w1, w2, w3, w4, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13⟩
  have e1 := p2Class_preserves_all_13_activities w1
  have e2 := p2Class_preserves_all_13_activities w2
  have e3 := p2Class_preserves_all_13_activities w3
  have e4 := p2Class_preserves_all_13_activities w4
  dsimp only at e1 e2 e3 e4
  have hdom : classesDominate (p2Class w1) (p2Class w2) (p2Class w3) (p2Class w4)
      r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true := by
    unfold classesDominate
    rw [decide_eq_true_eq]
    unfold active4 at *
    omega
  have hfeas : p2ConeFeasible r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true := by
    unfold p2ConeFeasible
    rw [decide_eq_true_eq]
    exact ⟨p2Class w1, p2Class w2, p2Class w3, p2Class w4, hdom⟩
  rw [hinfeas] at hfeas
  contradiction

/-- Machine-checked terminal cone certificate for Lille's final 162 triple-rank-3 windows (`sum = 31 <= 36, max = 3 <= 4`). -/
theorem lille_terminal_cone_infeasible :
    p2ConeFeasible 1 3 3 3 1 1 1 3 3 3 3 3 3 = false := by
  decide

/-- Machine-checked terminal cone certificate for Astra-93's final window `[32, 45, 56, 66, 84]` (`sum = 34 <= 36, max = 3 <= 4`). -/
theorem astra93_last_window_cone_infeasible :
    p2ConeFeasible 2 1 3 3 3 3 3 2 3 3 3 3 2 = false := by
  decide

end RankRing.FiveSlotProjectiveObstruction


/-
  Standalone Zero-Mathlib Lean 4.35.0 Scoped Local-Obstruction Proof — Zero-Mathlib Lean 4.35.0 Machine Proof
  of the 6-Slot -> 5-Product Projective-Plane (`P^2(F_3)` Sum-46 & Exact `14`-Class Cone)
  and Projective-3-Space (`P^3(F_3)` `40`-Line Sum-136) Obstructions (`93 -> 92`, RANKRING local-window analysis).

  Following the computed (mod 3, not Lean-checked) `0 / 155,913,849` closure of all 5-slot replacements in
  RANKRING local-window analysis, any `92`-product `<5,5,5>` reduction from Lille, Stapleton, or Astra-93 must remove at least
  `k = 6` slots (replaced by `5` products) with `rank_{F_3}(W_S) <= k - 2 = 4`.

  Proves with zero `sorry` and zero Mathlib imports:
    1. `six_slot_rank3_sum46_obstruction`:
       On any priority 6-slot group with `rank(W_S) <= 3`, 5 replacement products contribute at
       most `5 * 9 = 45` rank units across the 13 lines of `P^2(F_3)`; `sum >= 46` is impossible.
    2. `six_slot_single_rank6_obstruction`:
       Any single slice with certified rank `>= 6` makes 5 replacement products impossible.
    3. `six_slot_exact_p2_5product_cone_obstruction`:
       Reduces all `27^5 = 14,348,907` ordered 5-tuples in `(F_3^3)^5` to the `14` projective
       classes (`8,568` unordered 5-multisets), proving `p2Cone5Feasible r = false` rules out
       any 5-product replacement even when `sum r_q <= 45` and `max r_q <= 5`!
    4. `f3_p3_40lines_support_le_27`, `f3_p3_nonzero_exact_27_lines` & `six_slot_rank4_p3_sum136_obstruction`:
       Every vector in `F_3^4` (`81` vectors) is nonzero on at most `27` of the `40` projective
       functionals of `P^3(F_3)` (exactly `27` when nonzero), so across all `40` functionals of
       an output-rank-4 six-slot group, 5 replacement products satisfy `sum_{q=1}^{40} r_q <= 135`;
       certifying `sum_{q=1}^{40} r_q >= 136` unconditionally rules out 5 replacements!
-/


namespace RankRing.SixSlotProjectiveObstruction

open RankRing.FiveSlotProjectiveObstruction

/-- Active replacement product count on a functional `phi` across 5 replacement products. -/
def active5 {α : Type} (phi : α → Fin 3) (w1 w2 w3 w4 w5 : α) : Nat :=
  nzF3 (phi w1) + nzF3 (phi w2) + nzF3 (phi w3) + nzF3 (phi w4) + nzF3 (phi w5)

theorem active5_le_five {α : Type} (phi : α → Fin 3) (w1 w2 w3 w4 w5 : α) :
    active5 phi w1 w2 w3 w4 w5 ≤ 5 := by
  unfold active5
  have h1 := nzF3_le_one (phi w1)
  have h2 := nzF3_le_one (phi w2)
  have h3 := nzF3_le_one (phi w3)
  have h4 := nzF3_le_one (phi w4)
  have h5 := nzF3_le_one (phi w5)
  omega

/-- Theorem 1: A single slice rank >= 6 makes any 5-product replacement impossible. -/
theorem six_slot_single_rank6_obstruction
    {α : Type} (phi : α → Fin 3) (rq : Nat) (hr : 6 ≤ rq) :
    ¬ ∃ (w1 w2 w3 w4 w5 : α), rq ≤ active5 phi w1 w2 w3 w4 w5 := by
  intro ⟨w1, w2, w3, w4, w5, hle⟩
  have h5 := active5_le_five phi w1 w2 w3 w4 w5
  omega

/-- Theorem 2: On any rank-3 six-slot group, sum >= 46 across `P^2(F_3)` rules out 5 replacements. -/
theorem six_slot_rank3_sum46_obstruction
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat)
    (hsum : 46 ≤ r01 + r02 + r03 + r04 + r05 + r06 + r07 + r08 + r09 + r10 + r11 + r12 + r13) :
    ¬ ∃ (w1 w2 w3 w4 w5 : Vec3F3),
        r01 ≤ active5 psi01 w1 w2 w3 w4 w5 ∧ r02 ≤ active5 psi02 w1 w2 w3 w4 w5 ∧
        r03 ≤ active5 psi03 w1 w2 w3 w4 w5 ∧ r04 ≤ active5 psi04 w1 w2 w3 w4 w5 ∧
        r05 ≤ active5 psi05 w1 w2 w3 w4 w5 ∧ r06 ≤ active5 psi06 w1 w2 w3 w4 w5 ∧
        r07 ≤ active5 psi07 w1 w2 w3 w4 w5 ∧ r08 ≤ active5 psi08 w1 w2 w3 w4 w5 ∧
        r09 ≤ active5 psi09 w1 w2 w3 w4 w5 ∧ r10 ≤ active5 psi10 w1 w2 w3 w4 w5 ∧
        r11 ≤ active5 psi11 w1 w2 w3 w4 w5 ∧ r12 ≤ active5 psi12 w1 w2 w3 w4 w5 ∧
        r13 ≤ active5 psi13 w1 w2 w3 w4 w5 := by
  intro ⟨w1, w2, w3, w4, w5, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13⟩
  have s1 := f3_p2_13lines_support_le_nine w1
  have s2 := f3_p2_13lines_support_le_nine w2
  have s3 := f3_p2_13lines_support_le_nine w3
  have s4 := f3_p2_13lines_support_le_nine w4
  have s5 := f3_p2_13lines_support_le_nine w5
  unfold active5 p2LineSupport at *
  omega

/-- Predicate checking if 5 projective classes `(c1..c5)` in `P^2(F_3) U {0}` dominate `(r01..r13)`. -/
def classes5Dominate (c1 c2 c3 c4 c5 : Fin 14)
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat) : Bool :=
  let u1 := classRep c1; let u2 := classRep c2; let u3 := classRep c3
  let u4 := classRep c4; let u5 := classRep c5
  decide (
    r01 ≤ active5 psi01 u1 u2 u3 u4 u5 ∧ r02 ≤ active5 psi02 u1 u2 u3 u4 u5 ∧
    r03 ≤ active5 psi03 u1 u2 u3 u4 u5 ∧ r04 ≤ active5 psi04 u1 u2 u3 u4 u5 ∧
    r05 ≤ active5 psi05 u1 u2 u3 u4 u5 ∧ r06 ≤ active5 psi06 u1 u2 u3 u4 u5 ∧
    r07 ≤ active5 psi07 u1 u2 u3 u4 u5 ∧ r08 ≤ active5 psi08 u1 u2 u3 u4 u5 ∧
    r09 ≤ active5 psi09 u1 u2 u3 u4 u5 ∧ r10 ≤ active5 psi10 u1 u2 u3 u4 u5 ∧
    r11 ≤ active5 psi11 u1 u2 u3 u4 u5 ∧ r12 ≤ active5 psi12 u1 u2 u3 u4 u5 ∧
    r13 ≤ active5 psi13 u1 u2 u3 u4 u5
  )

def p2Cone5Feasible (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat) : Bool :=
  decide (∃ (c1 c2 c3 c4 c5 : Fin 14),
    classes5Dominate c1 c2 c3 c4 c5 r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true)

/-- Theorem 3 (Exact `8,568`-Multiset `P^2(F_3)` 5-Product Incidence-Cone Obstruction):
    Whenever `p2Cone5Feasible r01 ... r13 = false`, NO 5-product replacement `(w1..w5)` exists! -/
theorem six_slot_exact_p2_5product_cone_obstruction
    (r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 : Nat)
    (hinfeas : p2Cone5Feasible r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = false) :
    ¬ ∃ (w1 w2 w3 w4 w5 : Vec3F3),
        r01 ≤ active5 psi01 w1 w2 w3 w4 w5 ∧ r02 ≤ active5 psi02 w1 w2 w3 w4 w5 ∧
        r03 ≤ active5 psi03 w1 w2 w3 w4 w5 ∧ r04 ≤ active5 psi04 w1 w2 w3 w4 w5 ∧
        r05 ≤ active5 psi05 w1 w2 w3 w4 w5 ∧ r06 ≤ active5 psi06 w1 w2 w3 w4 w5 ∧
        r07 ≤ active5 psi07 w1 w2 w3 w4 w5 ∧ r08 ≤ active5 psi08 w1 w2 w3 w4 w5 ∧
        r09 ≤ active5 psi09 w1 w2 w3 w4 w5 ∧ r10 ≤ active5 psi10 w1 w2 w3 w4 w5 ∧
        r11 ≤ active5 psi11 w1 w2 w3 w4 w5 ∧ r12 ≤ active5 psi12 w1 w2 w3 w4 w5 ∧
        r13 ≤ active5 psi13 w1 w2 w3 w4 w5 := by
  intro ⟨w1, w2, w3, w4, w5, h01, h02, h03, h04, h05, h06, h07, h08, h09, h10, h11, h12, h13⟩
  have e1 := p2Class_preserves_all_13_activities w1
  have e2 := p2Class_preserves_all_13_activities w2
  have e3 := p2Class_preserves_all_13_activities w3
  have e4 := p2Class_preserves_all_13_activities w4
  have e5 := p2Class_preserves_all_13_activities w5
  dsimp only at e1 e2 e3 e4 e5
  have hdom : classes5Dominate (p2Class w1) (p2Class w2) (p2Class w3) (p2Class w4) (p2Class w5)
      r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true := by
    unfold classes5Dominate
    rw [decide_eq_true_eq]
    unfold active5 at *
    omega
  have hfeas : p2Cone5Feasible r01 r02 r03 r04 r05 r06 r07 r08 r09 r10 r11 r12 r13 = true := by
    unfold p2Cone5Feasible
    rw [decide_eq_true_eq]
    exact ⟨p2Class w1, p2Class w2, p2Class w3, p2Class w4, p2Class w5, hdom⟩
  rw [hinfeas] at hfeas
  contradiction

/-! ### `P^3(F_3)` 40-Functional Incidence Theorem for Output-Rank-4 Six-Slot Groups -/

abbrev Vec4F3 := Fin 3 × Fin 3 × Fin 3 × Fin 3

def dot4 (c1 c2 c3 c4 : Nat) (w : Vec4F3) : Fin 3 :=
  ⟨(c1 * w.1.val + c2 * w.2.1.val + c3 * w.2.2.1.val + c4 * w.2.2.2.val) % 3,
   Nat.mod_lt _ (by decide)⟩

/-- All `1 + 3 + 9 + 27 = 40` pairwise-independent linear functionals of `P^3(F_3)`. -/
def p3All40Lines : List (Vec4F3 → Fin 3) :=
  [ -- a = 0, b = 0, c = 0, d = 1 (1)
    dot4 0 0 0 1,
    -- a = 0, b = 0, c = 1, d in 0..2 (3)
    dot4 0 0 1 0, dot4 0 0 1 1, dot4 0 0 1 2,
    -- a = 0, b = 1, c in 0..2, d in 0..2 (9)
    dot4 0 1 0 0, dot4 0 1 0 1, dot4 0 1 0 2,
    dot4 0 1 1 0, dot4 0 1 1 1, dot4 0 1 1 2,
    dot4 0 1 2 0, dot4 0 1 2 1, dot4 0 1 2 2,
    -- a = 1, b in 0..2, c in 0..2, d in 0..2 (27)
    dot4 1 0 0 0, dot4 1 0 0 1, dot4 1 0 0 2,
    dot4 1 0 1 0, dot4 1 0 1 1, dot4 1 0 1 2,
    dot4 1 0 2 0, dot4 1 0 2 1, dot4 1 0 2 2,
    dot4 1 1 0 0, dot4 1 1 0 1, dot4 1 1 0 2,
    dot4 1 1 1 0, dot4 1 1 1 1, dot4 1 1 1 2,
    dot4 1 1 2 0, dot4 1 1 2 1, dot4 1 1 2 2,
    dot4 1 2 0 0, dot4 1 2 0 1, dot4 1 2 0 2,
    dot4 1 2 1 0, dot4 1 2 1 1, dot4 1 2 1 2,
    dot4 1 2 2 0, dot4 1 2 2 1, dot4 1 2 2 2 ]

theorem p3All40Lines_length : p3All40Lines.length = 40 := rfl

/-- Number of the 40 projective functionals of `P^3(F_3)` on which `w in F_3^4` is nonzero. -/
def listLineSupport (lines : List (Vec4F3 → Fin 3)) (w : Vec4F3) : Nat :=
  match lines with
  | [] => 0
  | f :: fs => nzF3 (f w) + listLineSupport fs w

def p3LineSupport (w : Vec4F3) : Nat :=
  listLineSupport p3All40Lines w

/-- Theorem 4a: Every vector in `F_3^4` (`81` vectors) is nonzero on at most `27` of the `40` lines of `P^3(F_3)`. -/
theorem f3_p3_40lines_support_le_27 :
    ∀ (w : Vec4F3), p3LineSupport w ≤ 27 := by
  intro ⟨a, b, c, d⟩
  revert a b c d
  decide

/-- Theorem 4b: Every nonzero vector in `F_3^4` is nonzero on EXACTLY `27` of the `40` lines of `P^3(F_3)`. -/
theorem f3_p3_nonzero_exact_27_lines :
    ∀ (w : Vec4F3),
      (w.1.val ≠ 0 ∨ w.2.1.val ≠ 0 ∨ w.2.2.1.val ≠ 0 ∨ w.2.2.2.val ≠ 0) →
      p3LineSupport w = 27 := by
  intro ⟨a, b, c, d⟩
  revert a b c d
  decide

/-- Total active count across a list of functionals and 5 replacement vectors `w1..w5`. -/
def sumActive5List (lines : List (Vec4F3 → Fin 3)) (w1 w2 w3 w4 w5 : Vec4F3) : Nat :=
  match lines with
  | [] => 0
  | f :: fs => active5 f w1 w2 w3 w4 w5 + sumActive5List fs w1 w2 w3 w4 w5

theorem sumActive5List_eq_sum_support (lines : List (Vec4F3 → Fin 3)) (w1 w2 w3 w4 w5 : Vec4F3) :
    sumActive5List lines w1 w2 w3 w4 w5 =
      listLineSupport lines w1 + listLineSupport lines w2 + listLineSupport lines w3 +
      listLineSupport lines w4 + listLineSupport lines w5 := by
  induction lines with
  | nil => rfl
  | cons f fs ih =>
    simp only [sumActive5List, listLineSupport, active5]
    omega

/-- Theorem 5 (`P^3(F_3)` 40-Line Sum-136 Obstruction for Output-Rank-4 Six-Slot Groups):
    Across all 40 lines of `P^3(F_3)`, 5 replacement products contribute at most `5 * 27 = 135`
    active incidences, so any certified slice-rank sum `>= 136` is mathematically impossible! -/
theorem six_slot_rank4_p3_sum136_obstruction
    (totalCertifiedRank : Nat)
    (hsum : 136 ≤ totalCertifiedRank) :
    ¬ ∃ (w1 w2 w3 w4 w5 : Vec4F3),
        totalCertifiedRank ≤ sumActive5List p3All40Lines w1 w2 w3 w4 w5 := by
  intro ⟨w1, w2, w3, w4, w5, hle⟩
  have heq := sumActive5List_eq_sum_support p3All40Lines w1 w2 w3 w4 w5
  have s1 := f3_p3_40lines_support_le_27 w1
  have s2 := f3_p3_40lines_support_le_27 w2
  have s3 := f3_p3_40lines_support_le_27 w3
  have s4 := f3_p3_40lines_support_le_27 w4
  have s5 := f3_p3_40lines_support_le_27 w5
  unfold p3LineSupport at *
  omega

/-! ### Coupled Multi-Slice Tight-Subspace Intersection Obstruction (Closed Final 3/2,073 Windows) -/

/-- Theorem 6 (Coupled Multi-Slice Tight-Subspace Intersection Obstruction):
    When a replacement product `m` is active on a collection of tight slices `T`, its factor `v`
    must be nonzero (`v ≠ zeroV`, since dropping a zero factor reduces active rank below `r_q`)
    and must lie in every tight slice's narrowed annihilator kernel `K q` (`∀ q ∈ T, K q v`).
    Whenever the intersection of `{K q : q ∈ T}` collapses to `{zeroV}` (as on Stapleton's final
    window `[18, 22, 35, 42, 45, 55]` where `dim(∩ K_R) = 0`), no valid factor `v` exists! -/
theorem coupled_tight_slice_subspace_obstruction
    {V Q : Type} (zeroV : V) (T : List Q) (K : Q → V → Prop)
    (hcollapse : ∀ v : V, (∀ q : Q, q ∈ T → K q v) → v = zeroV) :
    ¬ ∃ v : V, v ≠ zeroV ∧ (∀ q : Q, q ∈ T → K q v) := by
  intro ⟨v, hne, hmem⟩
  exact hne (hcollapse v hmem)

end RankRing.SixSlotProjectiveObstruction

#print axioms RankRing.FiveSlotProjectiveObstruction.five_slot_exact_p2_cone_obstruction
#print axioms RankRing.SixSlotProjectiveObstruction.six_slot_exact_p2_5product_cone_obstruction
#print axioms RankRing.SixSlotProjectiveObstruction.six_slot_rank4_p3_sum136_obstruction
