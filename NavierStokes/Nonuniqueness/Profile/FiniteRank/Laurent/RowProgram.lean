/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowParts

/-!
# The row check of the interaction program

`rowValueOf` is the row value with the 78 terms written out, so that every pairing has literal
arguments and the kernel computes each Gram row and each cosine part once per row
(`rowValueOf_eq`). `rowCheck` checks the six first-stage vectors and the nine cosine parts of
every field against their guard widths and the row value against a bound; a passing check
bounds the `θ` sum of the row (`rowSum_le_of_rowCheck`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open PDE.Analysis CAS.Numerics Finset
open CAS.Analysis

namespace LaurentKernel

variable {K : LaurentKernel} {Dmax Lmax : ℕ}

variable (K) in
/-- The row value with the terms written out. -/
def rowValueOf (sb cb : ℤ) (a : ℕ) : ℤ :=
  ([K.termValue sb cb a 1 4 0 0 0 0 0 0,
    K.termValue sb cb a (-2) 3 1 0 0 0 0 3,
    K.termValue sb cb a 1 4 0 0 0 0 1 1,
    K.termValue sb cb a (-1) 4 0 2 0 0 1 1,
    K.termValue sb cb a (-2) 3 1 0 0 0 1 4,
    K.termValue sb cb a 2 3 1 2 0 0 1 4,
    K.termValue sb cb a 1 2 2 0 0 0 3 3,
    K.termValue sb cb a 1 2 2 0 0 0 4 4,
    K.termValue sb cb a (-1) 2 2 2 0 0 4 4,
    K.termValue sb cb a 1 2 2 0 0 0 5 5,
    K.termValue sb cb a (-1) 2 2 2 0 0 5 5,
    K.termValue sb cb a (-2) 3 1 0 0 0 5 9,
    K.termValue sb cb a 2 3 1 2 0 0 5 9,
    K.termValue sb cb a 1 4 0 0 0 0 9 9,
    K.termValue sb cb a (-1) 4 0 2 0 0 9 9,
    K.termValue sb cb a 2 1 1 0 0 1 0 4,
    K.termValue sb cb a (-2) 1 1 2 0 1 0 4,
    K.termValue sb cb a (-2) 2 0 0 0 1 0 6,
    K.termValue sb cb a 2 2 0 2 0 1 0 6,
    K.termValue sb cb a (-2) 1 1 0 0 1 1 3,
    K.termValue sb cb a 2 1 1 2 0 1 1 3,
    K.termValue sb cb a (-2) 2 0 0 0 1 1 7,
    K.termValue sb cb a 2 2 0 2 0 1 1 7,
    K.termValue sb cb a 2 1 1 0 0 1 3 6,
    K.termValue sb cb a (-2) 1 1 2 0 1 3 6,
    K.termValue sb cb a 2 1 1 0 0 1 4 7,
    K.termValue sb cb a (-2) 1 1 2 0 1 4 7,
    K.termValue sb cb a 2 1 1 0 0 1 5 8,
    K.termValue sb cb a (-2) 1 1 2 0 1 5 8,
    K.termValue sb cb a (-2) 2 0 0 0 1 8 9,
    K.termValue sb cb a 2 2 0 2 0 1 8 9,
    K.termValue sb cb a 2 1 1 0 0 9 0 5,
    K.termValue sb cb a (-2) 1 1 2 0 9 0 5,
    K.termValue sb cb a 2 1 1 1 0 9 1 5,
    K.termValue sb cb a (-2) 1 1 3 0 9 1 5,
    K.termValue sb cb a (-2) 1 1 0 0 9 3 9,
    K.termValue sb cb a 2 1 1 2 0 9 3 9,
    K.termValue sb cb a (-2) 1 1 1 0 9 4 9,
    K.termValue sb cb a 2 1 1 3 0 9 4 9,
    K.termValue sb cb a 1 0 0 0 1 1 0 0,
    K.termValue sb cb a (-1) 0 0 2 1 1 0 0,
    K.termValue sb cb a 2 0 0 0 1 1 0 7,
    K.termValue sb cb a (-2) 0 0 2 1 1 0 7,
    K.termValue sb cb a 1 0 0 0 1 1 1 1,
    K.termValue sb cb a (-2) 0 0 2 1 1 1 1,
    K.termValue sb cb a 1 0 0 4 1 1 1 1,
    K.termValue sb cb a (-2) 0 0 0 1 1 1 6,
    K.termValue sb cb a 4 0 0 2 1 1 1 6,
    K.termValue sb cb a (-2) 0 0 4 1 1 1 6,
    K.termValue sb cb a 1 0 0 0 1 1 6 6,
    K.termValue sb cb a (-2) 0 0 2 1 1 6 6,
    K.termValue sb cb a 1 0 0 4 1 1 6 6,
    K.termValue sb cb a 1 0 0 0 1 1 7 7,
    K.termValue sb cb a (-1) 0 0 2 1 1 7 7,
    K.termValue sb cb a 1 0 0 0 1 1 8 8,
    K.termValue sb cb a (-1) 0 0 2 1 1 8 8,
    K.termValue sb cb a 2 0 0 0 1 9 0 8,
    K.termValue sb cb a (-2) 0 0 2 1 9 0 8,
    K.termValue sb cb a (-2) 0 0 1 1 9 0 9,
    K.termValue sb cb a 2 0 0 3 1 9 0 9,
    K.termValue sb cb a 2 0 0 1 1 9 1 8,
    K.termValue sb cb a (-2) 0 0 3 1 9 1 8,
    K.termValue sb cb a 2 0 0 0 1 9 1 9,
    K.termValue sb cb a (-4) 0 0 2 1 9 1 9,
    K.termValue sb cb a 2 0 0 4 1 9 1 9,
    K.termValue sb cb a (-2) 0 0 0 1 9 6 9,
    K.termValue sb cb a 4 0 0 2 1 9 6 9,
    K.termValue sb cb a (-2) 0 0 4 1 9 6 9,
    K.termValue sb cb a (-2) 0 0 1 1 9 7 9,
    K.termValue sb cb a 2 0 0 3 1 9 7 9,
    K.termValue sb cb a 1 0 0 0 9 9 0 0,
    K.termValue sb cb a (-1) 0 0 2 9 9 0 0,
    K.termValue sb cb a 2 0 0 1 9 9 0 1,
    K.termValue sb cb a (-2) 0 0 3 9 9 0 1,
    K.termValue sb cb a 1 0 0 2 9 9 1 1,
    K.termValue sb cb a (-1) 0 0 4 9 9 1 1,
    K.termValue sb cb a 1 0 0 0 9 9 9 9,
    K.termValue sb cb a (-1) 0 0 2 9 9 9 9] : List ℤ).sum

/-- The row-value program with shared intermediates equals the specified sum of interaction
terms. -/
theorem rowValueOf_eq (sb cb : ℤ) (a : ℕ) : K.rowValueOf sb cb a = K.rowValue sb cb a := by
  simp only [rowValue, gramTerms, List.map_cons, List.map_nil]
  rfl

variable (K) in
/-- The guards of the nine parts of the field `j` at the node `a`. -/
def partGuards (g : ℕ → ℕ) (a j : ℕ) : Bool :=
  signedGuardCheck K.W (g 0) K.q (K.cosPart a 0 j) &&
    signedGuardCheck K.W (g 1) K.q (K.cosPart a 1 j) &&
    signedGuardCheck K.W (g 3) K.q (K.cosPart a 3 j) &&
    signedGuardCheck K.W (g 4) K.q (K.cosPart a 4 j) &&
    signedGuardCheck K.W (g 5) K.q (K.cosPart a 5 j) &&
    signedGuardCheck K.W (g 6) K.q (K.cosPart a 6 j) &&
    signedGuardCheck K.W (g 7) K.q (K.cosPart a 7 j) &&
    signedGuardCheck K.W (g 8) K.q (K.cosPart a 8 j) &&
    signedGuardCheck K.W (g 9) K.q (K.cosPart a 9 j)

variable (K) in
/-- The guards of the six first-stage vectors at the node `a`. -/
def stageGuards (gS a : ℕ) : Bool :=
  signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 0 false) &&
    signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 1 false) &&
    signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 2 false) &&
    signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 0 true) &&
    signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 1 true) &&
    signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a 2 true)

variable (K) in
/-- The check of the row `a`: the guards and `cb² rowValue ≤ bound`. -/
def rowCheck (g : ℕ → ℕ) (gS : ℕ) (sb cb : ℤ) (a bound : ℕ) : Bool :=
  K.stageGuards gS a && natAll K.F (K.partGuards g a) &&
    decide (cb * cb * K.rowValueOf sb cb a ≤ (bound : ℤ))

/-- A passing interaction row check supplies all six first-stage guards, the nine nonredundant
factor guards, and the cosine-word-squared row bound. -/
theorem rowCheck_spec {g : ℕ → ℕ} {gS : ℕ} {sb cb : ℤ} {a bound : ℕ}
    (h : K.rowCheck g gS sb cb a bound = true) :
    (∀ A < 3, ∀ βk : Bool, signedGuardCheck K.w₁ gS (K.F * K.L) (K.stageOne a A βk) = true) ∧
    (∀ v < 10, v ≠ 2 → ∀ j < K.F, signedGuardCheck K.W (g v) K.q (K.cosPart a v j) = true) ∧
    cb * cb * K.rowValue sb cb a ≤ (bound : ℤ) := by
  simp only [rowCheck, stageGuards, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs0, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hs5⟩, hp⟩, hv⟩ := h
  refine ⟨fun A hA βk ↦ ?_, fun v hv' hv2 j hj ↦ ?_, by rwa [← rowValueOf_eq]⟩
  · interval_cases A <;> cases βk <;> assumption
  · have hj' := natAll_spec hp hj
    simp only [partGuards, Bool.and_eq_true] at hj'
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hj'
    interval_cases v <;> first | assumption | exact absurd rfl hv2

/-- **One `β` row.** A passing row check bounds the `θ` sum of the squared interaction
components over all pairs of fields. -/
theorem rowSum_le_of_rowCheck (hK : K.Valid Dmax Lmax) (hG' : K.ValidG) {Nmax : ℕ}
    (hP : K.ValidP Nmax) {r₀ : ℕ}
    (hmom : K.moment = packSlots K.Wp (2 * K.qp - 1) (laurentMoment r₀ K.qp)) (hW : r₀ < K.Wp)
    (hc0 : K.c0 = 2 ^ r₀) {P : ℕ} (hP0 : 0 < P) (hTP : K.Tp ≤ P) (hT1 : 1 ≤ K.T)
    (hT : K.T % 2 = 0) (hc : K.c ≤ slotBias K.W) {qΛ : ℕ} (hlam : K.LamRows qΛ)
    {g : ℕ → ℕ} (hgW : ∀ v < 10, g v < K.W)
    (hok : gramTerms.all (K.termOk (guardBound g) partParity) = true) {gS : ℕ} {sb cb : ℤ}
    {a bound : ℕ} (hchk : K.rowCheck g gS sb cb a bound = true) (p : ℕ) :
    ∑ n : Fin (P + 1), quarterSinWeight P n * ∑ i ∈ range K.F, ∑ j ∈ range K.F, ∑ k,
      (pairPolyValue (interactionPoly k) (rowNodeVars ((sb : ℝ) / 2 ^ 62) ((cb : ℝ) / 2 ^ 62)
        (n * Real.pi / (2 * P)) (fun j v ↦ K.partSeries p a j v (n * Real.pi / (2 * P))) i j)) ^ 2
      ≤ (bound : ℝ) / 2 ^ (376 + (r₀ + 4 * p)) + ((cb : ℝ) / 2 ^ 62) ^ 2 *
        (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 *
          |(cb : ℝ) / 2 ^ 62| ^ τ.e1 * K.termErr (guardBound g) (r₀ + 4 * p) τ).sum := by
  obtain ⟨_, hparts, hval⟩ := rowCheck_spec hchk
  have hrow := rowParts_of_guards hK hlam hT hgW hparts
  have habs := abs_rowValue_sub_le hK hG' hP hmom hW hc0 hP0 hTP hT1 hc (p := p) hrow hok sb cb
  rw [sum_rowNodes_eq]
  have hle := (abs_le.mp habs).1
  have ht : (0 : ℝ) ≤ ((cb : ℝ) / 2 ^ 62) ^ 2 := sq_nonneg _
  have hv : ((cb : ℝ) / 2 ^ 62) ^ 2 * ((K.rowValue sb cb a : ℝ) / 2 ^ (252 + (r₀ + 4 * p))) ≤
      (bound : ℝ) / 2 ^ (376 + (r₀ + 4 * p)) := by
    have hcast : ((cb * cb * K.rowValue sb cb a : ℤ) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast hval
    have e1 : ((cb : ℝ) / 2 ^ 62) ^ 2 * ((K.rowValue sb cb a : ℝ) / 2 ^ (252 + (r₀ + 4 * p))) =
        ((cb * cb * K.rowValue sb cb a : ℤ) : ℝ) / 2 ^ (376 + (r₀ + 4 * p)) := by
      rw [show 376 + (r₀ + 4 * p) = 124 + (252 + (r₀ + 4 * p)) by ring, pow_add (2 : ℝ) 124]
      push_cast
      field_simp
    rw [e1]
    exact div_le_div_of_nonneg_right hcast (pow_pos (by norm_num) _).le
  calc _ ≤ ((cb : ℝ) / 2 ^ 62) ^ 2 * ((K.rowValue sb cb a : ℝ) / 2 ^ (252 + (r₀ + 4 * p)) +
        (gramTerms.map fun τ ↦ |(τ.coef : ℝ)| * |(sb : ℝ) / 2 ^ 62| ^ τ.e0 *
          |(cb : ℝ) / 2 ^ 62| ^ τ.e1 * K.termErr (guardBound g) (r₀ + 4 * p) τ).sum) :=
        mul_le_mul_of_nonneg_left (by linarith) ht
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hv _

end LaurentKernel

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
