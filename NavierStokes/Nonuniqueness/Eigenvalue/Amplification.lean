/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Eigenvalue.AmplificationSandwich
public import NavierStokes.Nonuniqueness.Eigenvalue.DeterminantCertificates

/-!
# The dual Gram matrix and the weights of the odd fields

The dual weights `κ_j = μ_j^(-1/2)` lie between `2^40 / ampSHi j` and `2^40 / ampSLo j`, the
reciprocals of the rational bounds `ampSLo j / 2^40 ≤ √μ_j ≤ ampSHi j / 2^40` of the square roots
of the capture eigenvalues (`ampSqrt_bounds`, `oddDualWeight_mem`), and the dual Gram matrix
`∫ ⟪g_a, g_b⟫ = κ_a κ_b ∫_{B(0,32)} ⟪Q ψ̄_a, Q ψ̄_b⟫` is within `ampEQ / 2^30` of the midpoints
`ampQ` (`amp_hQ`, from the ball Gram enclosure `Ball.oddGram_mem` and `ampQ_bounds`).
`abs_mul_sub_le_max` bounds an affine function on an interval by its values at the ends. The
amplification bound of the frozen fields is `Eigenvalue.frozen_amplification`
(`Eigenvalue/FrozenAmplification`).
-/

@[expose] public noncomputable section

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open PDE.Analysis.Operator
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank
open scoped Sobolev RealInnerProductSpace Matrix

namespace NavierStokes.Nonuniqueness.Eigenvalue

open NavierStokes.Selfsimilar

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The stored bounds `ampSLo j / 2^40` and `ampSHi j / 2^40` of `√μ_j`, with `ampSLo j > 0`. -/
theorem ampSqrt_bounds (j : Fin 25) :
    ((ampSLo j : ℚ) / 2 ^ 40) ^ 2 ≤ Ball.oddCaptureEigenvalueRat j ∧
      Ball.oddCaptureEigenvalueRat j ≤ ((ampSHi j : ℚ) / 2 ^ 40) ^ 2 ∧ 0 < ampSLo j := by
  have h := ampSqrtOk_eq
  unfold ampSqrtOk at h
  rw [List.all_eq_true] at h
  exact of_decide_eq_true (h j (List.mem_finRange j))

/-- The dual weights `μ_j^(-1/2)` lie between the reciprocals of the rational bounds of `√μ_j`. -/
theorem oddDualWeight_mem (j : Fin 25) :
    (2 : ℝ) ^ 40 / ampSHi j ≤ oddDualWeight j ∧ oddDualWeight j ≤ (2 : ℝ) ^ 40 / ampSLo j := by
  obtain ⟨h1, h2, h3⟩ := ampSqrt_bounds j
  have hl : ((ampSLo j : ℝ) / 2 ^ 40) ^ 2 ≤ Ball.oddCaptureEigenvalue j := by
    have := (Rat.cast_le (K := ℝ)).mpr h1
    push_cast at this
    exact this
  have hh : Ball.oddCaptureEigenvalue j ≤ ((ampSHi j : ℝ) / 2 ^ 40) ^ 2 := by
    have := (Rat.cast_le (K := ℝ)).mpr h2
    push_cast at this
    exact this
  have hp : (0 : ℝ) < (ampSLo j : ℝ) / 2 ^ 40 := by
    have : (0 : ℝ) < ampSLo j := by exact_mod_cast h3
    positivity
  have e1 : (ampSLo j : ℝ) / 2 ^ 40 ≤ √(Ball.oddCaptureEigenvalue j) := Real.le_sqrt_of_sq_le hl
  have hph : (0 : ℝ) < (ampSHi j : ℝ) / 2 ^ 40 := lt_of_lt_of_le hp (by
    have := le_trans (Real.le_sqrt_of_sq_le hl) (Real.sqrt_le_sqrt hh)
    rwa [Real.sqrt_sq (by positivity)] at this)
  have e2 : √(Ball.oddCaptureEigenvalue j) ≤ (ampSHi j : ℝ) / 2 ^ 40 := by
    rw [show (ampSHi j : ℝ) / 2 ^ 40 = √(((ampSHi j : ℝ) / 2 ^ 40) ^ 2) from
      (Real.sqrt_sq hph.le).symm]
    exact Real.sqrt_le_sqrt hh
  have h0 : 0 < √(Ball.oddCaptureEigenvalue j) := lt_of_lt_of_le hp e1
  unfold oddDualWeight
  constructor
  · rw [show (2 : ℝ) ^ 40 / ampSHi j = ((ampSHi j : ℝ) / 2 ^ 40)⁻¹ by field_simp]
    exact inv_anti₀ h0 e2
  · rw [show (2 : ℝ) ^ 40 / ampSLo j = ((ampSLo j : ℝ) / 2 ^ 40)⁻¹ by field_simp]
    exact inv_anti₀ hp e1

/-- An affine function of `K` on `[l, h]` is at most the larger of its values at the ends. -/
theorem abs_mul_sub_le_max {K l h c q : ℝ} (hl : l ≤ K) (hh : K ≤ h) :
    |K * c - q| ≤ max |l * c - q| |h * c - q| := by
  rcases le_total 0 c with hc | hc
  · exact abs_le_max_abs_abs (by nlinarith) (by nlinarith)
  · exact (abs_le_max_abs_abs (by nlinarith) (by nlinarith)).trans (max_comm _ _).le

/-- The midpoints `ampQ` enclose the ball Gram centers at both ends of the weight products, with
the Gram error `10^-6 + 2^-58`. -/
theorem ampQ_bounds (a b : Fin 25) :
    |ampKLo a b * ((Ball.oddGramCenterNum a b : ℚ) / 2 ^ 60) - (ampQ a b : ℚ) / 2 ^ 30| +
        ampKHi a b * (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℚ) / 2 ^ 30 ∧
      |ampKHi a b * ((Ball.oddGramCenterNum a b : ℚ) / 2 ^ 60) - (ampQ a b : ℚ) / 2 ^ 30| +
        ampKHi a b * (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℚ) / 2 ^ 30 := by
  have h := ampQOk_eq
  unfold ampQOk at h
  rw [List.all_eq_true] at h
  have h2 := h a (List.mem_finRange a)
  rw [List.all_eq_true] at h2
  exact of_decide_eq_true (h2 b (List.mem_finRange b))

/-- **The dual Gram matrix within its enclosure.** -/
theorem amp_hQ (a b : Fin 25) :
    |(∫ x, ⟪oddDualField a x, oddDualField b x⟫) - (ampQ a b : ℝ) / 2 ^ 30| ≤
      (ampEQ : ℝ) / 2 ^ 30 := by
  rw [oddDualField, integral_inner_ballDual_ballDual]
  have hG := Ball.oddGram_mem a b
  set G := ∫ x in Metric.ball (0 : ℝ^3) 32,
    ⟪publishedCompensation.cartesianOperator x (Ball.oddApproximateEigenfunction a x),
      publishedCompensation.cartesianOperator x (Ball.oddApproximateEigenfunction b x)⟫
  change |oddDualWeight a * oddDualWeight b * G - (ampQ a b : ℝ) / 2 ^ 30| ≤ _
  obtain ⟨ha1, ha2⟩ := oddDualWeight_mem a
  obtain ⟨hb1, hb2⟩ := oddDualWeight_mem b
  obtain ⟨hq1, hq2⟩ := ampQ_bounds a b
  have hsa : (0 : ℝ) < ampSLo a := by exact_mod_cast (ampSqrt_bounds a).2.2
  have hsb : (0 : ℝ) < ampSLo b := by exact_mod_cast (ampSqrt_bounds b).2.2
  have hha : (0 : ℝ) < ampSHi a := by
    have : ampSLo a < ampSHi a ∨ ampSLo a ≥ ampSHi a := lt_or_ge _ _
    have h1 := (ampSqrt_bounds a).1
    have h2 := (ampSqrt_bounds a).2.1
    have hpos : (0 : ℚ) < ((ampSLo a : ℚ) / 2 ^ 40) ^ 2 := by
      have : (0 : ℚ) < ampSLo a := by exact_mod_cast (ampSqrt_bounds a).2.2
      positivity
    have : (0 : ℚ) < ((ampSHi a : ℚ) / 2 ^ 40) ^ 2 := lt_of_lt_of_le hpos (h1.trans h2)
    have : (0 : ℚ) < ampSHi a := by
      by_contra hc
      push Not at hc
      have : (ampSHi a : ℚ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      simp_all
    exact_mod_cast this
  have hhb : (0 : ℝ) < ampSHi b := by
    have h1 := (ampSqrt_bounds b).1
    have h2 := (ampSqrt_bounds b).2.1
    have hpos : (0 : ℚ) < ((ampSLo b : ℚ) / 2 ^ 40) ^ 2 := by
      have : (0 : ℚ) < ampSLo b := by exact_mod_cast (ampSqrt_bounds b).2.2
      positivity
    have : (0 : ℚ) < ((ampSHi b : ℚ) / 2 ^ 40) ^ 2 := lt_of_lt_of_le hpos (h1.trans h2)
    have : (0 : ℚ) < ampSHi b := by
      by_contra hc
      push Not at hc
      have : (ampSHi b : ℚ) = 0 := le_antisymm hc (Nat.cast_nonneg _)
      simp_all
    exact_mod_cast this
  have hKlo : ((ampKLo a b : ℚ) : ℝ) ≤ oddDualWeight a * oddDualWeight b := by
    have : ((ampKLo a b : ℚ) : ℝ) = (2 : ℝ) ^ 40 / ampSHi a * ((2 : ℝ) ^ 40 / ampSHi b) := by
      unfold ampKLo; push_cast; field_simp
    rw [this]
    exact mul_le_mul ha1 hb1 (by positivity) (le_trans (by positivity) ha1)
  have hKhi : oddDualWeight a * oddDualWeight b ≤ ((ampKHi a b : ℚ) : ℝ) := by
    have : ((ampKHi a b : ℚ) : ℝ) = (2 : ℝ) ^ 40 / ampSLo a * ((2 : ℝ) ^ 40 / ampSLo b) := by
      unfold ampKHi; push_cast; field_simp
    rw [this]
    exact mul_le_mul ha2 hb2 (le_trans (by positivity) hb1) (by positivity)
  have hK0 : 0 ≤ oddDualWeight a * oddDualWeight b :=
    le_trans (by unfold ampKLo; positivity) hKlo
  set K := oddDualWeight a * oddDualWeight b
  set c : ℝ := (Ball.oddGramCenterNum a b : ℝ) / 2 ^ 60
  set q : ℝ := (ampQ a b : ℝ) / 2 ^ 30
  have hq1' : |((ampKLo a b : ℚ) : ℝ) * c - q| + ((ampKHi a b : ℚ) : ℝ) *
      (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℝ) / 2 ^ 30 := by
    have := (Rat.cast_le (K := ℝ)).mpr hq1
    push_cast at this
    exact this
  have hq2' : |((ampKHi a b : ℚ) : ℝ) * c - q| + ((ampKHi a b : ℚ) : ℝ) *
      (1 / 10 ^ 6 + 1 / 2 ^ 58) ≤ (ampEQ : ℝ) / 2 ^ 30 := by
    have := (Rat.cast_le (K := ℝ)).mpr hq2
    push_cast at this
    exact this
  have hmax := abs_mul_sub_le_max (c := c) (q := q) hKlo hKhi
  have hKG : |K * (G - c)| ≤ ((ampKHi a b : ℚ) : ℝ) * (1 / 10 ^ 6 + 1 / 2 ^ 58) := by
    rw [abs_mul, abs_of_nonneg hK0]
    exact mul_le_mul hKhi hG (abs_nonneg _) (le_trans hK0 hKhi)
  calc |K * G - q| = |(K * c - q) + K * (G - c)| := by ring_nf
    _ ≤ |K * c - q| + |K * (G - c)| := abs_add_le _ _
    _ ≤ max |((ampKLo a b : ℚ) : ℝ) * c - q| |((ampKHi a b : ℚ) : ℝ) * c - q| +
        ((ampKHi a b : ℚ) : ℝ) * (1 / 10 ^ 6 + 1 / 2 ^ 58) := add_le_add hmax hKG
    _ ≤ (ampEQ : ℝ) / 2 ^ 30 := by
        rcases le_total |((ampKLo a b : ℚ) : ℝ) * c - q| |((ampKHi a b : ℚ) : ℝ) * c - q| with
          h | h
        · rw [max_eq_right h]; exact hq2'
        · rw [max_eq_left h]; exact hq1'

end NavierStokes.Nonuniqueness.Eigenvalue
