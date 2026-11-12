/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.LocalTheory.Sobolev.Word.Bounds

public import Euler.LocalTheory.Sobolev.H3.Commutator
import Euler.LocalTheory.Sobolev.Word.Constraints

/-!
# The `H³` difference energy for Euler

For two Euler solutions `U` and `U + W`, the difference `W` solves
`∂ₜW = -(U + W) · ∇W - W · ∇U - ∇P`. The pressure term pairs to zero with every
solenoidal word derivative, and the transport by the divergence-free field `U + W` leaves
only a commutator. So the `H³` difference energy grows at most like
`C (‖U‖_{H⁴} + ‖W‖_{H³}) ‖W‖²_{H³}`. This is the difference estimate behind uniqueness and
convergence in §5.1, and the inequality (6.5) of §6.2. The constant `3600 = 2 · 40 · 45` counts
the factor two of the energy derivative, the `40 = 1 + 3 + 9 + 27` words of length at most
three, and the bound `45` of each word pairing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 5.1 and 6.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 16.1 and 19.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev

open MeasureTheory InnerProductSpace ContinuousLinearMap EulerSmoothLimit EulerLpTranslation
  EulerLpTranslation.SmoothL2Field EulerMeanSolenoidal Finset
open scoped ContDiff

/-- Word derivatives commute with negation. -/
theorem wordField_neg (A : SmoothL2Field ℝ^3) {n : ℕ} (w : Fin n → Fin 3) :
    wordField (fieldNeg A) w = fieldNeg (wordField A w) := wordField_map _ A w

/-- Word bounds add under addition of fields. -/
private theorem wordBound_add {s : ℕ} {M N : ℝ} {A B : SmoothL2Field ℝ^3}
    (hA : WordBound s M A) (hB : WordBound s N B) : WordBound s (M + N) (addField A B) := by
  intro n hn w
  rw [wordField_add, toLp_addField]
  exact (norm_add_le _ _).trans (add_le_add (hA n hn w) (hB n hn w))

/-- The right-hand side `-(U + W) · ∇W - W · ∇U - P` of the difference equation. -/
@[expose] def differenceRhs (U W P : SmoothL2Field ℝ^3) : SmoothL2Field ℝ^3 :=
  fieldNeg (addField (addField (advectionField (addField U W) W) (advectionField W U)) P)

/-- The pointwise formula for the difference right-hand side. -/
theorem differenceRhs_field (U W P : SmoothL2Field ℝ^3) (x : ℝ^3) :
    (differenceRhs U W P).field x =
      -fderiv ℝ W.field x (U.field x + W.field x) - fderiv ℝ U.field x (W.field x) - P.field x := by
  simp only [differenceRhs, fieldNeg_field, addField_field, advectionField_field]
  abel

/-- The pressure and the transport by `U + W` drop out of each word pairing, leaving a
commutator and the term `W · ∇U`. -/
theorem differenceRhs_pairing (U W P : SmoothL2Field ℝ^3)
    (hdiv : ∀ x, EulerSmoothLimit.divergence (addField U W).field x = 0)
    (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n : ℕ} (w : Fin n → Fin 3) :
    ⟪(wordField W w).toLp, (wordField (differenceRhs U W P) w).toLp⟫_ℝ =
      -⟪(transportCommutator (addField U W) W w).toLp, (wordField W w).toLp⟫_ℝ-
        ⟪(wordField (advectionField W U) w).toLp, (wordField W w).toLp⟫_ℝ := by
  have ht : ⟪(wordField W w).toLp, (wordField (advectionField (addField U W) W) w).toLp⟫_ℝ =
      ⟪(transportCommutator (addField U W) W w).toLp, (wordField W w).toLp⟫_ℝ := by
    rw [real_inner_comm, transportCommutator, toLp_fieldSub, inner_sub_left,
      advection_inner_zero (addField U W) (wordField W w) hdiv, sub_zero]
  have hp : ⟪(wordField W w).toLp, (wordField P w).toLp⟫_ℝ=0 := by
    rw [real_inner_comm]
    exact word_pressure_pairing_zero P W hP hW w
  simp only [differenceRhs, wordField_neg, wordField_add, toLp_fieldNeg, toLp_addField,
    inner_neg_right, inner_add_right]
  rw [ht, hp, real_inner_comm (wordField W w).toLp (wordField (advectionField W U) w).toLp]
  ring

/-- Each word pairing of the difference right-hand side is at most `45 C (M + X) X²`, with `M`
an `H⁴` bound for `U` and `X` an `H³` bound for `W`. -/
private theorem differenceRhs_word_bound (U W P : SmoothL2Field ℝ^3) (M X : ℝ)
    (hU : WordBound 4 M U) (hWb : WordBound 3 X W)
    (hdiv : ∀ x, EulerSmoothLimit.divergence (addField U W).field x = 0)
    (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace)
    {n : ℕ} (hn : n ≤ 3) (w : Fin n → Fin 3) :
    ⟪(wordField W w).toLp, (wordField (differenceRhs U W P) w).toLp⟫_ℝ ≤
      45 * h3ProductConstant * (M + X) * X ^ 2 := by
  have hM := wordBound_nonneg hU
  have hX := wordBound_nonneg hWb
  have hC := h3ProductConstant_nonneg
  have hMX : 0 ≤ M + X := add_nonneg hM hX
  have hv := wordBound_add (wordBound_mono hU (by norm_num : 3 ≤ 4)) hWb
  have hk := transportCommutator_bound (addField U W) W (M + X) X hv hWb hn w
  have hs := source_advection_outer W U X M hWb hU hn w
  have hpow : (2 : ℝ) ^ n ≤ 8 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h ⊢
    exact h
  have hkcoef : 3 * ((2 : ℝ) ^ n - 1) ≤ 21 := by linarith
  have hscoef : 3 * (2 : ℝ) ^ n ≤ 24 := by linarith
  have hkb : ‖(transportCommutator (addField U W) W w).toLp‖ ≤
      21 * h3ProductConstant * (M + X) * X := hk.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hkcoef hC) hMX) hX)
  have hsb : ‖(wordField (advectionField W U) w).toLp‖ ≤
      24 * h3ProductConstant * (M + X) * X := by
    apply hs.trans
    calc
      _ ≤ 24 * h3ProductConstant * X * M := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscoef hC) hX) hM
      _ = 24 * h3ProductConstant * M * X := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hX) (by positivity)) hX
  have hsum : ‖(transportCommutator (addField U W) W w).toLp‖ +
      ‖(wordField (advectionField W U) w).toLp‖ ≤
        45 * h3ProductConstant * (M + X) * X :=
    (add_le_add hkb hsb).trans_eq (by ring)
  rw [differenceRhs_pairing U W P hdiv hW hP w]
  calc
    _ ≤ |⟪(transportCommutator (addField U W) W w).toLp, (wordField W w).toLp⟫_ℝ|+
        |⟪(wordField (advectionField W U) w).toLp, (wordField W w).toLp⟫_ℝ| := by
      linarith [neg_le_abs ⟪(transportCommutator (addField U W) W w).toLp, (wordField W w).toLp⟫_ℝ,
        neg_le_abs ⟪(wordField (advectionField W U) w).toLp, (wordField W w).toLp⟫_ℝ]
    _ ≤ ‖(transportCommutator (addField U W) W w).toLp‖ * ‖(wordField W w).toLp‖ +
        ‖(wordField (advectionField W U) w).toLp‖ * ‖(wordField W w).toLp‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ = (‖(transportCommutator (addField U W) W w).toLp‖ +
        ‖(wordField (advectionField W U) w).toLp‖) * ‖(wordField W w).toLp‖ := by ring
    _ ≤ (45 * h3ProductConstant * (M + X) * X) * X :=
      mul_le_mul hsum (hWb n hn w) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- The order-`m` energy production `2 ∑_{|w| ≤ m} ⟨∂^w A, ∂^w Q⟩`. -/
@[expose] def integerEnergyProduction (m : ℕ) (A Q : SmoothL2Field ℝ^3) : ℝ :=
  2 * (∑ n ∈ range (m + 1), ∑ w : Fin n → Fin 3,
    ⟪(wordField A w).toLp, (wordField Q w).toLp⟫_ℝ)

/-- The `H³` difference energy production is at most `3600 C (M + ‖W‖_{H³}) ‖W‖²_{H³}`. -/
theorem difference_energy_bound (U W P : SmoothL2Field ℝ^3) (M : ℝ)
    (hU : WordBound 4 M U)
    (hdiv : ∀ x, EulerSmoothLimit.divergence (addField U W).field x = 0)
    (hW : W.toLp ∈ solenoidalSpace) (hP : P.toLp ∈ gradientSpace) :
    integerEnergyProduction 3 W (differenceRhs U W P) ≤
      3600 * h3ProductConstant * (M + Real.sqrt (wordEnergy 3 W)) * wordEnergy 3 W := by
  let X := Real.sqrt (wordEnergy 3 W)
  have hx : X ^ 2 = wordEnergy 3 W := Real.sq_sqrt (wordEnergy_nonneg 3 W)
  have hh : (∑ n ∈ range 4, ∑ w : Fin n → Fin 3,
      ⟪(wordField W w).toLp, (wordField (differenceRhs U W P) w).toLp⟫_ℝ) ≤
        40 * (45 * h3ProductConstant * (M + X) * X ^ 2) := by
    calc
      _ ≤ ∑ n ∈ range 4, ∑ _w : Fin n → Fin 3, 45 * h3ProductConstant * (M + X) * X ^ 2 := by
        apply sum_le_sum
        intro n hn
        exact sum_le_sum (fun w _ ↦ differenceRhs_word_bound U W P M X hU
          (wordBound_sqrt_energy 3 W) hdiv hW hP (by have := mem_range.mp hn; omega) w)
      _ = _ := by norm_num [sum_range_succ]; ring
  apply (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 2)).trans_eq
  change 2 * (40 * (45 * h3ProductConstant * (M + X) * X ^ 2)) =
    3600 * h3ProductConstant * (M + X) * wordEnergy 3 W
  rw [← hx]
  ring

end EulerOrdinarySobolev
