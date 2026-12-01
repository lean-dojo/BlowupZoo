/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryGradSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryFields
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientFinal

/-!
# The gradient of the trial of (4.87) from its gradient rows

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs `‖∇w⊥‖² ≤ 89.4`
for the projected trial `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄`, where `w̄` is the stored trial of the authors'
file `up_w.mat`. Which bound of `∫ ∑_k |∂_k w̄|²` do the 77 checks of the gradient rows of the
stored trial give?

## The idea

The bound of the gradient form of one stored odd field from its stored values
(`integral_sum_inner_fderiv_le_storedGram`) is applied to `w̄`: data on the grid `2⁻¹¹¹` with
numerators at most `2¹¹⁰` (`auxiliaryFieldRows`), slots of 186 bits rounded by `2⁵⁹`, so that
the rounded rows are on the grid `2⁻⁵²`, and the 77 checked batches
`auxiliaryGradientRows_check`. The kernel adds the 77 stored values: the total is
`20367895213065778123840320176614564`, about `1.96 · 2¹¹³`. With the slot error
`gradDelta ≈ 8.2·10⁻¹⁶` of this layout the bound is `κ₁ · total + κ₂`, a rational number of
about `89.1583`, with `κ₂ ≈ 1.1·10⁻⁵`. So `∫ ∑_k |∂_k w̄|² ≤ 8916/100`.

## Main results

All for one example, the trial of the November data.

* `auxiliaryGradientSums_total`: the 77 stored values add up to the number above (a kernel
  check).
* `auxiliaryGradKappa_le`: `κ₁ · total + κ₂ ≤ 8916/100`.
* `integral_sum_norm_sq_fderiv_rawAuxiliary_le`: `∫ ∑_k ‖∂_k w̄‖² ≤ 8916/100`, with no
  hypothesis.

## Relations

`integral_sum_inner_fderiv_le_storedGram`, `gradientCheck_eq`,
`gradientSlotError_eq_gradDeltaOf`, `gradDelta`, `gradKappa₁`, `gradKappa₂Of` are of
`GradientFinal.lean` of this folder; `auxiliaryFieldRows` of `AuxiliaryFields.lean`;
`auxiliaryGradientCheck` of `AuxiliaryGradientPrograms.lean`; `auxiliaryGradientSums` and
`auxiliaryGradientRows_check` of `AuxiliaryGradSums.lean`; `FiniteRank.storedGram` of
`Exact/OddFields/GradientTotal.lean`; `November.rawAuxiliary_scale` of
`Exact/Candidates/AuxiliaryBound.lean`. The twin for the eigenfunction is
`integral_sum_inner_fderiv_rawEigenfunction_le` (`EigenGradientFinal.lean`). The bound is the
hypothesis `hG` of `November.integral_sum_norm_sq_fderiv_auxiliaryPerp_le_of_raw`
(`Exact/Candidates/AuxiliaryGradientProjection.lean`), and
`OddMatrix.integral_sum_norm_sq_fderiv_auxiliaryPerp_le` (`../OddMatrix/Enclosures.lean`) uses
it there.

## What stays open

The bound is from above only. `‖∇w⊥‖² ≤ 89.4` needs in addition a bound of the pairing
`⟨w̄, v̄⟩`, which is `abs_integral_inner_rawAuxiliary_vbar_le` (`AuxiliaryMassFinal.lean`).
(4.87) itself is `OddMatrix.eigenvalue_functional_le` (`../OddMatrix/OddFamilyBounds.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open scoped RealInnerProductSpace

/-- **The stored values of the 77 batches of the trial add up to
`20367895213065778123840320176614564`**, about `1.96 · 2¹¹³`: the kernel reads the 77
signed slots of width `128` and adds them. -/
theorem auxiliaryGradientSums_total :
    storedGram 77 1 auxiliaryGradientSums 0 0 = 20367895213065778123840320176614564 := by
  cega [fast]

-- the constants have closed powers of two up to `2^195`
set_option exponentiation.threshold 400 in
/-- **The number of the bound**: `κ₁` times the stored total plus `κ₂` for one field with the
slot error `gradDelta` is at most `8916/100`. The left side is a rational number, about
`89.1583`; its second term is about `1.1·10⁻⁵`. -/
theorem auxiliaryGradKappa_le :
    (gradKappa₁ : ℝ) * (storedGram 77 1 auxiliaryGradientSums 0 0 : ℝ) +
        (gradKappa₂Of 1 gradDelta : ℝ) ≤ 8916 / 100 := by
  rw [auxiliaryGradientSums_total]
  unfold gradKappa₂Of gradKappa₁ gradEta gradDelta gradDeltaOf
  push_cast
  norm_num

-- the side conditions have closed powers of two up to `2^186`
set_option exponentiation.threshold 400 in
/-- **The gradient of the stored trial**: `∫ ∑_k ‖∂_k w̄‖² ≤ 8916/100` for the trial
`w̄ = November.rawAuxiliary` of (4.87). It is `integral_sum_inner_fderiv_le_storedGram`, the
bound for one stored odd field, for `w̄`: the data rows `auxiliaryFieldRows` (grid `2⁻¹¹¹`,
slots of 186 bits, rounded by `2⁵⁹`), the slot error `gradDelta` and the 77 checked batches
`auxiliaryGradientRows_check`. The number is `auxiliaryGradKappa_le`. Nothing is a hypothesis.
The bound is from above only. -/
theorem integral_sum_norm_sq_fderiv_rawAuxiliary_le :
    ∫ x, ∑ k : Fin 3,
        ‖fderiv ℝ November.rawAuxiliary.cartesianVelocity x (EuclideanSpace.single k 1)‖ ^ 2 ≤
      8916 / 100 := by
  have h := (integral_sum_inner_fderiv_le_storedGram November.rawAuxiliary
    November.rawAuxiliary_scale (D := 111) (w := 186) (r := 59) (d := 2 ^ 110)
    auxiliaryFieldRows (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (δ := gradDelta)
    (gradientSlotError_eq_gradDeltaOf (D := 111) (r := 59) (by norm_num) (2 ^ 110)).le
    auxiliaryGradientSums
    (fun t ht ↦ (gradientCheck_eq 1 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) t
      (auxiliaryGradientSums t)).symm.trans (auxiliaryGradientRows_check t ht))).trans
    auxiliaryGradKappa_le
  simpa only [real_inner_self_eq_norm_sq] using h

end NavierStokes.Nonuniqueness.Exact.OddFields
