/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.GradientFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFields
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradSums
public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGradientRule
public import NavierStokes.Nonuniqueness.Exact.Transport.ForcingEven

/-!
# The gradient of the November eigenfunction: `∫ |∇v_raw|² ≤ 1.322`, and `d₀ ≤ 2` from its mass

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a bound of
`d₀ = ‖∇v̄‖²` for the normalized eigenfunction `v̄ = v_raw / ‖v_raw‖`; `d₀ ≤ 2` is enough for the
late projection. Which bound of `∫ ∑_k |∂_k v_raw|²` do the 77 checks of the gradient rows of
the raw eigenfunction give, and what is left to prove for `d₀ ≤ 2`?

## The idea

The bound of the gradient form of one stored odd field from its stored values
(`integral_sum_inner_fderiv_le_storedGram`) is applied to `v_raw`: data on the grid `2⁻¹²⁷`
with numerators at most `2¹¹⁹` (`eigenFieldRows`), slots of 202 bits rounded by `2⁷⁵`, so that
the rounded rows are on
the grid `2⁻⁵²`, and the 77 checked batches `eigenGradientRows_check`. The form is the integral
of a sum of squares, so its sign is known. The kernel adds the 77 stored values: the total is
`301786696038016962808582303204640`, about `1.86 · 2¹⁰⁷`. With the slot error
`eigenGradDelta ≈ 1.17·10⁻¹⁶` the bound is `κ₁ · total + κ₂`, a rational number of about
`1.32104`, with `κ₂ ≈ 2.2·10⁻⁷`. So `∫ ∑_k |∂_k v_raw|² ≤ 1322/1000`.

The number `d₀` is this integral divided by `‖v_raw‖²`, because `∇v̄ = ∇v_raw / ‖v_raw‖`. A lower
bound `m` of the mass `∫ |v_raw|²` gives `1/‖v_raw‖² ≤ 1/m`, so `d₀ ≤ 1.322 / m`, and `m = 9/10`
gives `d₀ ≤ 2`. The lower bound of the mass is a hypothesis here; `CrossFinal.lean` proves
more, `0.999998 ≤ ∫ |v_raw|²` (`le_integral_inner_rawEigenfunction`).

## Main results

All for one example, the eigenfunction of the November data, except the first.

* `eigenGradientCheck_eq` (scope: all batches and stored values): the check of a batch in terms
  of the general programs.
* `November.gradVbarSq_eq_inv_sq_mul_integral`: `d₀ = ‖v_raw‖⁻² ∫ ∑_k ⟨∂_k v_raw, ∂_k v_raw⟩`.
* `November.inv_rawNorm_sq_le_of_mass` (all `m > 0` below the mass): `‖v_raw‖⁻² ≤ 1/m`.
* `eigenGradDelta`: the slot error `gradDeltaOf 127 (2^119)`, as a rational number.
* `eigenGradientSums_total`: the sum of the 77 stored values, by a kernel check.
* `eigenGradKappa_le`: `κ₁ · total + gradKappa₂Of 1 eigenGradDelta ≤ 1322/1000`.
* `integral_sum_inner_fderiv_rawEigenfunction_le`:
  `∫ ∑_k ⟨∂_k v_raw, ∂_k v_raw⟩ ≤ 1322/1000`, with no hypothesis.
* `gradVbarSq_le_of_mass` (all `m > 0` below the mass): `d₀ ≤ 1322/1000/m`.
* `gradVbarSq_le_two_of_mass`: `d₀ ≤ 2` if `9/10 ≤ ∫ |v_raw|²`.

## Relations

`integral_sum_inner_fderiv_le_storedGram`, `gradientSlotError_eq_gradDeltaOf`, `gradDeltaOf`,
`gradKappa₁`, `gradKappa₂Of`, `gradEta` are of `GradientFinal.lean` of this folder;
`eigenFieldRows` of `EigenFields.lean`;
`eigenGradientCheck` of `EigenGradientPrograms.lean`; `eigenGradientSums` and
`eigenGradientRows_check` of `EigenGradSums.lean`; `FiniteRank.storedGram` of
`Exact/OddFields/GradientTotal.lean`; `gradientSlotError` of `Exact/OddFields/GradientSound.lean`.
`November.gradVbarSq` is of `Exact/Candidates/OddGram.lean`, `November.fderiv_vbar` of
`Exact/Candidates/OddGradientRule.lean`, `November.sqrt_le_rawNorm` of
`Exact/Candidates/RawSup.lean`, `November.rawEigenfunction_scale` of
`Exact/Candidates/Normalization.lean`. The twin for the 25 odd inverse fields is
`sum_integral_fderiv_rawInverseOdd_le` (`GradientFinal.lean`). `OddMatrix.gradVbarSq_le_two`
(`ExactCert/OddMatrix/GradientTest.lean`) is `gradVbarSq_le_two_of_mass` with the lower bound
`le_integral_inner_rawEigenfunction` of the mass (`CrossFinal.lean`), which is `0.999998` and
so above `9/10`: `d₀ ≤ 2` with no hypothesis. It is the fact `hd` of
`OddMatrix.grad_amplification_le_of_vbar`, and
`OddMatrix.grad_amplification_le` uses it.

## What stays open

The lower bound `9/10 ≤ ∫ |v_raw|²` of the mass of the raw eigenfunction is a hypothesis of
this module; in floating point the mass is `1`. `CrossFinal.lean` proves that the mass is
between `0.999998` and `1.000002` (`le_integral_inner_rawEigenfunction`,
`integral_inner_rawEigenfunction_le`). This module does not import it, so `d₀ ≤ 2` and
(4.82) with no hypothesis are in `ExactCert/OddMatrix/GradientTest.lean`
(`OddMatrix.gradVbarSq_le_two`, `OddMatrix.grad_amplification_le`). The bound of the integral is
from above only. Two statements of this module belong elsewhere:
`November.gradVbarSq_eq_inv_sq_mul_integral` is a step inside the proof of
`November.gradVbarSq_eq_periodRule` (`Exact/Candidates/OddGradientRule.lean`) and belongs
before it, and `November.inv_rawNorm_sq_le_of_mass` is a step inside
`November.integral_norm_sq_sum_smul_forcingEven_le_of_mass`
(`Exact/Transport/ForcingEven.lean`) and belongs next to it.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open MeasureTheory PDE.Analysis CAS.Analysis NavierStokes.SpectralProfile Finset
open scoped RealInnerProductSpace

/-- **The number `d₀` and the raw eigenfunction**: `∫ ∑_k |∂_k v̄|²` is `‖v_raw‖⁻²` times
`∫ ∑_k ⟨∂_k v_raw, ∂_k v_raw⟩`, because the derivative of `v̄` is the derivative of the raw
eigenfunction over its norm at every point (`fderiv_vbar`). No regularity is used. -/
theorem gradVbarSq_eq_inv_sq_mul_integral :
    gradVbarSq = rawNorm⁻¹ ^ 2 * ∫ x, ∑ k : Fin 3,
      ⟪fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1),
        fderiv ℝ rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1)⟫ := by
  rw [gradVbarSq, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [fderiv_vbar, _root_.smul_apply, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq, mul_sum]

/-- **The inverse square of the norm of the raw eigenfunction from a lower bound of its mass**:
if `0 < m ≤ ∫ |v_raw|²`, then `‖v_raw‖⁻² ≤ 1/m`. It is `sqrt_le_rawNorm`, squared and
inverted. The lower bound of the mass is a hypothesis. -/
theorem inv_rawNorm_sq_le_of_mass {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) : rawNorm⁻¹ ^ 2 ≤ 1 / m := by
  have hm' : m ≤ rawNorm ^ 2 :=
    calc m = Real.sqrt m ^ 2 := (Real.sq_sqrt hm.le).symm
      _ ≤ rawNorm ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg m) (sqrt_le_rawNorm hmass) 2
  rw [inv_pow, ← one_div]
  exact one_div_le_one_div_of_le hm hm'

end NavierStokes.Nonuniqueness.Exact.November

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)
open scoped RealInnerProductSpace

/-! ### The constants and the stored total -/

/-- The check of batch `t` of the eigenfunction is the general check of
`Exact/Trial/MassRowPrograms.lean` for the partial sums `gradientPartialOf` of the four rows
`4t, …, 4t + 3` of the rule with 306 intervals, for the family of the one field with the rows
`eigenRad`, `eigenSw`, by unfolding the definitions. The batch and the stored value are
variables, so nothing is evaluated. -/
theorem eigenGradientCheck_eq (t S : ℕ) :
    eigenGradientCheck t S = rowPartialCheckOf 1 192 (fun m ↦ signedSlot 128 m S)
      (gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 (fun _ ↦ eigenRad)
        (fun _ ↦ eigenSw) 202 75 (4 * t) 4) :=
  rfl

/-- The bound of the slot errors of the rounded gradient rows of the eigenfunction:
`gradientSlotError 300 127 75 (2^119) (gradientWeight 300)` as a rational number,
`gradDeltaOf 127 (2^119)`, about `1.17·10⁻¹⁶`. -/
def eigenGradDelta : ℚ := gradDeltaOf 127 (2 ^ 119)

/-- **The stored values of the 77 batches of the eigenfunction add up to
`301786696038016962808582303204640`**, about `1.86 · 2¹⁰⁷`: the kernel reads the 77 signed
slots of width `128` and adds them. -/
theorem eigenGradientSums_total :
    storedGram 77 1 eigenGradientSums 0 0 = 301786696038016962808582303204640 := by
  cega

-- the constants have closed powers of two up to `2^195`
set_option exponentiation.threshold 400 in
/-- **The number of the bound**: `κ₁` times the stored total plus `κ₂` for one field with the
slot error `eigenGradDelta` is at most `1322/1000`. The left side is a rational number, about
`1.32104`; its second term is about `2.2·10⁻⁷`. -/
theorem eigenGradKappa_le :
    (gradKappa₁ : ℝ) * (storedGram 77 1 eigenGradientSums 0 0 : ℝ) +
        (gradKappa₂Of 1 eigenGradDelta : ℝ) ≤ 1322 / 1000 := by
  rw [eigenGradientSums_total]
  unfold gradKappa₂Of gradKappa₁ gradEta eigenGradDelta gradDeltaOf
  push_cast
  norm_num

/-! ### The gradient of the raw eigenfunction -/

-- the side conditions have closed powers of two up to `2^202`
set_option exponentiation.threshold 400 in
/-- **The gradient of the raw eigenfunction**: `∫ ∑_k ⟨∂_k v_raw, ∂_k v_raw⟩ ≤ 1322/1000`. It is
`integral_sum_inner_fderiv_le_storedGram`, the bound for one stored odd field, for `v_raw`: the
data rows `eigenFieldRows` (grid `2⁻¹²⁷`, slots of 202 bits, rounded by `2⁷⁵`), the slot error
`eigenGradDelta` and the 77 checked batches `eigenGradientRows_check`. The number is
`eigenGradKappa_le`. Nothing is a hypothesis. The bound is from above only. -/
theorem integral_sum_inner_fderiv_rawEigenfunction_le :
    ∫ x, ∑ k : Fin 3,
        ⟪fderiv ℝ November.rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1),
          fderiv ℝ November.rawEigenfunction.cartesianVelocity x (EuclideanSpace.single k 1)⟫ ≤
      1322 / 1000 :=
  (integral_sum_inner_fderiv_le_storedGram November.rawEigenfunction
    November.rawEigenfunction_scale (D := 127) (w := 202) (r := 75) (d := 2 ^ 119)
    eigenFieldRows (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (δ := eigenGradDelta)
    (gradientSlotError_eq_gradDeltaOf (D := 127) (r := 75) (by norm_num) (2 ^ 119)).le
    eigenGradientSums
    (fun t ht ↦ (eigenGradientCheck_eq t (eigenGradientSums t)).symm.trans
      (eigenGradientRows_check t ht))).trans eigenGradKappa_le

/-! ### The number `d₀` from a lower bound of the mass -/

/-- **`d₀` from a lower bound of the mass of the raw eigenfunction**: if `0 < m ≤ ∫ |v_raw|²`,
then `d₀ = ∫ ∑_k |∂_k v̄|² ≤ 1322/1000/m`. The number `d₀` is `‖v_raw‖⁻²` times the integral of
`|∇v_raw|²` (`November.gradVbarSq_eq_inv_sq_mul_integral`), the first factor is at most `1/m`
(`November.inv_rawNorm_sq_le_of_mass`) and the second at most `1322/1000`
(`integral_sum_inner_fderiv_rawEigenfunction_le`). The lower bound `m` of the mass is a
hypothesis. -/
theorem gradVbarSq_le_of_mass {m : ℝ} (hm : 0 < m)
    (hmass : m ≤ ∫ x, ⟪November.rawEigenfunction.cartesianVelocity x,
      November.rawEigenfunction.cartesianVelocity x⟫) :
    November.gradVbarSq ≤ 1322 / 1000 / m := by
  rw [November.gradVbarSq_eq_inv_sq_mul_integral]
  refine (mul_le_mul (November.inv_rawNorm_sq_le_of_mass hm hmass)
    integral_sum_inner_fderiv_rawEigenfunction_le
    (integral_nonneg fun _ ↦ sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
    (one_div_pos.mpr hm).le).trans (le_of_eq ?_)
  ring

/-- **`d₀ ≤ 2` from the mass**: if `9/10 ≤ ∫ |v_raw|²`, then `d₀ = ∫ ∑_k |∂_k v̄|² ≤ 2`, the
bound that the late projection of (4.82) of arXiv:2509.25116v3 (p. 43) uses. It is
`gradVbarSq_le_of_mass` at `m = 9/10`, where the bound is `1322/900 < 1.47`. The lower bound
`9/10` of the mass is a hypothesis. -/
theorem gradVbarSq_le_two_of_mass
    (hmass : 9 / 10 ≤ ∫ x, ⟪November.rawEigenfunction.cartesianVelocity x,
      November.rawEigenfunction.cartesianVelocity x⟫) : November.gradVbarSq ≤ 2 :=
  (gradVbarSq_le_of_mass (by norm_num) hmass).trans (by norm_num)

end NavierStokes.Nonuniqueness.Exact.OddFields
