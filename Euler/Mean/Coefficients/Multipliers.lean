/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Solenoidal.Space
public import Euler.Analysis.Pressure.Representatives.Lifted
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Matrix multipliers on L²

The coefficients `F`, `Fᵀ`, `FᵀF` and `M` of the mean equation (3.19) are bounded continuous
matrix fields on ℝ³. Pointwise multiplication by such a field is a bounded operator on vector L²
of norm at most the sup norm of the field. The multiplier is linear and continuous in the
coefficient, and pointwise inverses, adjoints and quadratic upper bounds transfer to the operator
level.

## Main definitions

* `Field`: bounded continuous matrix fields on ℝ³.
* `multiplier`: pointwise multiplication by a field, as an operator on L².
* `multiplierMap`: the multiplier as a bounded linear map in the coefficient.

## Main results

* `multiplier_norm_le`: the multiplier norm is at most the sup norm.
* `multiplier_inverse`: pointwise inverses give inverse multipliers.
* `multiplier_adjoint`: pointwise adjoints give adjoint multipliers.
* `multiplier_quadratic_upper`: pointwise quadratic upper bounds transfer to the multiplier.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanCoefficients

open MeasureTheory InnerProductSpace EulerMeanSolenoidal Euler.LiftedPressure
open scoped NNReal BoundedContinuousFunction

/-- Bounded continuous matrix fields on ℝ³, with the sup norm. -/
abbrev Field := ℝ^3 →ᵇ (ℝ^3 →L[ℝ] ℝ^3)

/-- Pointwise multiplication `u ↦ (x ↦ A(x) u(x))` as a bounded operator on L². -/
@[expose] def multiplier (A : Field) : L2 →L[ℝ] L2 :=
  coefficientOperator A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

/-- The multiplier acts almost everywhere by pointwise matrix multiplication. -/
theorem multiplier_ae (A : Field) (u : L2) :
    multiplier A u =ᵐ[volume] fun x ↦ A x (u x) :=
  coefficientOperator_ae A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm u

/-- The multiplier has operator norm at most the sup norm of the field. -/
theorem multiplier_norm_le (A : Field) : ‖multiplier A‖ ≤ ‖A‖ :=
  coefficientOperator_norm_le A A.continuous.aestronglyMeasurable ‖A‖₊ A.norm_coe_le_norm

/-- The multiplier is additive in the coefficient. -/
theorem multiplier_add (A B : Field) : multiplier (A+B) = multiplier A + multiplier B := by rfl

/-- The multiplier is homogeneous in the coefficient. -/
theorem multiplier_smul (c : ℝ) (A : Field) : multiplier (c • A) = c • multiplier A := by rfl

/-- The multiplier as a linear map from coefficients to operators. -/
@[expose] def multiplierLinear : Field →ₗ[ℝ] (L2 →L[ℝ] L2) where
  toFun := multiplier
  map_add' := multiplier_add
  map_smul' := multiplier_smul

/-- The multiplier as a bounded linear map from coefficient fields, with the sup norm, to operators
on L². -/
@[expose] def multiplierMap : Field →L[ℝ] (L2 →L[ℝ] L2) where
  toLinearMap := multiplierLinear
  cont := AddMonoidHomClass.continuous_of_bound multiplierLinear 1 (fun A ↦ by
    change ‖multiplier A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using multiplier_norm_le A)

/-- `multiplierMap` applies `multiplier` to its argument. -/
@[simp] theorem multiplierMap_apply (A : Field) : multiplierMap A = multiplier A := by rfl

/-- If `A(x)` inverts `B(x)` at every point, the multipliers invert each other. -/
theorem multiplier_inverse (A B : Field) (hAB : ∀ x v, A x (B x v) = v) (u : L2) :
    multiplier A (multiplier B u) = u := by
  apply Lp.ext
  filter_upwards [multiplier_ae A (multiplier B u), multiplier_ae B u] with x ha hb
  rw [ha, hb, hAB]

/-- If `B(x) = A(x)ᵀ` at every point, the multiplier of `B` is the adjoint of the multiplier of
`A`. -/
theorem multiplier_adjoint (A B : Field) (hB : ∀ x, B x = (A x).adjoint) :
    multiplier B = (multiplier A).adjoint := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  rw [ContinuousLinearMap.adjoint_inner_left, MeasureTheory.L2.inner_def,
    MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiplier_ae B u, multiplier_ae A v] with x hb ha
  rw [hb, ha, hB, ContinuousLinearMap.adjoint_inner_left]

/-- The multiplier equals `coefficientOperator A` for any pointwise bound `C` on `A`. -/
theorem multiplier_eq_coefficientOperator (A : Field) (C : ℝ≥0)
    (hC : ∀ x, ‖A x‖ ≤ C) :
    multiplier A = coefficientOperator A A.continuous.aestronglyMeasurable C hC := by rfl

/-- A pointwise quadratic upper bound `⟪A(x) v, v⟫ ≤ K ‖v‖²` gives the same bound for the
multiplier on L². -/
theorem multiplier_quadratic_upper (A : Field) (K : ℝ)
    (hA : ∀ x v, ⟪A x v, v⟫_ℝ ≤ K * ‖v‖ ^ 2) (u : L2) :
    ⟪multiplier A u, u⟫_ℝ ≤ K * ‖u‖^2 := by
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def,
    ← integral_const_mul]
  apply integral_mono_ae (MeasureTheory.L2.integrable_inner (multiplier A u) u)
    ((MeasureTheory.L2.integrable_inner u u).const_mul K)
  filter_upwards [multiplier_ae A u] with x hx
  rw [hx, real_inner_self_eq_norm_sq]
  exact hA x (u x)

end Euler.MeanCoefficients
