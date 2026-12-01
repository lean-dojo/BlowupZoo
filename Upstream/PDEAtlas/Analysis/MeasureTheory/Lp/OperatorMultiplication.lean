/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.MeasureTheory.Lp.L2Pairing
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Multiplication by a bounded operator field on `L²`

## Motivation

A bounded measurable field `x ↦ K x` of operators on a Hilbert space `E`, for instance a
matrix-valued coefficient of a differential operator, acts on vector fields by
`(K F)(x) = K x (F x)`. What is the operator it defines on `L²(μ; E)`, and when is its quadratic
form `∫ ⟪K F, F⟫` between two multiples of `‖F‖²`?

## The idea

Hölder's inequality with the exponents `∞` and `2` makes `F ↦ K F` a continuous linear map of
`L²(μ; E)` for `K ∈ L∞(μ; E →L E)`. Its values are the pointwise products almost everywhere, so
its inner products are integrals of pointwise inner products. Pointwise self-adjointness and
pointwise bounds of the quadratic form then integrate to the same statements in `L²`.

## Main results

All of them hold for every measure, every real inner product space `E` and every field in `L∞`
(scope: all).

* `mulL2`, `mulL2_ae`, `inner_mulL2_eq_integral`: the operator, its pointwise form and its
  inner products.
* `inner_mulL2_comm`: self-adjoint in `L²` if self-adjoint at almost every point.
* `le_inner_mulL2_self`, `inner_mulL2_self_le`: `c ‖F‖² ≤ ⟪K F, F⟫`, respectively
  `⟪K F, F⟫ ≤ C ‖F‖²`, from the pointwise bounds.

## Relations

Level 8 of BlowupZoo has the same construction for the published compensation matrix on the ball
of radius `32`, `NavierStokes.Nonuniqueness.Ball.ballCompensationL2` (the equality of the two is
not stated), with
`ballCompensationL2_ae`, `inner_ballCompensationL2_eq_integral`, `inner_ballCompensationL2_comm`,
`inner_ballCompensationL2_self_le` and `inner_ballCompensationL2_self_ge`.
`PDE.Fluid.Stokes.Ball.sectorOperatorForm` uses it for the form `⟨u, Q v⟩_Ω` of Section 4.2 of
arXiv:2509.25116v3.

## What stays open

The operator norm of `mulL2 K` is not computed; only the two-sided bound of the quadratic form
is given.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

namespace PDE.Analysis

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Multiplication by an essentially bounded operator field on `L²(μ; E)`:
`(mulL2 K F)(x) = K x (F x)` almost everywhere. -/
def mulL2 (K : Lp (E →L[ℝ] E) ∞ μ) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2 K

/-- The multiplication acts pointwise almost everywhere. -/
theorem mulL2_ae (K : Lp (E →L[ℝ] E) ∞ μ) (F : Lp E 2 μ) :
    (mulL2 K F : α → E) =ᵐ[μ] fun x ↦ K x (F x) := by
  filter_upwards [(ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2) K F] with x hx
  rw [show (mulL2 K F : α → E) x = _ from hx]
  rfl

/-- The inner product with a product is the integral of the pointwise inner products. -/
theorem inner_mulL2_eq_integral (K : Lp (E →L[ℝ] E) ∞ μ) (F G : Lp E 2 μ) :
    ⟪mulL2 K F, G⟫ = ∫ x, ⟪K x (F x), G x⟫ ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulL2_ae K F] with x hx
  rw [hx]

/-- A field that is self-adjoint at almost every point multiplies to a self-adjoint operator of
`L²`. -/
theorem inner_mulL2_comm {K : Lp (E →L[ℝ] E) ∞ μ}
    (hK : ∀ᵐ x ∂μ, ∀ v w : E, ⟪K x v, w⟫ = ⟪v, K x w⟫) (F G : Lp E 2 μ) :
    ⟪mulL2 K F, G⟫ = ⟪F, mulL2 K G⟫ := by
  rw [inner_mulL2_eq_integral, real_inner_comm, inner_mulL2_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hK] with x hx
  rw [hx, real_inner_comm]

/-- A pointwise lower bound `c ‖v‖² ≤ ⟪K x v, v⟫` integrates to `c ‖F‖² ≤ ⟪K F, F⟫`. -/
theorem le_inner_mulL2_self {K : Lp (E →L[ℝ] E) ∞ μ} {c : ℝ}
    (hK : ∀ᵐ x ∂μ, ∀ v : E, c * ‖v‖ ^ 2 ≤ ⟪K x v, v⟫) (F : Lp E 2 μ) :
    c * ⟪F, F⟫ ≤ ⟪mulL2 K F, F⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae ((L2.integrable_inner F F).const_mul _) (L2.integrable_inner _ _) ?_
  filter_upwards [mulL2_ae K F, hK] with x hx hKx
  rw [hx, real_inner_self_eq_norm_sq]
  exact hKx (F x)

/-- A pointwise upper bound `⟪K x v, v⟫ ≤ C ‖v‖²` integrates to `⟪K F, F⟫ ≤ C ‖F‖²`. -/
theorem inner_mulL2_self_le {K : Lp (E →L[ℝ] E) ∞ μ} {C : ℝ}
    (hK : ∀ᵐ x ∂μ, ∀ v : E, ⟪K x v, v⟫ ≤ C * ‖v‖ ^ 2) (F : Lp E 2 μ) :
    ⟪mulL2 K F, F⟫ ≤ C * ⟪F, F⟫ := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner F F).const_mul _) ?_
  filter_upwards [mulL2_ae K F, hK] with x hx hKx
  rw [hx, real_inner_self_eq_norm_sq]
  exact hKx (F x)

end PDE.Analysis
