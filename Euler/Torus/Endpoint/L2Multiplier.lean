/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointL2Multiplier.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.MeasureTheory.Function.Holder

/-!
# Multiplication of `L²` functions by a bounded measurable operator field

If `‖A(t)‖ ≤ C` at almost every point of a measure space and `v` is square integrable, then
`t ↦ A(t) v(t)` is square integrable with norm at most `C ‖v‖`. We make this the bounded operator
`TorusEuler.endpointL2Multiplier` on `L²`, for a strongly measurable field `A` of operators, and
`TorusEuler.norm_endpointL2Multiplier_le` bounds its norm by `C`. It is the common base of the
multiplication operators of the folder, for example in `Euler.Torus.Endpoint.MixedOperators` and
`Euler.Torus.Endpoint.CoefficientCompatibility`.

## Motivation

The coefficients `K` and `Ω` of the endpoint problem (4.9) of the paper act on a label velocity
by multiplication at each point, `(K v)(t, a) = K(t, a) v(t, a)`. Appendix A solves the problem
in Hilbert spaces of square integrable functions, in time at one label and in time and label
together. Is multiplication by a bounded measurable field of operators a bounded operator on
`L²`, and what is its norm? This module answers once, for an arbitrary measure space, so that
every later use is an instance.

## The idea

If `‖A(t)‖ ≤ C` at almost every point and `v` is square integrable, then
`|A(t) v(t)| ≤ C |v(t)|`, so `A v` is square integrable with norm at most `C ‖v‖`. In Mathlib's
terms this is the Hölder inequality with exponents `∞`, `2`, `2` for the bilinear map
`(A, v) ↦ A v`.

## Main results

* **lemma** `TorusEuler.memLp_endpointL2Mul`: if `A` is strongly measurable with `‖A‖ ≤ C` almost
  everywhere and `v` is in `L²`, then `t ↦ A(t) v(t)` is in `L²`.
* **definition** `TorusEuler.endpointL2Multiplier`: the bounded operator `v ↦ A v` from `L²` with
  values in `E` to `L²` with values in `F`, for such a field `A` of operators from `E` to `F`.
* **lemma** `TorusEuler.endpointL2Multiplier_apply_ae`: the operator acts pointwise, almost
  everywhere.
* **lemma** `TorusEuler.norm_endpointL2Multiplier_le`: its operator norm is at most `C`, for
  `C ≥ 0`.

## Relations

The module uses only Mathlib. Its operator is the common base of the multiplication operators
of the folder: `TorusEuler.endpointTimeMultiplier` (in time, at one label),
`TorusEuler.endpointTimeCoefficient` (the same, for a coefficient that depends on the label),
`TorusEuler.endpointWeakCoefficient` (in the label, at one time) and
`TorusEuler.endpointJointModeInsert` (in time and label). It is also used in
`Euler.Torus.Endpoint.StrongWeakAgreement` and `Euler.Torus.Endpoint.WeakInstantaneous`.

## What stays open

Nothing of interest. The measurability and the bound of the field are hypotheses; each use
supplies them, usually from continuity on a compact set.
-/

@[expose] public section

open MeasureTheory

namespace TorusEuler

variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The evaluation `(A, v) ↦ A v` of a bounded operator at a vector, as a bounded bilinear map.
The Hölder inequality is applied to it. -/
noncomputable def endpointOperatorEval : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F :=
  (ContinuousLinearMap.apply ℝ F).flip

/-- An essentially bounded strongly measurable operator field multiplies `L²` representatives
pointwise: if `A` is strongly measurable with `‖A t‖ ≤ C` at almost every point of a measure
space and `v` is square integrable, then `t ↦ A t (v t)` is square integrable.
`Euler.Torus.Endpoint.MixedProjection` uses it for the integrability of Fourier moments. It is
the Hölder inequality with exponents `∞`, `2`, `2`. -/
theorem memLp_endpointL2Mul (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {C : ℝ} (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) {v : α → E} (hv : MemLp v 2 μ) :
    MemLp (fun t => A t (v t)) 2 μ :=
  (endpointOperatorEval (E := E) (F := F)).memLp_of_bilin 2
    (memLp_top_of_bound hA C hbound) hv

/-- Pointwise action of an essentially bounded strongly measurable operator field on `L²`: the
bounded operator `v ↦ (t ↦ A t (v t))` from `L²` with values in `E` to `L²` with values in `F`, on
an arbitrary measure space. All multiplication operators of the endpoint problem are instances:
in time at one label, in the label at one time, and in time and label together. It is Mathlib's
Hölder operator for the bilinear map `endpointOperatorEval`, with `A` as an element of `L^∞`. -/
noncomputable def endpointL2Multiplier (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {C : ℝ} (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (endpointOperatorEval (E := E) (F := F)).holderL μ ⊤ 2 2
    ((memLp_top_of_bound hA C hbound).toLp A)

/-- The multiplication operator acts pointwise: at almost every point `t` the value of
`endpointL2Multiplier A hA hbound v` is `A t (v t)`. Every later identity between
multiplication operators is proved from this. -/
theorem endpointL2Multiplier_apply_ae (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {C : ℝ} (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) (v : Lp E 2 μ) :
    ⇑(endpointL2Multiplier A hA hbound v) =ᵐ[μ] fun t => A t (v t) := by
  let hA_top := memLp_top_of_bound hA C hbound
  have h := (endpointOperatorEval (E := E) (F := F)).coeFn_holder (r := 2) (hA_top.toLp A) v
  filter_upwards [h, hA_top.coeFn_toLp] with t ht hAt
  exact ht.trans (congrArg (fun B : E →L[ℝ] F => B (v t)) hAt)

/-- The operator norm of the multiplication operator is at most the bound `C ≥ 0` of the field.
`Euler.Torus.Endpoint.MixedOperators` uses this to bound a coefficient that acts on time paths.
The proof compares `‖A t (v t)‖` with `C ‖v t‖` at almost every point. -/
theorem norm_endpointL2Multiplier_le (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
    {C : ℝ} (hbound : ∀ᵐ t ∂μ, ‖A t‖ ≤ C) (hC : 0 ≤ C) :
    ‖endpointL2Multiplier A hA hbound‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro v
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [endpointL2Multiplier_apply_ae A hA hbound v, hbound] with t ht hAt
  rw [ht]
  exact ((A t).le_opNorm (v t)).trans (mul_le_mul_of_nonneg_right hAt (norm_nonneg _))

end TorusEuler
