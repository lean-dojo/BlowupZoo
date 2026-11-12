/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Field.Geometry.CrossProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.InnerProductSpace.Calculus
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The potential multiplier

The potential multiplier `-(m ×)/‖m‖²` turns a field tangential to `m` into
a vector whose cross product with `m` returns the field. It is smooth in
`m` away from zero, and its time derivative along a curve `m(t)` is
computed on any time set.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCrossProduct

open InnerProductSpace Matrix WithLp
open scoped ContDiff

private local instance : AddCommGroup (ℝ^3 →L[ℝ] ℝ^3) :=
  (inferInstance : NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3)).toAddCommGroup
private local instance : Module ℝ (ℝ^3 →L[ℝ] ℝ^3) :=
  (inferInstance : NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3)).toModule
private local instance : TopologicalSpace (ℝ^3 →L[ℝ] ℝ^3) :=
  (inferInstance : PseudoMetricSpace (ℝ^3 →L[ℝ] ℝ^3)).toUniformSpace.toTopologicalSpace

/-- The cross product `a ↦ a ×` as a linear map into operators. -/
@[expose] def crossOperatorLinear : ℝ^3 →ₗ[ℝ] (ℝ^3 →L[ℝ] ℝ^3) where
  toFun := crossLeft
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    simp [crossLeft_apply, cross, map_add]
  map_smul' r a := by
    apply ContinuousLinearMap.ext
    intro v
    simp [crossLeft_apply, cross, map_smul]

/-- The cross product `a ↦ a ×` as a bounded linear map of norm at most one.
-/
@[expose] def crossOperator : ℝ^3 →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) :=
  crossOperatorLinear.mkContinuous 1 (fun a ↦ by
    change ‖crossLeft a‖ ≤ 1*‖a‖
    simpa only [one_mul] using crossLeft_norm_le a)

/-- The cross operator sends `a` to `crossLeft a`. -/
@[simp] theorem crossOperator_apply (a : ℝ^3) : crossOperator a = crossLeft a := by rfl

/-- The potential multiplier is `-(⟨m, m⟩)⁻¹ (m ×)`. -/
private theorem potentialMultiplier_eq_inner (m : ℝ^3) :
    potentialMultiplier m = -((⟪m, m⟫_ℝ)⁻¹) • crossOperator m := by
  rw [real_inner_self_eq_norm_sq]
  rfl

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The potential multiplier of a smooth nonvanishing field is smooth. -/
theorem potentialMultiplier_contDiff (m : X → ℝ^3) (hm : ContDiff ℝ ∞ m)
    (hnz : ∀ x, m x ≠ 0) : ContDiff ℝ ∞ (fun x ↦ potentialMultiplier (m x)) := by
  simp_rw [potentialMultiplier_eq_inner]
  exact ((hm.inner ℝ hm).inv (fun x ↦ by cas)).neg.smul
    (crossOperator.contDiff.comp hm)

/-- The time derivative `2⟨m, ṁ⟩/‖m‖⁴ (m ×) - ‖m‖⁻² (ṁ ×)` of the potential
multiplier. -/
@[expose] def potentialMultiplierDerivative (m mt : ℝ^3) : ℝ^3 →L[ℝ] ℝ^3 :=
  (2*⟪m, mt⟫_ℝ/(‖m‖^2)^2) • crossLeft m - ((‖m‖^2)⁻¹) • crossLeft mt

/-- The potential multiplier along a curve `m(t)` has derivative `potentialMultiplierDerivative`
within any time set. -/
theorem potentialMultiplier_hasDerivWithinAt (s : Set ℝ) (t : ℝ)
    (m : ℝ → ℝ^3) (mt : ℝ^3) (hm : HasDerivWithinAt m mt s t) (hnz : m t ≠ 0) :
    HasDerivWithinAt (fun r ↦ potentialMultiplier (m r))
      (potentialMultiplierDerivative (m t) mt) s t := by
  have hnorm : HasDerivWithinAt (fun r ↦ ‖m r‖^2) (2*⟪m t, mt⟫_ℝ) s t := by
    simpa only [real_inner_self_eq_norm_sq, real_inner_comm mt (m t), ← two_mul] using hm.inner ℝ hm
  have hInv := hnorm.inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hnz))
  have hcross : HasDerivWithinAt (fun r ↦ crossLeft (m r)) (crossLeft mt) s t :=
    crossOperator.hasFDerivAt.comp_hasDerivWithinAt t hm
  have h := hInv.neg.smul hcross
  simpa only [potentialMultiplier, potentialMultiplierDerivative, Pi.neg_apply,
    Pi.inv_apply, Pi.smul_def', Pi.neg_def, neg_div, neg_neg, sub_eq_add_neg, neg_smul,
        add_comm] using h

end Euler.PacketCrossProduct
