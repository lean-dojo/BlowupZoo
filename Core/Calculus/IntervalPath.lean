/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration and differentiation of continuous interval paths

Paths on a closed interval are extended by clamping with `Set.IccExtend`.
Integration is a bounded linear operator for arbitrary integration endpoints.
The fundamental theorem of calculus identifies integral equations with
interior derivatives and recovers one-sided derivatives at both endpoints.

## Main definitions

* `Core.IntervalPath.integralOperator`: `f ↦ ∫ r in s..t, f r` for the clamped path `f`.
* `ContinuousMap.integralFrom`: the primitive of a path based at the left endpoint.
* `ContinuousMap.integralCLM`: integration from the left endpoint as a bounded operator on
  `C(Icc a b, E)`.

## Main results

* `Core.IntervalPath.integral_equation_of_hasDerivAt`: interior derivatives give the integral
  equation.
* `Core.IntervalPath.hasDerivWithinAt_of_integral_equation`: the integral equation gives the
  derivative within the closed interval.
-/

public section

noncomputable section

namespace Core.IntervalPath

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b : ℝ} (hab : a ≤ b)

/-- Integration of a clamped path, bounded by the length of the integration interval. -/
@[expose] def integralOperator (s t : ℝ) : C(Icc a b, E) →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ r in s..t, IccExtend hab f r
      map_add' := fun f g ↦
        intervalIntegral.integral_add
          ((continuous_IccExtend_iff.mpr f.continuous).intervalIntegrable s t)
          ((continuous_IccExtend_iff.mpr g.continuous).intervalIntegrable s t)
      map_smul' := fun c f ↦ intervalIntegral.integral_smul c (IccExtend hab f) }
    |t - s| (fun f ↦ by
      exact (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun r _ ↦ f.norm_coe_le_norm (projIcc a b hab r))).trans_eq (mul_comm _ _))

/-- `integralOperator hab s t f` is the integral of `IccExtend hab f` from `s` to `t`. -/
@[simp] theorem integralOperator_apply (s t : ℝ) (f : C(Icc a b, E)) :
    integralOperator hab s t f = ∫ r in s..t, IccExtend hab f r := by rfl

/-- The bound also applies when integration endpoints lie outside the path domain. -/
private theorem norm_integralOperator_le (s t : ℝ) (f : C(Icc a b, E)) :
    ‖integralOperator hab s t f‖ ≤ |t - s| * ‖f‖ := by
  apply (integralOperator (E := E) hab s t).le_of_opNorm_le
  unfold integralOperator
  exact LinearMap.mkContinuous_norm_le _ (abs_nonneg _) _

variable [CompleteSpace E]

/-- Interior derivatives and continuous endpoint values determine the integral equation. -/
theorem integral_equation_of_hasDerivAt (u f : C(Icc a b, E))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (IccExtend hab u) (IccExtend hab f t) t)
    (x : Icc a b) :
    u x = u ⟨a, le_rfl, hab⟩ + integralOperator hab a x f := by
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.property.1
    (continuous_IccExtend_iff.mpr u.continuous).continuousOn
    (fun t ht ↦ hd t ⟨ht.1, ht.2.trans_le x.property.2⟩)
    ((continuous_IccExtend_iff.mpr f.continuous).intervalIntegrable a x)
  change integralOperator hab a x f =
    u (projIcc a b hab x) - u (projIcc a b hab a) at hi
  rw [projIcc_of_mem hab x.property, projIcc_of_mem hab ⟨le_rfl, hab⟩] at hi
  exact (eq_add_of_sub_eq hi.symm).trans (add_comm _ _)

/-- A continuous integral equation gives its derivative within the closed interval, including
a degenerate interval. -/
theorem hasDerivWithinAt_of_integral_equation (u f : C(Icc a b, E))
    (heq : ∀ x, u x = u ⟨a, le_rfl, hab⟩ + integralOperator hab a x f)
    (x : Icc a b) :
    HasDerivWithinAt (IccExtend hab u) (f x) (Icc a b) x := by
  have hd := (((continuous_IccExtend_iff (h := hab)).mpr f.continuous).integral_hasStrictDerivAt a
    (x : ℝ)).hasDerivAt.const_add (u ⟨a, le_rfl, hab⟩)
  have hwithin := hd.hasDerivWithinAt (s := Icc a b)
  rw [show IccExtend hab f (x : ℝ) = f x from IccExtend_of_mem hab f x.property] at hwithin
  apply hwithin.congr_of_mem _ x.property
  intro t ht
  rw [IccExtend_of_mem hab u ht]
  exact heq ⟨t, ht⟩

end Core.IntervalPath

namespace ContinuousMap

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ}

/-- The primitive based at the left endpoint, using the constant extension outside the interval. -/
@[expose] def integralFrom (hab : a ≤ b) (f : C(Icc a b, E)) (t : ℝ) : E :=
  Core.IntervalPath.integralOperator hab a t f

/-- The primitive of the constant extension is differentiable at every real time. -/
theorem hasDerivAt_integralFrom (hab : a ≤ b) (f : C(Icc a b, E)) (t : ℝ) :
    HasDerivAt (integralFrom hab f) (f (projIcc a b hab t)) t :=
  ((continuous_IccExtend_iff.mpr f.continuous).integral_hasStrictDerivAt a t).hasDerivAt

/-- Integration from the left endpoint as a bounded operator on continuous interval paths. -/
@[expose] def integralCLM (hab : a ≤ b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous {
    toFun f := ⟨fun t ↦ integralFrom hab f t,
      (continuous_iff_continuousAt.mpr
        (fun t ↦ (hasDerivAt_integralFrom hab f t).continuousAt)).comp continuous_subtypeVal⟩
    map_add' f g := by
      ext t
      exact (Core.IntervalPath.integralOperator hab a t).map_add f g
    map_smul' c f := by
      ext t
      exact (Core.IntervalPath.integralOperator hab a t).map_smul c f }
    (b - a) (fun f ↦ by
      apply (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr hab) (norm_nonneg f))).mpr
      intro t
      change ‖Core.IntervalPath.integralOperator hab a t f‖ ≤ _
      refine (Core.IntervalPath.norm_integralOperator_le hab a t f).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg f)
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1)]
      exact sub_le_sub_right t.property.2 a)

/-- `integralCLM hab f` at `t` is `integralFrom hab f t`. -/
@[simp] theorem integralCLM_apply (hab : a ≤ b) (f : C(Icc a b, E)) (t : Icc a b) :
    integralCLM hab f t = integralFrom hab f t := by rfl

end ContinuousMap
