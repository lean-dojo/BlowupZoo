/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Calculus.Precomp
public import Euler.Analysis.Smooth.TimeField.Calculus.Linear
public import Euler.Analysis.Smooth.Flow.Regularity.TimeGevrey
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Dilating the flow

A physical label dilation of a smooth velocity has the conjugate flow. Displacement, material
velocity and material acceleration are the dilations of the corresponding original fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.SmoothBanachFlow

open Set ContinuousLinearMap MeasureTheory Euler.SmoothFlowGevrey
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E) (ell : ℝ)

/-- The dilated velocity `ℓ A(t, ℓ⁻¹ x)`. -/
@[expose] def scaledCoefficient : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  (A.precompLinear (ell⁻¹ • ContinuousLinearMap.id ℝ E)).map (ell • ContinuousLinearMap.id ℝ E)

/-- The dilated velocity unfolds to its defining formula. -/
@[simp] private theorem scaledCoefficient_apply (t : Icc (0 : ℝ) T) (x : E) :
    (scaledCoefficient T A ell).field t x = ell • A.field t (ell⁻¹ • x) := rfl

/-- Time derivatives pass to the dilated velocity. -/
theorem scaledCoefficient_timeDerivative
    (A₁ : SmoothTimeField (Icc (0 : ℝ) T) E E)
    (htime : SmoothTimeField.TimeDerivative T hT A A₁) :
    SmoothTimeField.TimeDerivative T hT (scaledCoefficient T A ell) (scaledCoefficient T A₁ ell) :=
  (htime.precompLinear (ell⁻¹ • ContinuousLinearMap.id ℝ E)).map (ell • ContinuousLinearMap.id ℝ E)

variable [FiniteDimensional ℝ E]

/-- The flow of the dilated velocity is the conjugated flow. -/
private theorem scaled_flow_eq (hell : ell ≠ 0) (s t : ℝ) (x : E) :
    (flowData T hT (scaledCoefficient T A ell)).flow s t x =
      ell • (flowData T hT A).flow s t (ell⁻¹ • x) := by
  let V := flowData T hT (scaledCoefficient T A ell)
  have hd (r : ℝ) : HasDerivAt (fun q ↦ ell • (flowData T hT A).flow s q (ell⁻¹ • x))
      (V.velocity r (ell • (flowData T hT A).flow s r (ell⁻¹ • x))) r := by
    have h := ((flowData T hT A).flow_hasDerivAt s r (ell⁻¹ • x)).const_smul ell
    convert h using 1
    change ell • A.field (projIcc 0 T hT r)
      (ell⁻¹ • (ell • (flowData T hT A).flow s r (ell⁻¹ • x))) = _
    simp only [smul_smul, inv_mul_cancel₀ hell, one_smul]
    rfl
  have hi : ell • (flowData T hT A).flow s s (ell⁻¹ • x) = x := by cas
  exact (congrFun (V.flow_unique s x _ hd hi) t).symm

/-- The dilated displacement is the conjugated displacement. -/
theorem scaled_displacement_eq (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) (x : E) :
    displacement T hT (scaledCoefficient T A ell) t x =
      ell • displacement T hT A t (ell⁻¹ • x) := by
  rw [displacement_eq, displacement_eq]
  change (flowData T hT (scaledCoefficient T A ell)).flow 0 t x - x = _
  rw [scaled_flow_eq T hT A ell hell, smul_sub, smul_smul, mul_inv_cancel₀ hell, one_smul]
  rfl

/-- The material velocity scales with the dilation; at scale zero both sides vanish. -/
theorem scaled_materialVelocity_eq (t : Icc (0 : ℝ) T) (x : E) :
    materialVelocity T hT (scaledCoefficient T A ell) t x =
      ell • materialVelocity T hT A t (ell⁻¹ • x) := by
  rcases eq_or_ne ell 0 with rfl | hell
  · simp only [materialVelocity, scaledCoefficient_apply, zero_smul]
  unfold materialVelocity
  rw [scaledCoefficient_apply]
  change ell • A.field t (ell⁻¹ • (flowData T hT (scaledCoefficient T A ell)).flow 0 t x) = _
  rw [scaled_flow_eq T hT A ell hell, smul_smul, inv_mul_cancel₀ hell, one_smul]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The derivative of the dilated velocity is the derivative at the rescaled point. -/
private theorem scaledCoefficient_fderiv (hell : ell ≠ 0) (t : Icc (0 : ℝ) T) (x : E) :
    fderiv ℝ ((scaledCoefficient T A ell).field t : E → E) x =
      fderiv ℝ (A.field t : E → E) (ell⁻¹ • x) := by
  have h := ((((A.smooth t).differentiable (by simp) (ell⁻¹ • x)).hasFDerivAt).comp x
    ((ell⁻¹ • ContinuousLinearMap.id ℝ E).hasFDerivAt)).const_smul ell
  change HasFDerivAt (fun y ↦ ell • A.field t (ell⁻¹ • y)) _ x at h
  change fderiv ℝ (fun y ↦ ell • A.field t (ell⁻¹ • y)) x = _
  rw [h.fderiv]
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, comp_apply, id_apply, map_smul, smul_smul,
      mul_inv_cancel₀ hell, one_smul]

omit [FiniteDimensional ℝ E] in
/-- Dilation preserves trace-free velocities at every scale, including the zero velocity at scale
zero. -/
theorem scaledCoefficient_trace_zero
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap = 0)
    (t : Icc (0 : ℝ) T) (x : E) :
    LinearMap.trace ℝ E (fderiv ℝ ((scaledCoefficient T A ell).field t : E → E) x).toLinearMap =
      0 := by
  rcases eq_or_ne ell 0 with rfl | hell
  · have hz : ((scaledCoefficient T A 0).field t : E → E) = fun _ ↦ 0 := by
      funext y
      simp only [scaledCoefficient_apply, zero_smul]
    rw [hz]
    simp
  rw [scaledCoefficient_fderiv T A ell hell]
  exact hdiv t _

end Euler.SmoothBanachFlow
