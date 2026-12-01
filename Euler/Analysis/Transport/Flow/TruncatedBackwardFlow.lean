/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Geometry.Volume
public import Euler.Analysis.Smooth.TimeField.Calculus.Linear
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Backward particle flows of smooth truncations

For a smooth time-dependent field `A` on `[0, 1]` and `T ≤ 1`, the reversed field
`s ↦ -A (T - s)` generates backward flow homeomorphisms. Their time parameter is clamped to
`[0, T]`, so they are defined and volume preserving at every real time when `A` is divergence
free. Running the reversed flow from the endpoint `T` recovers trajectories of the original
field, the forward paths used in the local trapping arguments.

## Main definitions

* `Euler.ComparatorBridge.TruncatedBackwardFlow.reverseField`: the reversed field.
* `Euler.ComparatorBridge.TruncatedBackwardFlow.homeomorph`: the backward flow maps.
* `Euler.ComparatorBridge.TruncatedBackwardFlow.velocity`: the backward velocity.
* `Euler.ComparatorBridge.TruncatedBackwardFlow.endpointPath`: trajectories of the original
  field.

## Main results

* `Euler.ComparatorBridge.TruncatedBackwardFlow.curve_hasDerivAt`: backward trajectories
  solve the backward ODE.
* `Euler.ComparatorBridge.TruncatedBackwardFlow.endpointPath_hasDerivAt`: `endpointPath`
  solves the ODE of `A`.
* `Euler.ComparatorBridge.TruncatedBackwardFlow.homeomorph_measurePreserving`: the backward
  flow maps preserve Haar measure.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ContDiff Topology BoundedContinuousFunction

namespace Euler.ComparatorBridge.TruncatedBackwardFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  (A : SmoothTimeField (Icc (0 : ℝ) 1) E E)
  (T : ℝ) (hT : 0 ≤ T) (hT1 : T ≤ 1)

/-- Time reversal `s ↦ T - s` from `[0, T]` into the original unit interval. -/
def reverseTime : C(Icc (0 : ℝ) T, Icc (0 : ℝ) 1) where
  toFun s := ⟨T - s, sub_nonneg.mpr s.property.2,
    (sub_le_self T s.property.1).trans hT1⟩
  continuous_toFun := by fun_prop

/-- The reversed field `s ↦ -A (T - s)`. -/
def reverseField : SmoothTimeField (Icc (0 : ℝ) T) E E :=
  (A.compTime (reverseTime T hT1)).map (-ContinuousLinearMap.id ℝ E)

omit [FiniteDimensional ℝ E] in
/-- The reversed field at `(s, x)` is `-A(T - s, x)`. -/
@[simp] theorem reverseField_apply (s : Icc (0 : ℝ) T) (x : E) :
    (reverseField A T hT1).field s x = -A.field (reverseTime T hT1 s) x := by rfl

/-- The global Picard flow of the reversed field. -/
def flowData : Euler.BoundedLipschitzFlow.Data E :=
  Euler.SmoothBanachFlow.flowData T hT (reverseField A T hT1)

/-- The backward flow map at time `s`, with `s` clamped to `[0, T]`. -/
def homeomorph (s : ℝ) : E ≃ₜ E :=
  (flowData A T hT hT1).flowHomeomorph 0 (projIcc 0 T hT s)

/-- The backward velocity at every real time, extended by its endpoint values outside
`[0, T]`. -/
def velocity (s : ℝ) (x : E) : E := (flowData A T hT hT1).velocity s x

omit [FiniteDimensional ℝ E] in
@[simp] private theorem velocity_eq (s : ℝ) (x : E) :
    velocity A T hT hT1 s x =
      -A.field (reverseTime T hT1 (projIcc 0 T hT s)) x := by rfl

omit [FiniteDimensional ℝ E] in
/-- On the interval, the velocity is the original field at reversed time. -/
theorem velocity_eq_realField (s : ℝ) (hs : s ∈ Icc 0 T) (x : E) :
    velocity A T hT hT1 s x = -A.realField 1 zero_le_one (T - s) x := by
  rw [velocity_eq]
  simp only [SmoothTimeField.realField, Euler.VolterraConvolution.extendPath,
    projIcc_of_mem hT hs,
    projIcc_of_mem zero_le_one (show T - s ∈ Icc (0 : ℝ) 1 from
      ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩)]
  rfl

/-- The backward flow map at time `s` is the forward map of the reversed Picard flow at the
clamped time `projIcc 0 T hT s`. -/
@[simp] theorem homeomorph_apply (s : ℝ) (x : E) :
    homeomorph A T hT hT1 s x =
      (flowData A T hT hT1).forward (projIcc 0 T hT s) x := by rfl

/-- The backward flow at time zero is the identity. `simp` proves it from `homeomorph_apply`. -/
theorem homeomorph_zero (x : E) :
    homeomorph A T hT hT1 0 x = x := by norm_num

/-- The backward flow is jointly continuous in time and position. -/
private theorem homeomorph_joint_continuous :
    Continuous (fun sx : ℝ × E ↦ homeomorph A T hT hT1 sx.1 sx.2) := by
  exact (flowData A T hT hT1).forward_joint_continuous.comp
    (((continuous_subtype_val.comp (continuous_projIcc (a := 0) (b := T) (h := hT))).comp
            continuous_fst).prodMk
      continuous_snd)

omit [FiniteDimensional ℝ E] in
/-- The backward velocity is jointly continuous in time and position. -/
private theorem velocity_joint_continuous :
    Continuous (Function.uncurry (velocity A T hT hT1)) :=
  (flowData A T hT hT1).continuous

/-- Each backward trajectory is continuous in time. -/
theorem curve_continuous (x : E) :
    Continuous (fun s ↦ homeomorph A T hT hT1 s x) :=
  (homeomorph_joint_continuous A T hT hT1).comp
    (continuous_id.prodMk continuous_const)

/-- The speed along each backward trajectory is continuous in time. -/
theorem speed_continuous (x : E) :
    Continuous (fun s ↦ velocity A T hT hT1 s (homeomorph A T hT hT1 s x)) := by
  convert (velocity_joint_continuous A T hT hT1).comp
    (continuous_id.prodMk (curve_continuous A T hT hT1 x)) using 1
  rfl

/-- At interior times each backward trajectory solves the backward ODE. -/
theorem curve_hasDerivAt (x : E) (s : ℝ) (hs : s ∈ Ioo 0 T) :
    HasDerivAt (fun r ↦ homeomorph A T hT hT1 r x)
      (velocity A T hT hT1 s (homeomorph A T hT hT1 s x)) s := by
  have he : (fun r ↦ homeomorph A T hT hT1 r x) =ᶠ[𝓝 s]
      (fun r ↦ (flowData A T hT hT1).forward r x) := by
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
    simp only [homeomorph_apply, projIcc_of_mem hT hr]
  have hd := (flowData A T hT hT1).forward_hasDerivAt s x
  have hv : homeomorph A T hT hT1 s x = (flowData A T hT hT1).forward s x := by
    simp only [homeomorph_apply, projIcc_of_mem hT ⟨hs.1.le, hs.2.le⟩]
  rw [hv]
  exact hd.congr_of_eventuallyEq he

/-- The trajectory of the original field through `a` at time `0`, obtained by running the
reversed flow from its endpoint `T`. -/
def endpointPath (a : E) (r : ℝ) : E :=
  (flowData A T hT hT1).flow T (T - r) a

/-- The endpoint path starts at `a`. -/
@[simp] theorem endpointPath_zero (a : E) : endpointPath A T hT hT1 a 0 = a := by
  simp only [endpointPath, sub_zero, Euler.BoundedLipschitzFlow.Data.flow_initial]

/-- At time `T` the endpoint path is the inverse of the backward flow map at time `T`,
applied to `a`. -/
@[simp] theorem endpointPath_end (a : E) :
    endpointPath A T hT hT1 a T = (homeomorph A T hT hT1 T).symm a := by
  change (flowData A T hT hT1).flow T (T-T) a =
    (flowData A T hT hT1).flow (projIcc 0 T hT T) 0 a
  simp only [sub_self, projIcc_of_mem hT (show T ∈ Icc 0 T from ⟨hT, le_rfl⟩)]

/-- Each trajectory `endpointPath a` is continuous. -/
theorem endpointPath_continuous (a : E) : Continuous (endpointPath A T hT hT1 a) :=
  ((flowData A T hT hT1).flow_continuous_time T a).comp
    (continuous_const.sub continuous_id)

/-- At interior times the forward trajectory solves the ODE of the original field. -/
theorem endpointPath_hasDerivAt (a : E) (r : ℝ) (hr : r ∈ Ioo 0 T) :
    HasDerivAt (endpointPath A T hT hT1 a)
      (A.realField 1 zero_le_one r (endpointPath A T hT hT1 a r)) r := by
  unfold endpointPath
  have hd := ((flowData A T hT hT1).flow_hasDerivAt T (T-r) a).scomp r
    ((hasDerivAt_const r T).sub (hasDerivAt_id r))
  have hv := velocity_eq_realField A T hT hT1 (T-r)
    (show T-r ∈ Icc 0 T from ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    (endpointPath A T hT hT1 a r)
  simp only [sub_sub_cancel] at hv
  change (flowData A T hT hT1).velocity (T-r)
    ((flowData A T hT hT1).flow T (T-r) a) = _ at hv
  simpa only [Function.comp_def, zero_sub, neg_smul, one_smul, hv,
    neg_neg, endpointPath] using hd

omit [FiniteDimensional ℝ E] in
/-- Reversing time keeps a divergence-free field divergence free. -/
private theorem reverseField_divergence
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap = 0)
    (s : Icc (0 : ℝ) T) (x : E) :
    LinearMap.trace ℝ E
      (fderiv ℝ ((reverseField A T hT1).field s : E → E) x).toLinearMap = 0 := by
  have he : ((reverseField A T hT1).field s : E → E) =
      fun y ↦ -A.field (reverseTime T hT1 s) y := by rfl
  rw [he, fderiv_fun_neg]
  change LinearMap.trace ℝ E
    (-(fderiv ℝ (A.field (reverseTime T hT1 s) : E → E) x).toLinearMap) = 0
  rw [map_neg, hdiv, neg_zero]

section Measure

variable [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- For a divergence-free field each backward flow map preserves the measure. -/
theorem homeomorph_measurePreserving
    (hdiv : ∀ t x, LinearMap.trace ℝ E (fderiv ℝ (A.field t : E → E) x).toLinearMap = 0)
    (s : ℝ) : MeasurePreserving (homeomorph A T hT hT1 s) μ μ := by
  exact Euler.SmoothBanachFlow.forward_measurePreserving T hT (reverseField A T hT1)
    (reverseField_divergence A T hT1 hdiv) μ (projIcc 0 T hT s)

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
/-- The backward velocity inherits square integrability from the original field. -/
theorem velocity_memLp (hmem : ∀ t, MemLp (A.field t : E → E) 2 μ) (s : ℝ) :
    MemLp (velocity A T hT hT1 s) 2 μ := by
  have he : velocity A T hT hT1 s =
      fun x ↦ -A.field (reverseTime T hT1 (projIcc 0 T hT s)) x := by rfl
  rw [he]
  exact (hmem _).neg

omit [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
/-- The backward velocity inherits the uniform energy bound. -/
theorem velocity_energy (energy : ℝ)
    (henergy : ∀ t, (∫ x, ‖A.field t x‖ ^ 2 ∂μ) ≤ energy) (s : ℝ) :
    (∫ x, ‖velocity A T hT hT1 s x‖ ^ 2 ∂μ) ≤ energy := by cas

omit [Measure.IsAddHaarMeasure μ] in
/-- The squared speed along the flow is jointly measurable in time and initial point. -/
theorem action_joint_measurable :
    AEStronglyMeasurable
      (fun sx : ℝ × E ↦ ‖velocity A T hT hT1 sx.1
        (homeomorph A T hT hT1 sx.1 sx.2)‖ ^ 2)
      ((volume.restrict (Icc 0 T)).prod μ) := by
  exact (((velocity_joint_continuous A T hT hT1).comp
    (continuous_fst.prodMk (homeomorph_joint_continuous A T hT hT1))).norm.pow
        2).aestronglyMeasurable

end Measure

end Euler.ComparatorBridge.TruncatedBackwardFlow
