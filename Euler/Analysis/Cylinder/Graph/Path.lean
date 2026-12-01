/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Mollification.Mollifier.Uniform
public import Euler.Analysis.Cylinder.Graph.Realization

/-!
# Continuous paths on a phase graph

Restriction to a fixed continuous phase graph maps a continuous cylinder path, with continuous
angular derivative, to a continuous path in spatial L². The proof applies the uniform trace estimate
to differences.

## Main definitions

* `graphPathValue`: the graph restriction of the path at time `t`
* `graphPath`: the graph restriction as a continuous path in spatial L²

## Main results

* `graphPathValue_ae`: the graph restriction is represented by the field on the graph
* `graphPathValue_continuous`: the graph restriction is continuous in time

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderGraphTrace

open Set MeasureTheory Filter Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.TransportDerivatives
open scoped ContDiff Topology

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K]
  (u v : C(K, LiftL2 P)) (f : K → LiftDomain P → ℝ^3)
  (hf : ∀ t x, ContDiff ℝ ∞ (localFieldLift P (f t) x))
  (hu : ∀ t, (u t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P] f t)
  (hv : ∀ t, (v t : LiftDomain P → ℝ^3) =ᵐ[liftMeasure P]
    fieldDerivative P (0, 1) (f t))
  (θ : ℝ^3 → AddCircle P) (hθ : Continuous θ)

/-- The graph restriction of the path at time `t`. -/
@[expose] def graphPathValue (t : K) : Lp (ℝ^3) 2 (volume : Measure (ℝ^3)) :=
  graphRealization P (f t) (hf t) (u t) (v t) (hu t) (hv t) θ hθ

/-- The graph restriction is represented by the field on the graph. -/
theorem graphPathValue_ae (t : K) :
    (graphPathValue P u v f hf hu hv θ hθ t : ℝ^3 → ℝ^3) =ᵐ[volume]
      fun x ↦ f t (x,θ x) :=
  graphRealization_ae P (f t) (hf t) (u t) (v t) (hu t) (hv t) θ hθ

/-- Trace estimate for differences of graph restrictions. -/
private theorem graphPathValue_sub_norm_sq_le (t s : K) :
    ‖graphPathValue P u v f hf hu hv θ hθ t-
      graphPathValue P u v f hf hu hv θ hθ s‖^2 ≤
      (2/P)*‖u t-u s‖^2+(2*P)*‖v t-v s‖^2 := by
  refine graph_norm_sq_le P (fun x ↦ f t x-f s x)
    (fun x ↦ (hf t x).sub (hf s x)) (u t-u s) (v t-v s) ?_ ?_ θ hθ _ ?_
  · filter_upwards [Lp.coeFn_sub (u t) (u s),hu t,hu s] with x hs ht hu
    exact hs.trans (congrArg₂ (·-·) ht hu)
  · filter_upwards [Lp.coeFn_sub (v t) (v s),hv t,hv s] with x hs ht hu
    exact hs.trans ((congrArg₂ (·-·) ht hu).trans
      (Euler.MollifierUniform.fieldDerivative_sub P (0,1) (f t) (f s) (hf t) (hf s) x).symm)
  · filter_upwards [Lp.coeFn_sub
      (graphPathValue P u v f hf hu hv θ hθ t)
      (graphPathValue P u v f hf hu hv θ hθ s),
      graphPathValue_ae P u v f hf hu hv θ hθ t,
      graphPathValue_ae P u v f hf hu hv θ hθ s] with x hs ht hu
    exact hs.trans (congrArg₂ (·-·) ht hu)

/-- The graph restriction is continuous in time. -/
theorem graphPathValue_continuous :
    Continuous (graphPathValue P u v f hf hu hv θ hθ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun s ↦ (2/P)*‖u s-u t‖^2+(2*P)*‖v s-v t‖^2)
      (𝓝 t) (𝓝 (0 : ℝ)) := by
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      mul_zero,add_zero] using
      ((((u.continuous.tendsto t).sub_const (u t)).norm.pow 2).const_mul (2/P)).add
        ((((v.continuous.tendsto t).sub_const (v t)).norm.pow 2).const_mul (2*P))
  have hsq := squeeze_zero
    (fun s ↦ sq_nonneg ‖graphPathValue P u v f hf hu hv θ hθ s-
      graphPathValue P u v f hf hu hv θ hθ t‖)
    (fun s ↦ graphPathValue_sub_norm_sq_le P u v f hf hu hv θ hθ s t) hlim
  have hr := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def,Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using hr

/-- The graph restriction as a continuous path in spatial L². -/
@[expose] def graphPath : C(K,Lp (ℝ^3) 2 (volume : Measure (ℝ^3))) :=
  ⟨graphPathValue P u v f hf hu hv θ hθ,
    graphPathValue_continuous P u v f hf hu hv θ hθ⟩

end Euler.CylinderGraphTrace
