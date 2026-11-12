/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.Flow.Banach
public import Euler.Analysis.Linear.Fundamental.Path

/-!
# The invertible Jacobian of the constructed nonlinear flow

Differentiating the path-space equation identifies its derivative with
the homogeneous linear evolution. The already constructed inverse
flow is therefore differentiable and smooth; its derivative is the
inverse fundamental operator, without an independent inverse assumption.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

open scoped ContDiff Topology

namespace Euler.SmoothBanachFlow

open Set Euler.LinearDuhamel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (T : ℝ) (hT : 0 ≤ T) (A : SmoothTimeField (Icc (0 : ℝ) T) E E)

/-- The linear evolution `J̇ = DA(t, Φ) J` along the trajectory of `x`. -/
@[expose] def jacobianEvolution (x : E) :
    Evolution T hT (A.derivative.superposition (pathFamily T hT A x)) :=
  constructedEvolution T hT (A.derivative.superposition (pathFamily T hT A x))

/-- The Volterra operator maps the initial-value solution to the constant path. -/
private theorem volterra_initialOperator {B : C(Icc (0 : ℝ) T, E →L[ℝ] E)}
    (U : Evolution T hT B) (v : E) :
    volterraOperator T hT B (U.initialOperator v) =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) v := by
  have h := U.solution_integral 0 v
  rw [U.solution_eq_operators, map_zero, add_zero, add_zero] at h
  exact sub_eq_iff_eq_add.mpr h

/-- The derivative of the trajectory map is the initial-value solution operator of the
linearized equation. -/
private theorem pathFamily_fderiv (x : E) :
    fderiv ℝ (pathFamily T hT A) x = (jacobianEvolution T hT A x).initialOperator := by
  have hp := ((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt
  have hc := (pathOperator_hasFDerivAt T hT A (pathFamily T hT A x)).comp x hp
  have he : (pathOperator T hT A) ∘ pathFamily T hT A =
      (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T)) :=
    funext (pathOperator_pathFamily T hT A)
  rw [he] at hc
  have hconst := ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ)
    (E := E) (F := C(Icc (0 : ℝ) T, E)) (x := x)
    (ContinuousLinearMap.const ℝ (Icc (0 : ℝ) T))
  have hD := hc.unique hconst
  apply ContinuousLinearMap.ext
  intro v
  apply (jacobianEvolution T hT A x).volterraOperator_injective
  rw [volterra_initialOperator]
  exact congrArg (fun L : E →L[ℝ] C(Icc (0 : ℝ) T, E) ↦ L v) hD

/-- The backward Jacobian evolution is the identity at time zero. -/
private theorem jacobianEvolution_backward_initial (x : E) :
    (jacobianEvolution T hT A x).backward ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ E := by
  have h := (jacobianEvolution T hT A x).backward_forward ⟨0, le_rfl, hT⟩
  simpa only [jacobianEvolution, constructedEvolution_initial, ContinuousLinearMap.comp_id] using h

/-- Evaluating the initial-value solution at `t` gives the forward Jacobian. -/
private theorem initialOperator_evaluation (x : E) (t : Icc (0 : ℝ) T) :
    (ContinuousMap.evalCLM ℝ t).comp (jacobianEvolution T hT A x).initialOperator =
      (jacobianEvolution T hT A x).forward t := by
  apply ContinuousLinearMap.ext
  intro v
  change (jacobianEvolution T hT A x).forward t
    ((jacobianEvolution T hT A x).backward ⟨0, le_rfl, hT⟩ v) = _
  rw [jacobianEvolution_backward_initial, ContinuousLinearMap.id_apply]

/-- The flow at time `t` has label derivative the forward Jacobian. -/
theorem forward_hasFDerivAt_label (t : Icc (0 : ℝ) T) (x : E) :
    HasFDerivAt (fun y ↦ (flowData T hT A).forward t y)
      ((jacobianEvolution T hT A x).forward t) x := by
  have h := (ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp x
    (((pathFamily_contDiff T hT A).differentiable (by simp) x).hasFDerivAt)
  rw [pathFamily_fderiv, initialOperator_evaluation] at h
  exact h

/-- The label derivative of the flow is the forward Jacobian. -/
theorem forward_fderiv (t : Icc (0 : ℝ) T) (x : E) :
    fderiv ℝ (fun y ↦ (flowData T hT A).forward t y) x =
      (jacobianEvolution T hT A x).forward t :=
  (forward_hasFDerivAt_label T hT A t x).fderiv

end Euler.SmoothBanachFlow
