/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Sobolev.Embedding.PointEvaluation

/-!
# Joint continuity of point evaluation

Point evaluation of the continuous representative of a cylinder `H³` field is bounded
uniformly in the point, so evaluation is jointly continuous in the field and the point.
As a consequence every continuous path in `H³` has a representative that is jointly
continuous in time and space. This is how Sobolev solutions of the correction equation in
§3.6 become continuous functions on `[0, S] × ℝ³ × 𝕋`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.SobolevJointEvaluation

open Euler.LiftedGradientSpace Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation

variable (period : ℝ) [Fact (0 < period)]

/-- The point-evaluation operators have a uniform bound independent of the spatial point. -/
theorem pointEvaluation_norm_le (x : LiftDomain period) :
    ‖pointEvaluation period x‖ ≤ sobolevEmbeddingConstant period 3 :=
  (pointEvaluation period x).opNorm_le_bound
    (sobolevEmbeddingConstant_nonneg period 3) (fun u ↦ representative_bound period u x)

/-- Evaluation is jointly continuous in an `H³` field and a cylinder point. -/
private theorem pointEvaluation_joint_continuous :
    Continuous (fun p : SobolevSpace period 3 × LiftDomain period ↦
      pointEvaluation period p.2 p.1) := by
  apply continuous_prod_of_continuous_lipschitzWith _
    ⟨sobolevEmbeddingConstant period 3, sobolevEmbeddingConstant_nonneg period 3⟩
  · exact fun u ↦ representative_continuous period u
  · intro x
    exact ContinuousLinearMap.lipschitzWith_of_opNorm_le
      (f := pointEvaluation period x)
      (K := ⟨sobolevEmbeddingConstant period 3, sobolevEmbeddingConstant_nonneg period 3⟩)
      (pointEvaluation_norm_le period x)

/-- Every continuous `H³` path has a jointly continuous spatial representative. -/
theorem path_representative_joint_continuous {T : Type*} [TopologicalSpace T]
    (u : C(T, SobolevSpace period 3)) :
    Continuous (fun p : T × LiftDomain period ↦ pointEvaluation period p.2 (u p.1)) :=
  (pointEvaluation_joint_continuous period).comp
    ((u.continuous.comp continuous_fst).prodMk continuous_snd)

end Euler.SobolevJointEvaluation
