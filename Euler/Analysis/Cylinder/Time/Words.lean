/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Time.Regularity
import Euler.Analysis.Cylinder.Sobolev.Classical.WordBounds
import Euler.Analysis.Sobolev.Words.Blocks

/-! # Time derivatives of classical word derivatives

For a path with smooth orbit, each classical spatial and angular word derivative of the point field
is the representative of the corresponding derivative path, is jointly continuous, and commutes with
time differentiation on the closed interval.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.MetricTransport
  Euler.CylinderSobolevSpace Euler.CylinderSobolev Euler.SobolevWordBlocks
  Euler.LpCylinderTranslation
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Classical word derivatives of the point field are point evaluations of the derivative path. -/
private theorem pointField_word_eq_evaluation (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (n : ℕ) (w : Fin n → Fin 4) (t : K) (x : LiftDomain P) :
    iteratedFieldDerivative P w (pointField P p hp t) x =
      Euler.SobolevPointEvaluation.pointEvaluation P x
        (wordBlock P 3 n w (sobolevPath P (3+n) p hp t)) := by
  symm
  apply Euler.SobolevPointEvaluation.pointEvaluation_eq
  · exact smoothField_continuous P _
        (iteratedFieldDerivative_smooth P w _ (pointField_smooth P p hp t))
  · have he : value P (wordBlock P 3 n w (sobolevPath P (3+n) p hp t)) = strongWord P (p t) w := by
      rw [wordBlock_value]
      exact sobolev_coordinate P (3+n) (p t) (path_evaluation_smooth P p hp t)
        ⟨⟨n,by omega⟩,w⟩
    rw [he, pointField_eq_representative]
    exact strongWord_ae P (p t) (path_evaluation_smooth P p hp t) w

/-- Classical word derivatives of the point field are jointly continuous. -/
theorem pointField_word_joint_continuous (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (n : ℕ) (w : Fin n → Fin 4) :
    Continuous
    (fun z : K × LiftDomain P ↦ iteratedFieldDerivative P w (pointField P p hp z.1) z.2) := by
  let v : C(K,SobolevSpace P 3) :=
      (wordBlock P 3 n w).compLeftContinuous ℝ K (sobolevPath P (3+n) p hp)
  have h := Euler.SobolevJointEvaluation.path_representative_joint_continuous P v
  change Continuous (fun z : K × LiftDomain P ↦ Euler.SobolevPointEvaluation.pointEvaluation P z.2
    (wordBlock P 3 n w (sobolevPath P (3+n) p hp z.1))) at h
  simpa only [pointField_word_eq_evaluation] using h

end Euler.CylinderSmoothOrbit
