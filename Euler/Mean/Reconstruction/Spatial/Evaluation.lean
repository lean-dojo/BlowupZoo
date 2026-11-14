/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Sobolev.Orbit

/-!
# Evaluation of reconstructed fields

Point evaluation of the smooth representative is bounded by a finite Sobolev norm of the orbit,
and the reconstructed fields are jointly continuous. The cylinder lift of a spatial field agrees
almost everywhere with its representative.

## Main results

* `pointEvaluation_ordinary`: Sobolev evaluation is evaluation of the representative.
* `representative_bound`: the Sobolev embedding bound for point values.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanSmoothRepresentative

open MeasureTheory EulerMeanSolenoidal Euler.MeanOrdinaryLift Euler.LiftedGradientSpace
  Euler.CylinderSobolevSpace Euler.SobolevPointEvaluation
open scoped ContDiff

/-- The cylinder lift of a field agrees almost everywhere with its representative. -/
private theorem ordinaryLift_representative_ae (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) :
    (ordinaryLift u : LiftDomain 1 → ℝ^3) =ᵐ[liftMeasure 1]
      fun x ↦ representative u hu x.1 :=
  (ordinaryLift_ae u).trans
    (ordinaryProjection_measurePreserving.quasiMeasurePreserving.ae (representative_ae u hu))

/-- Sobolev point evaluation at `(x, 0)` is the value of the smooth representative at `x`. -/
theorem pointEvaluation_ordinary (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (x : ℝ^3) :
    pointEvaluation 1 (x, 0) (ordinarySobolev 3 u hu) = representative u hu x := by
  apply pointEvaluation_eq 1 (x, 0) (ordinarySobolev 3 u hu)
    (fun p : LiftDomain 1 ↦ representative u hu p.1)
    ((representative_smooth u hu).continuous.comp continuous_fst)
  rw [ordinarySobolev_value]
  exact ordinaryLift_representative_ae u hu

/-- Sobolev embedding: point values are bounded by the L² norms of the first three derivatives,
uniformly in the point. -/
theorem representative_bound (u : EulerMeanSolenoidal.L2) (hu : SmoothOrbit u) (x : ℝ^3) :
    ‖representative u hu x‖ ≤ sobolevEmbeddingConstant 1 3 *
      ∑ n ∈ Finset.range 4,
        ‖iteratedFDeriv ℝ n (fun a : ℝ^3 ↦ EulerMeanSolenoidal.translation a u) 0‖ := by
  have H := Euler.SobolevPointEvaluation.representative_bound 1 (ordinarySobolev 3 u hu) (x, 0)
  change ‖pointEvaluation 1 (x, 0) (ordinarySobolev 3 u hu)‖ ≤
    sobolevEmbeddingConstant 1 3 * ‖ordinarySobolev 3 u hu‖ at H
  rw [pointEvaluation_ordinary] at H
  exact H.trans (mul_le_mul_of_nonneg_left (ordinarySobolev_norm_le 3 u hu)
    (sobolevEmbeddingConstant_nonneg 1 3))

end Euler.MeanSmoothRepresentative
