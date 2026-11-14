/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.Profiles.Natural.Profile
import NavierStokes.Profiles.Similarity.Coordinates
import NavierStokes.Profiles.Axis.Regularity.Axisymmetric.Fields
import NavierStokes.Analysis.Smooth.Families.ParameterIntegral
import NavierStokes.Analysis.Calculus.BlowupImplication

/-!
# Similarity coordinates of the natural core

The natural axis profile of Appendix B.3 is a pair of similarity profiles in `(X, η)`. It is read
at a spacetime point through the similarity scale `Q` and angle `η` with backward time `1 - t`. On
the plane `z = 0` the scale is the backward time and the angle vanishes.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Interval BigOperators

namespace NavierStokes.NaturalCore

open ProblemStatement AxisymmetricFields

/-- The similarity scale `Q` at a spacetime profile point, with backward time `1 - t`. -/
noncomputable def physicalQ (h : ℝ) (p : ProfilePoint) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (1 - p.1, p.2.2)

/-- The similarity angle `η` at a spacetime profile point. -/
noncomputable def physicalEta (h : ℝ) (p : ProfilePoint) : ℝ :=
  SimilarityCoordinates.coordinateEta (2 * h) (1 - p.1, p.2.2)

/-- On the plane `z = 0` the similarity scale is the backward time `1 - t`. -/
theorem physicalQ_at_zero_z {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    {t : ℝ} (ht : t < 1) (s : ℝ) : physicalQ h (t, (s, 0)) = 1 - t := by
  apply (SimilarityCoordinates.eq_coordinateQ (by linarith) (by linarith)
    (p := (1 - t, 0)) (sub_pos.mpr ht) (sub_pos.mpr ht) ?_).symm
  simp [SimilarityCoordinates.forwardScalar]

/-- On the plane `z = 0` the similarity angle vanishes. -/
theorem physicalEta_at_zero_z (h t s : ℝ) : physicalEta h (t, (s, 0)) = 0 := by
  simp [physicalEta, SimilarityCoordinates.coordinateEta]

end NavierStokes.NaturalCore
