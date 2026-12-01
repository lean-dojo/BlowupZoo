/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Mean.Path
public import Euler.Analysis.Cylinder.Mean.Representative
public import Euler.Analysis.Cylinder.Time.Regularity
public import Euler.Mean.Reconstruction.SmoothRepresentative

/-!
# Angular means of solved cylinder paths

For a path with smooth orbit, the spatial mean at each time is represented by the angular integral
of the continuous point field, has a smooth orbit, and its smooth representative is that integral.

## Main results

* `pathMean_pointField_ae`: the spatial mean at each time is represented by the angular integral of
  the point field
* `mean_slice_orbit`: the spatial mean at each time has a smooth spatial orbit
* `mean_pointField_eq`: the smooth representative of the mean is the angular integral of the point
  field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSpatialMean

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, LiftL2 P)) (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

include hp

/-- The spatial mean at each time is represented by the angular integral of the point field. -/
private theorem pathMean_pointField_ae (t : K) :
    (pathMean P p t : ℝ^3 → ℝ^3) =ᵐ[volume] rawMean P (pointField P p hp t) := by
  have h := mean_ae_rawMean P (sobolevPath P 3 p hp t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  simpa only [pathMean_apply, sobolevPath_value] using h

/-- The spatial mean at each time has a smooth spatial orbit. -/
theorem mean_slice_orbit (t : K) :
    Euler.MeanSmoothRepresentative.SmoothOrbit (pathMean P p t) := by
  have h := (ContinuousMap.evalCLM ℝ t).contDiff.comp (pathMean_orbit_contDiff P p hp)
  exact h

/-- The smooth representative of the mean is the angular integral of the point field. -/
theorem mean_pointField_eq (t : K) :
    Euler.MeanSmoothRepresentative.representative (pathMean P p t) (mean_slice_orbit P p hp t) =
      rawMean P (pointField P p hp t) := by
  apply Euler.MeanSmoothRepresentative.representative_unique
  · exact rawMean_continuous P (sobolevPath P 3 p hp t) (pointField P p hp t)
      (smoothField_continuous P _ (pointField_smooth P p hp t))
      (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  · exact pathMean_pointField_ae P p hp t

end Euler.CylinderSpatialMean
