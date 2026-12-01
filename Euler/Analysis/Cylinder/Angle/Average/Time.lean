/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Average.Representative
public import Euler.Analysis.Cylinder.Time.Regularity

/-! # Angular means of continuous-time cylinder fields

For a path with a smooth translation orbit, zero L² angular mean at a time is equivalent to zero
classical angular mean of the continuous point field at every label. Averaging preserves smooth
orbits.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAngleAverage

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- Zero L² average at a time is equivalent to zero classical angular mean of the point field. -/
theorem pointField_mean_zero_iff (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) (t : K) :
    average P (p t) = 0 ↔
      ∀ y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P))) = 0 := by
  have h := average_eq_zero_iff P (sobolevPath P 3 p hp t) (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (by simpa only [sobolevPath_value] using pointField_ae P p hp t)
  simpa only [sobolevPath_value] using h

/-- The path average of a path with smooth orbit has a smooth orbit. -/
theorem pathAverage_orbit_contDiff (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (pathAverage P p)) := by
  simpa only [Function.comp_def, pathAverage_translation] using
    (pathAverage (K := K) (V := ℝ^3) P).contDiff.comp hp

end Euler.CylinderAngleAverage
