/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Analysis.Cylinder.Scalar.Time
public import Euler.Analysis.Cylinder.Time.Regularity

/-! # Equal slices have equal representatives

If two paths with smooth orbits agree at some times as L² fields, their continuous representatives
agree everywhere at those times.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderSmoothOrbit

open MeasureTheory Euler.LiftedGradientSpace Euler.LpCylinderTranslation Euler.MetricTransport
  Euler.CylinderScalarPrimitive
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K L : Type*} [TopologicalSpace K] [CompactSpace K]
  [TopologicalSpace L] [CompactSpace L]

/-- Equal L² slices have equal vector representatives. -/
theorem pointField_eq_of_slice_eq (p : C(K, LiftL2 P)) (q : C(L, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p))
    (hq : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a q))
    (t : K) (s : L) (he : p t = q s) : pointField P p hp t = pointField P q hq s := by
  have h := pointField_ae P p hp t
  rw [he] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (pointField_ae P q hq s))
    (smoothField_continuous P _ (pointField_smooth P p hp t))
    (smoothField_continuous P _ (pointField_smooth P q hq s))

/-- Equal L² slices have equal scalar representatives. -/
theorem scalarPointField_eq_of_slice_eq (p : C(K, CylinderL2 P ℝ)) (q : C(L, CylinderL2 P ℝ))
    (hp : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a p))
    (hq : ContDiff ℝ ∞ (fun a ↦ pathTranslate P a q))
    (t : K) (s : L) (he : p t = q s) : scalarPointField P p hp t = scalarPointField P q hq s := by
  have h := scalarPointField_ae P p hp t
  rw [he] at h
  exact Measure.eq_of_ae_eq (h.symm.trans (scalarPointField_ae P q hq s))
    (scalarPointField_continuous P p hp t) (scalarPointField_continuous P q hq s)

end Euler.CylinderSmoothOrbit
