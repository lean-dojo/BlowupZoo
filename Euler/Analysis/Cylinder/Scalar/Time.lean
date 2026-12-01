/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Cylinder.Cover.Descent.RetractRepresentative
public import Euler.Analysis.Cylinder.Scalar.Primitive

/-!
# Scalar representatives of cylinder paths

A scalar path with smooth orbit has a jointly continuous representative, obtained by embedding
through `e₀`, evaluating the vector representative and projecting back. This is the case
`J = scalarEmbed`, `L = scalarProject` of `Euler.CylinderRetractRepresentative.pointField`, and
the results below are the scalar forms of the results there.

## Main definitions

* `scalarPointField`: the scalar point field: the projection of the vector point field of the
  embedded path

## Main results

* `scalarPointField_smooth`: the scalar point field has smooth local lifts
* `scalarPointField_continuous`: the scalar point field is continuous at each time
* `scalarPointField_ae`: the scalar point field represents the path at each time
* `scalarPointField_eq`: any continuous scalar representative is this same jointly continuous field

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderScalarPrimitive

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.CylinderSmoothOrbit Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, CylinderL2 P ℝ))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The scalar point field: the projection of the vector point field of the embedded path. -/
def scalarPointField (t : K) (x : LiftDomain P) : ℝ :=
  scalarProject (pointField P (pathMap P scalarEmbed p)
    (pathMap_orbit_contDiff P scalarEmbed p hp) t x)

/-- The scalar point field has smooth local lifts. -/
theorem scalarPointField_smooth (t : K) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (scalarPointField P p hp t) x) :=
  Euler.CylinderRetractRepresentative.pointField_smooth P scalarEmbed scalarProject p hp t x

/-- The scalar point field is continuous at each time. -/
theorem scalarPointField_continuous (t : K) :
    Continuous (scalarPointField P p hp t) :=
  Euler.CylinderRetractRepresentative.pointField_continuous P scalarEmbed scalarProject p hp t

/-- The scalar point field represents the path at each time. -/
theorem scalarPointField_ae (t : K) :
    (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] scalarPointField P p hp t :=
  Euler.CylinderRetractRepresentative.pointField_ae P scalarEmbed scalarProject p hp
    project_embed t

/-- Any continuous scalar representative is this same jointly continuous field. -/
theorem scalarPointField_eq (t : K) (f : LiftDomain P → ℝ) (hf : Continuous f)
    (hrep : (p t : LiftDomain P → ℝ) =ᵐ[liftMeasure P] f) :
    scalarPointField P p hp t = f :=
  Euler.CylinderRetractRepresentative.pointField_eq P scalarEmbed scalarProject p hp
    project_embed t f hf hrep

end Euler.CylinderScalarPrimitive
