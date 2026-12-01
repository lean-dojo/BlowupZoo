/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Angle.Representative
public import Euler.Analysis.Cylinder.Angle.WordBounds
public import Euler.Analysis.Cylinder.Time.Regularity

/-!
# Time dependence of the angular primitive

The L² angular primitive commutes with mixed translations, so it preserves smooth orbits and acts on
Sobolev paths. For mean-zero paths its point field is the classical mean-zero primitive at every
time, and it commutes with time differentiation.

## Main results

* `pathPrimitive_translation`: the path primitive commutes with mixed path translations
* `pathPrimitive_orbit_contDiff`: the path primitive preserves smooth orbits
* `primitive_sobolevPath`: the Sobolev path of the primitive is the Sobolev primitive of the Sobolev
  path
* `pointField_primitive_formula`: the representative of the time-dependent L² primitive is the same
  explicit angular integral
* `pathPrimitive_time_derivative`: the path primitive commutes with time differentiation on `[0, T]`

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderAnglePrimitive

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSobolevSpace
  Euler.CylinderSmoothOrbit Euler.LpCylinderTranslation Euler.MetricTransport
  Euler.VolterraConvolution
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)]
  {K : Type*} [TopologicalSpace K] [CompactSpace K]

omit [CompactSpace K] in
/-- The path primitive commutes with mixed path translations. -/
theorem pathPrimitive_translation (p : C(K, LiftL2 P)) (a : LiftTangent) :
    pathPrimitive P (pathTranslate P a p) = pathTranslate P a (pathPrimitive P p) := by
  apply ContinuousMap.ext
  intro t
  exact primitive_mixed_translation P a (p t)

/-- The path primitive preserves smooth orbits. -/
theorem pathPrimitive_orbit_contDiff (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) :
    ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a (pathPrimitive P p)) := by
  simpa only [Function.comp_def, pathPrimitive_translation] using
    (pathPrimitive (K := K) P).contDiff.comp hp

/-- The Sobolev path of the primitive is the Sobolev primitive of the Sobolev path. -/
private theorem primitive_sobolevPath (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p)) (q : ℕ) (t : K) :
    sobolevPath P q (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t =
      sobolevPrimitive P q (sobolevPath P q p hp t) := by
  apply value_injective P
  change value P (sobolevPath P q (pathPrimitive P p) _ t) =
    primitive P (value P (sobolevPath P q p hp t))
  rw [sobolevPath_value, sobolevPath_value]
  rfl

/-- The representative of the time-dependent L² primitive is the same explicit angular integral. -/
theorem pointField_primitive_formula (p : C(K, LiftL2 P))
    (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
    (hmean : ∀ t y, (∫ s in (0 : ℝ)..P, pointField P p hp t (y,(s : AddCircle P)))=0)
    (t : K) (y : ℝ^3) (θ : ℝ) :
    pointField P (pathPrimitive P p) (pathPrimitive_orbit_contDiff P p hp) t (y,(θ : AddCircle P)) =
      Euler.AngleMeanZeroPrimitive.primitive P
        (fun s ↦ pointField P p hp t (y,(s : AddCircle P))) θ := by
  unfold pointField
  rw [primitive_sobolevPath P p hp 3 t]
  apply pointEvaluation_primitive_classical P (sobolevPath P 3 p hp t)
    (pointField P p hp t)
    (smoothField_continuous P _ (pointField_smooth P p hp t))
  · simpa only [sobolevPath_value] using pointField_ae P p hp t
  · exact hmean t

section Time

variable (T : ℝ) (hT : 0 ≤ T) (p f : C(Icc (0 : ℝ) T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hf : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a f))
  (hd : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt (extendPath T hT p) (f t) (Icc (0 : ℝ) T) t)

include hd in
/-- The path primitive commutes with time differentiation on `[0, T]`. -/
theorem pathPrimitive_time_derivative (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (pathPrimitive P p)) (pathPrimitive P f t)
      (Icc (0 : ℝ) T) t :=
  primitive_hasDerivWithinAt P _ t (extendPath T hT p) (f t) (hd t)

end Time
end Euler.CylinderAnglePrimitive
