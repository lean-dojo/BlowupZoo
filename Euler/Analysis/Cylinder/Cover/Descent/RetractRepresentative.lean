/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Curl.Classical.PressureCurl
public import Euler.Analysis.Cylinder.Algebra.ConstantMap
public import Euler.Analysis.Cylinder.Time.Regularity

/-!
# Pointwise representatives for coordinate spaces in ℝ³

For a coordinate space `U` with a bounded embedding `J : U → ℝ³` and a left inverse `L`, the
continuous representative of a `U`-valued path with smooth orbit is `L` applied to the
representative of its image under `J`. This transfers H³ point evaluation, with continuity,
smoothness, uniqueness and time derivatives, to fields such as those on the two-dimensional
reference plane.

## Main definitions

* `pointField`: the continuous representative of a `U`-valued path at time `t`
* `pointPath`: the time path of the representative at a fixed point

## Main results

* `pointField_smooth`: the representative has smooth local lifts
* `pointField_continuous`: the representative is continuous at each time
* `pointField_ae`: the representative is an L² representative of the path
* `pointField_eq`: the representative equals every continuous L² representative
* `pointPath_hasDerivWithinAt`: time derivatives of paths pass to the pointwise representatives

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderRetractRepresentative

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.LpCylinderTranslation
  Euler.CylinderConstantMap Euler.VolterraConvolution Euler.MetricTransport
open scoped ContDiff

variable (P : ℝ) [Fact (0 < P)] {U : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  (J : U →L[ℝ] ℝ^3) (L : ℝ^3 →L[ℝ] U)
  {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p : C(K, CylinderL2 P U))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The continuous representative of a `U`-valued path at time `t`. -/
@[expose] def pointField (t : K) (x : LiftDomain P) : U :=
  L (Euler.CylinderSmoothOrbit.pointField P (pathMap P J p) (pathMap_orbit_contDiff P J p hp) t x)

/-- The representative has smooth local lifts. -/
theorem pointField_smooth (t : K) (x : LiftDomain P) :
    ContDiff ℝ ∞ (localFieldLift P (pointField P J L p hp t) x) :=
  L.contDiff.comp (Euler.CylinderSmoothOrbit.pointField_smooth P
    (pathMap P J p) (pathMap_orbit_contDiff P J p hp) t x)

/-- The representative is continuous at each time. -/
theorem pointField_continuous (t : K) : Continuous (pointField P J L p hp t) :=
  smoothField_continuous P _ (pointField_smooth P J L p hp t)

/-- The time path of the representative at a fixed point. -/
@[expose] def pointPath (x : LiftDomain P) : C(K,U) :=
  ⟨fun t ↦ pointField P J L p hp t x,
    L.continuous.comp ((Euler.SobolevPointEvaluation.pointEvaluation P x).continuous.comp
      (Euler.CylinderSmoothOrbit.sobolevPath P 3 (pathMap P J p)
        (pathMap_orbit_contDiff P J p hp)).continuous)⟩

/-- The representative is an L² representative of the path. -/
theorem pointField_ae (hL : ∀ v : U, L (J v) = v) (t : K) :
    p t =ᵐ[liftMeasure P] pointField P J L p hp t := by
  filter_upwards [map_ae P J (p t),Euler.CylinderSmoothOrbit.pointField_ae P
    (pathMap P J p) (pathMap_orbit_contDiff P J p hp) t] with x hm he
  change (map P J (p t)) x = _ at he
  change p t x = L _
  rw [← he,hm,hL]

/-- The representative equals every continuous L² representative. -/
theorem pointField_eq (hL : ∀ v : U, L (J v) = v) (t : K)
    (f : LiftDomain P → U) (hf : Continuous f) (hrep : p t =ᵐ[liftMeasure P] f) :
    pointField P J L p hp t = f :=
  Measure.eq_of_ae_eq ((pointField_ae P J L p hp hL t).symm.trans hrep)
    (pointField_continuous P J L p hp t) hf

section Time

variable (T : ℝ) (hT : 0 ≤ T)
  (p q : C(Icc (0 : ℝ) T, CylinderL2 P U))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a q))
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT p) (q t) (Icc (0 : ℝ) T) t)

include hd in
/-- Time derivatives of paths pass to the pointwise representatives. -/
theorem pointPath_hasDerivWithinAt (x : LiftDomain P) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (pointPath P J L p hp x))
      (pointPath P J L q hq x t) (Icc (0 : ℝ) T) t := by
  have hdJ (s : Icc (0 : ℝ) T) :
      HasDerivWithinAt (extendPath T hT (pathMap P J p)) (pathMap P J q s)
        (Icc (0 : ℝ) T) s :=
    (map P J).hasFDerivAt.comp_hasDerivWithinAt (s : ℝ) (hd s)
  exact L.hasFDerivAt.comp_hasDerivWithinAt (t : ℝ)
    (Euler.CylinderSmoothOrbit.pointField_hasDerivWithinAt P T hT
      (pathMap P J p) (pathMap P J q) (pathMap_orbit_contDiff P J p hp)
      (pathMap_orbit_contDiff P J q hq) hdJ t x)

end Time
end Euler.CylinderRetractRepresentative
