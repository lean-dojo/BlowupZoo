/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Packets.Forcing.OrbitForcing
public import Euler.Analysis.Cylinder.Mean.Time

/-!
# Angular means as mean forcing

The mean equation in §3.5 is forced by the angle mean of the quadratic terms. The
cylinder-to-space mean is the normalized angular integral. Its translation regularity gives
smooth spatial L² jets, so the mean of a smooth cylinder path is an admissible input for the
mean provider.

## Main definitions

* `angularMeanRaw`: the angle mean of a cylinder path.
* `angularMeanForcing`: the angle mean as admissible mean forcing.

## Main results

* `angularMean_orbit`: the angle mean has a smooth translation orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.MeanPacketProvider

open Set MeasureTheory Euler.LiftedGradientSpace Euler.CylinderSmoothOrbit
  Euler.LpCylinderTranslation Euler.CylinderSpatialMean Euler.MeanTimeContinuousTranslation
  Euler.PacketProfileRecursion
open scoped ContDiff

variable (D : Data) (P : ℝ) [Fact (0 < P)]
  (p : C(Icc (0 : ℝ) D.T, LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent ↦ pathTranslate P a p))

/-- The angle mean `(1/P) ∫ f dθ` of the cylinder path, as a raw field. -/
def angularMeanRaw : VectorField := fun z ↦
  rawMean P (pointField P p hp (D.clamp z.1)) z.2.1

include hp in
/-- The angular mean of a cylinder path has a smooth spatial translation orbit. -/
theorem angularMean_orbit :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ pathTranslation D.T a (pathMean P p)) := by
  simpa only [pathTranslation, spatialPathTranslation, EulerLpTranslation.translation,
    EulerMeanSolenoidal.translation] using pathMean_orbit_contDiff P p hp

/-- The angle mean of a smooth cylinder path is admissible mean forcing. -/
def angularMeanForcing : Forcing D (angularMeanRaw D P p hp) :=
  Forcing.ofOrbitPath (pathMean P p) (angularMean_orbit D P p hp) (fun t x θ ↦ by
    simp only [angularMeanRaw, Data.clamp_coe]
    exact congrFun (mean_pointField_eq P p hp t).symm x)

/-- `angularMeanForcing` for any raw field that agrees with the angle mean on `[0, T]`. -/
def angularMeanForcingOfRaw (raw : VectorField)
    (hraw : ∀ (t : Icc (0 : ℝ) D.T) x θ,
      raw (t, (x, θ)) = pointField P p hp t (x, (θ : AddCircle P))) :
    Forcing D (fun z ↦ P⁻¹ • (∫ θ in (0 : ℝ)..P, raw (z.1,(z.2.1,θ)))) := by
  apply (angularMeanForcing D P p hp).congr
  intro t x θ
  simp only [angularMeanRaw, Data.clamp_coe, rawMean]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  exact hraw t x s

end Euler.MeanPacketProvider
