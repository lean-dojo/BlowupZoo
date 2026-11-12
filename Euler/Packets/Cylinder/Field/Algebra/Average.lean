/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Field.Algebra.Basic
public import Euler.Mean.Packets.Forcing.AngularForcing
import Euler.Analysis.Cylinder.Angle.Average.Time

/-!
# Angular averages of field witnesses

The angular mean of a field witness is again a witness, with path the average of the path over
the circle. The high part `raw - ⟨raw⟩θ` and the mean forcing of the mean inverse follow.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the angle mean `f̄_p` of (3.36), the forcing of the mean equation (3.37).
-/

public section

noncomputable section

namespace Euler.PacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap Euler.CylinderSmoothOrbit Euler.MetricTransport
  Euler.CylinderAngleAverage Euler.CylinderSpatialMean Euler.PacketProfileRecursion
open scoped ContDiff

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField}

/-- The angle mean of a field witness: its path is the average of the path over the circle, and
its raw field is the angular integral of the raw field. -/
@[expose]
def angleMean (G : Field P T raw) : Field P T (Euler.PacketProfileRecursion.angleMean P raw) :=
  ofLifted (pathAverage P G.path) (by exact pathAverage_orbit_contDiff P G.path G.orbit)
    (fun t x ↦ rawMean P (pointField P G.path G.orbit t) x.1)
    (fun t ↦ (rawMean_continuous P (sobolevPath P 3 G.path G.orbit t)
      (pointField P G.path G.orbit t)
      (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
      (by simpa only [sobolevPath_value] using pointField_ae P G.path G.orbit t)).comp
        continuous_fst)
    (fun t ↦ by
      have h := average_ae_rawMean P (sobolevPath P 3 G.path G.orbit t)
        (pointField P G.path G.orbit t)
        (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t))
        (by simpa only [sobolevPath_value] using pointField_ae P G.path G.orbit t)
      simpa only [sobolevPath_value, pathAverage_apply] using h)
    (fun t x θ ↦ by
      change P⁻¹ • (∫ s in (0 : ℝ)..P, raw (t, (x, s))) =
        P⁻¹ • (∫ s in (0 : ℝ)..P, pointField P G.path G.orbit t (x, (s : AddCircle P)))
      congr 1
      apply intervalIntegral.integral_congr
      intro s _
      exact G.raw_eq t x s)

/-- The high part `raw - ⟨raw⟩θ` of a field witness. -/
@[expose]
def highPart (G : Field P T raw) : Field P T (raw-Euler.PacketProfileRecursion.angleMean P raw) :=
  G.sub G.angleMean

/-- The path of the angular mean is the averaged path. -/
@[simp] theorem angleMean_path (G : Field P T raw) :
    G.angleMean.path = pathAverage P G.path := by rfl

/-- The angle mean of a field witness as a forcing of the mean inverse of `D`. -/
def meanForcing (D : Euler.MeanPacketProvider.Data) {raw : VectorField}
    (G : Field P D.T raw) :
    Euler.MeanPacketProvider.Forcing D (Euler.PacketProfileRecursion.angleMean P raw) :=
  Euler.MeanPacketProvider.angularMeanForcingOfRaw D P G.path G.orbit raw G.raw_eq

end Euler.PacketCylinderField.Field
