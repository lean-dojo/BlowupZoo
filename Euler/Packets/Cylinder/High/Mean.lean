/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Algebra.Average

public import Euler.Packets.Cylinder.Recursion.KnownForce
import Euler.Packets.Cylinder.Jets.AngularRegularity
public import Euler.Analysis.Cylinder.Angle.Average.Time

/-!
# The high forcing has zero angle mean

The high forcing of the recursion is the forcing minus its angle mean, so the angular integral
vanishes and the average of each path slice is zero, as the transverse inverse (3.29) requires.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set MeasureTheory Euler.PacketPointJets Euler.PacketProfileRecursion Euler.CylinderAngleAverage

variable {P T : ℝ} [Fact (0 < P)]

/-- A field with zero angular integrals has path slices of zero average. -/
theorem Field.average_zero_of_raw_integral {raw : VectorField} (G : Field P T raw)
    (h : ∀ (t : Icc (0 : ℝ) T) x, (∫ θ in (0 : ℝ)..P, raw (t, (x, θ))) = 0)
    (t : Icc (0 : ℝ) T) : average P (G.path t) = 0 := by
  apply (pointField_mean_zero_iff P G.path G.orbit t).mpr
  intro x
  convert h t x using 1
  apply intervalIntegral.integral_congr
  intro θ _
  exact (G.raw_eq t x θ).symm

variable {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The high forcing has zero angle mean. -/
theorem PrefixFields.highForce_mean_zero (F : PrefixFields P T p a)
    (C : CoefficientData P T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
    (newMean : Field P T (meanResult O p a).1)
    (hB : ∀ (t : Icc (0 : ℝ) T) x θ,
      (meanResult O p a).1 (t, (x, θ)) = (meanResult O p a).1 (t, (x, 0)))
    (t : Icc (0 : ℝ) T) (x : ℝ^3) :
    (∫ θ in (0 : ℝ)..P, Euler.PacketProfileRecursion.highForce O p a (t, (x, θ))) = 0 := by
  let K := F.knownForce C (by omega) hT Ct hCt pressure
  let A := SpatialJetField.fastAdvection C.normal
    (SpatialJetField.ofField O.interval newMean)
    (SpatialJetField.ofField O.interval (F.high 1 (by omega)))
  have hK : IntervalIntegrable (fun θ ↦ Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) -
      Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ))) volume 0 P := by
    simpa only [Euler.PacketProfileRecursion.meanForce, C.period_eq, Pi.sub_apply] using
      ((K.sub K.angleMean).raw_angle_continuous t x).intervalIntegrable 0 P
  have hA : IntervalIntegrable (fun θ ↦ fastAdvection (O.normal (t, (x, θ)))
      (slicedJet O.interval (meanResult O p a).1 (t, (x, θ)))
      (slicedJet O.interval (a 1).high (t, (x, θ)))) volume 0 P :=
    (A.raw_angle_continuous t x).intervalIntegrable 0 P
  change (∫ θ in (0 : ℝ)..P, (Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) -
    Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ))) -
      fastAdvection (O.normal (t, (x, θ)))
        (slicedJet O.interval (meanResult O p a).1 (t, (x, θ)))
        (slicedJet O.interval (a 1).high (t, (x, θ)))) = 0
  rw [intervalIntegral.integral_sub hK hA]
  have hm : (∫ θ in (0 : ℝ)..P, Euler.PacketProfileRecursion.knownForce O p a (t, (x, θ)) -
      Euler.PacketProfileRecursion.meanForce O p a (t, (x, θ))) = 0 := by
    simpa only [Euler.PacketProfileRecursion.meanForce, C.period_eq, Pi.sub_apply] using
      K.subtract_mean_integral t x
  rw [hm, mean_primary_integral_zero C.normal (F.high 1 (by omega)) O.interval hB t x, sub_self]

end Euler.PacketCylinderField
