/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Recursion.RecursiveAdmissibility
import Euler.Packets.Field.Sliced.Assembly

/-!
# Regularity and locality of a profile

Each profile of the recursion carries its coefficients as packet fields, their time derivatives
on the closed interval, support in a fixed spatial set `S`, and angle independence of the mean.
`ProfileRegularity` records these witnesses. It is closed under equality of profiles and holds
for the zero profile, and a family of witnesses below grade `p` gives the prefix fields and
prefix locality used by the next recursion step.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)]

/-- Vanishing outside `S` transports across equal time endpoints. -/
theorem raw_zero_changeTime {raw : VectorField} {T' : ℝ} (h : T = T') (S : Set ℝ^3)
    (hs : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0) :
    ∀ (t : Icc (0 : ℝ) T') x, x ∉ S → ∀ θ : ℝ, raw (t, (x, θ)) = 0 := by
  subst T'
  exact hs

/-- Regularity, time-derivative and locality witnesses for one profile. -/
structure ProfileRegularity (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
    (S : Set ℝ^3) (a : Profile) where
  /-- The high coefficient as a packet field. -/
  high : Field P T a.high
  /-- The mean coefficient as a packet field. -/
  mean : Field P T a.mean
  /-- The corrector as a packet field. -/
  corrector : Field P T a.corrector
  /-- The gradient of the high pressure as a packet field. -/
  pressure : Field P T (pressureGradient a.highPressure)
  /-- The time derivative of the high coefficient. -/
  highT : VectorField
  /-- The time derivative of the mean coefficient. -/
  meanT : VectorField
  /-- The time derivative of the corrector. -/
  correctorT : VectorField
  /-- The time derivative of the high coefficient as a packet field. -/
  highDerivative : Field P T highT
  /-- The time derivative of the mean coefficient as a packet field. -/
  meanDerivative : Field P T meanT
  /-- The time derivative of the corrector as a packet field. -/
  correctorDerivative : Field P T correctorT
  /-- `highT` is the time derivative of the high coefficient. -/
  high_time : TimeDerivative hT high highDerivative
  /-- `meanT` is the time derivative of the mean coefficient. -/
  mean_time : TimeDerivative hT mean meanDerivative
  /-- `correctorT` is the time derivative of the corrector. -/
  corrector_time : TimeDerivative hT corrector correctorDerivative
  /-- The high coefficient vanishes outside `S`. -/
  high_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, a.high (t, (x, θ)) = 0
  /-- The corrector vanishes outside `S`. -/
  corrector_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ, a.corrector (t, (x, θ)) = 0
  /-- The high pressure gradient vanishes outside `S`. -/
  pressure_zero : ∀ (t : Icc (0 : ℝ) T) x, x ∉ S → ∀ θ : ℝ,
    pressureGradient a.highPressure (t, (x, θ)) = 0
  /-- The mean coefficient does not depend on the angle. -/
  mean_angle : ∀ (t : Icc (0 : ℝ) T) x θ, a.mean (t, (x, θ)) = a.mean (t, (x, 0))

namespace ProfileRegularity

variable {hT : 0 ≤ T} {S : Set ℝ^3} {a b : Profile}

/-- Transport of regularity witnesses along an equality of profiles. -/
def congr (G : ProfileRegularity P T hT S a) (h : a = b) : ProfileRegularity P T hT S b := h ▸ G

/-- The regularity witnesses of the zero profile. -/
def zero (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T) (S : Set ℝ^3) :
    ProfileRegularity P T hT S (0 : Profile) where
  high := Field.zero P T
  mean := Field.zero P T
  corrector := Field.zero P T
  pressure := (Field.zero P T).congr (fun t x θ ↦ by
    change pressureGradient (0 : ScalarField) (t, (x, θ)) = 0
    simp [pressureGradient, pressureJet_zero])
  highT := 0
  meanT := 0
  correctorT := 0
  highDerivative := Field.zero P T
  meanDerivative := Field.zero P T
  correctorDerivative := Field.zero P T
  high_time := Field.zero_time hT
  mean_time := Field.zero_time hT
  corrector_time := Field.zero_time hT
  high_zero _ _ _ _ := rfl
  corrector_zero _ _ _ _ := rfl
  pressure_zero t x _ θ := by
    change pressureGradient (0 : ScalarField) (t, (x, θ)) = 0
    simp [pressureGradient, pressureJet_zero]
  mean_angle _ _ _ := rfl

/-- The prefix fields assembled from witnesses below grade `p`. -/
@[expose] def prefixFields {p : ℕ} {a : ℕ → Profile}
    (G : ∀ i, i < p → ProfileRegularity P T hT S (a i)) : PrefixFields P T p a where
  high i hi := (G i hi).high
  mean i hi := (G i hi).mean
  corrector i hi := (G i hi).corrector

/-- The prefix locality assembled from witnesses below grade `p`. -/
theorem prefixLocality {p : ℕ} {a : ℕ → Profile}
    (G : ∀ i, i < p → ProfileRegularity P T hT S (a i)) : PrefixLocality T p a S where
  high_zero i hi := (G i hi).high_zero
  corrector_zero i hi := (G i hi).corrector_zero
  mean_angle i hi := (G i hi).mean_angle

end ProfileRegularity
end Euler.PacketCylinderField
