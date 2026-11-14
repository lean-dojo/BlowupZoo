/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Cylinder.Parity.Forcing
import Euler.Packets.Cylinder.Recursion.MeanStep
public import Euler.Mean.Packets.Symmetry.Parity
import Euler.Packets.Cylinder.Recursion.PressureLocality

/-!
# Parity of the profile recursion

The packet is odd under `(x, θ) ↦ (-x, -θ)`: velocity coefficients are odd and pressures even.
When the inverse frame, strain and normal are even, the mean and high forcings of the recursion
are odd, and the mean inverse keeps oddness. Time derivatives of odd fields are odd.

## Main definitions

* `CoefficientEven`: the inverse frame, strain and normal are even.
* `ProfileParity`: the velocity coefficients of a profile are odd and its pressures even.

## Main results

* `PrefixFields.meanForce_odd`, `PrefixFields.highForce_odd`: the forcings of the recursion are
  odd.
* `PrefixFields.solvedMean_odd`, `PrefixFields.solvedHighForce_odd`: the mean inverse keeps
  oddness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

/-- The coefficients of the recursion are even under the reflection. -/
structure CoefficientEven (T : ℝ) (O : Operators) : Prop where
  /-- The inverse frame is even. -/
  inverse : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t, (-x, -θ)) = O.inverseFrame (t, (x, θ))
  /-- The strain is even. -/
  strain : ∀ (t : Icc (0 : ℝ) T) x θ, O.strain (t, (-x, -θ)) = O.strain (t, (x, θ))
  /-- The normal is even. -/
  normal : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t, (-x, -θ)) = O.normal (t, (x, θ))

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The mean forcing is odd. -/
theorem PrefixFields.meanForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p - 1)).highPressure)) :
    JointOdd T (Euler.PacketProfileRecursion.meanForce O p a) := by
  have hk := F.knownForce_odd H C hp hT Ct hCt hpressure E.inverse E.strain E.normal
  have hm := (F.knownForce C hp hT Ct hCt pressure).angleMean_odd hk
  simpa only [Euler.PacketProfileRecursion.meanForce, C.period_eq] using hm

/-- The high forcing is odd. -/
theorem PrefixFields.highForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (E : CoefficientEven T O) (hp : 2 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P T (pressureGradient (a (p - 1)).highPressure))
    (hpressure : JointOdd T (pressureGradient (a (p - 1)).highPressure))
    (hnewMean : JointOdd T (meanResult O p a).1) :
    JointOdd T (Euler.PacketProfileRecursion.highForce O p a) := by
  have hk := F.knownForce_odd H C (by omega) hT Ct hCt hpressure E.inverse E.strain E.normal
  have hm := F.meanForce_odd H C E (by omega) hT Ct hCt pressure hpressure
  have hB : JointOdd T (fun z ↦ (slicedJet O.interval (meanResult O p a).1 z).1) := hnewMean
  have hA : JointOdd T (fun z ↦ (slicedJet O.interval (a 1).high z).1) := H.high 1 (by omega)
  have ha := (SpatialJetField.ofField O.interval (F.high 1 (by omega))).fastAdvection_odd
    (J := slicedJet O.interval (meanResult O p a).1) O.normal E.normal hB hA
  exact (hk.sub hm).sub ha

/-- The mean coefficient solved from an odd forcing is odd. -/
private theorem PrefixFields.solvedMean_odd (M : Euler.MeanPacketProvider.Data)
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : Euler.MeanPacketProvider.EvenData M) (hp : 1 ≤ p)
    {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le (F.corrector (p - 1) (by omega)) Ct)
    (pressure : Field P M.T (pressureGradient (a (p - 1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M) :
    JointOdd M.T (meanResult O p a).1 := by
  have hf := F.meanForce_odd H C E hp M.T_pos Ct hCt pressure hpressure
  intro t x θ
  rw [meanResult, hmean]
  exact Euler.MeanPacketProvider.meanSolve_odd M hM _ ⟨F.meanForcing M C hp Ct hCt pressure⟩
    (fun s y ↦ by simpa only [neg_zero] using hf s y 0) t x θ

/-- The high forcing with the solved mean is odd. -/
theorem PrefixFields.solvedHighForce_odd (M : Euler.MeanPacketProvider.Data)
    (F : PrefixFields P M.T p a) (H : PrefixOdd M.T p a)
    (C : CoefficientData P M.T O) (E : CoefficientEven M.T O)
    (hM : Euler.MeanPacketProvider.EvenData M) (hp : 2 ≤ p)
    {corrector_t : VectorField} (Ct : Field P M.T corrector_t)
    (hCt : TimeDerivative M.T_pos.le
      (F.corrector (p - 1)
        (Nat.sub_lt (lt_of_lt_of_le (Nat.zero_lt_succ 1) hp) (Nat.zero_lt_succ 0))) Ct)
    (pressure : Field P M.T (pressureGradient (a (p - 1)).highPressure))
    (hpressure : JointOdd M.T (pressureGradient (a (p - 1)).highPressure))
    (hmean : O.meanSolve = Euler.MeanPacketProvider.meanSolve M) :
    JointOdd M.T (Euler.PacketProfileRecursion.highForce O p a) :=
  F.highForce_odd H C E hp M.T_pos Ct hCt pressure hpressure
    (F.solvedMean_odd M H C E hM (by omega) Ct hCt pressure hpressure hmean)

end Euler.PacketCylinderField

end

end

section

/-! Joint parity carried by the profile fields and their time derivatives. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketPointJets Euler.PacketProfileRecursion

/-- The velocity components are odd and the scalar pressures are even.
Pressure-gradient parity follows from scalar parity and is not independent
data for a recursive profile. -/
structure ProfileParity (T : ℝ) (a : Profile) : Prop where
  /-- The high coefficient is odd. -/
  high : JointOdd T a.high
  /-- The mean coefficient is odd. -/
  mean : JointOdd T a.mean
  /-- The corrector is odd. -/
  corrector : JointOdd T a.corrector
  /-- The high pressure is even. -/
  highPressure : ∀ (t : Icc (0 : ℝ) T) x θ, a.highPressure (t, (-x, -θ)) =
      a.highPressure (t, (x, θ))
  /-- The mean pressure is even. -/
  meanPressure : ∀ (t : Icc (0 : ℝ) T) x θ, a.meanPressure (t, (-x, -θ)) =
      a.meanPressure (t, (x, θ))

namespace ProfileParity

/-- Even scalar pressure supplies the odd gradient used in the recursion. -/
theorem pressure {T : ℝ} {a : Profile} (H : ProfileParity T a) :
    JointOdd T (pressureGradient a.highPressure) :=
  fun t ↦ pressureGradient_odd a.highPressure t (H.highPressure t)

/-- The zero profile has the parity. -/
theorem zero (T : ℝ) : ProfileParity T (0 : Profile) where
  high := JointOdd.zero T
  mean := JointOdd.zero T
  corrector := JointOdd.zero T
  highPressure _ _ _ := rfl
  meanPressure _ _ _ := rfl

/-- Parity below grade `p` gives prefix oddness. -/
theorem prefixOdd {T : ℝ} {p : ℕ} {a : ℕ → Profile}
    (H : ∀ i, i < p → ProfileParity T (a i)) : PrefixOdd T p a where
  high i hi := (H i hi).high
  mean i hi := (H i hi).mean
  corrector i hi := (H i hi).corrector

/-- Parity transports along equal time endpoints. -/
theorem changeTime {T T' : ℝ} {a : Profile} (H : ProfileParity T a) (h : T = T') :
    ProfileParity T' a := by grind

end ProfileParity

/-- Oddness transports along equal time endpoints. -/
theorem JointOdd.changeTime {T T' : ℝ} {raw : VectorField} (H : JointOdd T raw) (h : T = T') :
    JointOdd T' raw := by
  subst T'
  exact H

end Euler.PacketCylinderField

end

end
