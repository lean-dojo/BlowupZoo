/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Parity.Time

public import Euler.Packets.Cylinder.Parity.Jet
import Euler.Packets.Cylinder.Jets.AngularRegularity
public import Euler.Packets.Cylinder.Recursion.KnownForce

/-!
# Parity of the recursive forcing

The angle mean of an odd periodic field is odd, and grade convolutions of odd fields are odd.
With odd prefix profiles and even coefficients, the known jets, the nonlinear terms and the known
forcing of (3.36) are odd.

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

namespace Euler.PacketCylinderField.Field

open Set Euler.PacketProfileRecursion

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} (G : Field P T raw)

include G in
/-- The angle mean of an odd field is odd. -/
theorem angleMean_odd (hodd : JointOdd T raw) :
    JointOdd T (Euler.PacketProfileRecursion.angleMean P raw) := by
  intro t x θ
  have he : (fun s : ℝ ↦ raw (t, (-x, s))) = fun s : ℝ ↦ -raw (t, (x, -s)) := by
    funext s
    simpa only [neg_neg] using hodd t x (-s)
  have hs := (G.raw_periodic t x).intervalIntegral_add_eq (-P) 0
  simp only [neg_add_cancel, zero_add] at hs
  change P⁻¹ • (∫ s in (0 : ℝ)..P, raw (t, (-x, s))) =
    -(P⁻¹ • (∫ s in (0 : ℝ)..P, raw (t, (x, s))))
  rw [he, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_neg (f := fun s : ℝ ↦ raw (t, (x, s))), neg_zero, hs, smul_neg]

end Euler.PacketCylinderField.Field

end

end

section

/-! The recursive force preserves joint odd parity from its prefix data. -/

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketPointJets Euler.PacketProfileRecursion

/-- Oddness of the high, mean and corrector coefficients below grade `p`. -/
structure PrefixOdd (T : ℝ) (p : ℕ) (a : ℕ → Profile) : Prop where
  /-- The high coefficients are odd. -/
  high : ∀ i, i < p → JointOdd T (a i).high
  /-- The mean coefficients are odd. -/
  mean : ∀ i, i < p → JointOdd T (a i).mean
  /-- The correctors are odd. -/
  corrector : ∀ i, i < p → JointOdd T (a i).corrector

/-- Grade convolutions of odd fields are odd. -/
theorem JointOdd.convolution {T : ℝ} (M n : ℕ) (f : ℕ → ℕ → VectorField)
    (hf : ∀ i j, JointOdd T (f i j)) :
    JointOdd T (fun z ↦ ∑ i ∈ range (M+1), ∑ j ∈ range (M+1),
      if i+j=n then f i j z else 0) := by
  intro t x θ
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : i+j=n
  · simp only [h, ite_true, hf i j t x θ]
  · simp only [h, ite_false, neg_zero]

variable {P T : ℝ} [Fact (0 < P)] {O : Operators} {p : ℕ} {a : ℕ → Profile}

/-- The values of the known jets are odd. -/
theorem PrefixOdd.knownJet_value_odd (H : PrefixOdd T p a) (hp : 1 ≤ p) (i : ℕ) :
    JointOdd T (fun z ↦ (knownJets O p a z i).1) := by
  intro t x θ
  by_cases hi : i < p
  · by_cases hz : i = 0
    · subst i
      simp [knownJets, history, velocityJet, show (0 : ℕ) < p by omega]
    · simp only [knownJets, history, hi, ite_true, velocityJet, hz, ite_false]
      change (a i).high (t, (-x, -θ)) + (a i).mean (t, (-x, -θ)) +
        (a (i-1)).corrector (t, (-x, -θ)) =
          -((a i).high (t, (x, θ)) + (a i).mean (t, (x, θ)) + (a (i-1)).corrector (t, (x, θ)))
      rw [H.high i hi, H.mean i hi, H.corrector (i-1) (by omega), neg_add, neg_add]
  · by_cases he : i = p
    · subst i
      simpa [knownJets, history, slicedJet] using H.corrector (p-1) (by omega) t x θ
    · simp only [knownJets, history, hi, ite_false, he, Prod.fst_zero, neg_zero]

/-- The nonlinear term is odd. -/
private theorem PrefixFields.nonlinear_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (hp : 1 ≤ p)
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t, (-x, -θ)) = O.inverseFrame (t, (x, θ)))
    (hN : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t, (-x, -θ)) = O.normal (t, (x, θ))) :
    JointOdd T
        (fun z ↦ nonlinearGrade (p+1) p (O.inverseFrame z) (O.normal z) (knownJets O p a z)) := by
  have hs (i j : ℕ) := (F.knownJet O hp j).slowAdvection_odd O.inverseFrame hI
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  have ha (i j : ℕ) := (F.knownJet O hp j).fastAdvection_odd O.normal hN
    (H.knownJet_value_odd (O := O) hp i) (H.knownJet_value_odd (O := O) hp j)
  exact (JointOdd.convolution (p+1) p _ hs).add (JointOdd.convolution (p+1) (p+1) _ ha)

/-- The known forcing is odd. -/
theorem PrefixFields.knownForce_odd (F : PrefixFields P T p a) (H : PrefixOdd T p a)
    (C : CoefficientData P T O) (hp : 1 ≤ p) (hT : 0 < T)
    {corrector_t : VectorField} (Ct : Field P T corrector_t)
    (hCt : TimeDerivative hT.le
      (F.corrector (p - 1)
        (Nat.sub_lt (Nat.lt_of_succ_le hp) (Nat.zero_lt_succ 0))) Ct)
    (hpressure : JointOdd T (pressureGradient (a (p - 1)).highPressure))
    (hI : ∀ (t : Icc (0 : ℝ) T) x θ, O.inverseFrame (t, (-x, -θ)) = O.inverseFrame (t, (x, θ)))
    (hM : ∀ (t : Icc (0 : ℝ) T) x θ, O.strain (t, (-x, -θ)) = O.strain (t, (x, θ)))
    (hN : ∀ (t : Icc (0 : ℝ) T) x θ, O.normal (t, (-x, -θ)) = O.normal (t, (x, θ))) :
    JointOdd T (Euler.PacketProfileRecursion.knownForce O p a) := by
  have hC := H.corrector (p-1) (by omega)
  have ht : JointOdd T corrector_t :=
    (F.corrector (p-1) (by omega)).timeDerivative_odd Ct hT hCt hC
  have hL : JointOdd T
      (fun z ↦ linearPart (O.strain z) (slicedJet O.interval (a (p-1)).corrector z)) := by
    intro t x θ
    change (slicedJet O.interval (a (p-1)).corrector (t, (-x, -θ))).2 timeDirection +
      O.strain (t, (-x, -θ)) ((a (p-1)).corrector (t, (-x, -θ))) =
        -((slicedJet O.interval (a (p-1)).corrector (t, (x, θ))).2 timeDirection +
          O.strain (t, (x, θ)) ((a (p-1)).corrector (t, (x, θ))))
    simp only [C.interval_eq, (F.corrector (p-1) (by omega)).slicedJet_temporal hT Ct hCt,
      ht t x θ, hM t x θ, hC t x θ, map_neg, neg_add]
  have hQ : JointOdd T
      (fun z ↦ slowPressure (O.inverseFrame z) (pressureJet (a (p-1)).highPressure z)) := by
    intro t x θ
    change (O.inverseFrame (t, (-x, -θ))).adjoint
        (pressureGradient (a (p-1)).highPressure (t, (-x, -θ))) =
      -((O.inverseFrame (t, (x, θ))).adjoint (pressureGradient (a (p-1)).highPressure (t, (x, θ))))
    rw [hI, hpressure, map_neg]
  exact ((hL.add hQ).add (F.nonlinear_odd H hp hI hN)).neg

end Euler.PacketCylinderField

end

end
