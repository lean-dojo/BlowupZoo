/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.High.PartBounds
import Euler.Packets.Finite.Bounds.AssemblyBounds
import Euler.Packets.Finite.Bounds.FrequencyBounds

public import Euler.Packets.Profile.Step.Budget
public import Euler.Packets.Pressure.Covector
public import Euler.Packets.Grades.Forcing.RemainderBounds

/-!
# The pressure covector remainder

The finite pressure covector differs from the leading angular primary `κ ∂θ π₁ m` by a cylinder
field of order `k⁻²`. Grades zero and one of the covector reduce to zero and the angular primary.
The remaining grades obey the same word budgets as the velocity, so the bound is uniform in the
truncation length chosen by the source frequency guard.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPressure

open Set Euler.PacketPointJets Euler.PacketProfileRecursion Euler.PacketCylinderField
  Euler.PacketTimeProfile Euler.PacketShiftArithmetic Euler.PacketCoarseMajorant
  Euler.PacketFiniteFrequency Euler.FiniteGrades

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set ℝ^3}
  (hT : 0 < T) (m : ℝ^3)
  (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (K : ∀ i, i ≤ N → PressureBudget P T hT.le m (a i) S R i)

/-- The field of one covector grade assembled from the pressure budgets. -/
def covectorGradeField (i : ℕ) : Field P T (covectorGrades N m a i) :=
  Field.assembleFamily N
    (fun j ↦ pressureGradient (a j).meanPressure+angularPressure m (a j).highPressure)
    (fun j ↦ pressureGradient (a j).highPressure)
    (fun j hj ↦ (K j hj).mean.add (K j hj).angular) (fun j hj ↦ (G j hj).pressure) i

variable (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0 = 0)

include hG hR ha in
/-- Word bound `3 H0^(2i)` for covector grade `i`. -/
private theorem covectorGrade_bound (i : ℕ) :
    (covectorGradeField hT m G K i).WordBound 6 R (3*S.H0^(2*i)) (highShift i) := by
  apply Field.wordBound_assembleFamily N _ _ _ _ R S.H0 hR S.H0_one_le
  · intro j hj
    by_cases hj0 : j=0
    · subst j
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          (pressureGradient (a 0).meanPressure+angularPressure m (a 0).highPressure)
          (t, (x, θ))=0 := by
        intro t x θ
        rw [ha]
        simp [pressureGradient, angularPressure, pressureJet_zero]
      exact (Field.wordBound_of_zero ((K 0 hj).mean.add (K 0 hj).angular) hz 6 R
          (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have hm := (K j hj).mean_bound.remove_mean_profile hT.le S
      have hq := (K j hj).angular_bound.remove_high_profile hT.le S (by omega)
      simp only [mul_one] at hm hq
      have hm' := hm.mono_shift hR (pow_nonneg S.H0_pos.le _)
        (show meanShift j ≤ highShift j by unfold meanShift highShift; omega)
      change ((K j hj).mean.add (K j hj).angular).WordBound 6 R (2*S.H0^(2*j)) (highShift j)
      rw [two_mul (S.H0^(2*j))]
      exact hm'.add hq
  · intro j hj
    by_cases hj0 : j=0
    · subst j
      exact (Field.wordBound_of_zero (G 0 hj).pressure
        (fun _ _ _ ↦ by rw [ha]; simp [pressureGradient, pressureJet_zero])
        6 R (highShift 0)).mono_amplitude (zero_le_one.trans hR) (by norm_num)
    · simpa only [mul_one] using (hG j hj (by omega)).pressure.remove_high_profile hT.le S
        (by omega)

include ha in
/-- The covector grade zero vanishes. -/
private theorem covectorGrades_zero : covectorGrades N m a 0=0 := by
  apply assemble_zero
  rw [ha]
  funext z
  simp [pressureGradient, angularPressure, pressureJet_zero]

include ha in
/-- The covector grade one is the angular primary pressure. -/
private theorem covectorGrades_one (hN : 1 ≤ N) (hm : (a 1).meanPressure = 0) :
    covectorGrades N m a 1=angularPressure m (a 1).highPressure := by
  rw [covectorGrades, assemble_interior N 1 le_rfl hN]
  simp only [Nat.sub_self, hm, ha]
  funext z
  simp [pressureGradient, angularPressure, pressureJet_zero]

/-- The covector sum minus its leading angular primary term. -/
@[expose] def covectorRemainder (κ : ℝ) : VectorField :=
  fieldSum (N+1) κ (covectorGrades N m a)-κ • angularPressure m (a 1).highPressure

/-- The covector remainder as a cylinder field. -/
def covectorRemainderField (hN : 1 ≤ N) (hm : (a 1).meanPressure = 0) (κ : ℝ) :
    Field P T (covectorRemainder (N := N) (a := a) m κ) :=
  (Field.evaluateRemainder (N+1) (by omega) κ (covectorGrades N m a)
    (covectorGradeField hT m G K)).congr
      (fun _ _ _ ↦ by rw [covectorGrades_one m ha hN hm]; rfl)

include hG hR in
/-- The covector remainder is of order `k⁻²`. -/
theorem covectorRemainder_bound (hN : 1 ≤ N) (hm : (a 1).meanPressure = 0)
    {O : Operators} {C : CoefficientData P T O} (BC : CoefficientBudget C)
    (k : ℝ) (hk : 4 ≤ k) (hbase : tailBase R S.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (covectorRemainderField hT m G K ha hN hm k⁻¹).WordBound 6 (4*R)
      ((fixedVelocityGradeCost R S.H0 2+2)/k^2) 0 := by
  have hk0 : 0 < k := by linarith
  let B := tailBase R S.H0 BC.termCost N
  have hB : 0 ≤ B := tailBase_nonneg R S.H0 BC.termCost BC.termCost_nonneg N
  have hsmall : k⁻¹*B ≤ 1/2 := by
    simpa only [div_eq_mul_inv, mul_comm] using Euler.PacketTailBound.grade_ratio_le_half k B hk
        hbase
  have hz := covectorGrades_zero (N := N) m ha
  have h := Field.wordBound_evaluateRemainder N hN k⁻¹ B (fixedVelocityGradeCost R S.H0 2)
    (inv_nonneg.mpr hk0.le) hB hsmall (covectorGrades N m a) (covectorGradeField hT m G K)
    6 (4*R) (by linarith) (fun _ _ _ ↦ by rw [hz]; rfl)
    ((covectorGrade_bound hT m G K hG hR ha 2).fixed_velocity_grade (zero_le_one.trans hR)
      S.H0_pos.le)
    (fun n _ hn ↦ (covectorGrade_bound hT m G K hG hR ha n).coarse_velocity_grade
      hR S.H0_one_le BC.termCost BC.one_le_termCost N hN (by omega))
  exact (h.mono_amplitude (by linarith)
    (remainder_low_high_le k B (fixedVelocityGradeCost R S.H0 2) hk0
      (fourth_power_le_frequency k B (by linarith) hB hbase))).of_path_eq _ rfl

end Euler.PacketPressure
