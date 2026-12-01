/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.High.PartBounds

public import Euler.Packets.Finite.Profile.Fields
import Euler.Packets.Finite.Bounds.AssemblyBounds
import CAS.CEGA
public import Euler.Packets.Profile.Budget.Basic

/-!
# Profile bounds for the finite velocity

The finite approximate velocity and its time derivative share the same
profile bounds: each grade, and each time derivative of a grade, has word
amplitude `3 H0^(2n)` at the high shift.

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

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketShiftArithmetic

/-- The time derivative of the zero field is zero. -/
theorem rawTimeDerivative_zero (T : ℝ) : rawTimeDerivative T 0=0 := by
  funext z
  simp [rawTimeDerivative]

namespace ProfileRegularity

variable {P T : ℝ} [Fact (0 < P)] {N : ℕ} {a : ℕ → Profile} {support : Set ℝ^3}
  (hT : 0 < T) (G : ∀ i, i ≤ N → ProfileRegularity P T hT.le support (a i))
  {S : Scales (Icc (0 : ℝ) T)} {R : ℝ}
  (hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) S R i)
  (hR : 1 ≤ R) (ha : a 0 = 0)

include hG hR ha

/-- Every velocity grade of the finite approximation has word amplitude `3
H0^(2n)`. -/
theorem velocityGrade_bound (n : ℕ) :
    (velocityGradeField hT G n).WordBound 6 R (3*S.H0^(2*n)) (highShift n) := by
  apply Field.wordBound_assembleFamily N _ _ _ _ R S.H0 hR S.H0_one_le
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          ((a 0).high+(a 0).mean) (t, (x, θ))=0 := by
        intro t x θ
        rw [ha]
        change (0 : ℝ^3)+0=0
        exact zero_add 0
      exact (Field.wordBound_of_zero ((G 0 hi).high.add (G 0 hi).mean) hz 6 R
          (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have h := hG i hi (by omega)
      have hm := (h.mean.remove_mean_profile hT.le S).mono_shift hR
        (mul_nonneg (pow_nonneg S.H0_pos.le _) zero_le_one)
        (show meanShift i ≤ highShift i by unfold meanShift highShift; omega)
      simpa only [mul_one, two_mul] using (h.high.remove_high_profile hT.le S (by omega)).add hm
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      exact (Field.wordBound_of_zero (G 0 hi).corrector
        (fun _ _ _ ↦ by rw [ha]; rfl) 6 R (highShift 0)).mono_amplitude
          (zero_le_one.trans hR) (by norm_num)
    · simpa only [mul_one] using (hG i hi (by omega)).corrector.remove_high_profile hT.le S
        (by omega)

/-- The time derivative of every velocity grade has the same word amplitude
`3 H0^(2n)` as the grade itself. -/
theorem velocityGradeDerivative_bound (n : ℕ) :
    (velocityGradeDerivativeField hT G n).WordBound 6 R (3*S.H0^(2*n)) (highShift n) := by
  apply Field.wordBound_assembleFamily N _ _ _ _ R S.H0 hR S.H0_one_le
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hf : (a 0).high+(a 0).mean=0 := by cas
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          rawTimeDerivative T ((a 0).high+(a 0).mean) (t, (x, θ))=0 := by
        intro t x θ
        rw [hf, rawTimeDerivative_zero]
        rfl
      exact (Field.wordBound_of_zero _ hz 6 R (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have h := hG i hi (by omega)
      have hm := (h.meanDerivative.remove_mean_profile hT.le S).mono_shift hR
        (mul_nonneg (pow_nonneg S.H0_pos.le _) zero_le_one)
        (show meanShift i ≤ highShift i by unfold meanShift highShift; omega)
      have hs := (h.highDerivative.remove_high_profile hT.le S (by omega)).add hm
      have hs' : ((G i hi).highDerivative.add (G i hi).meanDerivative).WordBound
          6 R (2*S.H0^(2*i)) (highShift i) := by simpa only [mul_one, two_mul] using hs
      exact hs'.of_path_eq _ rfl
  · intro i hi
    by_cases hi0 : i=0
    · subst i
      have hf : (a 0).corrector=0 := by rw [ha]; rfl
      have hz : ∀ (t : Icc (0 : ℝ) T) x θ,
          rawTimeDerivative T (a 0).corrector (t, (x, θ))=0 := by
        intro t x θ
        rw [hf, rawTimeDerivative_zero]
        rfl
      exact (Field.wordBound_of_zero _ hz 6 R (highShift 0)).mono_amplitude
        (zero_le_one.trans hR) (by norm_num)
    · have hb : (G i hi).correctorDerivative.WordBound 6 R (S.H0^(2*i)) (highShift i) := by
        simpa only [mul_one] using
          (hG i hi (by omega)).correctorDerivative.remove_high_profile hT.le S (by omega)
      exact hb.of_path_eq _ rfl

end ProfileRegularity
end Euler.PacketCylinderField
