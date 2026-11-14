/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Profile.CoarseBounds

public import Euler.Packets.Finite.Profile.Bounds
public import Euler.Packets.Tail.Base

/-!
# Coarse bounds for the velocity grades

A velocity grade `n` has a word bound with amplitude `3H^(2n)` and a
derivative shift `s = highShift n`. Splitting `(n+s)! ≤ 2^(n+s) n! s!`
removes the shift at radius `4R` and costs `(4R)^s (s!)²` in the amplitude. Low grades keep this
fixed polynomial cost. For grades up to `2N + 2` the same bound is also absorbed
into the power `tailBase^(n+1)` of the common tail base from `Tail/Base`.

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

open Euler.PacketProfileRecursion Euler.PacketShiftArithmetic Euler.PacketCoarseMajorant
  Euler.Gevrey

/-- The fixed cost `3 H^(2n) (4R)^s (s!)²` of velocity grade `n`, with `s =
highShift n` the derivative shift moved into the amplitude. -/
@[expose] def fixedVelocityGradeCost (R H : ℝ) (n : ℕ) : ℝ :=
  (3*H^(2*n))*((4*R)^(highShift n)*((highShift n).factorial : ℝ)^2)

/-- The fixed velocity grade cost is nonnegative. -/
theorem fixedVelocityGradeCost_nonneg (R H : ℝ) (hR : 0 ≤ R) (n : ℕ) :
    0 ≤ fixedVelocityGradeCost R H n := by
  unfold fixedVelocityGradeCost
  rw [pow_mul H 2 n]
  positivity

namespace Field

variable {P T : ℝ} [Fact (0 < P)] {raw : VectorField} {G : Field P T raw}
  {q d n : ℕ} {R A H : ℝ}

/-- A word bound with shift `d` becomes an unshifted word bound at radius
`4R`, paying `(4R)^d (d!)²` in the amplitude. -/
private theorem WordBound.split_fixed_shift (hG : G.WordBound q R A d) (hR : 0 ≤ R) (hA : 0 ≤ A) :
    G.WordBound q (4*R) (A*((4*R)^d*(d.factorial : ℝ)^2)) 0 := by
  intro j
  exact (hG j).trans ((mul_le_mul_of_nonneg_left (majorant_coarse_split R hR d j) hA).trans_eq
    (by ring))

/-- Velocity grade `n` has an unshifted word bound at radius `4R` with its
fixed grade cost. -/
theorem WordBound.fixed_velocity_grade (hG : G.WordBound q R (3 * H ^ (2 * n)) (highShift n))
    (hR : 0 ≤ R) (hH : 0 ≤ H) :
    G.WordBound q (4*R) (fixedVelocityGradeCost R H n) 0 :=
  hG.split_fixed_shift hR (mul_nonneg (by norm_num) (pow_nonneg hH _))

/-- For `n ≤ 2N + 2`, velocity grade `n` has an unshifted word bound at
radius `4R` with amplitude `tailBase^(n+1)`. -/
theorem WordBound.coarse_velocity_grade (hG : G.WordBound q R (3 * H ^ (2 * n)) (highShift n))
    (hR : 1 ≤ R) (hH : 1 ≤ H) (C : ℝ) (hC : 1 ≤ C) (N : ℕ) (hN : 1 ≤ N)
    (hn : n ≤ 2 * N + 2) : G.WordBound q (4*R) ((tailBase R H C N)^(n+1)) 0 := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hNN : (2 : ℝ) ≤ ((N+2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ N+2 by omega)
  have hP : (3 : ℝ) ≤ 1+18*((N+2 : ℕ) : ℝ)^2 := by nlinarith
  have hPC : (3 : ℝ) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C :=
    hP.trans (le_mul_of_one_le_right (by positivity) hC)
  have ha : 3*H^(2*n) ≤ (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2) := by
    calc
      _ ≤ 3*H^(2*n+2) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) (by norm_num)
      _ ≤ _ := mul_le_mul_of_nonneg_right hPC (pow_nonneg hH0 _)
  have h := (hG.mono_amplitude (zero_le_one.trans hR) ha).coarse_grade hR N n hN hn
    (show highShift n ≤ 110*(n+1) by unfold highShift; omega)
  exact h.mono_amplitude (by linarith) (tailBase_absorption R H C hC0 N n)

end Field
end Euler.PacketCylinderField
