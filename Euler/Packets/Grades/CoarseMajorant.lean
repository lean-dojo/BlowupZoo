/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.MajorantShift

/-!
# The coarse grade base

A polynomial base `(4R(550N)²)^110` controls every surviving grade of the
finite packet after the final factorial split. Its degree in `N` is 220,
which leaves room below the source exponent 300 for the finite sums.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
-/

public section

namespace Euler.PacketCoarseMajorant

open Euler.Gevrey


/-- The coarse grade base `(4R(550N)²)^110`. Its degree in `N` is 220, which
leaves room below the source exponent 300 for the finite sums. The factor
`550 = 5·110` comes from `d ≤ 110(p+1)` with `p ≤ 2N+2`, so `d ≤ 550N`. -/
@[expose] def gradeBase (R : ℝ) (N : ℕ) : ℝ := (4*R*(550*(N : ℝ))^2)^110

/-- The coarse grade base is nonnegative. -/
theorem gradeBase_nonneg (R : ℝ) (N : ℕ) : 0 ≤ gradeBase R N := by cas

/-- Every shift `d ≤ 110(p+1)` with `p ≤ 2N+2` has `d! ≤ (550N)^d`. -/
private theorem factorial_le_grade_power (N p d : ℕ) (hN : 1 ≤ N) (hp : p ≤ 2 * N + 2)
    (hd : d ≤ 110 * (p + 1)) : (d.factorial : ℝ) ≤ (550*(N : ℝ))^d := by
  have hdN : d ≤ 550*N := by omega
  have h := (Nat.factorial_le_pow d).trans (Nat.pow_le_pow_left hdN d)
  exact_mod_cast h

/-- For `d ≤ 110(p+1)` and `p ≤ 2N+2`, the majorant of shift `d` is at most
`gradeBase R N ^ (p+1)` times the shift-zero majorant at radius `4R`: the radius is enlarged
once and the grade dependence sits in one polynomial base. -/
theorem majorant_grade_bound (R : ℝ) (hR : 1 ≤ R) (N p d n : ℕ)
    (hN : 1 ≤ N) (hp : p ≤ 2 * N + 2) (hd : d ≤ 110 * (p + 1)) :
    majorant R d n ≤ (gradeBase R N)^(p+1)*majorant (4*R) 0 n := by
  have hB : (1 : ℝ) ≤ 550*(N : ℝ) := by
    have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hbase : (1 : ℝ) ≤ 4*R*(550*(N : ℝ))^2 := by nlinarith
  have hfac := factorial_le_grade_power N p d hN hp hd
  have hfac2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ (d.factorial : ℝ) by positivity) hfac 2
  have hfactor : (4*R)^d*(d.factorial : ℝ)^2 ≤ (gradeBase R N)^(p+1) := by
    calc
      _ ≤ (4*R)^d*((550*(N : ℝ))^d)^2 :=
        mul_le_mul_of_nonneg_left hfac2 (pow_nonneg (by linarith) _)
      _ = (4*R*(550*(N : ℝ))^2)^d := by
        have hpow : ((550*(N : ℝ))^d)^2=((550*(N : ℝ))^2)^d := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm d 2]
        rw [hpow]
        exact (mul_pow (4*R) ((550*(N : ℝ))^2) d).symm
      _ ≤ (4*R*(550*(N : ℝ))^2)^(110*(p+1)) := pow_le_pow_right₀ hbase hd
      _ = (gradeBase R N)^(p+1) := by rw [pow_mul]; rfl
  exact (majorant_coarse_split R (by linarith) d n).trans
    (mul_le_mul_of_nonneg_right hfactor (majorant_nonneg (4*R) (by linarith) 0 n))

end Euler.PacketCoarseMajorant
