/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Grades.CoarseMajorant

/-!
# The base of the geometric tail

The residual of the finite approximate solution is a sum over grades, with
a multiplicity factor `1 + 18(N+2)²` per grade and a fixed profile envelope `C H²`.
Before the geometric tail is summed, both factors are absorbed once into a
single base, `tailBase`, so that grade `n` contributes at most `tailBase^(n+1)`.
The base is a polynomial in `N` of degree 222: the grade base contributes
degree 220 and the multiplicity two more.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

namespace Euler.PacketCoarseMajorant


/-- The tail base `(1 + C(1 + 18(N+2)²)) H² gradeBase R N`, which absorbs
the residual multiplicity and the profile envelope into the grade base. -/
def tailBase (R H C : ℝ) (N : ℕ) : ℝ :=
  (1+C*(1+18*((N+2 : ℕ) : ℝ)^2))*H^2*gradeBase R N

/-- The tail base is nonnegative. -/
theorem tailBase_nonneg (R H C : ℝ) (hC : 0 ≤ C) (N : ℕ) :
    0 ≤ tailBase R H C N := by
  unfold tailBase
  exact mul_nonneg (mul_nonneg (by positivity) (sq_nonneg H)) (gradeBase_nonneg R N)

/-- The envelope is absorbed once into the base, with no dependence on
the surviving grade in that base. -/
theorem tailBase_absorption (R H C : ℝ) (hC : 0 ≤ C) (N n : ℕ) :
    (1+18*((N+2 : ℕ) : ℝ)^2)*C*H^(2*n+2)*(gradeBase R N)^(n+1) ≤
      (tailBase R H C N)^(n+1) := by
  let A : ℝ := 1+C*(1+18*((N+2 : ℕ) : ℝ)^2)
  have hA : 1 ≤ A := by
    have h : 0 ≤ C*(1+18*((N+2 : ℕ) : ℝ)^2) := by positivity
    dsimp [A]
    linarith only [h]
  have hf : (1+18*((N+2 : ℕ) : ℝ)^2)*C ≤ A^(n+1) := by
    calc
      _ ≤ A := by dsimp [A]; nlinarith
      _ ≤ A*A^n := le_mul_of_one_le_right (le_trans zero_le_one hA) (one_le_pow₀ hA)
      _ = A^(n+1) := (pow_succ' A n).symm
  have hH : H^(2*n+2) = (H^2)^(n+1) := by ring
  calc
    _ = ((1+18*((N+2 : ℕ) : ℝ)^2)*C)*
        ((H^2)^(n+1)*(gradeBase R N)^(n+1)) := by rw [hH]; ring
    _ ≤ A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) :=
      mul_le_mul_of_nonneg_right hf
        (mul_nonneg (pow_nonneg (sq_nonneg H) _) (pow_nonneg (gradeBase_nonneg R N) _))
    _ = (tailBase R H C N)^(n+1) := by
      unfold tailBase
      rw [mul_pow, mul_pow]
      change A^(n+1)*((H^2)^(n+1)*(gradeBase R N)^(n+1)) =
        (A^(n+1)*(H^2)^(n+1))*(gradeBase R N)^(n+1)
      ring

/-- The constant `(1 + 163C) H² (4R·550²)^110` in the polynomial bound on
the tail base. -/
@[expose] def tailPolynomialConstant (R H C : ℝ) : ℝ :=
  (1+163*C)*H^2*(4*R*550^2)^110

/-- The tail polynomial constant is nonnegative. -/
theorem tailPolynomialConstant_nonneg (R H C : ℝ) (hC : 0 ≤ C) :
    0 ≤ tailPolynomialConstant R H C := by cas

/-- The grade base is the monomial `(4R·550²)^110 N^220`. -/
private theorem gradeBase_polynomial (R : ℝ) (N : ℕ) :
    gradeBase R N = (4*R*550^2)^110*(N : ℝ)^220 := by
  unfold gradeBase
  rw [show 4*R*(550*(N : ℝ))^2 = (4*R*550^2)*(N : ℝ)^2 by ring, mul_pow, ← pow_mul]

/-- Finite multiplicity raises the degree of the base from 220 to 222. -/
theorem tailBase_polynomial_bound (R H C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : 1 ≤ N) :
    tailBase R H C N ≤ tailPolynomialConstant R H C*(N : ℝ)^222 := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2 : (1 : ℝ) ≤ (N : ℝ)^2 := one_le_pow₀ hn
  have hnplus : (N : ℝ)+2 ≤ 3*(N : ℝ) := by linarith
  have hp := pow_le_pow_left₀ (show (0 : ℝ) ≤ (N : ℝ)+2 by positivity) hnplus 2
  have hf : (1 : ℝ)+18*((N+2 : ℕ) : ℝ)^2 ≤ 163*(N : ℝ)^2 := by grind
  have hm := mul_le_mul_of_nonneg_left hf hC
  have hfactor : (1 : ℝ)+C*(1+18*((N+2 : ℕ) : ℝ)^2) ≤
      (1+163*C)*(N : ℝ)^2 := by nlinarith only [hm, hn2]
  calc
    _ ≤ ((1+163*C)*(N : ℝ)^2)*H^2*gradeBase R N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor (sq_nonneg H))
        (gradeBase_nonneg R N)
    _ = tailPolynomialConstant R H C*(N : ℝ)^222 := by
      rw [gradeBase_polynomial, tailPolynomialConstant]
      ring

end Euler.PacketCoarseMajorant
