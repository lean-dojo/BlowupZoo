/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Gevrey.Basic
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Majorant shifts and the factorial split

Raising the shift of the majorant by one multiplies it by `R(n+d+1)²`, so
for `R ≥ 1` the majorant is monotone in the shift. The final coarse split
uses `(n+d)! ≤ 2^(n+d) n! d!`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.1 and 3.5.
-/

public section

namespace Euler.Gevrey

/-- Raising the shift by one multiplies the majorant by `R(n+d+1)²`. -/
theorem majorant_succ (R : ℝ) (d n : ℕ) :
    majorant R (d+1) n=R*((n+d+1 : ℕ) : ℝ)^2*majorant R d n := by
  simp only [majorant, show n+(d+1)=n+d+1 by omega, Nat.factorial_succ,
    Nat.cast_mul, pow_succ]
  ring

/-- For `R ≥ 1` the majorant is monotone in the shift. -/
theorem majorant_mono_shift (R : ℝ) (hR : 1 ≤ R) (d D n : ℕ) (h : d ≤ D) :
    majorant R d n ≤ majorant R D n := by
  have hf : ((n+d).factorial : ℝ) ≤ ((n+D).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.add_le_add_left h n)
  have hs : ((n+d).factorial : ℝ)^2 ≤ ((n+D).factorial : ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) hf 2
  exact mul_le_mul (pow_le_pow_right₀ hR (Nat.add_le_add_left h n)) hs
    (sq_nonneg _) (pow_nonneg (by linarith) _)

/-- `(n+d)! ≤ 2^(n+d) n! d!`, from the binomial bound `C(n+d,n) ≤ 2^(n+d)`.
-/
private theorem factorial_sum_split (n d : ℕ) :
    (n+d).factorial ≤ 2^(n+d)*n.factorial*d.factorial := by
  calc
    (n+d).factorial=(n+d).choose n*n.factorial*d.factorial := by
      simpa only [Nat.add_sub_cancel_left] using
        (Nat.choose_mul_factorial_mul_factorial (show n ≤ n+d by omega)).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (n+d) n))

/-- The majorant of shift `d` is at most `(4R)^d (d!)²` times the shift-zero majorant at radius
`4R`. -/
theorem majorant_coarse_split (R : ℝ) (hR : 0 ≤ R) (d n : ℕ) :
    majorant R d n ≤ ((4*R)^d*(d.factorial : ℝ)^2)*majorant (4*R) 0 n := by
  have hf : ((n+d).factorial : ℝ) ≤ (2 : ℝ)^(n+d)*(n.factorial : ℝ)*(d.factorial : ℝ) := by
    exact_mod_cast factorial_sum_split n d
  have hs := pow_le_pow_left₀ (show (0 : ℝ) ≤ ((n+d).factorial : ℝ) by positivity) hf 2
  have hpow : ((2 : ℝ)^(n+d))^2=(4 : ℝ)^(n+d) := by cas
  calc
    majorant R d n ≤ R^(n+d)*((2 : ℝ)^(n+d)*(n.factorial : ℝ)*(d.factorial : ℝ))^2 :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg hR _)
    _ = (4*R)^(n+d)*(n.factorial : ℝ)^2*(d.factorial : ℝ)^2 := by
      simp only [mul_pow, hpow]
      ring
    _ = _ := by
      simp only [majorant, Nat.add_zero, pow_add]
      ring

end Euler.Gevrey
