/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-!
# Products in log-convex sequences

For a nonnegative sequence with `x_{n+1}² ≤ x_n x_{n+2}`, products of intermediate entries are
bounded by the product of the outer entries: `x_a x_b ≤ x_s x_{a+b-s}` for `s ≤ a ≤ b`. The proof
covers zero entries and uses neither logarithms nor division. It gives the interpolation of Sobolev
word norms in the local theory.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

namespace Euler.NonnegativeLogConvex

variable (x : ℕ → ℝ) (hx : ∀ n, 0 ≤ x n)
  (hc : ∀ n, (x (n + 1)) ^ 2 ≤ x n * x (n + 2))

include hx hc

/-- Moving one step outward on both sides: `x_{a+1} x_{a+d} ≤ x_a x_{a+d+1}`. -/
private theorem cross (a d : ℕ) : x (a + 1) * x (a + d) ≤ x a * x (a + d + 1) := by
  induction d with
  | zero => simp only [Nat.add_zero]; exact le_of_eq (mul_comm _ _)
  | succ d ih =>
    by_cases hz : x (a + d) = 0
    · have hz' : x (a + d + 1) = 0 := by
        have h := hc (a + d)
        rw [hz, zero_mul] at h
        nlinarith [hx (a + d + 1)]
      simpa only [Nat.add_succ, hz', mul_zero] using
        mul_nonneg (hx a) (hx (a + d + 2))
    · have hp : 0 < x (a + d) := lt_of_le_of_ne (hx (a + d)) (Ne.symm hz)
      apply (mul_le_mul_iff_right₀ hp).mp
      calc
        x (a + d) * (x (a + 1) * x (a + d.succ)) =
            (x (a + 1) * x (a + d)) * x (a + d + 1) := by simp only [Nat.add_succ]; ring
        _ ≤ (x a * x (a + d + 1)) * x (a + d + 1) :=
          mul_le_mul_of_nonneg_right ih (hx _)
        _ = x a * (x (a + d + 1)) ^ 2 := by ring
        _ ≤ x a * (x (a + d) * x (a + d + 2)) := mul_le_mul_of_nonneg_left (hc _) (hx a)
        _ = x (a + d) * (x a * x (a + d.succ + 1)) := by simp only [Nat.add_succ]; ring

/-- Moving `k` steps outward on both sides: `x_{a+k} x_{a+k+d} ≤ x_a x_{a+2k+d}`. -/
private theorem pair (a k d : ℕ) :
    x (a + k) * x (a + k + d) ≤ x a * x (a + 2 * k + d) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    have h := cross x hx hc (a + k) (d + 1)
    have hh := ih (d + 2)
    convert h.trans hh using 1 <;> congr 2 <;> omega

/-- Intermediate products are bounded by outer products: `x_a x_b ≤ x_s x_{a+b-s}` for `s ≤ a ≤
b`. -/
theorem between (s a b : ℕ) (hsa : s ≤ a) (hab : a ≤ b) :
    x a * x b ≤ x s * x (a + b - s) := by
  have h := pair x hx hc s (a - s) (b - a)
  convert h using 1 <;> congr 2 <;> omega

end Euler.NonnegativeLogConvex
