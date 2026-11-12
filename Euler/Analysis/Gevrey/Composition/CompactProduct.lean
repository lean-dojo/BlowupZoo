/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.Generating.Derivatives

public import Euler.Analysis.Gevrey.Functions
import CAS.Continuum.Interval.Inclusion.Elementary
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Products with a compactly supported factor

The product rule for bounds `A Rⁿ (n!)²` needs the bounds only at the point where it is applied. So
if one factor has compact support `K`, the other factor needs bounds only on `K`, and a factor such
as a polynomial or a linear map, which is unbounded on the whole space, is allowed. This is how
cutoff functions multiply the linear and polynomial terms of the packet expansion.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.GevreyFunctions

open Euler.Gevrey Euler.GevreyGeneratingDerivatives
open scoped ContDiff

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Pointwise product rule: factorial bounds for `f` and `g` at `x` give `3AB` times the
majorant for `f g` at `x`. -/
theorem product_bound_at (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R A B : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (x : E)
    (hb₁ : ∀ n, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R 0 n)
    (hb₂ : ∀ n, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R 0 n) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤ (3 * A * B) * majorant R 0 n := by
  have hp := sequence_product_majorant R A B hR hA hB 0 0
    (fun k ↦ ‖iteratedFDeriv ℝ k f x‖) (fun k ↦ ‖iteratedFDeriv ℝ k g x‖)
    (fun k ↦ by simpa only [abs_norm] using hb₁ k)
    (fun k ↦ by simpa only [abs_norm] using hb₂ k) n
  exact (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans
    ((le_abs_self _).trans (by simpa using hp))

/-- The unshifted majorant is at least one when `R ≥ 1`. -/
private theorem majorant_one_le (R : ℝ) (hR : 1 ≤ R) (n : ℕ) : 1 ≤ majorant R 0 n := by
  have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  simpa only [majorant, Nat.add_zero] using
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR) (by nlinarith : (1 : ℝ) ≤ (n.factorial : ℝ) ^ 2)

/-- On the ball of radius `r ≥ 1` the identity map satisfies the factorial bound with constant
`r`. -/
private theorem id_bound_on_ball (r R : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (x : E) (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (id : E → E) x‖ ≤ r * majorant R 0 n := by
  cases n with
  | zero => simpa only [norm_iteratedFDeriv_zero, id_eq, majorant, Nat.zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one] using hx
  | succ n =>
    have hi := norm_iteratedFDeriv_id_le (n + 1) (Nat.succ_pos _) x
    have hnorm : ‖iteratedFDeriv ℝ (n + 1) (id : E → E) x‖ ≤ 1 := by grind
    exact hnorm.trans (one_le_mul_of_one_le_of_one_le hr (majorant_one_le R hR _))

/-- On the ball of radius `r ≥ 1` a continuous linear map `L` satisfies the factorial bound with
constant `‖L‖ r`. -/
theorem linear_bound_on_ball (L : E →L[ℝ] V) (r R : ℝ) (hr : 1 ≤ r) (hR : 1 ≤ R)
    (x : E) (hx : ‖x‖ ≤ r) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (L : E → V) x‖ ≤ (‖L‖ * r) * majorant R 0 n := by
  have h :=
      L.norm_iteratedFDeriv_comp_left (f := id) (x := x) contDiffAt_id (by simp : (n : ℕ∞ω) ≤ ∞)
  exact h.trans (by simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (id_bound_on_ball r R hr hR x hx n) (norm_nonneg L))

/-- If `f` is supported in `K` and `g` has factorial bounds on `K`, then `f g` has global
factorial bounds with constant `3AB`. -/
theorem compact_product_bound (f g : E → ℝ) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (K : Set E) (hK : tsupport f ⊆ K) (R A B : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb₁ : ∀ n x, ‖iteratedFDeriv ℝ n f x‖ ≤ A * majorant R 0 n)
    (hb₂ : ∀ x ∈ K, ∀ n, ‖iteratedFDeriv ℝ n g x‖ ≤ B * majorant R 0 n) :
    ∀ n x, ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤ (3 * A * B) * majorant R 0 n := by
  intro n x
  by_cases hx : x ∈ K
  · exact product_bound_at f g hf hg R A B hR hA hB x (fun j ↦ hb₁ j x) (hb₂ x hx) n
  · have hn : x ∉ tsupport (fun y ↦ f y * g y) := fun h ↦ hx (hK (tsupport_mul_subset_left h))
    have hz : iteratedFDeriv ℝ n (fun y ↦ f y * g y) x = 0 := by
      by_contra hh
      exact hn (support_iteratedFDeriv_subset n hh)
    rw [hz, norm_zero]
    exact mul_nonneg (by positivity) (majorant_nonneg R hR 0 n)

end Euler.GevreyFunctions
