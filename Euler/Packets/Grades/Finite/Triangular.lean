/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

public import Euler.Packets.Grades.Finite.Diagonal

/-!
# Triangular dependence of quadratic grades

The grades of a quadratic term `B(u,u)` are solved for one at a time, so it matters which
coefficients of `u` enter each grade. If `u₀ = 0`, grade `p` of the convolution depends only on the
coefficients below `p`. Grade `p+1` depends on the new coefficient `u_p` only through
`B(u_p, u₁) + B(u₁, u_p)`, so changing `u_p` by `δ` adds `B(δ, u₁) + B(u₁, δ)`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5: the forcing (3.35) and its splitting (3.36).
-/

public section

noncomputable section

namespace Euler.FiniteGrades

open Finset

variable {V W : Type*} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- If `u₀ = 0` and `u'` agrees with `u` below `p`, the convolution grades `p` of `B(u',u')` and
`B(u,u)` agree. -/
theorem convolution_strict_congr (M p : ℕ) (hp : 0 < p) (hMp : p ≤ M)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : ℕ → V) (hu0 : u 0 = 0)
    (hu : ∀ i < p, u' i = u i) :
    convolution M B u' u' p = convolution M B u u p := by
  rw [convolution_eq_range M p hMp, convolution_eq_range M p hMp]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ p := by have h := mem_range.mp hi; omega
  by_cases hi0 : i=0
  · simp only [hi0, hu 0 hp, hu0, map_zero, LinearMap.zero_apply]
  by_cases hip : i=p
  · simp only [hip, Nat.sub_self, hu 0 hp, hu0, map_zero]
  rw [hu i (by omega), hu (p-i) (by omega)]

/-- If `u₀ = 0`, `u'` agrees with `u` below `p ≥ 2`, and `u'_p = u_p + δ`, then grade `p+1` of
`B(u',u')` is grade `p+1` of `B(u,u)` plus `B(δ, u₁) + B(u₁, δ)`. -/
theorem convolution_next_delta (M p : ℕ) (hp : 2 ≤ p) (hMp : p + 1 ≤ M)
    (B : V →ₗ[ℝ] V →ₗ[ℝ] W) (u u' : ℕ → V) (δ : V) (hu0 : u 0 = 0)
    (hu : ∀ i < p, u' i = u i) (hδ : u' p = u p + δ) :
    convolution M B u' u' (p+1) = convolution M B u u (p+1) +
      B δ (u 1) + B (u 1) δ := by
  rw [convolution_eq_range M (p+1) hMp, convolution_eq_range M (p+1) hMp]
  have hterm : ∀ i ∈ range (p+2),
      B (u' i) (u' (p+1-i)) = B (u i) (u (p+1-i)) +
        (if i=p then B δ (u 1) else 0) + (if i=1 then B (u 1) δ else 0) := by
    intro i hi
    have hi' : i ≤ p+1 := by have h := mem_range.mp hi; omega
    by_cases hi0 : i=0
    · simp [hi0, hu 0 (by omega), hu0, show (0 : ℕ) ≠ p by omega]
    by_cases hiend : i=p+1
    · simp [hiend, hu 0 (by omega), hu0, show p ≠ 0 by omega]
    by_cases hip : i=p
    · simp [hip, hδ, hu 1 (by omega), show p ≠ 1 by omega, map_add,
        LinearMap.add_apply]
    by_cases hi1 : i=1
    · simp [hi1, hδ, hu 1 (by omega), show 1 ≠ p by omega, map_add]
    rw [hu i (by omega), hu (p+1-i) (by omega)]
    simp [hip, hi1]
  calc
    _ = ∑ i ∈ range (p+2),
        (B (u i) (u (p+1-i)) + (if i=p then B δ (u 1) else 0) +
          (if i=1 then B (u 1) δ else 0)) := sum_congr rfl hterm
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib]
      simp only [sum_ite_eq', mem_range, show p < p+2 by omega,
        show 1 < p+2 by omega, ite_true]

end Euler.FiniteGrades
