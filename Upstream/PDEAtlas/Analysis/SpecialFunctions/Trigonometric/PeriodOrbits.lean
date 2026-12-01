/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.PeriodRule
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Parity

/-!
# The nodes of the period rule by orbits of two reflections

## Motivation

The exact rule for tables of any parity samples the full period in `β`. A table with a parity
about `0` and about `π/2` is known on the period from its values on `[0, π/2]`. How does a node
sum over the period read in terms of these values?

## The idea

The `4n` nodes `i π / (2n)` are the four fixed nodes `0`, `π/2`, `π`, `3π/2` and, for each node
`β` strictly between `0` and `π/2`, the four points `β`, `π - β`, `π + β`, `2π - β`. A table with
parities takes at the three reflected points its value at `β` with a sign.

## Main results

* `sum_range_four_mul_eq_orbits`, `sum_periodNodes_eq_orbits` (all functions, all `H`): a sum
  over the `4 (H + 1)` nodes of the period is the sum over the four fixed nodes and the `H`
  orbits of four.
* `TrigPoly2.eval_pi_sub_of_parity`, `eval_neg_of_parity`, `eval_pi_add_of_parity`,
  `eval_two_pi_sub_of_parity` (all tables with parities): the values at the reflected points.

## Relations

The rule is `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` (`PeriodRule`), next to
which the module belongs; the parities are `ParityAtβ` of PDEAtlas. The energy of the raw
eigenpair residual (`Exact/Odd/ResidualRule.lean`) is a sum of this kind.

## What stays open

Nothing.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

/-- **A sum over a period by orbits of two reflections.** For every `f` and `H`, the sum of
`f i` over `i < 4 (H + 1)` is `f 0 + f n + f (2n) + f (3n)`, with `n = H + 1`, plus the sum over
`j < H` of the four values at `j + 1`, `2n - (j + 1)`, `2n + (j + 1)`, `4n - (j + 1)`. The range
is cut into four blocks of length `n`; each gives its first term and `H` others, and the second
and fourth blocks are read backwards. -/
theorem sum_range_four_mul_eq_orbits (H : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (4 * (H + 1)), f i =
      f 0 + f (H + 1) + f (2 * (H + 1)) + f (3 * (H + 1)) +
        ∑ j ∈ range H, (f (j + 1) + f (2 * (H + 1) - (j + 1)) + f (2 * (H + 1) + (j + 1)) +
          f (4 * (H + 1) - (j + 1))) := by
  have hblock : ∀ c : ℕ, ∑ x ∈ range (H + 1), f (c + x) =
      f c + ∑ j ∈ range H, f (c + (j + 1)) := fun c ↦ by
    rw [sum_range_succ', add_zero]
    exact add_comm _ _
  have hrev : ∀ c : ℕ, ∑ j ∈ range H, f (c + (j + 1)) =
      ∑ j ∈ range H, f (c + (H + 1) - (j + 1)) := fun c ↦ by
    rw [← sum_range_reflect (fun j ↦ f (c + (j + 1))) H]
    refine sum_congr rfl fun j hj ↦ ?_
    have := mem_range.mp hj
    congr 1
    omega
  have h4 : 4 * (H + 1) = (H + 1) + (H + 1) + (H + 1) + (H + 1) := by ring
  rw [h4, sum_range_add, sum_range_add, sum_range_add]
  have h0 := hblock 0
  simp only [zero_add] at h0
  rw [h0, hblock (H + 1), hblock (H + 1 + (H + 1)), hblock (H + 1 + (H + 1) + (H + 1)),
    hrev (H + 1), hrev (H + 1 + (H + 1) + (H + 1))]
  simp only [sum_add_distrib]
  have e2 : H + 1 + (H + 1) = 2 * (H + 1) := by ring
  have e3 : H + 1 + (H + 1) + (H + 1) = 3 * (H + 1) := by ring
  have e4 : 3 * (H + 1) + (H + 1) = 4 * (H + 1) := by ring
  rw [e3, e2, e4]
  ring

/-- **A node sum over the period by orbits.** For weights `W`, a function `g` of `β` and the
`4n` nodes `i π / (2n)`, `n = H + 1`, the weighted sum of the node values is the sum over the
nodes `0`, `π/2`, `π`, `3π/2` and, for each node `β` strictly between `0` and `π/2`, over the
four points `β`, `π - β`, `π + β`, `2π - β`. It is `sum_range_four_mul_eq_orbits` with the
arguments of `g` written out. -/
theorem sum_periodNodes_eq_orbits (H : ℕ) (W : ℕ → ℝ) (g : ℝ → ℝ) :
    ∑ i ∈ range (2 * (2 * (H + 1))), W i * g (i * Real.pi / (2 * (H + 1) : ℕ)) =
      W 0 * g 0 + W (H + 1) * g (Real.pi / 2) + W (2 * (H + 1)) * g Real.pi +
        W (3 * (H + 1)) * g (3 * Real.pi / 2) +
        ∑ j ∈ range H,
          (W (j + 1) * g ((j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ)) +
            W (2 * (H + 1) - (j + 1)) * g (Real.pi - (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ)) +
            W (2 * (H + 1) + (j + 1)) * g (Real.pi + (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ)) +
            W (4 * (H + 1) - (j + 1)) *
              g (2 * Real.pi - (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ))) := by
  have hn : ((2 * (H + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show 2 * (2 * (H + 1)) = 4 * (H + 1) by ring,
    sum_range_four_mul_eq_orbits H fun i ↦ W i * g (i * Real.pi / (2 * (H + 1) : ℕ))]
  have a0 : ((0 : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) = 0 := by simp
  have a1 : ((H + 1 : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) = Real.pi / 2 := by
    push_cast
    field_simp
  have a2 : ((2 * (H + 1) : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) = Real.pi :=
    mul_div_cancel_left₀ _ hn
  have a3 : ((3 * (H + 1) : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) = 3 * Real.pi / 2 := by
    push_cast
    field_simp
  have c4 : ((4 * (H + 1) : ℕ) : ℝ) = 2 * ((2 * (H + 1) : ℕ) : ℝ) := by
    push_cast
    ring
  rw [a0, a1, a2, a3]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  have hj' : j + 1 ≤ 2 * (H + 1) := by have := mem_range.mp hj; omega
  have hj'' : j + 1 ≤ 4 * (H + 1) := by omega
  have b1 : ((2 * (H + 1) - (j + 1) : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) =
      Real.pi - (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ) := by
    rw [Nat.cast_sub hj', sub_mul, sub_div, mul_div_cancel_left₀ _ hn]
  have b2 : ((2 * (H + 1) + (j + 1) : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) =
      Real.pi + (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ) := by
    rw [Nat.cast_add, add_mul, add_div, mul_div_cancel_left₀ _ hn]
  have b3 : ((4 * (H + 1) - (j + 1) : ℕ) : ℝ) * Real.pi / (2 * (H + 1) : ℕ) =
      2 * Real.pi - (j + 1 : ℕ) * Real.pi / (2 * (H + 1) : ℕ) := by
    rw [Nat.cast_sub hj'', c4, sub_mul, sub_div, mul_assoc, mul_div_assoc,
      mul_div_cancel_left₀ _ hn]
  rw [b1, b2, b3]

namespace TrigPoly2

variable {Mβ Mθ : ℕ} {t : TrigPoly2 Mβ Mθ ℝ} {e₀ eπ : Bool}

/-- A table with the parity `eπ` about `β = π/2` takes at `π - β` its value at `β` with the
sign of `eπ`. This is the definition of the parity, with `2 · π/2 = π`. -/
theorem eval_pi_sub_of_parity (hπ : ParityAtβ (Real.pi / 2) eπ t) (β θ : ℝ) :
    t.eval (Real.pi - β) θ = cond eπ 1 (-1) * t.eval β θ := by
  rw [← two_mul_pi_div_two_sub, hπ θ β]

/-- A table with the parity `e₀` about `β = 0` takes at `-β` its value at `β` with the sign of
`e₀`. -/
theorem eval_neg_of_parity (h₀ : ParityAtβ 0 e₀ t) (β θ : ℝ) :
    t.eval (-β) θ = cond e₀ 1 (-1) * t.eval β θ := by
  have h := h₀ θ β
  rwa [mul_zero, zero_sub] at h

/-- A table with parities about `β = 0` and `β = π/2` takes at `π + β` its value at `β` with
the product of the two signs: `π + β` is the reflection of `-β` about `π/2`. -/
theorem eval_pi_add_of_parity (h₀ : ParityAtβ 0 e₀ t) (hπ : ParityAtβ (Real.pi / 2) eπ t)
    (β θ : ℝ) :
    t.eval (Real.pi + β) θ = cond eπ 1 (-1) * (cond e₀ 1 (-1) * t.eval β θ) := by
  rw [show Real.pi + β = Real.pi - -β by ring, eval_pi_sub_of_parity hπ, eval_neg_of_parity h₀]

/-- A table with parities about `β = 0` and `β = π/2` takes at `2π - β` its value at `β` with
the sign of `e₀`: three reflections, two of them about `π/2`. -/
theorem eval_two_pi_sub_of_parity (h₀ : ParityAtβ 0 e₀ t) (hπ : ParityAtβ (Real.pi / 2) eπ t)
    (β θ : ℝ) :
    t.eval (2 * Real.pi - β) θ =
      cond eπ 1 (-1) * (cond e₀ 1 (-1) * (cond eπ 1 (-1) * t.eval β θ)) := by
  rw [show 2 * Real.pi - β = Real.pi - -(Real.pi - β) by ring, eval_pi_sub_of_parity hπ,
    eval_neg_of_parity h₀, eval_pi_sub_of_parity hπ]

end TrigPoly2

end PDE.Analysis
