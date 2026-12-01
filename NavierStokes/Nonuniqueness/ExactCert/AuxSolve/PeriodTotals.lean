/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.PeriodNodeBound
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The sums over the 8032 nodes of the mesh 2008 as integer sums, in closed numbers

## Motivation

`integral_norm_sq_le_of_periodNodeOk` bounds three squared norms by `4π · 22³` times sums over
the nodes of upper terms with the stored weights, the scale `22⁴ · 2^524` of the forms and a
radius. A kernel adds up integers. Which integer sum, compared with which integer, gives which
number for a norm?

## The idea

The radius of a node is at most `m / (22⁴ · 2^80)` for a natural number `m`, which is the
integer `E = m · 2^444` over the scale. The weights are integers over
`eigenWeightDen = 4 · 10^20 · 4016 · 2^103`. So the sum of the upper terms is the integer sum of
`nodeUpperInt` over `eigenWeightDen · 22⁴ · 2^524` (`sum_nodeUpper_le_div`), and if that sum is
at most `c · 2^650`, the powers of two cancel:
`4π · 22³ · c · 2^650 / (4 · 10^20 · 4016 · 2^103 · 22⁴ · 2^524) = π c 2^23 / (10^20 · 4016 · 22)`.
The radius itself is `3 (2 ε s + 2 ε² + s² / 2^81)` with `s = cap / (22² · 2^222)`, and
`s ≤ 2^10 / 22²` for a cap of at most `2^232`. For a rational `ε` this bound of the radius is a
rational number, and `m` is chosen above it. With `π < 3.14159265358979323847` the bound of
the norm is a rational number too, and it is compared with the number `b` of the statement.

## Main results

* `nodeRadius_le_of_cap_le` (all `ε ≥ 0`, all caps of at most `2^232`): the radius is at most
  its value at `s = 2^10 / 22²`.
* `mul_sum_nodeUpper_le_of_zSum_le` (all integers of weights, all integer bounds, all `m`, `c`):
  `4π · 22³ ∑_a nodeUpper … ≤ π c 2^23 / (10^20 · 4016 · 22)` from the integer comparison.
* `le_of_le_mul_sum_nodeUpper_of_zSum_le` (all real numbers `I`, `b`, all `ε ≥ 0`, all caps of
  at most `2^232`, all integers of weights, all integer bounds, all `m`, `c`): if `I` is at
  most `4π · 22³ ∑_a nodeUpper …` at the radius `nodeRadius ε cap`, then `I ≤ b`, from the
  integer comparison, the comparison of the radius with `m` and the comparison of the closed
  number with `b`.

## Relations

`AuxSolve.sum_nodeUpper_le_div`, `nodeUpperInt` (`Exact/AuxSolve/PeriodNorm.lean`), `nodeRadius`
(`PeriodNodeBound.lean`), `EigenResidual.eigenWeightDen`, `Real.pi_lt_d20` (Mathlib). The third
statement chains the first two with the bound of `π`. `PeriodBound.lean` applies it to the
three sums of the period family.

## What stays open

No sum is evaluated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- A natural number shifted left by `k` bits, as a real number, is the number times `2^k`,
for every `k`. It is `Nat.shiftLeft_eq` (`a <<< b = a * 2 ^ b` in Lean core, restated in Mathlib
as `Nat.shiftLeft_eq_mul_pow`) with the cast to the real numbers pushed through the product.
Mathlib has no lemma that gives the cast form in one rewrite. It is stated with a variable
exponent, so that no power is evaluated. -/
private theorem cast_shiftLeft (m k : ℕ) : ((m <<< k : ℕ) : ℝ) = m * 2 ^ k := by
  rw [Nat.shiftLeft_eq]
  push_cast
  rfl

/-- **The radius of a node at a cap of at most `2^232`.** For `ε ≥ 0` and `cap ≤ 2^232` the
radius `nodeRadius ε cap` is at most `3 (2 ε s + 2 ε² + s² / 2^81)` with `s = 2^10 / 22²`: the
quotient `cap / (22² · 2^222)` is at most `s`, and the radius grows with it. -/
theorem nodeRadius_le_of_cap_le {ε : ℝ} (hε : 0 ≤ ε) {cap : ℕ} (hcap : cap ≤ 2 ^ 232) :
    nodeRadius ε cap ≤
      3 * (2 * ε * (2 ^ 10 / 22 ^ 2) + 2 * ε ^ 2 + (2 ^ 10 / 22 ^ 2) ^ 2 / 2 ^ 81) := by
  have hc : (cap : ℝ) ≤ 2 ^ 10 * 2 ^ 222 := by
    rw [← pow_add]
    exact_mod_cast hcap
  have hs : (cap : ℝ) / (22 ^ 2 * 2 ^ 222) ≤ 2 ^ 10 / 22 ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hc]
  have hs0 : (0 : ℝ) ≤ cap / (22 ^ 2 * 2 ^ 222) := by positivity
  unfold nodeRadius
  nlinarith [mul_le_mul_of_nonneg_left hs hε, mul_le_mul hs hs hs0 (hs0.trans hs)]

/-- **The sum over the nodes from an integer comparison.** For integers `U a` of the weights
over `eigenWeightDen`, integer bounds `flo a`, `fhi a` of the forms, a radius
`e ≤ m / (22⁴ · 2^80)` and natural numbers `m`, `c`: if the integer sum of
`nodeUpperInt (U a) (m · 2^444) (flo a) (fhi a)` over the 8032 nodes is at most `c · 2^650`, then
`4π · 22³` times the sum of the upper terms is at most `π c 2^23 / (10^20 · 4016 · 22)`. -/
theorem mul_sum_nodeUpper_le_of_zSum_le {U flo fhi : ℕ → ℤ} {e : ℝ} {m c : ℕ}
    (he : e ≤ m / (22 ^ 4 * 2 ^ 80))
    (hB : zSum 8032 (fun a ↦ nodeUpperInt (U a) (Nat.shiftLeft m 444) (flo a) (fhi a)) ≤
      Int.ofNat (Nat.shiftLeft c 650)) :
    4 * Real.pi * 22 ^ 3 * ∑ a ∈ range 8032, nodeUpper ((U a : ℝ) / eigenWeightDen)
        (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80) e (flo a) (fhi a) ≤
      Real.pi * (c * 2 ^ 23 / (10 ^ 20 * 4016 * 22)) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 2 ^ 222 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 2 ^ 80 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = 2 ^ 103 := ⟨_, rfl⟩
  have hx0 : 0 < x := hx ▸ by positivity
  have hy0 : 0 < y := hy ▸ by positivity
  have hz0 : 0 < z := hz ▸ by positivity
  have h444 : ((Nat.shiftLeft m 444 : ℕ) : ℝ) = m * (x * x) := by
    rw [show Nat.shiftLeft m 444 = m <<< 444 from rfl, cast_shiftLeft,
      show (444 : ℕ) = 222 + 222 from rfl, pow_add, hx]
  have h650 : ((Int.ofNat (Nat.shiftLeft c 650) : ℤ) : ℝ) =
      c * (2 ^ 23 * (z * (x * x * y))) := by
    rw [show Int.ofNat (Nat.shiftLeft c 650) = ((c <<< 650 : ℕ) : ℤ) from rfl,
      Int.cast_natCast, cast_shiftLeft,
      show (650 : ℕ) = 23 + (103 + (222 + 222 + 80)) from rfl, pow_add, pow_add, pow_add,
      pow_add, hx, hy, hz]
  have hDw : eigenWeightDen = 4 * 10 ^ 20 * (4016 * z) := by
    rw [hz]
    unfold eigenWeightDen
    norm_num
  have hD : (22 : ℝ) ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80 = 22 ^ 4 * (x * x * y) := by
    rw [hx, hy]
    ring
  have hD0 : (0 : ℝ) < 22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80 := by positivity
  have he' : e ≤ ((Nat.shiftLeft m 444 : ℕ) : ℝ) /
      (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80) := by
    rw [h444, hD]
    refine he.trans (le_of_eq ?_)
    rw [← hy]
    field_simp
  have hsum := sum_nodeUpper_le_div eigenWeightDen_pos hD0 he' flo fhi hB
  have hpi : (0 : ℝ) ≤ 4 * Real.pi * 22 ^ 3 := by positivity
  refine (mul_le_mul_of_nonneg_left hsum hpi).trans (le_of_eq ?_)
  rw [h650, hDw, hD]
  field_simp

/-- **A number below the sum over the nodes is below a closed number.** For all real numbers
`I`, `b`, all `ε ≥ 0`, all caps `cap ≤ 2^232`, all integers `U a`, `flo a`, `fhi a` and all
natural numbers `m`, `c`: let `I` be at most
`4π · 22³ ∑_a nodeUpper (U a / eigenWeightDen) (22⁴ · 2^524) (nodeRadius ε cap) (flo a) (fhi a)`,
the sum over the 8032 nodes. If the number `3 (2 ε s + 2 ε² + s² / 2^81)` at `s = 2^10 / 22²`,
which bounds the radius, is at most `m / (22⁴ · 2^80)`, the integer sum of
`nodeUpperInt (U a) (m · 2^444) (flo a) (fhi a)` over the nodes is at most `c · 2^650`, and
`3.14159265358979323847 · c · 2^23 / (10^20 · 4016 · 22) ≤ b`, then `I ≤ b`. The proof chains
`nodeRadius_le_of_cap_le`, `mul_sum_nodeUpper_le_of_zSum_le` and `Real.pi_lt_d20`. For numerals
`ε`, `m`, `c`, `b` the first and the last comparison are inequalities between rational
numbers. -/
theorem le_of_le_mul_sum_nodeUpper_of_zSum_le {I ε b : ℝ} {cap m c : ℕ} {U flo fhi : ℕ → ℤ}
    (hε : 0 ≤ ε) (hcap : cap ≤ 2 ^ 232)
    (hI : I ≤ 4 * Real.pi * 22 ^ 3 * ∑ a ∈ range 8032, nodeUpper ((U a : ℝ) / eigenWeightDen)
      (22 ^ 2 * 2 ^ 222 * (22 ^ 2 * 2 ^ 222) * 2 ^ 80) (nodeRadius ε cap) (flo a) (fhi a))
    (hm : 3 * (2 * ε * (2 ^ 10 / 22 ^ 2) + 2 * ε ^ 2 + (2 ^ 10 / 22 ^ 2) ^ 2 / 2 ^ 81) ≤
      m / (22 ^ 4 * 2 ^ 80))
    (hB : zSum 8032 (fun a ↦ nodeUpperInt (U a) (Nat.shiftLeft m 444) (flo a) (fhi a)) ≤
      Int.ofNat (Nat.shiftLeft c 650))
    (hb : 3.14159265358979323847 * ((c : ℝ) * 2 ^ 23 / (10 ^ 20 * 4016 * 22)) ≤ b) : I ≤ b := by
  have hq : (0 : ℝ) ≤ (c : ℝ) * 2 ^ 23 / (10 ^ 20 * 4016 * 22) := by positivity
  -- the radius, the integer sum, the bound of `π`, the number `b`
  exact ((hI.trans (mul_sum_nodeUpper_le_of_zSum_le
    ((nodeRadius_le_of_cap_le hε hcap).trans hm) hB)).trans
    (mul_le_mul_of_nonneg_right Real.pi_lt_d20.le hq)).trans hb

end NavierStokes.Nonuniqueness.Exact.AuxSolve
