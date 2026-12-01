/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBounds
public import PDE.Analysis.SpecialFunctions.Trigonometric.QuotientWeightParity

/-!
# The forms of replaced modes at a sine: their change with the modes

## Motivation

A certificate evaluates `sin (kβ)`, its two derivatives and its quotient by `sin β` with stored
modes in the place of the exact cosines and sines (`TrigPoly2.derivModes`,
`TrigPoly2.divSinModes`). How much does each of these forms change when the modes change?

## The idea

Each form at a frequency is a finite sum of modes with fixed weights, so two families of modes
within `r` of each other give values within `w r`, where `w` is the sum of the absolute values
of the weights: `k` for the derivative at the frequency `k`, `k²` for the second derivative, and
`2j` for the quotient by the sine at the even frequency `2j`, which is twice the sum of the `j`
cosines of the odd frequencies below it. The derivative of the quotient by the cosine at the
odd frequency `2l + 1` is treated by the recurrence `Q_{l+1} = 2 m_{2l+2} - Q_l` of the
quotients, which adds `2 (2l + 2)` to the weight at each step: the weight is `2 l (l + 1)`.

## Main results

All for every two families of modes and every frequency (scope: all).

* `TrigPoly2.divSinModes_one_even`: the quotient by the sine at an even frequency as a sum.
* `TrigPoly2.divCosModes_odd_succ`: the recurrence of the quotients by the cosine at the odd
  frequencies.
* `TrigPoly2.abs_derivModes_one_sub_le`, `TrigPoly2.abs_derivModes_derivModes_one_sub_le`,
  `TrigPoly2.abs_divSinModes_even_sub_le`: the change of the three forms at a sine.
* `TrigPoly2.abs_divCosModes_derivModes_odd_sub_le`: the change of the quotient by the cosine
  of the derivative of a cosine.

## Relations

This is the companion of `ModeFormBounds.lean`, which has the forms at a cosine
(`TrigPoly2.abs_derivModes_zero_sub_le` and its companions), and belongs next to it. The forms
are PDEAtlas's `TrigPoly2.derivModes` and `TrigPoly2.divSinModes` (`TrigPoly2Separable.lean`)
and the staged `TrigPoly2.divCosModes` with `TrigPoly2.divCosModes_odd`
(`CosineQuotientModes.lean`). The closed form of the quotient by the sine is
`PDE.Analysis.sum_range_trigQuotientWeight_even` (`QuotientWeightParity.lean`), which
`EigenResidual.betaCoefQE_sub` and `EigenResidual.natAbs_betaCoefQE_sub_le` unfold by hand. The
mode values at a mesh node of the certificate of (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43) use the bounds (`InverseResidual.NodeModes`).

## What stays open

The quotient by the sine at an odd frequency and the quotient by the cosine at a sine are not
treated: nothing uses them.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

namespace TrigPoly2

/-! ### Closed forms -/

/-- The quotient by the sine at the even frequency `2j`: twice the cosine modes of the odd
frequencies below it, for every family of modes. -/
theorem divSinModes_one_even (A : Fin 2 → ℕ → ℝ) (j : ℕ) :
    divSinModes A 1 (2 * j) = ∑ s ∈ range j, 2 * A 0 (2 * s + 1) := by
  simp only [divSinModes, Fin.isValue, one_ne_zero, ↓reduceIte]
  exact sum_range_trigQuotientWeight_even j (A 0)

/-- The recurrence of the quotients by the cosine at the odd frequencies:
`Q_{l+1} = 2 m_{2l+2} - Q_l`, for every family of modes, cosines and sines alike. -/
theorem divCosModes_odd_succ (A : Fin 2 → ℕ → ℝ) (i : Fin 2) (l : ℕ) :
    divCosModes A i (2 * (l + 1) + 1) = 2 * A i (2 * l + 2) - divCosModes A i (2 * l + 1) := by
  have hsum : ∑ s ∈ range l, 2 * (-1 : ℝ) ^ (l + 1 - 1 - s) * A i (2 * s + 2) =
      -∑ s ∈ range l, 2 * (-1 : ℝ) ^ (l - 1 - s) * A i (2 * s + 2) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun s hs ↦ ?_
    have hs' := mem_range.mp hs
    rw [show l + 1 - 1 - s = l - 1 - s + 1 by omega, pow_succ]
    ring
  rw [divCosModes_odd, divCosModes_odd, sum_range_succ, hsum, show l + 1 - 1 - l = 0 by omega,
    pow_zero, pow_succ]
  ring

/-! ### The forms of two families of modes at a sine -/

/-- The derivative form at a sine changes by at most `k r`, if the modes change by at most `r`:
for all families of modes and every frequency `k`. -/
theorem abs_derivModes_one_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (k : ℕ) :
    |derivModes X 1 k - derivModes Y 1 k| ≤ (k : ℝ) * r := by
  have e : derivModes X 1 k - derivModes Y 1 k = (k : ℝ) * (X 0 k - Y 0 k) := by
    rw [derivModes_one, derivModes_one]
    ring
  rw [e, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_mul_of_nonneg_left (h 0 k) (Nat.cast_nonneg k)

/-- The second derivative form at a sine changes by at most `k² r`, if the modes change by at
most `r`: for all families of modes and every frequency `k`. -/
theorem abs_derivModes_derivModes_one_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (k : ℕ) :
    |derivModes (derivModes X) 1 k - derivModes (derivModes Y) 1 k| ≤ (k : ℝ) ^ 2 * r := by
  have e : derivModes (derivModes X) 1 k - derivModes (derivModes Y) 1 k =
      -((k : ℝ) ^ 2 * (X 1 k - Y 1 k)) := by
    rw [derivModes_one, derivModes_one, derivModes_zero, derivModes_zero]
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)]
  exact mul_le_mul_of_nonneg_left (h 1 k) (by positivity)

/-- The quotient by the sine at the even frequency `2j` changes by at most `2j r`, if the modes
change by at most `r`: for all families of modes. -/
theorem abs_divSinModes_even_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (j : ℕ) :
    |divSinModes X 1 (2 * j) - divSinModes Y 1 (2 * j)| ≤ ((2 * j : ℕ) : ℝ) * r := by
  have e : divSinModes X 1 (2 * j) - divSinModes Y 1 (2 * j) =
      ∑ s ∈ range j, 2 * (X 0 (2 * s + 1) - Y 0 (2 * s + 1)) := by
    rw [divSinModes_one_even, divSinModes_one_even, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [e]
  refine (abs_sum_range_le_mul (c := 2 * r) j fun s ↦ ?_).trans_eq ?_
  · rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (h 0 (2 * s + 1)) (by norm_num)
  · push_cast
    ring

/-! ### The quotient by the cosine of a derivative -/

/-- The quotient by the cosine of the derivative form at the odd frequency `2l + 1` of a cosine
changes by at most `2 l (l + 1) r`, if the modes change by at most `r`: for all families of
modes. By induction on `l` along `divCosModes_odd_succ`. -/
theorem abs_divCosModes_derivModes_odd_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (l : ℕ) :
    |divCosModes (derivModes X) 0 (2 * l + 1) - divCosModes (derivModes Y) 0 (2 * l + 1)| ≤
      ((2 * l * (l + 1) : ℕ) : ℝ) * r := by
  induction l with
  | zero =>
    have e0 : ∀ Z : Fin 2 → ℕ → ℝ, divCosModes (derivModes Z) 0 (2 * 0 + 1) = 0 := fun Z ↦ by
      rw [divCosModes_odd, sum_range_zero, derivModes_zero, Nat.cast_zero, neg_zero, zero_mul,
        mul_zero, add_zero]
    rw [e0, e0, sub_zero, abs_zero]
    simp
  | succ l ih =>
    have hd := abs_le.mp (abs_derivModes_zero_sub_le h (2 * l + 2))
    have ih' := abs_le.mp ih
    rw [divCosModes_odd_succ, divCosModes_odd_succ, abs_le]
    push_cast at hd ih' ⊢
    constructor <;> linarith [hd.1, hd.2, ih'.1, ih'.2]

end TrigPoly2

end PDE.Analysis
