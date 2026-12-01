/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.ModeFormBoundsSine

/-!
# The forms of replaced modes: bounds from the modes up to a frequency

## Motivation

A certificate that works at an angle off a mesh stores `cos (kβ)` and `sin (kβ)` only for the
frequencies `k` up to a bound `F`. The bounds of `ModeFormBounds.lean` and
`ModeFormBoundsSine.lean` for the change of a form with the modes ask that the modes of all
frequencies are close. Do the same bounds hold when only the modes up to `F` are close?

## The idea

Each form at a frequency reads finitely many modes: a derivative at `k` reads the frequency
`k`, a quotient at `k` reads frequencies below `k`, and the quotient by the sine of a table of
cosines of degree `N` reads frequencies below `N`. Take two families that are close up to `F`
and replace the first one above `F` by the second one. A form that reads the frequencies up to
`F` only does not change, and the two families are now close at every frequency, so the bound
for all frequencies applies. This is one statement for every function of a family of modes
(`abs_sub_le_of_forall_modes_le`); the bounds of the forms are its cases.

The quotient by the cosine at an even frequency `2j` is the sum of the `j` modes of the odd
frequencies below it with the weights `±2`, for cosines and sines alike, so it changes by at
most `2j r`.

## Main results

* `TrigPoly2.abs_sub_le_of_forall_modes_le` (all real functions of a family of modes that read
  the frequencies up to `F` only, all weights): a bound for families close at all frequencies
  is a bound for families close up to `F`.
* `TrigPoly2.abs_divCosModes_even_sub_le` (all pairs of families of modes, cosines and sines,
  all `j`): the change of the quotient by the cosine at an even frequency.
* `TrigPoly2.abs_derivModes_zero_sub_le_of_le`, `abs_derivModes_one_sub_le_of_le`,
  `abs_derivModes_derivModes_zero_sub_le_of_le`, `abs_derivModes_derivModes_one_sub_le_of_le`,
  `abs_divSinModes_even_sub_le_of_le`, `abs_divCosModes_odd_sub_le_of_le`,
  `abs_divCosModes_even_sub_le_of_le`, `abs_divSinOfCosModes_odd_sub_le_of_le` (all pairs of
  families of modes close up to `F`, every frequency up to `F` that the form reads): the
  bounds of the two older modules and the new one, with the hypothesis up to `F`.

## Relations

`TrigPoly2.abs_derivModes_zero_sub_le`, `abs_derivModes_derivModes_zero_sub_le`,
`abs_divCosModes_odd_sub_le`, `abs_divSinOfCosModes_odd_sub_le` (`ModeFormBounds.lean`) and
`TrigPoly2.abs_derivModes_one_sub_le`, `abs_derivModes_derivModes_one_sub_le`,
`abs_divSinModes_even_sub_le` (`ModeFormBoundsSine.lean`) are used as they are; each is the
case of its form `_of_le` in which the modes are close at every frequency. The closed forms
are `TrigPoly2.derivModes_zero`, `derivModes_one` (PDEAtlas, `TrigPoly2Separable.lean`),
`divSinModes_one_even` (`ModeFormBoundsSine.lean`), `divCosModes_even`, `divCosModes_odd`
(`CosineQuotientModes.lean`) and `divSinOfCosModes_odd` (`CosineTableQuotientModes.lean`). The
first stages of the row program of the residual of stored odd fields of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5) use the bounds at nodes whose words are stored up to a
frequency.

## What stays open

`TrigPoly2.abs_divCosModes_derivModes_odd_sub_le` has no form `_of_le` here, and the quotient
by the sine at an odd frequency is not treated: nothing uses them.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open Finset

namespace TrigPoly2

/-! ### A form that reads the modes up to a frequency -/

/-- **A bound for families of modes close at all frequencies is a bound for families close up
to a frequency.** Let `Φ` be a real function of a family of modes that takes the same value on
two families that agree at the frequencies up to `F`, and let `|Φ X - Φ Y| ≤ w r` whenever the
modes of `X` and `Y` are within `r` at every frequency. Then `|Φ X - Φ Y| ≤ w r` whenever the
modes are within `r` at the frequencies up to `F`. For every such function, every `w` and all
families. -/
theorem abs_sub_le_of_forall_modes_le {Φ : (Fin 2 → ℕ → ℝ) → ℝ} {F : ℕ} {w : ℝ}
    (hΦ : ∀ X Y : Fin 2 → ℕ → ℝ, (∀ i, ∀ k ≤ F, X i k = Y i k) → Φ X = Φ Y)
    (hw : ∀ (X Y : Fin 2 → ℕ → ℝ) (r : ℝ), (∀ i k, |X i k - Y i k| ≤ r) →
      |Φ X - Φ Y| ≤ w * r)
    {X Y : Fin 2 → ℕ → ℝ} {r : ℝ} (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) :
    |Φ X - Φ Y| ≤ w * r := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (h 0 0 (Nat.zero_le F))
  have e : Φ X = Φ fun i k ↦ if k ≤ F then X i k else Y i k :=
    hΦ X (fun i k ↦ if k ≤ F then X i k else Y i k) fun i k hk ↦ (ite_eq_left hk).symm
  rw [e]
  refine hw (fun i k ↦ if k ≤ F then X i k else Y i k) Y r fun i k ↦ ?_
  by_cases hk : k ≤ F
  · rw [ite_eq_left hk]
    exact h i k hk
  · rw [ite_eq_right hk, sub_self, abs_zero]
    exact hr

/-! ### The quotient by the cosine at an even frequency -/

/-- The quotient by the cosine at the even frequency `2j` changes by at most `2j r`, if the
modes change by at most `r`: for all families of modes, cosines (`i = 0`) and sines (`i = 1`)
alike. -/
theorem abs_divCosModes_even_sub_le {X Y : Fin 2 → ℕ → ℝ} {r : ℝ}
    (h : ∀ i k, |X i k - Y i k| ≤ r) (i : Fin 2) (j : ℕ) :
    |divCosModes X i (2 * j) - divCosModes Y i (2 * j)| ≤ ((2 * j : ℕ) : ℝ) * r := by
  have e : divCosModes X i (2 * j) - divCosModes Y i (2 * j) =
      ∑ s ∈ range j, 2 * (-1 : ℝ) ^ (j - 1 - s) * (X i (2 * s + 1) - Y i (2 * s + 1)) := by
    rw [divCosModes_even, divCosModes_even, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring
  rw [e]
  refine (abs_sum_range_le_mul (c := 2 * r) j fun s ↦ ?_).trans_eq ?_
  · rw [abs_mul, abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (h i (2 * s + 1)) (by norm_num)
  · push_cast
    ring

/-! ### The bounds of the forms from the modes up to a frequency -/

variable {X Y : Fin 2 → ℕ → ℝ} {r : ℝ} {F : ℕ}

/-- The derivative form at a cosine of the frequency `k ≤ F` changes by at most `k r`, if the
modes of the frequencies up to `F` change by at most `r`: for all families of modes. -/
theorem abs_derivModes_zero_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) {k : ℕ}
    (hk : k ≤ F) : |derivModes X 0 k - derivModes Y 0 k| ≤ (k : ℝ) * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ derivModes A 0 k)
    (w := (k : ℝ)) (fun A B hAB ↦ ?_) (fun _ _ _ hAB ↦ abs_derivModes_zero_sub_le hAB k) h
  rw [derivModes_zero, derivModes_zero, hAB 1 k hk]

/-- The derivative form at a sine of the frequency `k ≤ F` changes by at most `k r`, if the
modes of the frequencies up to `F` change by at most `r`: for all families of modes. -/
theorem abs_derivModes_one_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) {k : ℕ}
    (hk : k ≤ F) : |derivModes X 1 k - derivModes Y 1 k| ≤ (k : ℝ) * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ derivModes A 1 k)
    (w := (k : ℝ)) (fun A B hAB ↦ ?_) (fun _ _ _ hAB ↦ abs_derivModes_one_sub_le hAB k) h
  rw [derivModes_one, derivModes_one, hAB 0 k hk]

/-- The second derivative form at a cosine of the frequency `k ≤ F` changes by at most
`k² r`, if the modes of the frequencies up to `F` change by at most `r`: for all families of
modes. -/
theorem abs_derivModes_derivModes_zero_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r)
    {k : ℕ} (hk : k ≤ F) :
    |derivModes (derivModes X) 0 k - derivModes (derivModes Y) 0 k| ≤ (k : ℝ) ^ 2 * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ derivModes (derivModes A) 0 k)
    (w := (k : ℝ) ^ 2) (fun A B hAB ↦ ?_)
    (fun _ _ _ hAB ↦ abs_derivModes_derivModes_zero_sub_le hAB k) h
  rw [derivModes_zero, derivModes_zero, derivModes_one, derivModes_one, hAB 0 k hk]

/-- The second derivative form at a sine of the frequency `k ≤ F` changes by at most `k² r`,
if the modes of the frequencies up to `F` change by at most `r`: for all families of modes. -/
theorem abs_derivModes_derivModes_one_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r)
    {k : ℕ} (hk : k ≤ F) :
    |derivModes (derivModes X) 1 k - derivModes (derivModes Y) 1 k| ≤ (k : ℝ) ^ 2 * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ derivModes (derivModes A) 1 k)
    (w := (k : ℝ) ^ 2) (fun A B hAB ↦ ?_)
    (fun _ _ _ hAB ↦ abs_derivModes_derivModes_one_sub_le hAB k) h
  rw [derivModes_one, derivModes_one, derivModes_zero, derivModes_zero, hAB 1 k hk]

/-- The quotient by the sine at the even frequency `2j ≤ F` changes by at most `2j r`, if the
modes of the frequencies up to `F` change by at most `r`: for all families of modes. -/
theorem abs_divSinModes_even_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) {j : ℕ}
    (hj : 2 * j ≤ F) :
    |divSinModes X 1 (2 * j) - divSinModes Y 1 (2 * j)| ≤ ((2 * j : ℕ) : ℝ) * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ divSinModes A 1 (2 * j))
    (w := ((2 * j : ℕ) : ℝ)) (fun A B hAB ↦ ?_)
    (fun _ _ _ hAB ↦ abs_divSinModes_even_sub_le hAB j) h
  rw [divSinModes_one_even, divSinModes_one_even]
  exact sum_congr rfl fun s hs ↦ by
    rw [hAB 0 (2 * s + 1) (by have := mem_range.mp hs; omega)]

/-- The quotient by the cosine at the odd frequency `2l + 1 ≤ F` of a cosine changes by at
most `(2l+1) r`, if the modes of the frequencies up to `F` change by at most `r`: for all
families of modes. -/
theorem abs_divCosModes_odd_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) {l : ℕ}
    (hl : 2 * l + 1 ≤ F) :
    |divCosModes X 0 (2 * l + 1) - divCosModes Y 0 (2 * l + 1)| ≤
      ((2 * l + 1 : ℕ) : ℝ) * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ divCosModes A 0 (2 * l + 1))
    (w := ((2 * l + 1 : ℕ) : ℝ)) (fun A B hAB ↦ ?_)
    (fun _ _ _ hAB ↦ abs_divCosModes_odd_sub_le hAB l) h
  have hs : ∀ s ∈ range l, 2 * (-1 : ℝ) ^ (l - 1 - s) * A 0 (2 * s + 2) =
      2 * (-1 : ℝ) ^ (l - 1 - s) * B 0 (2 * s + 2) := fun s hs ↦ by
    rw [hAB 0 (2 * s + 2) (by have := mem_range.mp hs; omega)]
  rw [divCosModes_odd, divCosModes_odd, hAB 0 0 (Nat.zero_le F), sum_congr rfl hs]

/-- The quotient by the cosine at the even frequency `2j ≤ F` changes by at most `2j r`, if
the modes of the frequencies up to `F` change by at most `r`: for all families of modes,
cosines and sines alike. -/
theorem abs_divCosModes_even_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) (i : Fin 2)
    {j : ℕ} (hj : 2 * j ≤ F) :
    |divCosModes X i (2 * j) - divCosModes Y i (2 * j)| ≤ ((2 * j : ℕ) : ℝ) * r := by
  refine abs_sub_le_of_forall_modes_le (F := F) (Φ := fun A ↦ divCosModes A i (2 * j))
    (w := ((2 * j : ℕ) : ℝ)) (fun A B hAB ↦ ?_)
    (fun _ _ _ hAB ↦ abs_divCosModes_even_sub_le hAB i j) h
  rw [divCosModes_even, divCosModes_even]
  exact sum_congr rfl fun s hs ↦ by
    rw [hAB i (2 * s + 1) (by have := mem_range.mp hs; omega)]

/-- The quotient by the sine of a table of cosines of degree `2K + 1`, at an odd frequency
`2m + 1`, changes by at most `2 (K+1) r`, if the modes of the frequencies up to `F ≥ 2K`
change by at most `r`: for all families of modes. -/
theorem abs_divSinOfCosModes_odd_sub_le_of_le (h : ∀ i, ∀ k ≤ F, |X i k - Y i k| ≤ r) {K : ℕ}
    (hK : 2 * K ≤ F) (m : ℕ) :
    |divSinOfCosModes (2 * K + 1) X 0 (2 * m + 1) -
        divSinOfCosModes (2 * K + 1) Y 0 (2 * m + 1)| ≤ ((K + 1 : ℕ) : ℝ) * 2 * r := by
  refine abs_sub_le_of_forall_modes_le (F := F)
    (Φ := fun A ↦ divSinOfCosModes (2 * K + 1) A 0 (2 * m + 1)) (w := ((K + 1 : ℕ) : ℝ) * 2)
    (fun A B hAB ↦ ?_) (fun _ _ _ hAB ↦ abs_divSinOfCosModes_odd_sub_le hAB K m) h
  rw [divSinOfCosModes_odd, divSinOfCosModes_odd]
  exact sum_congr rfl fun s hs ↦ by
    rw [hAB 1 (2 * s) (by have := mem_range.mp hs; omega)]

end TrigPoly2

end PDE.Analysis
