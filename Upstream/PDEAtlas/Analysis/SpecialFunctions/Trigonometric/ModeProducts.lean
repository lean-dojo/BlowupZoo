/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinModes
public import CAS.Analysis.SpecialFunctions.Trigonometric.EvenCosineSeries

/-!
# Products of trigonometric modes of one kind are even cosine series

## Motivation

The sine rule on `[0, π/2]` integrates a combination of the cosines `cos(2k x)` against `sin x`
without error (`CAS.Analysis.IsEvenCosineSeries.integral_mul_sin_eq_rule`). A product of two
finite sums of cosines, or of two finite sums of sines, is not given in that form. When is it
such a combination, and of which degree?

## The idea

When all frequencies have one parity. A product of two cosines, or of two sines, is half of
`cos((f - f') x) ± cos((f + f') x)` (`trigMode_mul_trigMode`). If `f` and `f'` have one parity,
then `|f - f'|` and `f + f'` are even, so the product is a combination of `cos(2k x)` with
`k ≤ (f + f')/2`. A product of two sums is the double sum of the products of two modes.

## Main results

* `isEvenCosineSeries_trigMode_mul_trigMode` (scope: both kinds of modes, all pairs of natural
  frequencies of one parity): the product of two modes is an even cosine series of degree
  `(f + f')/2`.
* `isEvenCosineSeries_sum_trigMode_mul_sum_trigMode` (both kinds, all pairs of finite families
  of frequencies of one parity bounded by `D`, all coefficients): the product of two
  combinations is an even cosine series of degree `D`.

## Relations

Uses the product formula `trigMode_mul_trigMode` with `trigSumSign`, `trigDiffSign`
(`PDE/Analysis/SpecialFunctions/Trigonometric/TrigPoly2.lean`), the sign `trigModeSign`
(`QuarterSinModes`) and SymLean's `CAS.Analysis.IsEvenCosineSeries` with `cos_two_mul`, `add`,
`const_mul`, `sum`, `mono`, `congr`
(`CAS/Analysis/SpecialFunctions/Trigonometric/EvenCosineSeries.lean`).
`sum_quarterSinWeight_mul_trigMode_mul_trigMode` (`QuarterSinModes`) is the sine rule on the
same product of two modes. BlowupZoo applies the second statement to the angular bases of a
stored odd field (`NavierStokes/Nonuniqueness/Exact/OddFields/AngularGram.lean`).

## What stays open

A product of a cosine and a sine is a sine series and is not treated. For frequencies of
different parity the product has cosines of odd frequency, which are not in
`IsEvenCosineSeries`.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open CAS.Analysis Finset

/-- **A product of two modes of one kind and one parity is an even cosine series.** For
frequencies `f`, `f'` of one parity, `cos(f x) cos(f' x)` and `sin(f x) sin(f' x)` are
combinations of `cos(2k x)` with `k ≤ (f + f')/2`: by `trigMode_mul_trigMode` the product is
half of `cos(|f - f'| x) ± cos((f + f') x)`, and `|f - f'|`, `f + f'` are even. -/
theorem isEvenCosineSeries_trigMode_mul_trigMode (ι : Fin 2) {f f' : ℕ}
    (hpar : f % 2 = f' % 2) :
    IsEvenCosineSeries ((f + f') / 2) (fun x ↦ trigMode ι (f * x) * trigMode ι (f' * x)) := by
  have hι : ι = 0 ∨ ι = 1 := by revert ι; decide
  obtain ⟨e, he⟩ : ∃ e : ℕ, f + f' = 2 * e := ⟨(f + f') / 2, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d : ℕ, Nat.dist f f' = 2 * d :=
    ⟨Nat.dist f f' / 2, by unfold Nat.dist; omega⟩
  have hde : d ≤ e := by unfold Nat.dist at hd; omega
  have hE : (f + f') / 2 = e := by omega
  have hsum : (trigSumSign ι ι : ℝ) = trigModeSign ι := by
    rcases hι with rfl | rfl <;> simp [trigSumSign, trigModeSign]
  have hdiff : (trigDiffSign ι ι f f' : ℝ) = 1 := by
    rcases hι with rfl | rfl <;> simp [trigDiffSign]
  have hzero : ι + ι = 0 := by rcases hι with rfl | rfl <;> decide
  have hprod : ∀ x : ℝ,
      1 / 2 * Real.cos (2 * d * x) + trigModeSign ι / 2 * Real.cos (2 * e * x) =
        trigMode ι (f * x) * trigMode ι (f' * x) := by
    intro x
    rw [trigMode_mul_trigMode, hsum, hdiff, hzero, he, hd, trigMode_zero, trigMode_zero]
    push_cast
    ring
  rw [hE]
  exact (((IsEvenCosineSeries.cos_two_mul (D := e) (k := d) hde).const_mul (1 / 2)).add
    ((IsEvenCosineSeries.cos_two_mul (D := e) (k := e) le_rfl).const_mul
      (trigModeSign ι / 2))).congr hprod

/-- **A product of two combinations of modes of one kind is an even cosine series.** Let the
frequencies `φ j`, `j ∈ s`, and `ψ j'`, `j' ∈ t`, have one parity and be at most `D`. Then for
all coefficients the product of `∑ a_j m(φ_j x)` and `∑ a'_j' m(ψ_j' x)`, with `m` the cosine or
the sine, is a combination of `cos(2k x)` with `k ≤ D`: the product is the double sum of the
products of two modes, each of which is such a combination by
`isEvenCosineSeries_trigMode_mul_trigMode`. -/
theorem isEvenCosineSeries_sum_trigMode_mul_sum_trigMode (ι : Fin 2) {κ κ' : Type*}
    (s : Finset κ) (t : Finset κ') {D : ℕ} (φ : κ → ℕ) (ψ : κ' → ℕ)
    (hpar : ∀ j ∈ s, ∀ j' ∈ t, φ j % 2 = ψ j' % 2)
    (hφ : ∀ j ∈ s, φ j ≤ D) (hψ : ∀ j' ∈ t, ψ j' ≤ D) (a : κ → ℝ) (a' : κ' → ℝ) :
    IsEvenCosineSeries D (fun x ↦ (∑ j ∈ s, a j * trigMode ι (φ j * x)) *
      ∑ j' ∈ t, a' j' * trigMode ι (ψ j' * x)) := by
  have h : ∀ x : ℝ, ∑ j ∈ s, ∑ j' ∈ t, a j * a' j' *
      (trigMode ι (φ j * x) * trigMode ι (ψ j' * x)) =
      (∑ j ∈ s, a j * trigMode ι (φ j * x)) * ∑ j' ∈ t, a' j' * trigMode ι (ψ j' * x) :=
    fun x ↦ by
      rw [sum_mul_sum]
      exact sum_congr rfl fun j _ ↦ sum_congr rfl fun j' _ ↦ by ring
  exact (IsEvenCosineSeries.sum (D := D) s fun j hj ↦
    IsEvenCosineSeries.sum (D := D) t fun j' hj' ↦
      ((isEvenCosineSeries_trigMode_mul_trigMode ι (hpar j hj j' hj')).mono (E := D)
        (by have h1 := hφ j hj; have h2 := hψ j' hj'; omega)).const_mul (a j * a' j')).congr h

end PDE.Analysis
