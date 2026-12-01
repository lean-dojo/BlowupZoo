/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.Weights
public import NavierStokes.Nonuniqueness.Exact.Data.Layout
public import CAS.Numerics.Binary64Grid

/-!
# The coefficient rows of a table of binary64 words

## Motivation

The compensation matrix `Q` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 6.1) is stored as
six tables of binary64 numbers. The program for the radial combinations at the quadrature nodes
reads the coefficients as integers on the grid `2⁻¹²⁸`, one packed row for each radial mode. How
does a table of words become such rows without rounding, and how does the kernel know that the
rows are the table?

## The idea

A binary64 number is an integer over a power of two. When the lowest set bit of every number
of a table is `2⁻¹²⁸` or higher, every number of the table is an integer over `2¹²⁸`, and the
integer is found from the word by a shift. `wideRow` computes these integers for a row of the
table, in signed slots of `222` bits. The rows are computed once, by compiled code, when the
module that stores them is elaborated, and nothing is trusted in that step: `wideRowCheck` is a
finite test, run by the kernel, that every word of the row is a finite number on the grid, of
absolute value at most `1`, and that the stored slot is its numerator. A passing test for all
`300` rows gives the hypotheses `CoefficientRows` and `RowsOf` of the pairing certificate, and
the two budgets of the remainder are sums over the same rows.

## Main results

All for every table of `300` by `150` words (scope: all).

* `wideRows_spec`: passing tests give `CoefficientRows` and every value of the table as its
  numerator over `2 ^ 128`.
* `rowsOf_of_checks`: six tables with passing tests are the coefficient rows of an expansion
  whose coefficients are the values of the tables.
* `RowsOf.sum_abs_mul_pow_eq`: the weighted budgets of an expansion are those of its rows.

## Relations

The programs `wideRow`, `wideRows`, `wideRowCheck` are defined in `Pairing/Programs.lean`. The
decoding is SymLean's `decodeWordToGrid` with `gridSlotCheck`
(`CAS/Numerics/Binary64Grid.lean`); a word is read by `Data.word`, which undoes the flipped top
bit of the stored slot. `CoefficientRows`, `numerator`, `RowsOf` are those of
`Pairing/RadialRows.lean` and `Pairing/Weights.lean`. The certificate of the November matrix
applies `rowsOf_of_checks` to the six tables of `approx_Q.mat`.

## What stays open

A table with a number whose lowest set bit is below `2⁻¹²⁸` does not pass the test. The six
November tables pass it: their lowest set bits are at `2⁻⁹⁵` or higher.
-/

@[expose] public section

open Finset Real CAS.Numerics

namespace NavierStokes.Nonuniqueness.Exact.Ball.Pairing

/-- Row `m < 300` of the list is slot `m` of the literal. -/
theorem wideRows_getD (lit : ℕ) {m : ℕ} (hm : m < 300) :
    (wideRows lit).getD m 0 = slot (222 * 150) m lit := by
  unfold wideRows
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact hm),
    List.getElem_map, List.getElem_range]

/-- **The rows of a table.** If every row of a literal passes the test against the row of words
of a table, the literal holds coefficient rows and every number of the table is its numerator
over `2 ^ 128`. -/
theorem wideRows_spec {rows : ℕ → ℕ} {lit : ℕ}
    (h : ∀ m : Fin 300, wideRowCheck (rows m) (slot (222 * 150) m lit) = true) :
    CoefficientRows (wideRows lit) ∧ ∀ m < 300, ∀ l < 150,
      ((Data.value rows m l : ℚ) : ℝ) = (numerator (wideRows lit) m l : ℝ) / 2 ^ 128 := by
  have hrow (m : ℕ) (hm : m < 300) : slot (222 * 150) m lit < 2 ^ (222 * 150) ∧
      ∀ l < 150, gridSlotCheck 222 128 (slot (222 * 150) m lit) l (Data.word rows m l) = true ∧
        decodeWordToGridMagnitude 128 (Data.word rows m l) ≤ 2 ^ 128 := by
    have hm' := h ⟨m, hm⟩
    simp only [wideRowCheck, Bool.and_eq_true, Nat.blt_eq] at hm'
    refine ⟨hm'.1, fun l hl ↦ ?_⟩
    have := natAll_spec hm'.2 hl
    simp only [Bool.and_eq_true, Nat.ble_eq] at this
    exact this
  have hnum (m : ℕ) (hm : m < 300) (l : ℕ) (hl : l < 150) :
      numerator (wideRows lit) m l = decodeWordToGrid 128 (Data.word rows m l) := by
    unfold numerator
    rw [wideRows_getD lit hm]
    exact signedSlot_eq_decodeWordToGrid ((hrow m hm).2 l hl).1
  refine ⟨⟨fun m hm ↦ ?_, fun m hm l hl ↦ ?_⟩, fun m hm l hl ↦ ?_⟩
  · rw [wideRows_getD lit hm]
    exact (hrow m hm).1
  · have hmag := ((hrow m hm).2 l hl).2
    have e := hnum m hm l hl
    unfold numerator at e
    rw [e, decodeWordToGrid_eq]
    have hmag' : (decodeWordToGridMagnitude 128 (Data.word rows m l) : ℤ) ≤ 2 ^ 128 := by
      exact_mod_cast hmag
    split_ifs
    · rw [abs_of_nonneg (by positivity)]
      exact hmag'
    · rw [abs_neg, abs_of_nonneg (by positivity)]
      exact hmag'
  · rw [hnum m hm l hl, Data.value,
      binary64DyadicValue_eq_toRat_of_gridSlotCheck ((hrow m hm).2 l hl).1,
      FloatLib.Numerics.Interval.BinaryGrid.toRat_eq_div,
      signedSlot_eq_decodeWordToGrid ((hrow m hm).2 l hl).1]
    push_cast
    rfl

/-- **Six tables of words as the coefficient rows of an expansion.** If the coefficients of an
expansion are the values of six tables of words, its radial families are `cos((2m+1) t)` or
`sin((2m+2) t)`, and the six literals pass the tests against the tables, then the lists
`wideRows (lit s)` are the coefficient rows of the expansion. -/
theorem rowsOf_of_checks {Q : Expansion 300 150} {table : Fin 6 → ℕ → ℕ} {lit : Fin 6 → ℕ}
    (hcoef : ∀ s (m : Fin 300) (n : Fin 150),
      Q.coefficient s m n = ((Data.value (table s) m n : ℚ) : ℝ))
    (hrad : ∀ s, Q.radial s = .cosOdd ∨ Q.radial s = .sinEven)
    (h : ∀ s, ∀ m : Fin 300, wideRowCheck (table s m) (slot (222 * 150) m (lit s)) = true) :
    RowsOf Q fun s ↦ wideRows (lit s) :=
  ⟨fun s ↦ (wideRows_spec (h s)).1,
    fun s m n ↦ by rw [hcoef, (wideRows_spec (h s)).2 m m.isLt n n.isLt], hrad⟩

/-- **The weighted budgets of an expansion are those of its rows**: for every entry, base rate
and order, `∑ₘ (∑ₙ |qₘₙ|) (ρ + (2m + 2) π / 64) ^ k` is the same sum over the numerators of the
rows divided by `2 ^ 128`. -/
theorem RowsOf.sum_abs_mul_pow_eq {Q : Expansion 300 150} {rows : Fin 6 → List ℕ}
    (h : RowsOf Q rows) (s : Fin 6) (ρ : ℝ) (k : ℕ) :
    ∑ m : Fin 300, (∑ n : Fin 150, |Q.coefficient s m n|) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ k =
      ∑ m ∈ range 300, (∑ n ∈ range 150, |(numerator (rows s) m n : ℝ)| / 2 ^ 128) *
        (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ k := by
  rw [← Fin.sum_univ_eq_sum_range (fun m ↦ (∑ n ∈ range 150,
    |(numerator (rows s) m n : ℝ)| / 2 ^ 128) * (ρ + (2 * (m : ℝ) + 2) * π / 64) ^ k) 300]
  refine sum_congr rfl fun m _ ↦ ?_
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun n ↦ |(numerator (rows s) m n : ℝ)| / 2 ^ 128) 150]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [h.coefficient s m n, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 128)]

end NavierStokes.Nonuniqueness.Exact.Ball.Pairing
