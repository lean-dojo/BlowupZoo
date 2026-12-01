/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Horner's rule on natural numbers, written for the kernel

## Motivation

A kernel certificate that evaluates one polynomial at thousands of nodes pays for every
reduction step. Which form of Horner's rule costs the least there?

## The idea

Write the recurrence with `Nat.mul` and `Nat.add` on natural numbers and read the coefficients
from the top down, `acc ← acc · i + c_k`. The kernel then performs one multiplication and one
addition of literals at each step and unfolds no instance. Signed coefficients are split into
their positive and negative parts by the caller.

## Main results

* `natHornerDown`: the recurrence. `natHornerDown c i d d` is the value of the polynomial with
  the coefficients `c 0, …, c d` at `i`.
* `natHornerDown_eq_sum` (all coefficient functions, all `i`, `d`):
  `natHornerDown c i d d = ∑_{k ≤ d} c k · iᵏ`.

## Relations

`CAS.Continuum.finiteHornerEval` is Horner's rule over any semiring, and
`CAS.Polynomial.listHornerEval` its form on lists. They are the general statements; this module
is the form for bulk evaluation in the kernel.
`PDE.Analysis.SpecialFunctions.sphericalBesselCellNat` uses it for the values of spherical
Bessel functions at the nodes of a cell.

## What stays open

The link with `finiteHornerEval` is through the common sum, not a direct equation.
-/

@[expose] public section

namespace CAS.Numerics

/-- Horner's rule on natural numbers, coefficients read downwards: after `j` steps the value is
`∑_{t ≤ j} c (d - j + t) · iᵗ`. At `j = d` it is the polynomial with the coefficients
`c 0, …, c d` at `i`. -/
def natHornerDown (c : ℕ → ℕ) (i d : ℕ) : ℕ → ℕ
  | 0 => c d
  | j + 1 => Nat.add (Nat.mul (natHornerDown c i d j) i) (c (Nat.sub d (Nat.succ j)))

/-- The value after `j ≤ d` steps of `natHornerDown`. -/
theorem natHornerDown_eq_sum_of_le (c : ℕ → ℕ) (i d : ℕ) :
    ∀ j, j ≤ d → natHornerDown c i d j = ∑ t ∈ Finset.range (j + 1), c (d - j + t) * i ^ t
  | 0, _ => by simp [natHornerDown]
  | j + 1, hj => by
    have ih := natHornerDown_eq_sum_of_le c i d j (by omega)
    rw [natHornerDown, ih]
    simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq, Nat.succ_eq_add_one]
    rw [Finset.sum_range_succ' _ (j + 1), Finset.sum_mul]
    simp only [pow_zero, mul_one, Nat.add_zero]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show d - (j + 1) + (t + 1) = d - j + t by omega, pow_succ, mul_assoc]

/-- **Horner's rule on natural numbers.** For every coefficient function `c` and all `i`, `d`,
`natHornerDown c i d d = ∑_{k ≤ d} c k · iᵏ`. -/
theorem natHornerDown_eq_sum (c : ℕ → ℕ) (i d : ℕ) :
    natHornerDown c i d d = ∑ k ∈ Finset.range (d + 1), c k * i ^ k := by
  rw [natHornerDown_eq_sum_of_le c i d d le_rfl]
  simp

end CAS.Numerics
