/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Double sums over `Fin m × Fin n` as programs on lists

## Motivation

A certificate can end with one inequality between rational numbers whose left side is a double
sum over two finite index types. Such a sum is a sum over finite sets, which are built on
multisets and quotients. In which form is it a program made of lists only, like the other
programs that the kernel and compiled code evaluate?

## The idea

The double sum is written with sums of lists over `List.finRange`, and Mathlib's
`Fin.sum_univ_def` turns it back into the sum over the finite sets.

## Main results

* `finListSum2 f` (all `m`, `n`, all functions into an additive commutative monoid): the double
  sum of `f i j` by sums of lists.
* `finListSum2_eq` (same scope): it is `∑ i, ∑ j, f i j`.

## Relations

Mathlib's `Fin.sum_univ_def`. Used for the final inequality of (4.77) of the nonuniqueness proof
of Hou, Wang and Yang
(`NavierStokes/Nonuniqueness/ExactCert/InverseResidualOutside/FinalSumProgram.lean` in
BlowupZoo), where the kernel evaluates two sums of `18 × 18` rational numbers.

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

/-- The double sum of `f i j` over `i : Fin m`, `j : Fin n` by sums of lists over
`List.finRange`: a program made of lists only. -/
def finListSum2 {M : Type*} [AddCommMonoid M] {m n : ℕ} (f : Fin m → Fin n → M) : M :=
  ((List.finRange m).map fun i ↦ ((List.finRange n).map fun j ↦ f i j).sum).sum

/-- The double sum by list sums is the double sum over the finite sets, for every function into
an additive commutative monoid. -/
theorem finListSum2_eq {M : Type*} [AddCommMonoid M] {m n : ℕ} (f : Fin m → Fin n → M) :
    finListSum2 f = ∑ i, ∑ j, f i j := by
  unfold finListSum2
  simp only [Fin.sum_univ_def]

end CAS.Numerics
