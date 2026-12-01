/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.SandwichLDL
public import Upstream.SymLean.Numerics.LDLProposal

/-!
# The matrix of a sandwich test for compiled code

## Motivation

A proposal of an `LDLᵀ` factor (`ldltProposal`) reads the integer matrix
`td (t U - U V U)` of a sandwich test entry by entry. Each entry of that matrix is a double sum
over the entries of `U` and `V`. When an entry of `V` is itself a long computation, for example
a sum of hundreds of stored numbers, compiled code repeats it for every term of every double
sum. How is the matrix given to the proposal so that `U` and `V` are computed once?

## The idea

Both matrices are read once into arrays, the entries of `sandwichResidual` are computed from the
arrays, and the proposal is computed in the same definition, which returns a number. This is
for compiled code only: a proposal proves nothing, and the kernel checks the factor against
`sandwichResidual` itself.

## Main results

Definitions only (scope: all sizes, all integer matrices).

* `matrixArray A`: the entries of an `n × n` integer matrix in one array.
* `sandwichResidualOfArrays`: the matrix of `td (t U - U V U)` as a function of natural numbers,
  zero outside `n × n`, from the arrays.
* `sandwichProposal w s Uz Vz a b tn td τs`: the packed proposal of a factor of that matrix.

## Relations

`sandwichResidual`, `sandwichResidualN` (`SandwichLDL.lean`) are the matrix and its form for
natural numbers; `sandwichResidualOfArrays` is meant to have the values of `sandwichResidualN`,
and nothing is proved about it. `ldltProposal`, `ldltFactor`, `ldltDiagonal`
(`LDLProposal.lean`) are the proposal and its two parts. Used for the gradient Gram matrix of
(4.80) of the nonuniqueness proof of Hou, Wang and Yang
(`NavierStokes/Nonuniqueness/ExactCert/TrialGram/GradBound.lean` in BlowupZoo), where an entry
of `V` is a sum of 302 stored numbers.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace CAS.Numerics

/-- The entries of an `n × n` integer matrix in one array, entry `n i + j`. -/
def matrixArray {n : ℕ} (A : Fin n → Fin n → ℤ) : Array ℤ :=
  Array.ofFn (n := n * n) fun idx ↦
    if h : idx.val / n < n ∧ idx.val % n < n then A ⟨idx.val / n, h.1⟩ ⟨idx.val % n, h.2⟩ else 0

/-- The entry `(i, j)` of `td (t U - U V U)` on the scale `2 ^ (2 a + b)` from the arrays `U`,
`V` of the entries of two `n × n` integer matrices, zero outside `n × n`. -/
@[noinline] def sandwichResidualOfArrays (n : ℕ) (U V : Array ℤ) (a b : ℕ) (tn td : ℤ)
    (i j : ℕ) : ℤ :=
  if i < n ∧ j < n then
    tn * 2 ^ (a + b) * U.getD (n * i + j) 0 -
      td * (List.range n).foldl (fun acc l ↦ acc +
        (List.range n).foldl (fun acc' k ↦ acc' + U.getD (n * i + k) 0 * V.getD (n * k + l) 0)
          0 * U.getD (n * l + j) 0) 0
  else 0

/-- **The packed proposal of an `LDLᵀ` factor of the matrix of a sandwich test**, with both
matrices read once into arrays: `ldltProposal w n s` for the matrix `td (t U - U V U)` and the
shift `τs`. The result is a number, so compiled code computes the two arrays once; a function of
`i`, `j` defined from the arrays would be compiled with the arrays inside it and compute them
again for every entry. -/
def sandwichProposal (w s : ℕ) {n : ℕ} (Uz Vz : Fin n → Fin n → ℤ) (a b : ℕ) (tn td τs : ℤ) : ℕ :=
  let U := matrixArray Uz
  let V := matrixArray Vz
  ldltProposal w n s (sandwichResidualOfArrays n U V a b tn td) τs

end CAS.Numerics
