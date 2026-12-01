/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.GradRowPrograms
public import Upstream.SymLean.Numerics.WeightedGramCheck

/-!
# The kernel test of the stored columns of the angular Gram matrices of the gradient rows

## Motivation

The checks of the gradient rows (`Exact/Trial/GradRowPrograms.lean`) use stored columns of
eleven angular Gram matrices, which compiled code computed. Which program does the kernel run to
test that the stored columns are the rounded Gram matrices of the angular rows?

## The idea

The entry `(l, l')` of the matrix `m` is `∑_b Ω_b θ_l(b) θ'_{l'}(b)` over the `613` nodes of the
rule in `θ`, with the integer node weights `Ω = gradAngularWeight 612 lit m` and the signed
slots of width `233` of the angular rows of the two kinds of `m`. A weight is a sum of `612`
terms that each read the table of the words, and the kernel keeps what it reads until the end of
a declaration (about 7 GB for the `613` weights). So the test reads the weights from a stored
row (`gradStoredWeight`), which is compared with the weights once. The test is SymLean's
`CAS.Numerics.weightedGramCheck` (staged): every angular row is rewritten once with its slots
multiplied by the weights, or with its slots in the reverse order, in slots wide enough for a
product of two rows; one multiplication of two such numbers then gives an entry, which is
compared with the stored slot. The slots of the rewritten rows have `608` bits, and `736` bits
for the matrix `9`, whose weights carry the square of a cosine word.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
test.

## Main results

Definitions only (scope: all node weights `Ω`, all angular rows `Θ`, all column functions `G`).

* `gradColumnWidth m`: the slot width of the rewritten rows for the matrix `m`.
* `gradStoredWeight S lit m b`: the weight of the node `b` for the matrix `m` from a stored row
  `S` of upper sine weights.
* `gradColumnsCheckOf Ω Θ G m c₀ cnt`: the test of the columns `c₀, …, c₀ + cnt - 1` of the
  stored matrix `m`.

## Relations

`gradAngularWeight`, `gradMatrixShift`, `gradMatrixRowKind`, `gradMatrixColKind` are those of
`Exact/Trial/GradRowPrograms.lean`; `massWidth` is level 8's. What a passed test proves is
`gradColumnsSound_of_checks` (`Exact/Trial/GradColumnSound.lean`). The tests of the November
data are `ExactCert/TrialGram/GradColCheck00.lean` to `GradColCheck10.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-- The slot width of the rewritten rows in the test of the stored matrix `m`: `608`, and `736`
for the matrix `9`. -/
def gradColumnWidth (m : ℕ) : ℕ := cond (Nat.beq m 9) 736 608

/-- The integer weight of the node `b` for the stored matrix `m`, read from a stored row `S` of
upper sine weights in slots of `128` bits: slot `b` of `S`, and for the matrix `9` that slot
times the square of the upper cosine word of the words `lit` of the rule `612`. It is
`gradAngularWeight 612 lit m b` when the slots of `S` are the weights `sinWeightUpper 612 100`. -/
def gradStoredWeight (S lit m b : ℕ) : ℕ :=
  cond (Nat.beq m 9) (Nat.mul (slot 128 b S) (Nat.pow (cosUpperWord 612 lit b) 2)) (slot 128 b S)

/-- **The test of the columns `c₀, …, c₀ + cnt - 1` of the stored matrix `m`**, for node weights
`Ω m b`, angular rows `Θ κ l` of `613` signed slots of width `233` and stored columns `G m l'`:
each column is a row of `150` slots of width `massWidth`, and slot `149 - l` of column `l'` is
at most `2²¹⁶` in absolute value and within half a unit of the Gram entry
`∑_b Ω_b θ_l(b) θ'_{l'}(b)` over `2^(gradMatrixShift m)`. -/
def gradColumnsCheckOf (Ω : ℕ → ℕ → ℕ) (Θ G : ℕ → ℕ → ℕ) (m c₀ cnt : ℕ) : Bool :=
  weightedGramCheck 233 (gradColumnWidth m) 613 (gradMatrixShift m) massWidth 150 (Nat.pow 2 216)
    (Ω m) (Θ (gradMatrixRowKind m)) (Θ (gradMatrixColKind m)) (G m) c₀ cnt

end NavierStokes.Nonuniqueness.FiniteRank
