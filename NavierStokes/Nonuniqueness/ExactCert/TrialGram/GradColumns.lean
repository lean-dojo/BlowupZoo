/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols00
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols01
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols02
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols03
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols04
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols05
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols06
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols07
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols08
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols09
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradCols10

/-!
# The stored columns of the angular Gram matrices of the gradient rows

## Motivation

Which column function do the checks of the gradient rows of the even inverse fields use?

## The idea

Column `l'` of the matrix `m` is slot `l' % 8` of chunk `l' / 8` of the matrix, as for level 8's
`EvenMass.massCol`. The check and the stored value of a `β` row are those of
`Exact/Trial/GradPrograms.lean` for this column function.

## Main results

Definitions only (one example, the November data).

* `trialGradChunks`, `trialGradCol`: the chunks and the columns of the eleven matrices.
* `trialGradCheck a S`: the check of the `β` row `a` against the stored value `S`.
* `trialGradRowSumsOf a`: the stored value of the `β` row `a`, for compiled code.

## Relations

The chunks are `GradCols00.lean` to `GradCols10.lean`. `trialGradCheckOf` and `trialGradSumsOf`
are those of `Exact/Trial/GradPrograms.lean`. The rows are `GradRows00.lean` to
`GradRows75.lean`.

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-trial-grad.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The chunks of the columns of the angular Gram matrix `m`. -/
def trialGradChunks (m : ℕ) : List ℕ :=
  cond (Nat.beq m 0) trialGradChunks00 <|
  cond (Nat.beq m 1) trialGradChunks01 <|
  cond (Nat.beq m 2) trialGradChunks02 <|
  cond (Nat.beq m 3) trialGradChunks03 <|
  cond (Nat.beq m 4) trialGradChunks04 <|
  cond (Nat.beq m 5) trialGradChunks05 <|
  cond (Nat.beq m 6) trialGradChunks06 <|
  cond (Nat.beq m 7) trialGradChunks07 <|
  cond (Nat.beq m 8) trialGradChunks08 <|
  cond (Nat.beq m 9) trialGradChunks09 <|
  trialGradChunks10

/-- Column `l'` of the angular Gram matrix `m`: slot `149 - l` of width `368` holds the entry
`(l, l')`. -/
def trialGradCol (m l' : ℕ) : ℕ :=
  slot (368 * 150) (l' % 8) ((trialGradChunks m).getD (l' / 8) 0)

/-- **The check of the `β` row `a`** of the gradient rule for the stored columns: the weighted
row Gram matrix of the gradients of the 18 even inverse fields is within `2³²⁰` of `2³²⁰` times
the signed slots of width `128` of `S`. -/
def trialGradCheck (a S : ℕ) : Bool := trialGradCheckOf trialGradCol a S

/-- The stored value of the `β` row `a` for the stored columns. Compiled code computes it once;
it proves nothing, and the kernel tests it with `trialGradCheck`. -/
def trialGradRowSumsOf (a : ℕ) : ℕ := trialGradSumsOf trialGradCol a

end NavierStokes.Nonuniqueness.Exact.November
