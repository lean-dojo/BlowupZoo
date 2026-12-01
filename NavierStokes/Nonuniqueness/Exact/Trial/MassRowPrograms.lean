/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassGramCheck

/-!
# The kernel programs of the mass rows for data rows of any width

## Motivation

Level 8's programs of the mass Gram matrix read data rows in slots of 127 bits and are written
for its 19 fields (`massRowStage`, `massRowGram`, `massPartial`, `massPartialCheckOf`). Which
programs does the kernel run for data rows in wider slots and for any number of fields?

## The idea

Only the first stage of level 8's program reads the data. So a first stage in slots of width
`w = r + 127` is rounded by `2^r`, slot by slot, into slots of 127 bits (`roundRow`), and from
there on level 8's programs run unchanged: the row Gram entry of two fields (`rowGramOf`), the
weighted partial sums over a range of `β` rows (`rowPartialOf`) and their check against stored
values (`rowPartialCheckOf`), now for rows `X j k a` given as a function and for `n` fields.

The stored values are computed once by compiled code, with the spread and combined rows of every
field computed once per `β` row (`rowPartialArr`, `rowPartialSums`). The kernel shares equal
subterms and compiled code does not: inside level 8's `massCombined` the spread row would be
computed again for each of its 300 uses, so the combined row is taken from the spread row
(`combinedOfSpread`). That computation proves nothing: the kernel tests its output with
`rowPartialCheckOf`.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (scope: all slot widths `w`, all roundings `r`, all rows, all numbers `n` of
fields).

* `roundRowOf`, `roundRow`: a row rounded slot by slot into narrower slots.
* `roundedStage`, `roundedRowStage`: the rounded first stage of a velocity factor, and of field
  `j`, component `c` at the `β` row `a` of the mass rule.
* `rowGramOf`, `rowPartialOf`, `rowPartialCheckOf`: the row Gram entry, the weighted partial
  sums and their check.
* `rowMatrixOf`, `combinedOfSpread`, `rowMatrixSp`, `rowMatrixSt`, `rowMatrix`,
  `rowPartialStep`, `rowPartialArr`, `rowPartialSums`: the partial sums as one array and the
  stored values, for compiled code.

## Relations

`massEntry`, `massSpread`, `massCombined`, `massRowWeight` are level 8's
(`Profile/FiniteRank/MassGramRows.lean`, `MassGramCheck.lean`); `massRowGram` is `rowGramOf` of
the rows `massRowStage`, `massPartialCheckOf` is `rowPartialCheckOf 19`, and the arrays follow
level 8's `massRowMatrixOf`, `massRowMatrixSt`, `massPartialArr` with `n` for `19`.
`CAS.Numerics.roundRowByHalving` rounds the slots of a row in the same way, without the two
reductions; its slot lemma needs every one of the `2^d` rounded slots to fit, which the slots of a
first-stage row above the last one need not do. The meaning of the programs is proved in
`Exact/Trial/MassRows.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-! ### The rounded first stage -/

/-- A row of `q` slots of width `w` rounded by `2^r`, slot by slot, into slots of width `o`, by
`d` halvings of the row (`q ≤ 2^d`). The reduction of every rounded slot modulo `2^o` does
nothing where the rounding fits, and makes the map defined on all slots. -/
def roundRowOf (w o r d q H : ℕ) : ℕ :=
  Nat.mod (mapRowByHalving (fun x ↦ Nat.mod (roundSlotBiased w o r x) (Nat.pow 2 o)) w o d H)
    (Nat.pow 2 (o * q))

/-- A row of `150` slots of width `w` rounded by `2^r`, slot by slot, into slots of width
`127`: `roundRowOf` at level 8's slot width, with eight halvings for the `150` slots. -/
def roundRow (w r H : ℕ) : ℕ :=
  roundRowOf w 127 r 8 150 H

/-- The first stage of the velocity factor of array `arr` (`0` radial, `1` polar, `2` swirl) and
`β` kind `βk` at the node `a`, in slots of width `w`, rounded by `2^r` into 127-bit slots:
level 8's `massStageOne` for wider data, followed by `roundRow`. -/
def roundedStage (w r N lit a : ℕ) (βk : Bool) (arr : ℕ) (rad pol sw : ℕ → ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 (cond (Nat.beq arr 1) 301 300) (betaOffset βk 300)
    (betaCoef βk N 300 lit a) (cond (Nat.beq arr 0) rad (cond (Nat.beq arr 1) pol sw)))

/-- The rounded first-stage row of field `j` and component `c` at the `β` row `a` of the mass
rule (index `2a` of the words of the rule 606; row `303` uses the `β`-derivatives). Twin of
`massRowStage` for data rows of width `w = r + 127`. -/
def roundedRowStage (w r lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (j c a : ℕ) : ℕ :=
  roundedStage w r 606 lit (2 * a) (Nat.beq a 303) c (rad j) (pol j) (sw j)

/-! ### The row Gram entries, the partial sums and their check -/

/-- The row Gram entry of the fields `i`, `j` from the rows `X j c` of the three components:
level 8's `massRowGram` for any rows. -/
def rowGramOf (X : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ :=
  massEntry (massSpread (X i 0)) (massCombined (X j 0) (Mcol 0)) +
    massEntry (massSpread (X i 1)) (massCombined (X j 1) (Mcol 1)) +
    massEntry (massSpread (X i 2)) (massCombined (X j 2) (Mcol 2))

/-- The weighted partial sum of the row Gram matrices over the `β` rows `a₀ ≤ a < a₀ + cnt`, for
rows `X j k a`. Level 8's `massPartial` for any rows. -/
def rowPartialOf (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (a₀ cnt i j : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0 (fun m acc ↦ acc + (massRowWeight lit (a₀ + m) : ℤ) *
    rowGramOf (fun j k ↦ X j k (a₀ + m)) Mcol i j) cnt

/-- The check of partial sums `P i j`, `i, j < n`, against `2^r` times stored values
`S (n i + j)` within `2^r`. Level 8's `massPartialCheckOf` is the case `n = 19`. -/
def rowPartialCheckOf (n r : ℕ) (S : ℕ → ℤ) (P : ℕ → ℕ → ℤ) : Bool :=
  natAll n fun i ↦ natAll n fun j ↦ decide (|P i j - 2 ^ r * S (n * i + j)| ≤ 2 ^ r)

/-! ### The stored values, for compiled code -/

/-- The row Gram matrix of one `β` row of `n` fields from arrays of the spread rows `sp` and the
combined rows `cb` of the fields and three components: entry `n i + j`. -/
@[noinline] def rowMatrixOf (n : ℕ) (sp cb : Array ℕ) : Array ℤ :=
  Array.ofFn (n := n * n) fun idx ↦
    massEntry (sp.getD (3 * (idx.val / n)) 0) (cb.getD (3 * (idx.val % n)) 0) +
      massEntry (sp.getD (3 * (idx.val / n) + 1) 0) (cb.getD (3 * (idx.val % n) + 1) 0) +
      massEntry (sp.getD (3 * (idx.val / n) + 2) 0) (cb.getD (3 * (idx.val % n) + 2) 0)

/-- The combined row of a spread row `Hs`: `massCombined H Mcol` is
`combinedOfSpread (massSpread H) Mcol` by definition. Compiled code would spread the row again at
every slot inside `massCombined`, three hundred times; here the spread row is an argument and is
computed once. -/
@[noinline] def combinedOfSpread (Hs : ℕ) (Mcol : ℕ → ℕ) : ℕ :=
  Nat.sub (Nat.mod (packedRowCombination massWidth 150 150 (slotBias 67)
      (fun l ↦ slot massWidth l Hs) Mcol) (Nat.pow 2 (massWidth * 150)))
    (constSlots massWidth 150 (Nat.sub (slotBias massWidth) massBias))

/-- The combined rows of one `β` row from the array `sp` of its spread rows (entry `3 j + k` for
field `j` and component `k`), then the row Gram matrix. -/
@[noinline] def rowMatrixSp (n : ℕ) (Mcol : ℕ → ℕ → ℕ) (sp : Array ℕ) : Array ℤ :=
  rowMatrixOf n sp
    (Array.ofFn (n := 3 * n) fun k ↦ combinedOfSpread (sp.getD k.val 0) (Mcol (k.val % 3)))

/-- The spread rows of one `β` row from the array `st` of its rows (entry `3 j + k` for field
`j` and component `k`), then the combined rows and the row Gram matrix. -/
@[noinline] def rowMatrixSt (n : ℕ) (Mcol : ℕ → ℕ → ℕ) (st : Array ℕ) : Array ℤ :=
  rowMatrixSp n Mcol (Array.ofFn (n := 3 * n) fun k ↦ massSpread (st.getD k.val 0))

/-- The row Gram matrix of `n` fields from rows `R j k`, with the rows of every field computed
once. -/
def rowMatrix (n : ℕ) (R : ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) : Array ℤ :=
  rowMatrixSt n Mcol (Array.ofFn (n := 3 * n) fun k ↦ R (k.val / 3) (k.val % 3))

/-- One step of the partial sums: `acc + w R`, entry by entry. -/
def rowPartialStep (n : ℕ) (acc R : Array ℤ) (w : ℕ) : Array ℤ :=
  Array.ofFn (n := n * n) fun idx ↦ acc.getD idx.val 0 + (w : ℤ) * R.getD idx.val 0

/-- The weighted partial sums of the row Gram matrices of the `β` rows `a₀ ≤ a < a₀ + m` as one
array, entry `n i + j`. Its entries are meant to be those of `rowPartialOf`; nothing is proved
about it, since its output is tested by `rowPartialCheckOf`. -/
def rowPartialArr (n lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Mcol : ℕ → ℕ → ℕ) (a₀ : ℕ) : ℕ → Array ℤ
  | 0 => Array.ofFn (n := n * n) fun _ ↦ 0
  | m + 1 => rowPartialStep n (rowPartialArr n lit X Mcol a₀ m)
      (rowMatrix n (fun j k ↦ X j k (a₀ + m)) Mcol) (massRowWeight lit (a₀ + m))

/-- The entries of an array of `n * n` integers divided by `2^r` and rounded, in signed slots of
width `128`: the values that `rowPartialCheckOf n r` accepts for the partial sums in the
array. -/
def rowPartialSums (n r : ℕ) (A : Array ℤ) : ℕ :=
  biasedPack 128 (n * n) fun p ↦ (A.getD p 0 + 2 ^ (r - 1)) / 2 ^ r

end NavierStokes.Nonuniqueness.FiniteRank
