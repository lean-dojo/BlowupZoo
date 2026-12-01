/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.GradientFactorRows
public import CAS.Numerics.SinWeightBounds

/-!
# The kernel programs of the gradient rows for data rows of any width

## Motivation

The gradient form `c ↦ ∑ᵢ ∫ |∑ⱼ cⱼ ∂ᵢφⱼ|²` of decaying fields is a sum over the nodes of the
rule `304 × 613` of squares of the nine entries of the frame matrix of the derivative
(`Exact/Trial/GramRules.lean`). Which program does the kernel run at a `β` row to get an integer
matrix for the row, from the data rows of the fields and stored angular data?

## The idea

Level 8 writes `8 s` times the nine entries as sums of ten factor values, each a first stage in
`β` (one of six: radial, polar or swirl rows with the derivative or the quotient coefficients)
times angular rows of one of seven kinds (`eight_mul_scale_mul_eval_gradientTrig`). At the nodes
`θ_b` the factor value is `∑ₗ hₗ θₗ(b)` with the first-stage slots `h` and the stored integers
`θₗ(b)`. So the sum over `b` with integer weights `Ω_b` of a product of two factors is
`∑ₗ ∑ₗ' hₗ h'ₗ' Mₗₗ'` with the angular Gram matrix `Mₗₗ' = ∑_b Ω_b θₗ(b) θ'ₗ'(b)` of the two
kinds, which does not depend on the row or on the fields. With the first stages rounded into
127-bit slots, each such product is level 8's `massEntry` for a stored matrix
(`gradTerm`), and the row Gram entry of two fields is a signed sum of eighteen of them
(`gradRowGramOf`), for eleven matrices.

The stored values of a row are computed once by compiled code with every row and every
coefficient computed once (`gradRowArr`, `gradRowSums`); the entries of the angular Gram
matrices are computed by compiled code from the rows (`angularGramChunk`). Neither computation
proves anything.

This module has definitions only.

## Main results

Definitions only (scope: all slot widths, all roundings, all data rows, all column functions,
all numbers `n` of fields).

* `gradStage`, `gradRowStage`: the rounded first stage `s = 3 βk + arr` of the gradient factors.
* `gradTerm`, `gradRowGramOf`: the eighteen terms of the row Gram entry of two fields. The stages
  are `0` radial, `1` polar, `2` swirl with the derivative coefficients and `3, 4, 5` the same
  with the quotient coefficients; the matrices `0, …, 10` are those of the kind pairs `(0,0)`,
  `(2,2)`, `(4,4)`, `(1,1)`, `(1,2)`, `(2,1)`, `(3,3)`, `(3,0)`, `(0,3)`, `(6,6)` with the weight
  `cos²`, `(5,5)` (`gradMatrixRowKind`, `gradMatrixColKind`).
* `gradRowWeight`, `gradPartialOf`: the integer weight of a `β` row and the weighted row Gram
  entry; the check is `rowPartialCheckOf` of `Exact/Trial/MassRowPrograms.lean`.
* `cosUpperWord`, `gradAngularWeight`, `gradMatrixShift`: the integer node weights of the eleven
  matrices, upper bounds of the sine weights and for the matrix `9` of the sine weights times
  `cos²`, and the shifts that bring the entries below `2²¹⁶`.
* `angularGramEntry`, `angularGramHat`, `angularGramColumn`: the angular Gram matrix of two
  families of packed rows with integer node weights, divided by `2^s` and rounded, as columns in
  level 8's layout (slot `149 - l` of column `l'` holds the entry `(l, l')`).
* `gradComboStage`, `gradComboMatrix`, `gradStageArr`, `gradSpreadArr`, `gradCombinedArr`,
  `gradMatrixOf`, `gradRowArr`, `gradRowSums`, `signedSlotArray`, `weightedDot`,
  `angularGramChunkOf`, `angularGramChunk`: the same numbers for compiled code.

## Relations

The first stage is that of level 8's `gradientFactorRow` (`gradientOffset`, `gradientBetaCoef`,
`Profile/FiniteRank/GradientFactorRows.lean`), rounded by `roundRow`; the factors are level 8's
`gradFactorArray`, `gradFactorBeta`, `gradFactorAngular`
(`Profile/FiniteRank/GradientFactorValues.lean`): factor `v` has the stage `0, 1, 2, 3, 4, 5, 4,
3, 5, 5` and the kind `0, 2, 4, 1, 2, 4, 3, 0, 6, 5`. `massEntry`, `massSpread`, `massCombined`
and `massTanWeight` are level 8's, `sinWeightUpper` is SymLean's. The twin for the mass is
`rowGramOf`. The instance for the November data is `Exact/Trial/GradPrograms.lean`.

## What stays open

Nothing here: a definition proves nothing. The theorems about these programs are in later
modules. The stored columns are not shown to be `angularGramColumn`: their slots are within
half a unit of the scaled Gram entries when the tests of the columns pass
(`gradColumnsSound_of_checks`, `Exact/Trial/GradColumnSound.lean`). That the row Gram entries
bound the gradient form at the nodes is in `Exact/Trial/GradNodes.lean` and `GradFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank

open CAS.Numerics

/-! ### The rounded first stages -/

/-- The first stage `s = 3 βk + arr` of the gradient factors at the node `a` of the rule `N`
(`arr`: `0` radial, `1` polar, `2` swirl; `βk`: the derivative coefficients for `s < 3`, the
quotient coefficients for `3 ≤ s`), in slots of width `w`, rounded by `2^r` into 127-bit slots.
It is the first stage of level 8's `gradientFactorRow`, followed by `roundRow`. -/
def gradStage (w r N lit a s : ℕ) (rad pol sw : ℕ → ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 (cond (Nat.beq (s % 3) 1) 301 300)
    (gradientOffset 300) (gradientBetaCoef (Nat.ble 3 s) N 300 lit a)
    (cond (Nat.beq (s % 3) 0) rad (cond (Nat.beq (s % 3) 1) pol sw)))

/-- The rounded first stage `s` of field `j` at the `β` row `a` of the rule 303 (index `2a` of
the words of the rule 606). -/
def gradRowStage (w r lit : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (j s a : ℕ) : ℕ :=
  gradStage w r 606 lit (2 * a) s (rad j) (pol j) (sw j)

/-! ### The row Gram entry -/

/-- One term of the row Gram entry: the stage `s₁` of field `i` against the stage `s₂` of field
`j` through the stored matrix `m`, `∑ₗ ∑ₗ' h'ᵢₗ h'ⱼₗ' Mₗₗ'`, by level 8's `massEntry`. -/
def gradTerm (X : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (i j s₁ s₂ m : ℕ) : ℤ :=
  massEntry (massSpread (X i s₁)) (massCombined (X j s₂) (G m))

/-- **The row Gram entry of the gradient for the fields `i`, `j`** from the rounded stages
`X j s` and the columns `G m` of the eleven angular Gram matrices: the sum over the nine entries
of the frame matrix of the products of the two fields, expanded in the ten factors. The terms
are, in this order, the factor pairs `(0,0)` twice, `(1,1)`, `(2,2)`, `(3,3)`, `(4,4)`, `(5,5)`,
`(6,6)` twice, `(7,7)` twice, `(8,8)` with `cos²`, `(9,9)`, minus `(3,4)` and `(4,3)`, `(6,7)`
and `(7,6)` twice, `(0,6)`, `(6,0)`, `(0,7)`, `(7,0)`. -/
def gradRowGramOf (X : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (i j : ℕ) : ℤ :=
  2 * gradTerm X G i j 0 0 0 + gradTerm X G i j 1 1 1 + gradTerm X G i j 2 2 2 +
    gradTerm X G i j 3 3 3 + gradTerm X G i j 4 4 1 + gradTerm X G i j 5 5 2 +
    2 * gradTerm X G i j 4 4 6 + 2 * gradTerm X G i j 3 3 0 + gradTerm X G i j 5 5 9 +
    gradTerm X G i j 5 5 10 - gradTerm X G i j 3 4 4 - gradTerm X G i j 4 3 5 +
    2 * gradTerm X G i j 4 3 7 + 2 * gradTerm X G i j 3 4 8 + gradTerm X G i j 0 4 8 +
    gradTerm X G i j 4 0 7 + gradTerm X G i j 0 3 0 + gradTerm X G i j 3 0 0

/-- The integer weight `m (2⁶⁴ + m)` of the `β` row `a` of the gradient rule, with
`m = massTanWeight lit (2a)`: `2¹²⁸` times an upper bound of `sin² β / cos⁴ β`. -/
def gradRowWeight (lit a : ℕ) : ℕ :=
  Nat.mul (massTanWeight lit (2 * a)) (Nat.add (2 ^ 64) (massTanWeight lit (2 * a)))

/-- The weighted row Gram entry of the `β` row `a` for rows `X j s a` and columns `G m`. -/
def gradPartialOf (lit : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (a i j : ℕ) : ℤ :=
  (gradRowWeight lit a : ℤ) * gradRowGramOf (fun j s ↦ X j s a) G i j

/-! ### The angular Gram matrices -/

/-- The kind of the rows (the first index, the field `i`) of the stored matrix `m`. -/
def gradMatrixRowKind (m : ℕ) : ℕ := List.getD [0, 2, 4, 1, 1, 2, 3, 3, 0, 6, 5] m 0

/-- The kind of the columns (the second index, the field `j`) of the stored matrix `m`. -/
def gradMatrixColKind (m : ℕ) : ℕ := List.getD [0, 2, 4, 1, 2, 1, 3, 0, 3, 6, 5] m 0

/-- The word of `cos θ_b` at the node `b` of the rule `P`, plus one: an upper bound of
`2⁶² cos θ_b` when the words of `lit` are within one of the table. -/
def cosUpperWord (P lit b : ℕ) : ℕ := Nat.sub (Nat.add (cosWord P lit b) 1) (2 ^ 63)

/-- The integer weight of the node `b` of the rule `P` in `θ` for the stored matrix `m`: the
upper sine weight `sinWeightUpper P 100`, on the scale `P 2¹⁰⁰`; for the matrix `9` it is
multiplied by the square of `cosUpperWord`, on the scale `2¹²⁴`. -/
def gradAngularWeight (P lit m b : ℕ) : ℕ :=
  cond (Nat.beq m 9)
    (Nat.mul (sinWeightUpper P 100 (cosWord P lit) b) (Nat.pow (cosUpperWord P lit b) 2))
    (sinWeightUpper P 100 (cosWord P lit) b)

/-- The shift of the stored matrix `m`: its entries are divided by `2⁹⁴`, those of the matrix
`9` by `2²¹⁸`. -/
def gradMatrixShift (m : ℕ) : ℕ := cond (Nat.beq m 9) 218 94

/-- The integer Gram entry `∑_{b < q} Ω_b A(b) B(b)` of two packed rows `A`, `B` of signed slots
of width `w` with the node weights `Ω`. -/
def angularGramEntry (w q : ℕ) (Ω : ℕ → ℕ) (A B : ℕ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0
    (fun b acc ↦ acc + (Ω b : ℤ) * (signedSlot w b A * signedSlot w b B)) q

/-- The entry `(l, l')` of the angular Gram matrix of the rows `A l` and `B l'`, divided by
`2^s` and rounded. -/
def angularGramHat (w q : ℕ) (Ω : ℕ → ℕ) (s : ℕ) (A B : ℕ → ℕ) (l l' : ℕ) : ℤ :=
  (angularGramEntry w q Ω (A l) (B l') + 2 ^ (s - 1)) / 2 ^ s

/-- The column `l'` of the rounded angular Gram matrix in level 8's layout: slot `149 - l` of
width `massWidth` holds the entry `(l, l')`. -/
def angularGramColumn (w q : ℕ) (Ω : ℕ → ℕ) (s : ℕ) (A B : ℕ → ℕ) (l' : ℕ) : ℕ :=
  biasedPack massWidth 150 fun k ↦ angularGramHat w q Ω s A B (149 - k) l'

/-! ### The same numbers for compiled code -/

/-- The signed slots `0, …, q - 1` of a packed row as an array. -/
def signedSlotArray (w q A : ℕ) : Array ℤ :=
  Array.ofFn (n := q) fun b ↦ signedSlot w b.val A

/-- The weighted dot product `∑_{b < q} om_b x_b y_b` of arrays. -/
def weightedDot (q : ℕ) (om x y : Array ℤ) : ℤ :=
  Nat.rec (motive := fun _ ↦ ℤ) 0
    (fun b acc ↦ acc + om.getD b 0 * (x.getD b 0 * y.getD b 0)) q

/-- `cnt` columns of a rounded angular Gram matrix in one number, from the arrays of the node
weights, of the signed slots of the `150` rows of the first family and of `cnt` rows of the
second family: slot `t` of width `massWidth * 150` is the column of the row `ys t`. -/
@[noinline] def angularGramChunkOf (q s cnt : ℕ) (om : Array ℤ) (xs ys : Array (Array ℤ)) : ℕ :=
  packSlots (massWidth * 150) cnt fun t ↦
    biasedPack massWidth 150 fun k ↦
      (weightedDot q om (xs.getD (149 - k) #[]) (ys.getD t #[]) + 2 ^ (s - 1)) / 2 ^ s

/-- The columns `8c, …, 8c + cnt - 1` of the rounded angular Gram matrix of the rows `A l`,
`B l'` in one number, with every weight and every row read once. Its slots are meant to be
`angularGramColumn`; nothing is proved about it. -/
def angularGramChunk (w q : ℕ) (Ω : ℕ → ℕ) (s : ℕ) (A B : ℕ → ℕ) (c cnt : ℕ) : ℕ :=
  angularGramChunkOf q s cnt (Array.ofFn (n := q) fun b ↦ (Ω b.val : ℤ))
    (Array.ofFn (n := 150) fun l ↦ signedSlotArray w q (A l.val))
    (Array.ofFn (n := cnt) fun t ↦ signedSlotArray w q (B (8 * c + t.val)))

/-- The stage of the second field in the fifteen combined rows that the eighteen terms use. -/
def gradComboStage (t : ℕ) : ℕ := List.getD [0, 1, 2, 3, 4, 5, 4, 3, 5, 5, 4, 3, 3, 4, 0] t 0

/-- The matrix of the fifteen combined rows that the eighteen terms use. -/
def gradComboMatrix (t : ℕ) : ℕ := List.getD [0, 1, 2, 3, 1, 2, 6, 0, 9, 10, 4, 5, 7, 8, 7] t 0

/-- The rounded first stage from an array of coefficients and an array of data rows: `gradStage`
with both read once. -/
@[noinline] def gradStageArr (w r : ℕ) (coef rows : Array ℕ) (n₁ : ℕ) : ℕ :=
  roundRow w r (packedRowCombination w 150 n₁ (gradientOffset 300) (fun m ↦ coef.getD m 0)
    fun m ↦ rows.getD m 0)

/-- The spread rows of the six stages of `n` fields at one node, entry `6 j + s`, from the
arrays of the derivative and the quotient coefficients and the arrays of the data rows (entry
`3 j + arr`). -/
@[noinline] def gradSpreadArr (n w r : ℕ) (coefR coefQ : Array ℕ) (rows : Array (Array ℕ)) :
    Array ℕ :=
  Array.ofFn (n := 6 * n) fun k ↦
    massSpread (gradStageArr w r (cond (Nat.ble 3 (k.val % 6)) coefQ coefR)
      (rows.getD (3 * (k.val / 6) + k.val % 3) #[]) (cond (Nat.beq (k.val % 3) 1) 301 300))

/-- The fifteen combined rows of `n` fields, entry `15 j + t`, from the spread rows and the
array `cols` of the columns (entry `150 m + l'`). -/
@[noinline] def gradCombinedArr (n : ℕ) (cols sp : Array ℕ) : Array ℕ :=
  Array.ofFn (n := 15 * n) fun k ↦
    combinedOfSpread (sp.getD (6 * (k.val / 15) + gradComboStage (k.val % 15)) 0)
      fun l' ↦ cols.getD (150 * gradComboMatrix (k.val % 15) + l') 0

/-- The row Gram matrix of the gradient of `n` fields, entry `n i + j`, from the spread rows
`sp` and the combined rows `cb`: the eighteen terms of `gradRowGramOf`. -/
@[noinline] def gradMatrixOf (n : ℕ) (sp cb : Array ℕ) : Array ℤ :=
  Array.ofFn (n := n * n) fun idx ↦
    2 * massEntry (sp.getD (6 * (idx.val / n)) 0) (cb.getD (15 * (idx.val % n)) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 1) 0) (cb.getD (15 * (idx.val % n) + 1) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 2) 0) (cb.getD (15 * (idx.val % n) + 2) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 3) 0) (cb.getD (15 * (idx.val % n) + 3) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 4) 0) (cb.getD (15 * (idx.val % n) + 4) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 5) 0) (cb.getD (15 * (idx.val % n) + 5) 0) +
      2 * massEntry (sp.getD (6 * (idx.val / n) + 4) 0) (cb.getD (15 * (idx.val % n) + 6) 0) +
      2 * massEntry (sp.getD (6 * (idx.val / n) + 3) 0) (cb.getD (15 * (idx.val % n) + 7) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 5) 0) (cb.getD (15 * (idx.val % n) + 8) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 5) 0) (cb.getD (15 * (idx.val % n) + 9) 0) -
      massEntry (sp.getD (6 * (idx.val / n) + 3) 0) (cb.getD (15 * (idx.val % n) + 10) 0) -
      massEntry (sp.getD (6 * (idx.val / n) + 4) 0) (cb.getD (15 * (idx.val % n) + 11) 0) +
      2 * massEntry (sp.getD (6 * (idx.val / n) + 4) 0) (cb.getD (15 * (idx.val % n) + 12) 0) +
      2 * massEntry (sp.getD (6 * (idx.val / n) + 3) 0) (cb.getD (15 * (idx.val % n) + 13) 0) +
      massEntry (sp.getD (6 * (idx.val / n)) 0) (cb.getD (15 * (idx.val % n) + 13) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 4) 0) (cb.getD (15 * (idx.val % n) + 14) 0) +
      massEntry (sp.getD (6 * (idx.val / n)) 0) (cb.getD (15 * (idx.val % n) + 7) 0) +
      massEntry (sp.getD (6 * (idx.val / n) + 3) 0) (cb.getD (15 * (idx.val % n)) 0)

/-- The row Gram matrix of the gradient of `n` fields at the node `a` of the rule `N`, with the
coefficients, the data rows, the columns, the spread rows and the combined rows computed once.
Its entries are meant to be `gradRowGramOf` of the rows `gradStage`; nothing is proved about
it. -/
def gradRowArr (n w r N lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Array ℤ :=
  let sp := gradSpreadArr n w r
    (Array.ofFn (n := 301) fun m ↦ gradientBetaCoef false N 300 lit a m.val)
    (Array.ofFn (n := 301) fun m ↦ gradientBetaCoef true N 300 lit a m.val)
    (Array.ofFn (n := 3 * n) fun k ↦ Array.ofFn (n := 301) fun m ↦
      cond (Nat.beq (k.val % 3) 0) (rad (k.val / 3) m.val)
        (cond (Nat.beq (k.val % 3) 1) (pol (k.val / 3) m.val) (sw (k.val / 3) m.val)))
  gradMatrixOf n sp
    (gradCombinedArr n (Array.ofFn (n := 11 * 150) fun q ↦ G (q.val / 150) (q.val % 150)) sp)

/-- The stored value of a `β` row: the row Gram matrix at the node `a` of the rule `N` times the
weight `wt`, divided by `2^R` and rounded, in signed slots of width `128`. It is the value that
`rowPartialCheckOf n R` accepts for `gradPartialOf`; the kernel tests it. -/
def gradRowSums (n R w r N lit a : ℕ) (rad pol sw : ℕ → ℕ → ℕ) (G : ℕ → ℕ → ℕ) (wt : ℕ) : ℕ :=
  rowPartialSums n R (rowPartialStep n #[] (gradRowArr n w r N lit a rad pol sw G) wt)

end NavierStokes.Nonuniqueness.FiniteRank
