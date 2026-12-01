/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Kernel
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.RowBounds
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.TrigTable1212Data
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.BetaCoefficients
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenRadRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenPolRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenSwRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenA0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.EigenB0Rows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddConvRows
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddQuotRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.Assembly

/-!
# The programs of the forcing rows of the November data

## Motivation

The bound (4.83) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a matrix
above the Gram matrix of the 18 fields `F_j^U = (φ_j^U · ∇) v̄ + (v̄ · ∇) φ_j^U`. Its form is a
sum over the 1,211 rows `β_a = a π / 2424` of the forms of the rows
(`Exact/Transport/ForcingEven.lean`). Which program does the kernel run at a row for these
fields, and which numbers are stored?

## The idea

The 18 even inverse fields are run through level 8's stages with the data rows of
`Exact.Interaction.kernel`, on the mesh `1212` and with the second shift `52`, so that their
cosine parts are on the grid `2⁻⁵⁶` (`forcingKernel`). The columns `l ≥ 1` and the swirl of the
raw eigenfunction are run through the same stages (`eigenKernel`): their stored rows are
numerators on the grid `2⁻¹²⁰` in slots of 224 bits, at most `2¹¹²` in absolute value, and are
multiplied by `2³⁰` first (`eigenData`), so that the first shift `141` leaves the grid `2⁻⁷¹`
and level 8's size conditions hold; their coefficient rows are those of the odd class
(`oddLamRowSpec`). Column `0` of the eigenfunction has one angular mode: its parts are six
numbers at the row, first stages on rows of one slot (`forcingFirst`). The forcing rows are
rounded to the grid `2⁻⁴⁸` of four times the transport, and the moments of `sin θ` are on the
grid `2⁻⁵⁰`, so that an entry of the row is `64 · 22² · 2¹⁴⁶` times the entry of the form of the
row; the stored integers are the entries over `2⁵⁶` (`forcingLayout`).

The coefficient rows of the odd class and the moment row in slots of 160 bits are generated
literals: the programs take the function of the six literals and the moment literal as
arguments. The guard widths are those of a float mirror of all rows, with one or two bits of
margin, until the rows are screened.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
row.

## Main results

Definitions only (one example, the November data).

* `forcingKernel`, `eigenData`, `eigenKernel`: the two programs.
* `oddLamRowSpec`, `oddLamBoundOk`: what the six literals of the coefficient rows hold.
* `firstStageZ`, `forcingFirst`: the parts of column `0` of the raw eigenfunction.
* `forcingLayout`, `forcingGuard`, `forcingStageGuard`, `eigenGuard`, `eigenStageGuard`: the
  sizes.
* `forcingRowCheckOf lamLit momentLit a S`: the check of the row of the node `a` against the
  stored value `S`.
* `forcingRowSumsOf lamLit momentLit a`: the stored value of the row, for compiled code.

## Relations

The general programs are in `Exact/Transport/RowPrograms.lean`. The data rows of the even fields
are `Exact.Interaction.catLit0` to `catLit2`, which `Exact.Interaction.fieldRows` identifies
with the fields `November.rawInverseEven`; their coefficient rows are level 8's `evenLamLit0` to
`evenLamLit5`. The rows of the eigenfunction `eigenRad`, `eigenPol`, `eigenSw`, `eigenA0`,
`eigenB0`, the coefficients `betaCoefCosO`, `betaCoefDSinNegO` and the conversion rows
`oddConvRows`, `oddQuotRows` are those of `ExactCert/EigenResidual/`. The table of the mesh is
`trigTableLiteral1212` (`ExactCert/ForcingGram/TrigTable1212Data.lean`), the words are level 8's
`sinW`, `cosW`. The weights of the rows are `forcingWeightA`, `forcingWeightB`
(`ExactCert/ForcingGram/WeightSums.lean`). The generated modules are
`ExactCert/ForcingGram/Moment.lean`, `OddLam*.lean`, `Rows*.lean` and `RowSums.lean`
(`Computation/Exact/generate-forcing-rows.py`).

## What stays open

Nothing here: a definition proves nothing. That a passed check bounds the form of a row is not
proved.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent NavierStokes.Nonuniqueness.Exact.EigenResidual

/-! ### The two programs -/

/-- The program of the 18 even inverse fields at the rows of the mesh `1212`: the data rows and
the coefficient rows of `Exact.Interaction.kernel`, the table of the mesh `1212` and the second
shift `52`, so that the cosine parts are on the grid `2⁻⁵⁶`. -/
def forcingKernel : LaurentKernel :=
  { Interaction.kernel with
    N := 1212
    lit := trigTableLiteral1212
    r₂ := 52 }

/-- The data rows of the columns `l ≥ 1` and of the swirl of the raw eigenfunction (`A`: `0`
radial, `1` polar, `2` swirl), with every numerator multiplied by `2³⁰`: the grid `2⁻¹⁵⁰`, in
biased slots of 224 bits. -/
def eigenData (A m : ℕ) : ℕ :=
  scaleRow 224 150 30
    (cond (Nat.beq A 0) (eigenRad m) (cond (Nat.beq A 1) (eigenPol m) (eigenSw m)))

/-- The program of the columns `l ≥ 1` and of the swirl of the raw eigenfunction, one field, for
the six literals `lamLit g` of its coefficient rows and the literal `momentLit` of the moment
row in slots of 160 bits. The shifts `141` and `71` put the cosine parts on the grid `2⁻⁵⁶`. The
fields `Tp`, `Wp`, `c0`, `moment` are those of the pairing; `c`, `cG`, `d` are not used. -/
def eigenKernel (lamLit : ℕ → ℕ) (momentLit : ℕ) : LaurentKernel where
  N := 1212
  lit := trigTableLiteral1212
  F := 1
  M := 300
  L := 150
  T := 300
  Tp := 604
  w₁ := 224
  W := 160
  Wp := 160
  r₁ := 141
  r₂ := 71
  c := 2 ^ 48
  cG := 2 ^ 106
  d := 2 ^ 218
  c0 := 2 ^ 50
  data := eigenData
  lam := fun g l ↦ slotLookup (160 * 601 * groupSize g) 0 8 (lamLit g) l
  moment := momentLit

/-! ### The coefficient rows of the odd class -/

/-- The coefficient row `l` of the group `g` of the columns of the raw eigenfunction: the rounded
Laurent coefficients, scaled by `2⁵⁶`, of the kinds of the group on the window `300`, in slots
of 160 bits, from the stored conversion rows of 150 odd angular modes. The literal `lamLit g`
is meant to hold the 150 rows of the group `g`. -/
def oddLamRowSpec (g l : ℕ) : ℕ :=
  oddLamRowOf 840 852 (oddConvRows l) (oddQuotRows l) 150 160 300 56 g l

/-- Every coefficient of the row `l` of the group `g` is below `2⁶⁸`, the bound that level 8's
size condition of the second stage allows for the first shift `141`. -/
def oddLamBoundOk (g l : ℕ) : Bool :=
  oddLamBoundOf 840 852 (oddConvRows l) (oddQuotRows l) 150 300 56 68 g l

/-! ### Column `0` of the raw eigenfunction -/

/-- A first stage on `n` rows of one slot of 224 bits with the coefficients `coef`, without the
bias of its slot: the numerator over `2¹⁸²` of `firstStageValue n 300 coef rows`. -/
def firstStageZ (n : ℕ) (coef rows : ℕ → ℕ) : ℤ :=
  Int.sub (Int.ofNat (packedRowCombination 224 1 n (betaBiasE 300) coef rows))
    (Int.ofNat (slotBias 224))

/-- The parts of column `0` of the raw eigenfunction at the node `a` of the mesh `1212`, on the
grid `2⁻⁵⁶`: the radial factor `f = ∑ a_m cos ((2m+1) β)`, the polar factor
`g = ∑ b_m cos ((2m+1) β)` and their `β`-derivatives, each a first stage rounded by `2¹²⁶`, or by
`2¹²⁷` where half of it is needed. -/
def forcingFirst (a : ℕ) : Parts :=
  firstParts 160 300
    (zShift 127 (firstStageZ 300 (betaCoefCosO 1212 300 trigTableLiteral1212 a) eigenA0))
    (zShift 126 (firstStageZ 300 (betaCoefCosO 1212 300 trigTableLiteral1212 a) eigenA0))
    (zShift 127 (firstStageZ 301 (betaCoefCosO 1212 300 trigTableLiteral1212 a) eigenB0))
    (zShift 126 (firstStageZ 301 (betaCoefCosO 1212 300 trigTableLiteral1212 a) eigenB0))
    (zShift 127 (firstStageZ 300 (betaCoefDSinNegO 1212 300 trigTableLiteral1212 a) eigenA0))
    (zShift 126 (firstStageZ 301 (betaCoefDSinNegO 1212 300 trigTableLiteral1212 a) eigenB0))

/-! ### The sizes -/

/-- The sizes of the forcing rows: the products of two parts are rounded by `2⁵²` (grid `2⁻⁶⁰`),
the forcing rows by `2⁷⁴` (grid `2⁻⁴⁸`), their slots are tested against `46` bits, and the
stored values are the entries over `2⁵⁶`. With `46` bits the entries fit their slots of 160
bits: `1209 · 2⁴⁵ · (2⁴⁷ · 2⁵²) < 2¹⁵⁹`. -/
def forcingLayout : ForcingLayout := ⟨52, 74, 46, 56⟩

/-- The guard widths of the cosine parts of the even fields on the grid `2⁻⁵⁶`: those of level 8
on the grid `2⁻⁴⁰`, plus `16` bits for the grid and one of margin. The float mirror of all rows
needs `16`. -/
def forcingGuard (v : ℕ) : ℕ := Nat.add (Interaction.guard v) 17

/-- The guard widths of the cosine parts of the columns `l ≥ 1` of the raw eigenfunction on the
grid `2⁻⁵⁶`: two bits above the sizes `48, 49, -, 52, 54, 47, 53, 51, 47, 43` of the float mirror
of all rows. -/
def eigenGuard (v : ℕ) : ℕ := List.getD [50, 51, 0, 54, 56, 49, 55, 53, 49, 45] v 0

/-- The guard width of the first-stage vectors of the even fields, in slots of 186 bits: one bit
above level 8's width for the coarser mesh `606`. An estimate until the rows are screened. -/
def forcingStageGuard : ℕ := Nat.add Interaction.stageGuard 1

/-- The guard width of the first-stage vectors of the raw eigenfunction, in slots of 224 bits. An
estimate until a row is screened. -/
def eigenStageGuard : ℕ := 220

/-! ### The check and the stored value of a row -/

/-- **The check of the row of the node `a`** (`β = a π / 2424`, `1 ≤ a ≤ 1211`) against the
stored value `S`, for the literals `lamLit` of the coefficient rows of the odd class and
`momentLit` of the moment row. The entries of the matrix of the 18 forcing fields against the
raw eigenfunction are within `2⁵⁶` of `2⁵⁶` times the signed slots `18 i + j` of width `128` of
`S`, the trace of the matrix against column `0` alone is at most `2⁵⁶` times the slot `324`, and
all guards pass. -/
def forcingRowCheckOf (lamLit : ℕ → ℕ) (momentLit a S : ℕ) : Bool :=
  forcingRowCheck forcingKernel (eigenKernel lamLit momentLit) forcingLayout forcingGuard
    eigenGuard forcingStageGuard eigenStageGuard (forcingFirst a)
    (zMoment 160 1209 (2 ^ 50) momentLit) (sinW 1212 trigTableLiteral1212 a)
    (cosW 1212 trigTableLiteral1212 a) a S

/-- The stored value of the row of the node `a`: `325` signed slots of width `128`. Compiled
code computes it once, with the data rows and the coefficient rows of both programs read into
arrays; it proves nothing, and the kernel tests it with `forcingRowCheckOf`. -/
def forcingRowSumsOf (lamLit : ℕ → ℕ) (momentLit a : ℕ) : ℕ :=
  forcingRowSums
    (forcingKernel.withRows
      #[slotsArray (186 * 2700) 9 Interaction.catLit0,
        slotsArray (186 * 2700) 9 Interaction.catLit1,
        slotsArray (186 * 2700) 9 Interaction.catLit2]
      #[slotsArray (160 * 1202) 8 EvenInteraction.evenLamLit0,
        slotsArray (160 * 1202) 8 EvenInteraction.evenLamLit1,
        slotsArray (160 * 1202) 8 EvenInteraction.evenLamLit2,
        slotsArray (160 * 601) 8 EvenInteraction.evenLamLit3,
        slotsArray (160 * 601) 8 EvenInteraction.evenLamLit4,
        slotsArray (160 * 601) 8 EvenInteraction.evenLamLit5])
    ((eigenKernel lamLit momentLit).withRows
      #[Array.ofFn (n := 300) fun m ↦ eigenData 0 m.val,
        Array.ofFn (n := 301) fun m ↦ eigenData 1 m.val,
        Array.ofFn (n := 300) fun m ↦ eigenData 2 m.val]
      #[slotsArray (160 * 1202) 8 (lamLit 0), slotsArray (160 * 1202) 8 (lamLit 1),
        slotsArray (160 * 1202) 8 (lamLit 2), slotsArray (160 * 601) 8 (lamLit 3),
        slotsArray (160 * 601) 8 (lamLit 4), slotsArray (160 * 601) 8 (lamLit 5)])
    forcingLayout (forcingFirst a) (zMoment 160 1209 (2 ^ 50) momentLit)
    (sinW 1212 trigTableLiteral1212 a) (cosW 1212 trigTableLiteral1212 a) a

end NavierStokes.Nonuniqueness.Exact.November
