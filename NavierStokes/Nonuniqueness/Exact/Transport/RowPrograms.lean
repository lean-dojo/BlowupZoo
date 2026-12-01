/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Laurent.RowProgram
public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms
public import CAS.Numerics.PackedSignedRows

/-!
# The kernel programs of the forcing rows of a family of even fields and an odd field

## Motivation

The Gram form of the fields `F_j = (φ_j · ∇) v + (v · ∇) φ_j` of (4.57) of arXiv:2509.25116v3
(p. 40) is a sum over the rows `β_i` of the period rule of the forms of the rows
(`Exact/Transport/RawForcing.lean`). Which program does the kernel run at a row to test stored
integers against the matrix of the form of the row, from the cosine parts of the fields?

## The idea

At a row every transported value of a field is a cosine series in `θ`, or `sin θ` times one
(level 8's cosine parts, `LaurentKernel.cosPart`). The component `k` of the transport of a
field with the parts `b` by a field with the parts `a` is `sin^{ε_k} θ` times a polynomial in
the parts, `sin β`, `cos β` and `cos θ` (`transportRows`), with `ε = (0, 1, 1)`. A product of two
cosine series is the product of their coefficient rows, and `2 cos θ`, `4 sin² θ` are shifts. So
the three rows of a forcing field are sums of fourteen rounded products of rows for each of the
two transports (`forcingPair`). They are rounded once more, and the entry of two fields is the
moment form of their rows: the middle slots of three products of a row with a moment-weighted
row (`pairEntry`), as in level 8's kernel of the fields `Q ψ` (`Ball/QGram/TableKernel.lean`),
without rounding the weighted rows.

All rows are signed rows of SymLean (`zPack`) in slots of one width, so no bias is carried
through the products and no row is spread to wider slots. The check of a row
(`forcingRowCheck`) compares every entry with a stored integer; the kernel shares the rows of a
field between the entries because they are the same closed terms, as in level 8's `rowCheck`.
Compiled code has no such sharing: the producer of the stored value (`forcingRowSums`) takes
the first-stage vectors as arguments and keeps the rows of the fields in arrays.

The coefficient rows of the odd class (`oddLamRowOf`) are the twin of level 8's `lamRowOf`: the
six cosine kinds of the columns of an odd field, from stored conversion rows.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
row.

## Main results

Definitions only (scope: all program records, all layouts, all words and all moment rows).

* `zOfBiased`, `zProd`, `zCos`, `zSinSq`, `zMoment`, `zApply`, `scaleRow`: signed rows from
  biased rows, rounded products, the factors `2 cos θ` and `4 sin² θ`, the moment row, the
  moment-weighted row, and a biased row times a power of two.
* `Parts`, `Parts.add`, `firstParts`, `LaurentKernel.zPart`, `LaurentKernel.parts`: the nine
  cosine parts of a field as signed rows.
* `transportRows`: four times the three cosine rows of a transport.
* `ForcingLayout`, `PairRows`, `forcingPair`, `pairEntry`: the pairing rows of a field and the
  entry of two fields.
* `pairRowsOf`, `forcingEntry`, `forcingTrace`, `forcingRowCheck`: the check of a row against a
  stored value.
* `LaurentKernel.partsOfStages`, `slotsArray`, `LaurentKernel.withRows`, `forcingRowSums`: the
  stored value of a row, for compiled code.
* `oddCosNumerOf`, `oddLaurentCoeffOf`, `oddLaurentSlotOf`, `oddLamRowOf`: the coefficient rows
  of the odd class.

## Relations

`LaurentKernel`, `stageOne`, `stageTwo`, `fieldWindow`, `roundBlock`, `cosPart`
(`Profile/FiniteRank/Laurent/Program.lean`), `stageGuards`, `partGuards`
(`Laurent/RowProgram.lean`), `groupKind` (`Laurent/Bridge.lean`), `freqOf`, `cosDenom`
(`Laurent/Coefficients.lean`), `rowPartialCheckOf` (`Exact/Trial/MassRowPrograms.lean`) and
SymLean's signed rows (`zRound`, `zUp`, `zRestrict`, `zSlot`, `zGuard`, `zShift`, `zBias`,
`zSum`) are used as they are. `oddLaurentSlotOf` is the twin of `laurentSlotOf` for the odd
class, without the angular scale of the polar kinds. The instance for the November data is
`Exact/Transport/NovemberPrograms.lean`.

## What stays open

Nothing here: a definition proves nothing. No theorem about these programs is written.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.FiniteRank.Laurent

open CAS.Numerics

/-! ### Signed rows -/

/-- The signed row of a row of `n` slots of width `W` with the bias `2^(W-1)` in every slot. -/
def zOfBiased (W n x : ℕ) : ℤ := Int.sub (Int.ofNat x) (zBias W n)

/-- The product of two signed rows of `n` slots of width `W`, a row of `2n` slots, with every
slot rounded from `2^s` to `1`. -/
def zProd (W n s : ℕ) (x y : ℤ) : ℤ := zRound W (Nat.mul 2 n) s (Int.mul x y)

/-- `2 cos θ` times a centered row of cosine coefficients: the window grows by one. -/
def zCos (W : ℕ) (x : ℤ) : ℤ := Int.add x (zUp W 2 x)

/-- `4 sin² θ` times a centered row of cosine coefficients: the window grows by two. -/
def zSinSq (W : ℕ) (x : ℤ) : ℤ := Int.sub (Int.mul 2 (zUp W 2 x)) (Int.add x (zUp W 4 x))

/-- The signed moment row of `2q - 1` slots of width `W`: `c0` at the central slot `q - 1`,
minus the stored row of the negated other moments. -/
def zMoment (W q c0 moment : ℕ) : ℤ :=
  Int.sub (zUp W (Nat.sub q 1) (Int.ofNat c0)) (Int.ofNat moment)

/-- The moment-weighted row of a signed row `y` of `q` slots: the slots `q - 1, …, 2q - 2` of the
product with the moment row `μ`, a row of `3q - 1` slots. -/
def zApply (W q : ℕ) (μ y : ℤ) : ℤ :=
  zRestrict W (Nat.sub (Nat.mul 3 q) 1) (Nat.sub q 1) q (Int.mul y μ)

/-- A biased row of `n` slots of width `w` with every signed entry multiplied by `2^k`: the
row shifted up by `k` bits, less the surplus `(2^k - 1) 2^(w-1)` of the bias in every slot. -/
def scaleRow (w n k row : ℕ) : ℕ :=
  Nat.sub (Nat.shiftLeft row k)
    (constSlots w n (Nat.mul (Nat.sub (Nat.pow 2 k) 1) (slotBias w)))

/-! ### The cosine parts of a field -/

/-- The nine cosine parts of a field at a node, as signed rows of `2T + 1` slots: the transported
values are `p0`, `sin θ · p1`, `sin θ · p9`, `p3`, `sin θ · p4`, `sin θ · p5`, `sin θ · p6`, `p7`,
`p8`, `p9` (level 8's `partVec`). -/
structure Parts where
  /-- The radial table. -/
  p0 : ℤ
  /-- The polar table over `sin θ`. -/
  p1 : ℤ
  /-- The `β`-derivative of the radial table. -/
  p3 : ℤ
  /-- The `β`-derivative of the polar table over `sin θ`. -/
  p4 : ℤ
  /-- The `β`-derivative of the swirl table over `sin θ`. -/
  p5 : ℤ
  /-- The `θ`-derivative of the radial table over `sin θ`. -/
  p6 : ℤ
  /-- The `θ`-derivative of the polar table. -/
  p7 : ℤ
  /-- The `θ`-derivative of the swirl table. -/
  p8 : ℤ
  /-- The swirl table over `sin θ`. -/
  p9 : ℤ
  deriving Inhabited

/-- The parts of the sum of two fields. -/
def Parts.add (a b : Parts) : Parts :=
  ⟨Int.add a.p0 b.p0, Int.add a.p1 b.p1, Int.add a.p3 b.p3, Int.add a.p4 b.p4,
    Int.add a.p5 b.p5, Int.add a.p6 b.p6, Int.add a.p7 b.p7, Int.add a.p8 b.p8,
    Int.add a.p9 b.p9⟩

/-- The parts of a field with one angular mode `cos θ` (radial) and `sin θ` (polar) and no swirl,
on the window `T`, from its numbers at the node: `fh`, `dfh`, `gh` are half the radial factor,
half its `β`-derivative and half the polar factor; `f`, `g`, `dg` the radial factor, the polar
factor and its `β`-derivative. -/
def firstParts (W T : ℕ) (fh f gh g dfh dg : ℤ) : Parts :=
  ⟨Int.add (zUp W (Nat.sub T 1) fh) (zUp W (Nat.add T 1) fh), zUp W T g,
    Int.add (zUp W (Nat.sub T 1) dfh) (zUp W (Nat.add T 1) dfh), zUp W T dg, 0,
    zUp W T (Int.neg f), Int.add (zUp W (Nat.sub T 1) gh) (zUp W (Nat.add T 1) gh), 0, 0⟩

namespace LaurentKernel

variable (K : LaurentKernel)

/-- The cosine part `v` of the field `j` at the node `a` as a signed row: level 8's `cosPart`
without the bias. -/
def zPart (a v j : ℕ) : ℤ := zOfBiased K.W K.q (K.cosPart a v j)

/-- The nine parts of the field `j` at the node `a`. Every part is a closed term of the node
and the field, so the kernel forms it once in a declaration. -/
def parts (a j : ℕ) : Parts :=
  ⟨K.zPart a 0 j, K.zPart a 1 j, K.zPart a 3 j, K.zPart a 4 j, K.zPart a 5 j, K.zPart a 6 j,
    K.zPart a 7 j, K.zPart a 8 j, K.zPart a 9 j⟩

end LaurentKernel

/-! ### The rows of a transport -/

/-- Four times the three cosine rows of the transport of the field with the parts `b` by the
field with the parts `a`, rows of `2n + 4` slots for parts of `n = 2T + 1` slots, centred at the
slot `2T + 2`: with `t₀ = sin β`, `t₁ = cos β`, `t₂ = cos θ`,

* `a₀ t₀ t₁ (t₁ b₃ - t₀ b₀) + (1 - t₂²) t₁ (a₁ (b₆ - b₁) - a₉ b₉)`,
* `a₀ t₀ t₁ (t₁ b₄ - t₀ b₁) + a₁ t₁ (b₇ + b₀) - a₉ t₁ t₂ b₉`,
* `a₀ t₀ t₁ (t₁ b₅ - t₀ b₉) + a₁ t₁ b₈ + a₉ t₁ b₀ + a₉ t₁ t₂ b₁`.

The fourteen products of parts are rounded by `2^s`; `ρa`, `ρb`, `cb` are the numbers
`sin β cos² β`, `sin² β cos β`, `cos β` on one grid. The frame component `k` of the transport is
`sin^{ε_k} θ` times the row `k`, `ε = (0, 1, 1)`, up to the scale of the fields. -/
def transportRows (W n s : ℕ) (ρa ρb cb : ℤ) (a b : Parts) : ℤ × ℤ × ℤ :=
  let p00 := zProd W n s a.p0 b.p0
  let p01 := zProd W n s a.p0 b.p1
  let p03 := zProd W n s a.p0 b.p3
  let p04 := zProd W n s a.p0 b.p4
  let p05 := zProd W n s a.p0 b.p5
  let p09 := zProd W n s a.p0 b.p9
  let p10 := zProd W n s a.p1 b.p0
  let p11 := zProd W n s a.p1 b.p1
  let p16 := zProd W n s a.p1 b.p6
  let p17 := zProd W n s a.p1 b.p7
  let p18 := zProd W n s a.p1 b.p8
  let p90 := zProd W n s a.p9 b.p0
  let p91 := zProd W n s a.p9 b.p1
  let p99 := zProd W n s a.p9 b.p9
  let fa := Int.mul 4 ρa
  let fb := Int.mul 4 ρb
  let fc := Int.mul 4 cb
  let hc := Int.mul 2 cb
  (Int.add (Int.sub (Int.mul fa (zUp W 2 p03)) (Int.mul fb (zUp W 2 p00)))
      (Int.mul cb (zSinSq W (Int.sub (Int.sub p16 p11) p99))),
    Int.sub (Int.add (Int.sub (Int.mul fa (zUp W 2 p04)) (Int.mul fb (zUp W 2 p01)))
      (Int.mul fc (zUp W 2 (Int.add p17 p10)))) (Int.mul hc (zUp W 1 (zCos W p99))),
    Int.add (Int.add (Int.sub (Int.mul fa (zUp W 2 p05)) (Int.mul fb (zUp W 2 p09)))
      (Int.mul fc (zUp W 2 (Int.add p18 p90)))) (Int.mul hc (zUp W 1 (zCos W p91))))

/-! ### The pairing rows of a field -/

/-- The sizes of the forcing rows. -/
structure ForcingLayout where
  /-- The shift of the products of two parts. -/
  s₁ : ℕ
  /-- The shift of the forcing rows. -/
  s₂ : ℕ
  /-- The guard width of the rounded forcing rows. -/
  gX : ℕ
  /-- The shift of the stored values. -/
  r : ℕ

/-- The pairing rows of a forcing field at a node, rows of `q = 4T + 9` slots centred at the
slot `2T + 4`. -/
structure PairRows where
  /-- The rounded forcing row `0`. -/
  x0 : ℤ
  /-- The rounded forcing row `1`. -/
  x1 : ℤ
  /-- The rounded forcing row `2`. -/
  x2 : ℤ
  /-- The moment-weighted row of four times the row `0`. -/
  g0 : ℤ
  /-- The moment-weighted row of `4 sin² θ` times the row `1`. -/
  g1 : ℤ
  /-- The moment-weighted row of `4 sin² θ` times the row `2`. -/
  g2 : ℤ
  /-- Every slot of the three rounded forcing rows fits the guard width. -/
  ok : Bool
  deriving Inhabited

/-- The pairing rows of the forcing field of a field with the parts `φ` against a field with the
parts `e`, both on the window `T` in slots of width `W`. The three forcing rows are the sums of
the two transports, rounded by `2^s₂`; `μ` is the moment row of `8T + 17` slots. -/
def forcingPair (W T : ℕ) (Λ : ForcingLayout) (ρa ρb cb μ : ℤ) (φ e : Parts) : PairRows :=
  let n := Nat.add (Nat.mul 2 T) 1
  let m := Nat.add (Nat.mul 4 T) 6
  let q := Nat.add (Nat.mul 4 T) 9
  let A := transportRows W n Λ.s₁ ρa ρb cb φ e
  let B := transportRows W n Λ.s₁ ρa ρb cb e φ
  let x0 := zRound W m Λ.s₂ (Int.add A.1 B.1)
  let x1 := zRound W m Λ.s₂ (Int.add A.2.1 B.2.1)
  let x2 := zRound W m Λ.s₂ (Int.add A.2.2 B.2.2)
  ⟨zUp W 2 x0, zUp W 2 x1, zUp W 2 x2, zApply W q μ (Int.mul 4 (zUp W 2 x0)),
    zApply W q μ (zSinSq W x1), zApply W q μ (zSinSq W x2),
    zGuard W m Λ.gX x0 && zGuard W m Λ.gX x1 && zGuard W m Λ.gX x2⟩

/-- The entry of the pairing rows `x` of one field and `y` of another, rows of `q` slots of
width `W`: the sum over the three rows of the slot `q - 1` of the product of a forcing row of
`x` with the moment-weighted row of `y`. It is the moment form of the forcing rows of the two
fields with the weights `1`, `sin² θ`, `sin² θ`, times four. -/
def pairEntry (W q : ℕ) (x y : PairRows) : ℤ :=
  Int.add (Int.add (zSlot W (Nat.mul 2 q) (Nat.sub q 1) (Int.mul x.x0 y.g0))
      (zSlot W (Nat.mul 2 q) (Nat.sub q 1) (Int.mul x.x1 y.g1)))
    (zSlot W (Nat.mul 2 q) (Nat.sub q 1) (Int.mul x.x2 y.g2))

/-! ### The check of a row -/

/-- The pairing rows of the forcing field of the field `j` of the program `K` at the node `a`
against a field with the parts `e`, for the words `sb`, `cb` of `sin β`, `cos β` on the grid
`2⁻⁶²` and the moment row `μ`. -/
def pairRowsOf (K : LaurentKernel) (Λ : ForcingLayout) (μ sb cb : ℤ) (e : Parts) (a j : ℕ) :
    PairRows :=
  forcingPair K.W K.T Λ (zShift 124 (Int.mul sb (Int.mul cb cb)))
    (zShift 124 (Int.mul (Int.mul sb sb) cb)) cb μ (K.parts a j) e

/-- The entry `(i, j)` of the matrix of the forcing fields of the program `K` at the node `a`
against a field with the parts `e`. -/
def forcingEntry (K : LaurentKernel) (Λ : ForcingLayout) (μ sb cb : ℤ) (e : Parts)
    (a i j : ℕ) : ℤ :=
  pairEntry K.W (Nat.add (Nat.mul 4 K.T) 9) (pairRowsOf K Λ μ sb cb e a i)
    (pairRowsOf K Λ μ sb cb e a j)

/-- The trace of the matrix of the forcing fields of the program `K` at the node `a` against a
field with the parts `e`. -/
def forcingTrace (K : LaurentKernel) (Λ : ForcingLayout) (μ sb cb : ℤ) (e : Parts) (a : ℕ) : ℤ :=
  zSum K.F fun j ↦ forcingEntry K Λ μ sb cb e a j j

/-- **The check of the forcing row at the node `a` against a stored value `S`**, for the program
`KΦ` of the even fields, the program `Kv` of the part of the odd field that is run through the
stages (field `0` of `Kv`; same `W` and `T`), the parts `first` of the rest of the odd field, the
moment row `μ` and the words `sb`, `cb`. It tests the guards of the stages and of the parts of
both programs, the guards of the forcing rows, that every entry `(i, j)` of the matrix against
the whole odd field is within `2^r` of `2^r` times the signed slot `F i + j` of width `128` of
`S`, and that the trace of the matrix against `first` alone is at most `2^r` times the slot
`F²`. -/
def forcingRowCheck (KΦ Kv : LaurentKernel) (Λ : ForcingLayout) (g gv : ℕ → ℕ) (gS gSv : ℕ)
    (first : Parts) (μ sb cb : ℤ) (a S : ℕ) : Bool :=
  KΦ.stageGuards gS a && natAll KΦ.F (KΦ.partGuards g a) && Kv.stageGuards gSv a &&
    Kv.partGuards gv a 0 &&
    natAll KΦ.F (fun j ↦
      (pairRowsOf KΦ Λ μ sb cb (Parts.add (Kv.parts a 0) first) a j).ok &&
        (pairRowsOf KΦ Λ μ sb cb first a j).ok) &&
    rowPartialCheckOf KΦ.F Λ.r (fun m ↦ signedSlot 128 m S)
      (forcingEntry KΦ Λ μ sb cb (Parts.add (Kv.parts a 0) first) a) &&
    decide (forcingTrace KΦ Λ μ sb cb first a ≤ 2 ^ Λ.r * signedSlot 128 (KΦ.F * KΦ.F) S)

/-! ### The stored value, for compiled code -/

namespace LaurentKernel

variable (K : LaurentKernel)

/-- The rounded block `t` of a second-stage row, as a signed row. -/
def zBlock (P t : ℕ) : ℤ := zOfBiased K.W K.q (K.roundBlock P t)

/-- The parts of the field `j` from the six first-stage vectors `S0, …, S5` of a node (the
arrays radial, polar, swirl with the values, then with the `β`-derivatives). For the vectors
`K.stageOne a A βk` they are meant to be `K.parts a j`; nothing is proved about it. Every stage
is formed once. -/
def partsOfStages (S0 S1 S2 S3 S4 S5 j : ℕ) : Parts :=
  let P0 := K.stageTwo (K.fieldWindow S0 j) 0
  let P1 := K.stageTwo (K.fieldWindow S1 j) 1
  let P2 := K.stageTwo (K.fieldWindow S2 j) 2
  ⟨K.zBlock P0 0, K.zBlock P1 0, K.zBlock (K.stageTwo (K.fieldWindow S3 j) 3) 0,
    K.zBlock (K.stageTwo (K.fieldWindow S4 j) 4) 0,
    K.zBlock (K.stageTwo (K.fieldWindow S5 j) 5) 0, K.zBlock P0 1, K.zBlock P1 1, K.zBlock P2 1,
    K.zBlock P2 0⟩

/-- The program `K` with its data rows and its coefficient rows read from arrays (entry `A` of
`D` holds the rows `K.data A m`, entry `g` of `C` the rows `K.lam g l`). Compiled code reads a
row of an array at once, where `slotLookup` halves a literal at every call. -/
def withRows (D C : Array (Array ℕ)) : LaurentKernel :=
  { K with
    data := fun A m ↦ (D.getD A #[]).getD m 0
    lam := fun g l ↦ (C.getD g #[]).getD l 0 }

end LaurentKernel

/-- The slots `0, …, 2^d - 1` of width `w` of `x` appended to `acc`, by halving: compiled code
splits a literal of `2^d` rows in `d 2^d` steps on numbers of decreasing size. -/
def slotsAppend (w : ℕ) : ℕ → ℕ → Array ℕ → Array ℕ
  | 0, x, acc => acc.push (Nat.land x (slotMask w))
  | d + 1, x, acc =>
    slotsAppend w d (Nat.shiftRight x (w * 2 ^ d))
      (slotsAppend w d (Nat.land x (slotMask (w * 2 ^ d))) acc)

/-- The slots `0, …, 2^d - 1` of width `w` of `x` as an array. -/
def slotsArray (w d x : ℕ) : Array ℕ := slotsAppend w d x #[]

/-- **The stored value of the forcing row at the node `a`**, for compiled code: the entries of
the matrix against the whole odd field divided by `2^r` and rounded, at the slots `F i + j` of
width `128` with the bias `2^127`, and at the slot `F²` the trace of the matrix against `first`
divided by `2^r`, rounded and increased by one. The stages of both programs and the rows of
every field are computed once. It is the value that `forcingRowCheck` accepts; nothing is
proved about it. -/
def forcingRowSums (KΦ Kv : LaurentKernel) (Λ : ForcingLayout) (first : Parts) (μ sb cb : ℤ)
    (a : ℕ) : ℕ :=
  let q := Nat.add (Nat.mul 4 KΦ.T) 9
  let ρa := zShift 124 (Int.mul sb (Int.mul cb cb))
  let ρb := zShift 124 (Int.mul (Int.mul sb sb) cb)
  let S0 := KΦ.stageOne a 0 false
  let S1 := KΦ.stageOne a 1 false
  let S2 := KΦ.stageOne a 2 false
  let S3 := KΦ.stageOne a 0 true
  let S4 := KΦ.stageOne a 1 true
  let S5 := KΦ.stageOne a 2 true
  let e := Parts.add (Kv.partsOfStages (Kv.stageOne a 0 false) (Kv.stageOne a 1 false)
    (Kv.stageOne a 2 false) (Kv.stageOne a 0 true) (Kv.stageOne a 1 true)
    (Kv.stageOne a 2 true) 0) first
  let fields : Array Parts := Array.ofFn (n := KΦ.F) fun j ↦
    KΦ.partsOfStages S0 S1 S2 S3 S4 S5 j.val
  let rows : Array PairRows := fields.map fun φ ↦ forcingPair KΦ.W KΦ.T Λ ρa ρb cb μ φ e
  let rows0 : Array PairRows := fields.map fun φ ↦ forcingPair KΦ.W KΦ.T Λ ρa ρb cb μ φ first
  let t := rows0.foldl (fun s x ↦ Int.add s (pairEntry KΦ.W q x x)) 0
  biasedPack 128 (KΦ.F * KΦ.F + 1) fun p ↦
    cond (Nat.blt p (KΦ.F * KΦ.F))
      (zShift Λ.r (pairEntry KΦ.W q (rows.getD (p / KΦ.F) default)
        (rows.getD (p % KΦ.F) default)))
      (Int.add (zShift Λ.r t) 1)

/-! ### The coefficient rows of the odd class -/

/-- The absolute value of the numerator of the coefficient of `cos (f θ)` in the cosine kind `κ`
of the column `l` of an odd field, read from the stored conversion row `cr` (slots of width
`wc`) and quotient row `qr` (slots of width `wq`) of `l`, both with numerators over `2^(4L)`:

* `0`, the radial part: the conversion numerator at `f = 2k + 1`;
* `1`, the `θ`-derivative of the radial part over `sin θ`, and `2`, the polar part over `sin θ`:
  the quotient numerator at `f = 2s`;
* `3`, the `θ`-derivative of the polar part: `f²` times the conversion numerator at `f = 2k + 1`;
* `4`, the `θ`-derivative of the swirl part: `2l + 2` at `f = 2l + 2`;
* `5`, the swirl part over `sin θ`: `2` at `f = 2t + 1`, `t ≤ l`. -/
def oddCosNumerOf (wc wq cr qr κ l f : ℕ) : ℕ :=
  cond (Nat.beq κ 0)
    (cond (Nat.beq (f % 2) 1) (Nat.sub (slot wc (f / 2) cr) (slotBias wc)) 0) <|
  cond (Nat.ble κ 2)
    (cond (Nat.beq (f % 2) 0) (Nat.sub (slot wq (f / 2) qr) (slotBias wq)) 0) <|
  cond (Nat.beq κ 3)
    (cond (Nat.beq (f % 2) 1)
      (Nat.mul (Nat.mul f f) (Nat.sub (slot wc (f / 2) cr) (slotBias wc))) 0) <|
  cond (Nat.beq κ 4) (cond (Nat.beq f (2 * l + 2)) (2 * l + 2) 0)
    (cond (Nat.beq (f % 2) 1 && Nat.ble (f / 2) l) 2 0)

/-- The absolute value of the rounded Laurent coefficient of index `i` on the window `T` of the
kind `κ` of the column `l` of an odd field with `L` columns, scaled by `2^q`: half the
coefficient of `cos (f θ)` at the two indices `T ± f`, the coefficient itself at `f = 0`. Twin
of `laurentCoeffOf`, without the angular scale. -/
def oddLaurentCoeffOf (wc wq cr qr L T q κ l i : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul 2 (Nat.mul (Nat.shiftLeft (oddCosNumerOf wc wq cr qr κ l (freqOf T i))
      q) (cond (Nat.beq (freqOf T i) 0) 2 1))) (Nat.mul 2 (cosDenom L κ)))
    (Nat.mul 2 (Nat.mul 2 (cosDenom L κ)))

/-- The stored slot of the coefficient: the rounded coefficient with the bias `slotBias W`,
below it for the negative kind `1`. Twin of `laurentSlotOf`. -/
def oddLaurentSlotOf (wc wq cr qr L W T q κ l i : ℕ) : ℕ :=
  cond (Nat.beq κ 1) (Nat.sub (slotBias W) (oddLaurentCoeffOf wc wq cr qr L T q κ l i))
    (Nat.add (slotBias W) (oddLaurentCoeffOf wc wq cr qr L T q κ l i))

/-- The coefficient row `l` of the group `g` of an odd field with `L` columns, from the
conversion rows `cr`, `qr` of `l`: the blocks of `2T + 1` slots of width `W` of the kinds of the
group (`LaurentKernel.groupKind`). Twin of `lamRowOf`. -/
def oddLamRowOf (wc wq cr qr L W T q g l : ℕ) : ℕ :=
  packSlots W ((2 * T + 1) * groupSize g) fun i ↦
    oddLaurentSlotOf wc wq cr qr L W T q (LaurentKernel.groupKind g (i / (2 * T + 1))) l
      (i % (2 * T + 1))

/-- Every coefficient of the row `l` of the group `g` is below `2^b`. Twin of `lamBoundOf`. -/
def oddLamBoundOf (wc wq cr qr L T q b g l : ℕ) : Bool :=
  natAll ((2 * T + 1) * groupSize g) fun i ↦
    Nat.blt (oddLaurentCoeffOf wc wq cr qr L T q (LaurentKernel.groupKind g (i / (2 * T + 1))) l
      (i % (2 * T + 1))) (2 ^ b)

end NavierStokes.Nonuniqueness.FiniteRank.Laurent
