/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import CAS.Numerics.PackedRoundComb
public import CAS.Numerics.PackedListComb
public import CAS.Numerics.LaurentGram
public import CAS.Numerics.PackedSpreadSteps
public import CAS.Numerics.IntegerRounding

/-!
# The residual kernel: the program at one `β` node in natural-number arithmetic

`ResidualKernel` holds the packed inputs of the residual checks: the stored trigonometric table of
the nodes, the data of the `F` fields side by side (four sources: radial, polar stencil and swirl
in the odd cosines, pressure in the even sines, and the three components of a table `P`
subtracted from the velocity residual, in the odd sines), the angular rows of the field families,
the data of the profile (radial, polar stencil, swirl in the odd sines) and the angular rows of its
families, with the slot widths, precisions and offsets. At the node `j` it evaluates

* the fifteen first-stage vectors of the fields (`stage1`) and the six of the profile
  (`profStage1`), with the mode values of the residual transforms (`modeNat`, `profModeNat`);
* the node constants from the stored sine and cosine of the node (`nodeConst`);
* every series of the field and of the profile by second-stage passes: the first-stage segments
  spread to wider slots, the scalars of every column at once as a rounded combination of them with
  the node constants (`packedRoundComb`), and the combination of the family rows with these scalars
  (`packedSlotComb`).

The products, residual rows and pairings follow in
`NavierStokes.Nonuniqueness.Determinant.ResidualKernelRows`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics

/-- The packed inputs and sizes of the residual program. -/
structure ResidualKernel where
  /-- The `β` mesh: nodes `jπ/(2N)`. -/
  N : ℕ
  /-- The literal of the stored `trigTable N 62`. -/
  lit : ℕ
  /-- The number of fields. -/
  F : ℕ
  /-- The number of radial modes of the fields. -/
  M : ℕ
  /-- The number of angular columns (fields and profile). -/
  L : ℕ
  /-- The number of radial modes of the profile. -/
  MA : ℕ
  /-- The slot width of the field data and of their first stage. -/
  w₁ : ℕ
  /-- The slot width of the profile data and of its first stage. -/
  wA : ℕ
  /-- The slot width of the series rows. -/
  W : ℕ
  /-- The bias of the mode values. -/
  α : ℕ
  /-- The bias of the profile mode values. -/
  αA : ℕ
  /-- The offset of the rounded field scalars. -/
  β₀ : ℕ
  /-- The offset of the rounded profile scalars. -/
  β₀A : ℕ
  /-- The slot width of the field scalar rows. -/
  Ws : ℕ
  /-- The slot width of the profile scalar rows. -/
  WsA : ℕ
  /-- `2 ^ lg ≥ L` slots of the scalar rows. -/
  lg : ℕ
  /-- The field data rows of the source `src` from the last (`nrows src` rows), `F L` signed slots
  of width `w₁` each. -/
  data : ℕ → List ℕ
  /-- The field family rows of the family `f` from the first, one per `l < L`, `famLen f + 1`
  signed slots of width `W` each (a low slot, then the coefficients of the parity of the family):
  `0` S, `1` P̂, `2` P̂', `3` E, `4` η, `5` E', `6` D, `7` PL, `8` PDL, `9` and `10` the rows of `0`
  and `1` times `μ_l`, `11` the odd sines `sin ((2l+1)θ)`. -/
  fam : ℕ → List ℕ
  /-- The profile data rows of the source `src` from the last (`pnrows src` rows), `L` signed slots
  of width `wA` each. -/
  pdata : ℕ → List ℕ
  /-- The profile family rows of the family `f` from the first, one per `l < L`, `pfamLen f + 1`
  signed slots of width `W` each (a low slot, then the coefficients of its parity). -/
  pfam : ℕ → List ℕ
  /-- The number of coefficients of the rows of a field family (the coefficients of its parity). -/
  famLen : ℕ → ℕ
  /-- The number of coefficients of the rows of a profile family. -/
  pfamLen : ℕ → ℕ
  /-- The stored sums of the field data rows of every source. -/
  dataSum : ℕ → ℕ
  /-- The stored sums of the field family rows of every family. -/
  famSum : ℕ → ℕ
  /-- The stored sums of the profile data rows of every source. -/
  pdataSum : ℕ → ℕ
  /-- The stored sums of the profile family rows of every family. -/
  pfamSum : ℕ → ℕ

namespace ResidualKernel

variable (K : ResidualKernel)



/-- The number of data rows of a field source: `M + 1`, `M + 2` (stencil), `M + 1`, `M`, and
`M + 1` for the three components of `P`. -/
def nrows (src : ℕ) : ℕ :=
  cond (Nat.beq src 1) (K.M + 2) <|
  cond (Nat.beq src 3) (K.M) <|
  K.M + 1

/-- The number of data rows of a profile source: `MA` (radial, swirl), `MA + 1` (stencil). -/
def pnrows (src : ℕ) : ℕ := cond (Nat.beq src 1) (K.MA + 1) K.MA

/-- The stored cosine (`i = 0`) or sine (`i = 1`) of frequency `f` at the node `j`, as the biased
slot `value + 2^63`. -/
def rawTrig (i f j : ℕ) : ℕ := slot 64 (2 * (f * j % (4 * K.N)) + i) K.lit

/-- The biased mode values `κ_m + α` of the residual transforms at the node `j`, in natural
numbers: `0` the odd cosines at `2^62`, `1` minus `(2m+1)` times the odd sines, `2` minus
`(2m+1)²` times the odd cosines rounded to `2^50`, `3` the even sines, `4` `(2m+2)` times the
even cosines, `5` the quotients of the even sines by `cos β`, `6` the odd sines. -/
def modeNat (tr j m : ℕ) : ℕ :=
  cond (Nat.beq tr 0) (Nat.add (K.rawTrig 0 (2 * m + 1) j) (Nat.sub K.α (2 ^ 63))) <|
  cond (Nat.beq tr 1) (Nat.sub (Nat.add (Nat.mul (2 * m + 1) (2 ^ 63)) K.α) (Nat.mul (2 * m + 1)
      (K.rawTrig 1 (2 * m + 1) j))) <|
  cond (Nat.beq tr 2) (Nat.div (Nat.sub (Nat.add (Nat.mul ((2 * m + 1) ^ 2) (2 ^ 63)) (Nat.add (2 ^
      11) (Nat.mul K.α (2 ^ 12)))) (Nat.mul ((2 * m + 1) ^ 2) (K.rawTrig 0 (2 * m + 1) j))) (2 ^
      12)) <|
  cond (Nat.beq tr 3) (Nat.add (K.rawTrig 1 (2 * m + 2) j) (Nat.sub K.α (2 ^ 63))) <|
  cond (Nat.beq tr 4) (Nat.sub (Nat.add (Nat.mul (2 * m + 2) (K.rawTrig 0 (2 * m + 2) j)) K.α)
      (Nat.mul (2 * m + 2) (2 ^ 63))) <|
  cond (Nat.beq tr 5) (pressQuotNat K j m) <|
  Nat.add (K.rawTrig 1 (2 * m + 1) j) (Nat.sub K.α (2 ^ 63))
where
  /-- The biased quotient recursion `Q_0 = 2 s_1`, `Q_{m+1} = -Q_m + 2 s_{2m+3}`. -/
  pressQuotNat (K : ResidualKernel) (j : ℕ) : ℕ → ℕ
    | 0 => Nat.sub (Nat.add (Nat.mul 2 (K.rawTrig 1 1 j)) K.α) (2 ^ 64)
    | m + 1 => Nat.sub (Nat.add (Nat.mul 2 K.α) (Nat.mul 2 (K.rawTrig 1 (2 * m + 3) j)))
        (Nat.add (pressQuotNat K j m) (2 ^ 64))

/-- The combination of the data rows of the source `src` with the mode values `tr`. -/
def stageComb (src tr j : ℕ) : ℕ :=
  packedRevComb K.w₁ (K.F * K.L) (K.nrows src) K.α (K.modeNat tr j) (K.data src)
    (K.dataSum src)

/-- The field first-stage vector `v` at the node `j`: source `v / 3` and transform `v % 3` for the
velocity sources `v < 9`, the pressure transforms `3, 4, 5` for `v = 9, 10, 11`, and the
components of `P` in the odd sines for `v = 12, 13, 14`, with literal source and
transform indices. -/
def stage1 (v j : ℕ) : ℕ :=
  cond (Nat.beq v 0) (K.stageComb 0 0 j) <|
  cond (Nat.beq v 1) (K.stageComb 0 1 j) <|
  cond (Nat.beq v 2) (K.stageComb 0 2 j) <|
  cond (Nat.beq v 3) (K.stageComb 1 0 j) <|
  cond (Nat.beq v 4) (K.stageComb 1 1 j) <|
  cond (Nat.beq v 5) (K.stageComb 1 2 j) <|
  cond (Nat.beq v 6) (K.stageComb 2 0 j) <|
  cond (Nat.beq v 7) (K.stageComb 2 1 j) <|
  cond (Nat.beq v 8) (K.stageComb 2 2 j) <|
  cond (Nat.beq v 9) (K.stageComb 3 3 j) <|
  cond (Nat.beq v 10) (K.stageComb 3 4 j) <|
  cond (Nat.beq v 11) (K.stageComb 3 5 j) <|
  cond (Nat.beq v 12) (K.stageComb 4 6 j) <|
  cond (Nat.beq v 13) (K.stageComb 5 6 j) <|
  K.stageComb 6 6 j

/-- The biased profile mode values: the odd sines (`tr = 0`) and `(2m+1)` times the odd cosines,
at `2^62`, offset by `αA`. -/
def profModeNat (tr j m : ℕ) : ℕ :=
  cond (Nat.beq tr 0) (Nat.add (K.rawTrig 1 (2 * m + 1) j) (Nat.sub K.αA (2 ^ 63)))
    (Nat.sub (Nat.add (Nat.mul (2 * m + 1) (K.rawTrig 0 (2 * m + 1) j)) K.αA)
      (Nat.mul (2 * m + 1) (2 ^ 63)))

/-- The combination of the profile data rows of the source `src` with the mode values `tr`. -/
def profComb (src tr j : ℕ) : ℕ :=
  packedRevComb K.wA K.L (K.pnrows src) K.αA (K.profModeNat tr j) (K.pdata src) (K.pdataSum src)

/-- The profile first-stage vector `v`: source `v / 2`, transform `v % 2`, by literal indices. -/
def profStage1 (v j : ℕ) : ℕ :=
  cond (Nat.beq v 0) (K.profComb 0 0 j) <|
  cond (Nat.beq v 1) (K.profComb 0 1 j) <|
  cond (Nat.beq v 2) (K.profComb 1 0 j) <|
  cond (Nat.beq v 3) (K.profComb 1 1 j) <|
  cond (Nat.beq v 4) (K.profComb 2 0 j) <|
  K.profComb 2 1 j

/-! ### Node constants -/

/-- The stored sine and cosine of the node `j` at `2^62`. -/
def nodeSin (j : ℕ) : ℤ := signedSlot 64 (2 * (j % (4 * K.N)) + 1) K.lit

/-- See `nodeSin`. -/
def nodeCos (j : ℕ) : ℤ := signedSlot 64 (2 * (j % (4 * K.N))) K.lit

/-- `⌊(2 num + den) / (2 den)⌋`, which rounds `num / den` to the nearest integer, halves up. -/
def rDiv (num : ℤ) (den : ℕ) : ℤ := (2 * num + den) / ((2 * den : ℕ) : ℤ)

/-- The node constants at `2^48` from the stored sine `nodeSin j` and cosine `nodeCos j` of the
node: `0` sin β, `1` cos β, `2` sin β cos β / 22, `3` cos β / 22, `4` to `7` the coefficients
`coefU`, `coefD1`, `coefD2`, `coefN` of the field-only part at the scale `22`
(`coefN 22 β = -cos β / (22² sin β)`), `8` and `9` the products of `2` with `1` and `0`,
`10` sin β / 22, `11` sin² β / 22, `12` `1 / 22`. -/
def nodeConst (j n : ℕ) : ℤ :=
  cond (Nat.beq n 0) (roundShift 14 (K.nodeSin j)) <|
  cond (Nat.beq n 1) (roundShift 14 (K.nodeCos j)) <|
  cond (Nat.beq n 2) (rDiv (K.nodeSin j * K.nodeCos j) (22 * 2 ^ 76)) <|
  cond (Nat.beq n 3) (rDiv (K.nodeCos j) (22 * 2 ^ 14)) <|
  cond (Nat.beq n 4) (rDiv (-242 * K.nodeSin j * K.nodeCos j * ((2 ^ 124 : ℕ) : ℤ) + 3 *
      K.nodeSin j * K.nodeCos j ^ 3) (484 * 2 ^ 200)) <|
  cond (Nat.beq n 5) (rDiv (-242 * K.nodeSin j ^ 2 * ((2 ^ 124 : ℕ) : ℤ) - 2 * K.nodeCos j ^ 4
      + 2 * K.nodeSin j ^ 2 * K.nodeCos j ^ 2) (484 * 2 ^ 200)) <|
  cond (Nat.beq n 6) (rDiv (-(K.nodeSin j * K.nodeCos j ^ 3)) (484 * 2 ^ 200)) <|
  cond (Nat.beq n 7) (rDiv (-(K.nodeCos j * ((2 ^ 48 : ℕ) : ℤ))) (484 * (K.nodeSin j).toNat)) <|
  cond (Nat.beq n 8) (roundShift 48 (rDiv (K.nodeSin j * K.nodeCos j) (22 * 2 ^ 76) *
      roundShift 14 (K.nodeCos j))) <|
  cond (Nat.beq n 9) (roundShift 48 (rDiv (K.nodeSin j * K.nodeCos j) (22 * 2 ^ 76) *
      roundShift 14 (K.nodeSin j))) <|
  cond (Nat.beq n 10) (rDiv (K.nodeSin j) (22 * 2 ^ 14)) <|
  cond (Nat.beq n 11) (rDiv (K.nodeSin j ^ 2) (22 * 2 ^ 76)) <|
  rDiv ((2 ^ 48 : ℕ) : ℤ) 22

/-! ### Second-stage passes

The passes read the first-stage vectors through a function `st` (field) or `pst` (profile): at a
node `j` these are `fun v ↦ K.stage1 v j` and `fun v ↦ K.profStage1 v j`, and a check may replace
them by stored vectors equal to them. -/

/-- The segment of the field `a` in the first-stage vector `v`, spread to slots of width `Ws`, by
literal indices so that every segment is evaluated once. -/
def fieldVec (st : ℕ → ℕ) (a v : ℕ) : ℕ :=
  cond (Nat.beq v 0) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 0))) <|
  cond (Nat.beq v 1) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 1))) <|
  cond (Nat.beq v 2) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 2))) <|
  cond (Nat.beq v 3) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 3))) <|
  cond (Nat.beq v 4) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 4))) <|
  cond (Nat.beq v 5) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 5))) <|
  cond (Nat.beq v 6) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 6))) <|
  cond (Nat.beq v 7) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 7))) <|
  cond (Nat.beq v 8) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 8))) <|
  cond (Nat.beq v 9) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 9))) <|
  cond (Nat.beq v 10) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 10))) <|
  cond (Nat.beq v 11) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 11))) <|
  cond (Nat.beq v 12) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 12))) <|
  cond (Nat.beq v 13) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 13))) <|
  spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 14))

/-- A pass group: the terms `(c, v)` of the coefficient `c` on the first-stage vector `v`, and the
family. -/
abbrev PassGroup := List (ℤ × ℕ) × ℕ

/-- The scalars of a field pass group, every slot `l` the combination of the slots `l` of its
vectors rounded from `2^(99+48)` to `2^48` and offset by `β₀`. -/
def groupScalars (st : ℕ → ℕ) (a : ℕ) (cs : List (ℤ × ℕ)) : ℕ :=
  packedRoundComb K.Ws K.w₁ K.L 99 K.β₀
    (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.fieldVec st a c.2))

/-- The row of a field pass group: its scalars on the rows of its family. -/
def groupRow (st : ℕ → ℕ) (a : ℕ) (g : PassGroup) : ℕ :=
  packedSlotComb K.W (K.famLen g.2 + 1) K.L K.β₀ K.Ws (K.groupScalars st a g.1) (K.fam g.2)
    (K.famSum g.2)

/-- The groups of the field series `p` at the node `j`: `0` the field-only part of the radial
residual, `1` `U_0`, `2` `cos β ∂_β U_0 - sin β U_0`, `3` the polar field-only part, `4` `U_1`,
`5` the polar weighted derivative, `6` `∂_θ U_0`, `7` `∂_θ U_1`, `8` and `9` the swirl field-only
part (drift and radial Laplacian, angular Laplacian), `10` `U_2`, `11` the swirl weighted
derivative, `12` `∂_θ U_2`, `13` `U_2 / sin θ`, `14` and `15` the reduced pressure gradients. The
terms with the factor `μ_l` form a second group on the families `9`, `10`; the components of `P`
are subtracted from the field-only parts `0`, `3`, `8` (vectors `12`, `13`, `14` on the families
`7`, `11`, `3` of `cos ((2l+1)θ)`, `sin ((2l+1)θ)`, `sin ((2l+2)θ)`). -/
def fieldProgram (j p : ℕ) : List PassGroup :=
  let one : ℤ := ((2 ^ 48 : ℕ) : ℤ)
  let d2 : ℤ := ((2 ^ 12 : ℕ) : ℤ)
  cond (Nat.beq p 0) ([([(K.nodeConst j 4 - 2 * K.nodeConst j 7, 0), (K.nodeConst j 5, 1),
      (K.nodeConst j 6 * d2, 2), (K.nodeConst j 7, 3)], 0), ([(-K.nodeConst j 7, 0)], 9),
      ([(-one, 12)], 7)]) <|
  cond (Nat.beq p 1) ([([(one, 0)], 0)]) <|
  cond (Nat.beq p 2) ([([(K.nodeConst j 1, 1), (-K.nodeConst j 0, 0)], 0)]) <|
  cond (Nat.beq p 3) ([([(K.nodeConst j 4, 3), (K.nodeConst j 5, 4), (K.nodeConst j 6 * d2, 5)],
      1), ([(-K.nodeConst j 7, 3), (4 * K.nodeConst j 7, 0)], 10), ([(-one, 13)], 11)]) <|
  cond (Nat.beq p 4) ([([(one, 3)], 1)]) <|
  cond (Nat.beq p 5) ([([(K.nodeConst j 1, 4), (-K.nodeConst j 0, 3)], 1)]) <|
  cond (Nat.beq p 6) ([([(2 * one, 0)], 10)]) <|
  cond (Nat.beq p 7) ([([(one, 3)], 2)]) <|
  cond (Nat.beq p 8) ([([(K.nodeConst j 4, 6), (K.nodeConst j 5, 7), (K.nodeConst j 6 * d2, 8),
      (-one, 14)], 3)]) <|
  cond (Nat.beq p 9) ([([(K.nodeConst j 7, 6)], 4)]) <|
  cond (Nat.beq p 10) ([([(one, 6)], 3)]) <|
  cond (Nat.beq p 11) ([([(K.nodeConst j 1, 7), (-K.nodeConst j 0, 6)], 3)]) <|
  cond (Nat.beq p 12) ([([(one, 6)], 5)]) <|
  cond (Nat.beq p 13) ([([(one, 6)], 6)]) <|
  cond (Nat.beq p 14) ([([(K.nodeConst j 10, 10), (-K.nodeConst j 11, 11)], 7)]) <|
  [([(K.nodeConst j 12, 11)], 8)]

/-- The family of the first group of the field series `p`: the groups of a series have families
of one parity. -/
def seriesFam (j p : ℕ) : ℕ := ((K.fieldProgram j p).headD ([], 0)).2

/-- The field series `p` of the field `a` at the node `j` from the first-stage vectors `st`: the
sum of its group rows. -/
def fieldSeriesOf (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  biasedRowsSum K.W (K.famLen (K.seriesFam j p) + 1) ((K.fieldProgram j p).map (K.groupRow st a))

/-- The profile first-stage vector `v` spread to slots of width `WsA`, by literal indices. -/
def profVecS (pst : ℕ → ℕ) (v : ℕ) : ℕ :=
  cond (Nat.beq v 0) (spread K.wA K.WsA K.lg (pst 0)) <|
  cond (Nat.beq v 1) (spread K.wA K.WsA K.lg (pst 1)) <|
  cond (Nat.beq v 2) (spread K.wA K.WsA K.lg (pst 2)) <|
  cond (Nat.beq v 3) (spread K.wA K.WsA K.lg (pst 3)) <|
  cond (Nat.beq v 4) (spread K.wA K.WsA K.lg (pst 4)) <|
  spread K.wA K.WsA K.lg (pst 5)

/-- The row of a profile pass: scalars rounded from `2^(194+48)` to `2^48`, offset by `β₀A`. -/
def profPass (pst : ℕ → ℕ) (g : PassGroup) : ℕ :=
  packedSlotComb K.W (K.pfamLen g.2 + 1) K.L K.β₀A K.WsA (packedRoundComb K.WsA K.wA K.L 194 K.β₀A
    (g.1.map fun c ↦ (c.1.toNat, (-c.1).toNat, K.profVecS pst c.2))) (K.pfam g.2) (K.pfamSum g.2)

/-- The group and the family of the profile series `p` at the node `j` (vectors `2 src + tr`,
families `0` scalar, `1` its derivative, `2` polar, `3` its derivative, `4` swirl, `5` its
derivative, `6` the swirl quotient). -/
def profProgram (j p : ℕ) : PassGroup :=
  cond (Nat.beq p 0) (([(K.nodeConst j 2, 0)], 0)) <|
  cond (Nat.beq p 1) (([(K.nodeConst j 3, 2)], 2)) <|
  cond (Nat.beq p 2) (([(-K.nodeConst j 3, 0)], 1)) <|
  cond (Nat.beq p 3) (([(K.nodeConst j 3, 4)], 4)) <|
  cond (Nat.beq p 4) (([(K.nodeConst j 8, 1), (-K.nodeConst j 9, 0)], 0)) <|
  cond (Nat.beq p 5) (([(K.nodeConst j 8, 3), (-K.nodeConst j 9, 2)], 2)) <|
  cond (Nat.beq p 6) (([(K.nodeConst j 3, 2)], 3)) <|
  cond (Nat.beq p 7) (([(K.nodeConst j 3, 0)], 0)) <|
  cond (Nat.beq p 8) (([(K.nodeConst j 3, 4)], 6)) <|
  cond (Nat.beq p 9) (([(K.nodeConst j 8, 5), (-K.nodeConst j 9, 4)], 4)) <|
  ([(K.nodeConst j 3, 4)], 5)

/-- `∑ |c|` over the terms of a pass group. -/
def coefAbsSum (cs : List (ℤ × ℕ)) : ℕ :=
  List.rec (motive := fun _ ↦ ℕ) 0 (fun c _ s ↦ Nat.add c.1.natAbs s) cs

/-- The coefficients of every field group at the node `j` sum to at most `2^54` in absolute value
and those of all groups of a field series to at most `2^55`, and those of every profile group to
at most `2^52`: the bounds of the rounded combinations and of the series. -/
def coefsOK (j : ℕ) : Bool :=
  ((List.range 16).all fun p ↦ ((K.fieldProgram j p).all fun g ↦
      Nat.ble (coefAbsSum g.1) (2 ^ 54)) &&
    Nat.ble (((K.fieldProgram j p).map fun g ↦ coefAbsSum g.1).sum) (2 ^ 55))
    && (List.range 11).all fun p ↦ Nat.ble (coefAbsSum (K.profProgram j p).1) (2 ^ 52)

/-- The profile series `p` at the node `j` from the first-stage vectors `pst`. -/
def profSeriesOf (pst : ℕ → ℕ) (j p : ℕ) : ℕ := K.profPass pst (K.profProgram j p)

end ResidualKernel

end NavierStokes.Nonuniqueness.Determinant
