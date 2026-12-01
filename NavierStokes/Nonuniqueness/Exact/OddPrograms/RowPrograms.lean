/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StencilPrograms

/-!
# The kernel program of the rows of the residual of stored odd fields

## Motivation

The bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) need integrals
of the residuals `L_Ū Φ - λ Φ - ∇p` of the 25 stored odd inverse fields, of the stored
eigenfunction and of a stored trial. A rule for such an integral takes, at each node `β`, the
rows of coefficients in `θ` of the three components of the weighted residual. Which program
does the kernel run at a node to get these three rows as integers, for every field in the
authors' odd layout?

## The idea

The program is the row program of the even family (`InverseResidual.OperatorKernel`) with other
first stages and three other leaves. The three row expressions `velExpr0`, `velExpr1`,
`velExpr2`, the series, the leaves of the profile and the node constants are used as they are.

* First stages. A stored odd field has column `0` of its radial array in `cos ((2m+1)β)` and
  the other columns, the swirl and the pressure in `sin ((2m+2)β)`. One sum over `2M` terms
  gives both (`OddFields.stageData` with `mergedCoef`). There are five transforms of a column:
  value, first and second derivative, quotient by `sin β`, quotient by `cos β`; the quotients
  are sums of modes, so every node is allowed, also `β = 0` and `β = π/2`. The polar array is
  not stored: its first stage is the sum of the radial rows against the transposed divergence
  stencil of the family (`polarCoef`), with the sign that makes it `4 μ_l` times the polar
  column sum, `μ_l = (2l+1)(2l+2)`.
* Vectors. The even program's `scalarsOf` is applied to a list of stages in its own order. The
  entries that it reads as the pressure and as its tables are, here, the pressure stages
  (`22 cos β` times the derivative, and `22` times the value) and `22² λ sin β` times the
  quotients by `cos β` (`eigenStage`).
* Leaves. The first 24 leaves are those of the even program, on the angular rows of the odd
  family. The leaves `24, 25, 26`, which the expressions subtract, are `22²` times the
  eigenvalue term plus the pressure gradient.

The record of the program is the record of the even program (`base`) and what the odd layout
adds: the rows of the fields by field, and the number `λ` on a dyadic grid. The node enters
through the words of `base.lit` only, so a node is any angle whose words a literal holds.

This module has definitions only, so that a change in a proof does not make the kernel repeat
a row.

## Main results

Definitions only (scope: all program records with 150 angular columns, all nodes, all fields).

* `RowKernel`: the record.
* `RowKernel.laterCoef`, `firstCoef`, `polarCoef`, `stageOf`, `stageFrom`, `fieldStage`,
  `pressFrom`, `pressStage`, `eigenConst`, `eigenFrom`, `eigenStage`, `stageListFrom`,
  `stageList`: the first stages, from given numbers of the two families and at a node.
* `RowKernel.scalars`, `leafList`, `leaf`, `residualRow`: the vectors, the leaves and the three
  rows of a field at a node.
* `RowKernel.scalarGuards`, `sizeGuards`, `rowCheck`: the check of a node.

## Relations

`InverseResidual.OperatorKernel` with `scalarsOf`, `profStage`, `profLeaves`, `leafList`,
`leafU`, `leafF`, `series`, `scal`, `sinB`, `cosB` and the expressions `velExpr0`, `velExpr1`,
`velExpr2` (`Exact/InverseResidual/OperatorRowPrograms.lean`, `OperatorExprs.lean`);
`OddFields.stageData`, `stageCount` (`Exact/OddFields/StagePrograms.lean`); `mergedCoef`,
`stencilCoef` (`StencilPrograms.lean`); the coefficient functions `betaCoefSinE`,
`betaCoefDCosE`, `betaCoefDDSinE`, `betaCoefQE`, `betaCoefDE`, `betaCoefCosO`,
`betaCoefDSinNegO`, `betaCoefDDCosNegO`, `betaCoefQO`, `betaCoefDCO` with the bias `betaBiasE`
(`ExactCert/EigenResidual/BetaCoefficients.lean`). The real rows that the leaves stand for are
`residualLeaves` (`ExactLeaves.lean`); the proposition that the rows have to satisfy is
`ResidualRowsNear` (`RowsNear.lean`). That the rows of the program satisfy it, under hypotheses
on the record, on its data and on the node, is `RowKernel.residualRowsNear`
(`ProgramSound.lean`), with `residualRowsNear_of_stages` and `residualRowsNear_of_leaves`
(`RowsSound.lean`); for the records at a node with sound words it is
`RowKernel.residualRowsNear_of_wordsSoundAt` (`ExactCert/OddPrograms/MeshRows.lean`).

## What stays open

Nothing here: a definition proves nothing. No theorem about these programs is in this module;
the soundness of the program is in the modules that the Relations name.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDE betaCoefCosO betaCoefDSinNegO betaCoefDDCosNegO betaCoefQO
  betaCoefDCO betaQuotientPrefixE betaAlternatingPrefixE betaOriginPrefix betaAlternatingPrefixO)
open NavierStokes.Nonuniqueness.Exact.OddFields (stageData stageCount)

/-! ### The numbers of the polar stage -/

/-- The pad of the transposed divergence stencil of a family with the bias `betaBiasE M`. -/
def polarPad (M : ℕ) : ℕ := Nat.mul (Nat.mul 2 (betaBiasE M)) (Nat.add (Nat.mul 2 M) 1)

/-- The bias of the numbers of the polar stage: `(4M + 10)` times the bias of a family. -/
def polarBias (M : ℕ) : ℕ := Nat.mul (Nat.add (Nat.mul 4 M) 10) (betaBiasE M)

/-- The numbers of the polar first stage from the numbers `cE` of the family of the columns
`l ≥ 1` and `cO` of the family of column `0`, both with the bias `betaBiasE M`: the transposed
divergence stencils `6 κ_i + (2i+3) κ_(i+1) - (2i+1) κ_(i-1)` and
`6 κ_i + (2i+2) κ_(i+1) - 2i κ_(i-1)`, merged, at the bias `polarBias M`. Summed against the
radial rows this is `-4 μ_l` times the polar column sum. -/
def polarCoef (M : ℕ) (cE cO : ℕ → ℕ) : ℕ → ℕ :=
  mergedCoef M
    (stencilCoef 6 (fun i ↦ Nat.add (Nat.mul 2 i) 3) (fun i ↦ Nat.add (Nat.mul 2 i) 1) cE
      (betaBiasE M) (polarPad M))
    (stencilCoef 6 (fun i ↦ Nat.add (Nat.mul 2 i) 2) (fun i ↦ Nat.mul 2 i) cO
      (betaBiasE M) (polarPad M))

/-! ### The record of a program -/

/-- The record of the row program of the residual of `base.F` stored odd fields with `base.M`
by `150` modes at a profile with `base.N₁` by `base.K` modes. -/
structure RowKernel where
  /-- The sizes, the words of the nodes, the slot widths and shifts, the rows of the profile,
  the angular rows `lam` of the odd family and the caps, as a record of the even program. Its
  fields `rad`, `pol`, `sw`, `pr`, `tab`, `rt`, `moment`, `Tm`, `r₃` are not read. Its field
  `wt` is read through the widths `OperatorKernel.stageWidth` and `vecWidth` of the vectors of
  scalars, and the soundness asks `wt = w`. Its field `capY` is the cap of the rows of the
  weighted velocity, which `RowKernel.weightedVelocityCheck` reads
  (`VelocityRowPrograms.lean`). -/
  base : OperatorKernel
  /-- The radial rows of the field `j`: the row `m`, 150 signed slots of width `base.w`. -/
  rad : ℕ → ℕ → ℕ
  /-- The swirl rows of the field `j`. -/
  sw : ℕ → ℕ → ℕ
  /-- The rows of the stored pressure of the field `j`. -/
  pr : ℕ → ℕ → ℕ
  /-- The number `λ` of the residual `L v - λ v - ∇q`, on the grid `2^-gl`. -/
  lam : ℤ
  /-- The exponent of the grid of `lam`. -/
  gl : ℕ

namespace RowKernel

variable (K : RowKernel)

/-! ### First stages -/

/-- The numbers at the node `a` of the family of the columns `l ≥ 1`, of the swirl and of the
pressure under the transform `t`: `0` the value `sin ((2m+2)β)`, `1` its derivative, `2` its
second derivative, `3` its quotient by `sin β`, otherwise its quotient by `cos β`. -/
def laterCoef (a t : ℕ) : ℕ → ℕ :=
  cond (Nat.beq t 0) (betaCoefSinE K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 1) (betaCoefDCosE K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 2) (betaCoefDDSinE K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 3) (betaCoefQE K.base.N K.base.M K.base.lit a)
    (betaCoefDE K.base.N K.base.M K.base.lit a)

/-- The numbers at the node `a` of the family of column `0` under the transform `t`: `0` the
value `cos ((2m+1)β)`, `1` its derivative, `2` its second derivative, `3` the quotient
`(cos ((2m+1)β) - cos ((2M+3)β)) / sin β`, otherwise its quotient by `cos β`. -/
def firstCoef (a t : ℕ) : ℕ → ℕ :=
  cond (Nat.beq t 0) (betaCoefCosO K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 1) (betaCoefDSinNegO K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 2) (betaCoefDDCosNegO K.base.N K.base.M K.base.lit a) <|
  cond (Nat.beq t 3) (betaCoefQO K.base.N K.base.M K.base.lit a)
    (betaCoefDCO K.base.N K.base.M K.base.lit a)

/-- The rounded first stage of the source `c` (`0` and `1` the radial rows, `2` the swirl rows)
of all fields with the numbers `coef` at the bias `off`: the stage of the field `j` is in the
slots `150 j, …, 150 j + 149`. -/
def stageOf (c off : ℕ) (coef : ℕ → ℕ) : ℤ :=
  zSum K.base.F fun j ↦ zUp K.base.w (Nat.mul K.base.L j)
    (opStage K.base.w K.base.L (stageCount K.base.M c) off K.base.r coef
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c))

/-- The rounded first stage of the source `c` of all fields from the numbers `cE` of the family
of the columns `l ≥ 1` and `cO` of the family of column `0`: the radial array (`c = 0`) against
the two families, the swirl array (`c = 2`) against `cE`, and for `c = 1` minus the sum of the
radial rows against `polarCoef`, which is `4 μ_l` times the polar column sum. -/
def stageFrom (c : ℕ) (cE cO : ℕ → ℕ) : ℤ :=
  cond (Nat.beq c 1)
    (Int.neg (K.stageOf 1 (polarBias K.base.M) (polarCoef K.base.M cE cO)))
    (K.stageOf c (betaBiasE K.base.M) (cond (Nat.beq c 0) (mergedCoef K.base.M cE cO) cE))

/-- The rounded first stage of the source `c` of all fields at the node `a` under the transform
`t`. -/
def fieldStage (a c t : ℕ) : ℤ := K.stageFrom c (K.laterCoef a t) (K.firstCoef a t)

/-- The rounded first stage of the stored pressure of all fields from the numbers `cE` of a
family of the columns `l ≥ 1`: the pressure has the family `sin ((2m+2)β)` in every column. -/
def pressFrom (cE : ℕ → ℕ) : ℤ :=
  zSum K.base.F fun j ↦ zUp K.base.w (Nat.mul K.base.L j)
    (opStage K.base.w K.base.L K.base.M (betaBiasE K.base.M) K.base.rp cE (K.pr j))

/-- The rounded first stage of the stored pressure of all fields at the node `a` under the
transform `t`. -/
def pressStage (a t : ℕ) : ℤ := K.pressFrom (K.laterCoef a t)

/-- `22² λ sin β` on the grid `2^-62`, rounded: the node constant of the eigenvalue term. It is
rounded before it meets a stage, so that the product fits the slots of the stage. -/
def eigenConst (a : ℕ) : ℤ := zShift K.gl (Int.mul 484 (Int.mul K.lam (K.base.sinB a)))

/-- `22² λ sin β` times a first stage `x` of a quotient by `cos β`, rounded to the grid of the
first stages. -/
def eigenFrom (a : ℕ) (x : ℤ) : ℤ := zRound K.base.w K.base.nF 62 (Int.mul (K.eigenConst a) x)

/-- `22² λ sin β` times the first stage of the quotient by `cos β` of the source `c`, rounded:
the scalars of the eigenvalue term. -/
def eigenStage (a c : ℕ) : ℤ := K.eigenFrom a (K.fieldStage a c 4)

/-- The 23 stages at the node `a` from the numbers `cE t`, `cO t` of the two families under the
five transforms `t`, in the order that `OperatorKernel.scalarsOf` reads:

* `0, 1, 2`: the values of the three sources; `3, 4, 5`: their derivatives; `6, 7, 8`: their
  second derivatives; `9, 10, 11`: their quotients by `sin β`;
* `12`: `22 cos β` times the derivative of the pressure, rounded; `13`: `22` times the
  pressure;
* `14, 15, 16`: the scalars of the eigenvalue term of the three sources;
* `17` to `22`: the six first stages of the profile. -/
def stageListFrom (a : ℕ) (cE cO : ℕ → ℕ → ℕ) : List ℤ :=
  [K.stageFrom 0 (cE 0) (cO 0), K.stageFrom 1 (cE 0) (cO 0), K.stageFrom 2 (cE 0) (cO 0),
    K.stageFrom 0 (cE 1) (cO 1), K.stageFrom 1 (cE 1) (cO 1), K.stageFrom 2 (cE 1) (cO 1),
    K.stageFrom 0 (cE 2) (cO 2), K.stageFrom 1 (cE 2) (cO 2), K.stageFrom 2 (cE 2) (cO 2),
    K.stageFrom 0 (cE 3) (cO 3), K.stageFrom 1 (cE 3) (cO 3), K.stageFrom 2 (cE 3) (cO 3),
    zRound K.base.w K.base.nF 62 (Int.mul (Int.mul 22 (K.base.cosB a)) (K.pressFrom (cE 1))),
    Int.mul 22 (K.pressFrom (cE 0)),
    K.eigenFrom a (K.stageFrom 0 (cE 4) (cO 4)), K.eigenFrom a (K.stageFrom 1 (cE 4) (cO 4)),
    K.eigenFrom a (K.stageFrom 2 (cE 4) (cO 4)),
    K.base.profStage a 0 0, K.base.profStage a 1 0, K.base.profStage a 2 0,
    K.base.profStage a 0 1, K.base.profStage a 1 1, K.base.profStage a 2 1]

/-- The 23 stages at the node `a`: `stageListFrom` at the numbers of the node. The entries `0`
to `11` are `fieldStage a c t` for `t < 4`, the entries `12`, `13` are made of `pressStage a 1`
and `pressStage a 0`, the entries `14, 15, 16` are `eigenStage a c`. -/
def stageList (a : ℕ) : List ℤ := K.stageListFrom a (K.laterCoef a) (K.firstCoef a)

/-! ### Vectors, leaves, rows -/

/-- The 23 vectors of scalars at the node `a`: `OperatorKernel.scalarsOf` at the stages of this
program. The vectors `0` to `11` and `17` to `22` have the meaning that they have in the even
program; `12, 13, 14` are the scalars of the eigenvalue term; `15` is
`22 (sin β cos β ∂_β P - sin² β P)` and `16` is `22 P`, the scalars of the pressure gradient. -/
def scalars (a : ℕ) : List ℤ := K.base.scalarsOf a (K.stageList a)

/-- The 27 leaves of the field `j` from the scalars `s` and the leaves `P` of the profile: the
first 24 leaves of the even program, then `22²` times the eigenvalue term plus the pressure
gradient of the three components. Angular families of the fields: `0` the zonal harmonics of
odd degree, `1` their derivatives, `2` the harmonics times `μ_l`, `3` the polar rows over
`4 μ_l`, `4` their derivatives, `5` the polar rows over `4`, `6` `sin ((2l+2)θ)`, `7` its
derivative, `8` its quotient by `sin θ`, `9` its angular Laplacian, `10` `cos ((2l+1)θ)`,
`12` `-(2l+1) sin ((2l+1)θ)`. -/
def leafList (j : ℕ) (s P : List ℤ) : List ℤ :=
  List.append (List.take 24 (K.base.leafList j s P))
    [K.base.leafF K.base.nA (Int.add (K.base.series 0 (s.getD 12 0) j)
        (K.base.series 10 (s.getD 15 0) j)),
      K.base.leafF K.base.nA (Int.add (K.base.series 3 (s.getD 13 0) j)
        (K.base.series 12 (s.getD 16 0) j)),
      K.base.leafF K.base.nA (K.base.series 6 (s.getD 14 0) j)]

/-- The leaf `i` of the field `j` at the node `a`. -/
def leaf (a j i : ℕ) : ℤ :=
  List.getD (K.leafList j (K.scalars a) (K.base.profLeaves (K.scalars a))) i 0

/-- `22²` times the row of the component `k` of the weighted residual of the field `j` at the
node `a`, on the grid of the rows of the even program. -/
def residualRow (a j k : ℕ) : ℤ :=
  RowExpr.pack K.base.W (K.leaf a j) (K.base.scal a)
    (cond (Nat.beq k 0) (velExpr0 K.base.K)
      (cond (Nat.beq k 1) (velExpr1 K.base.K) (velExpr2 K.base.K)))

/-! ### The check of a node -/

/-- The guards of the scalars at the node `a`: every slot of the seventeen vectors of the
fields and of the six of the profile fits its guard width `base.gS i`. -/
def scalarGuards (a : ℕ) : Bool :=
  natAll 17 (fun i ↦ zGuard K.base.w K.base.nF (K.base.gS i) ((K.scalars a).getD i 0)) &&
    natAll 6 (fun i ↦ zGuard K.base.v K.base.K (K.base.gS (Nat.add 17 i))
      ((K.scalars a).getD (Nat.add 17 i) 0))

/-- The sums of absolute values of the leaves and of the rows of the field `j` at the node `a`
are at most their caps. -/
def sizeGuards (a j : ℕ) : Bool :=
  natAll 27 (fun i ↦ Nat.ble (zAbsSum K.base.W K.base.nX (K.leaf a j i)) (K.base.cap i)) &&
    natAll 3 (fun k ↦ Nat.ble (zAbsSum K.base.W K.base.nX (K.residualRow a j k)) K.base.capX)

/-- **The check of the node `a`**: the guards of the scalars, and the caps of the leaves and
of the rows of every field. -/
def rowCheck (a : ℕ) : Bool := K.scalarGuards a && natAll K.base.F (K.sizeGuards a)

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
