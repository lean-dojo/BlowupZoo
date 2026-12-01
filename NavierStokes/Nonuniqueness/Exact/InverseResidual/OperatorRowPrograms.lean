/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorExprs
public import NavierStokes.Nonuniqueness.Exact.Transport.RowPrograms
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.NodeModes
public import Upstream.SymLean.Numerics.SignedSpread

/-!
# The kernel program of a row of the operator of even fields less their tables

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) needs the norm over `ℝ³` of `L_Ū φ_j - ∇p_j` less
a stored table field, for the 18 even inverse fields. By level 8's exact rule this norm is a sum
over the rows `β_a = aπ/(2N)` of three integrals in `θ` of products of the rows of coefficients
of the velocity tables and of the reduced pressure gradient. Which program does the kernel run
at a row to test stored integers against these three numbers, for every field?

## The idea

The program mirrors level 8's exact rows (`EvenResidual.evResidualRow0`, `evPressRow0`, ...)
with integers.

* First stages: the data rows (exact binary64 words on a grid) are combined with the integer
  mode values of the row, read from the words of the mesh (`opStage`), and rounded once.
* Scalars: linear combinations of first stages with the integer node constants, rounded once.
  The eigenvalues of the angular modes never multiply a first stage: the terms that carry one
  use angular rows of their own, as in level 8's kernel.
* Series: a vector of scalars times the stored angular rows of a family (`series`), rounded
  once and spread to wide slots (`leafU`), or kept exact and moved up (`leafF`).
* Rows: the three velocity rows are the packed values of the expressions `velExpr0`, `velExpr1`,
  `velExpr2` at these leaves (`velRow`), with no rounding: products of rows are products of
  integers.
* Forms: the integral over `θ` of a product of two rows is one slot of the product of the two
  rows and the moment row (`rowForm`).

The check of a row (`opRowCheck`) tests the guards of the scalars, the sums of absolute values
of the leaves and of the rows against caps, and compares the three forms of every field with
stored integers. Compiled code has no sharing of closed terms, so the producer of the stored
value (`opRowSums`) binds every stage once.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
row.

## Main results

Definitions only (scope: all program records, all nodes, all fields).

* `OperatorKernel`: the record of a program: sizes, data rows, angular rows, widths, shifts,
  caps.
* `opStage`, `polTransposed`: a rounded first stage, and the coefficients of the polar first
  stage of the profile from its radial rows.
* `OperatorKernel.fieldStage`, `pressStage`, `tableStage`, `profStage`, `sinB`, `cosB`, `c0`,
  `c1`, `c4`, `cu`, `cd1`, `cd2`, `sinSq`: the first stages and the node constants.
* `OperatorKernel.weightedVec`, `driftVec`, `scalars`: the 23 vectors of scalars of a node.
* `OperatorKernel.window`, `series`, `pseries`, `leafU`, `leafF`, `profLeaves`, `leafList`,
  `leaf`, `scal`, `velRow`, `pressRowOf`, `pressRow`: the leaves and the rows.
* `OperatorKernel.rowForm`, `tX`, `formsOf`, `forms`, `scalarGuards`, `sizeGuards`, `storedOk`,
  `opRowCheck`: the forms and the check.
* `ceilShift`, `OperatorKernel.fieldSums`, `opRowSums`: the stored value.

## Relations

`CAS.Numerics.RowExpr.pack` with `velExpr0`, `velExpr1`, `velExpr2`
(`Exact/InverseResidual/OperatorExprs.lean`); SymLean's `packedRowCombination`, `zRound`,
`zGuard`, `zAbsSum`, `zSlot`, `spread`; the coefficient functions `betaCoefSinE`, `betaCoefDCosE`,
`betaCoefDDSinE`, `betaCoefQE`, `betaCoefDSinNegO`, `betaCoefDCO`
(`ExactCert/EigenResidual/BetaCoefficients.lean`), `betaCoefSin`, `betaCoefDCos`
(`Profile/ResidualBetaCoefficients.lean`), `sinWord`, `cosWord`
(`Profile/FiniteRank/InteractionCertificate.lean`); `zOfBiased`
(`Exact/Transport/RowPrograms.lean`). Level 8's kernel for its own data is
`EvenResidual/Kernel.lean`; it fixes the data grid `2^-37` and node constants at `2^-48`, which
is too coarse for the November data. The instance for the November data is
`Exact/InverseResidual/NovemberOperator.lean`.

## What stays open

Nothing here: a definition proves nothing. No theorem about these programs is in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics
open NavierStokes.SpectralProfile (betaWord betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDSinNegO betaCoefDCO)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaQuotientPrefixE betaAlternatingPrefixO)
open NavierStokes.Nonuniqueness.FiniteRank (sinWord cosWord)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased)

/-! ### General pieces -/

/-- A first stage: the combination of `rows` data rows of `n` slots of width `w` with the
coefficients `coef` at the bias `α`, as a signed row with every slot rounded from `2 ^ r` to
`1`. -/
def opStage (w n rows α r : ℕ) (coef data : ℕ → ℕ) : ℤ :=
  zRound w n r (zOfBiased w n (packedRowCombination w n rows α coef data))

/-- The coefficients of the polar first stage of a profile from its radial rows: for the
coefficients `c` at the bias `b` of a mode family, `3 c i + (i + 1) c (i + 1) - i c (i - 1)` at
the bias `(2 N₁ + 4) b`. Summed against the radial rows this is the sum of the polar stencil of
the radial rows against `c`. -/
def polTransposed (c : ℕ → ℕ) (b N₁ i : ℕ) : ℕ :=
  Nat.sub (Nat.add (Nat.add (Nat.mul 3 (c i)) (Nat.mul (Nat.add i 1) (c (Nat.add i 1))))
    (Nat.mul (Nat.mul 2 b) N₁)) (Nat.mul i (c (Nat.sub i 1)))

/-! ### The record of a program -/

/-- The record of the row program of the operator of `F` even fields with `M` by `L` modes at a
profile with `N₁` by `K` modes, less tables with `M + 1` by `L` coefficients. -/
structure OperatorKernel where
  /-- The mesh `β_a = aπ/(2N)`. -/
  N : ℕ
  /-- The literal of the words of the mesh. -/
  lit : ℕ
  /-- The number of fields. -/
  F : ℕ
  /-- The number of radial modes of a field. -/
  M : ℕ
  /-- The number of angular columns of a field. -/
  L : ℕ
  /-- The number of radial modes of the profile. -/
  N₁ : ℕ
  /-- The number of angular columns of the profile. -/
  K : ℕ
  /-- The slot width of the rows of the fields and of their first stages. -/
  w : ℕ
  /-- The slot width of the rows of the profile and of its first stages. -/
  v : ℕ
  /-- The slot width of the rows of the tables and of their first stages. -/
  wt : ℕ
  /-- The radial rows of the fields, all fields side by side. -/
  rad : ℕ → ℕ
  /-- The rows of the polar numerators of the fields. -/
  pol : ℕ → ℕ
  /-- The swirl rows of the fields. -/
  sw : ℕ → ℕ
  /-- The rows of the stored pressure of the fields. -/
  pr : ℕ → ℕ
  /-- The rows of the component `k` of the tables of the fields. -/
  tab : ℕ → ℕ → ℕ
  /-- The radial rows of the profile. -/
  prad : ℕ → ℕ
  /-- The swirl rows of the profile. -/
  psw : ℕ → ℕ
  /-- The shift of the first stages of the velocity rows of the fields. -/
  r : ℕ
  /-- The shift of the first stages of the pressure rows. -/
  rp : ℕ
  /-- The shift of the first stages of the tables. -/
  rt : ℕ
  /-- The shift of the first stages of the radial rows of the profile. -/
  rq : ℕ
  /-- The shift of the first stages of the swirl rows of the profile. -/
  rs : ℕ
  /-- The slot width of the angular rows and of the second stage. -/
  W₂ : ℕ
  /-- The angular rows of the fields: family, column; `4L + 1` slots. -/
  lam : ℕ → ℕ → ℕ
  /-- The angular rows of the profile: family, column; `4K + 1` slots. -/
  plam : ℕ → ℕ → ℕ
  /-- The shift of a series after the second stage. -/
  r₂ : ℕ
  /-- The slot width of the series, of the rows and of the pairings. -/
  W : ℕ
  /-- The number of spreading steps. -/
  lg : ℕ
  /-- The signed moment row: `2 Tm + 1` slots of width `W`. -/
  moment : ℤ
  /-- The half window of the moment row. -/
  Tm : ℕ
  /-- The shift of the stored values. -/
  r₃ : ℕ
  /-- The guard widths of the 23 vectors of scalars. -/
  gS : ℕ → ℕ
  /-- The caps of the sums of absolute values of the leaves. -/
  cap : ℕ → ℕ
  /-- The cap of the sums of absolute values of the velocity rows. -/
  capX : ℕ
  /-- The cap of the sums of absolute values of the pressure rows. -/
  capY : ℕ

namespace OperatorKernel

variable (K : OperatorKernel)

/-- The number of slots of a vector over the columns of all fields. -/
def nF : ℕ := Nat.mul K.F K.L

/-- The number of slots of a series of a field. -/
def nA : ℕ := Nat.add (Nat.mul 4 K.L) 1

/-- The number of slots of a series of the profile. -/
def nP : ℕ := Nat.add (Nat.mul 4 K.K) 1

/-- The number of slots of a velocity row: the window `2L + 2K + 1`. -/
def nX : ℕ := Nat.add (Nat.mul 4 (Nat.add K.L K.K)) 3

/-! ### First stages -/

/-- The rounded first stage of the source `src` of the fields (`0` radial, `1` polar numerators,
`2` swirl) with the mode coefficients `coef` at the bias `betaBiasE M`. -/
def fieldStage (src : ℕ) (coef : ℕ → ℕ) : ℤ :=
  opStage K.w K.nF (cond (Nat.beq src 1) (Nat.add K.M 1) K.M) (betaBiasE K.M) K.r coef
    (cond (Nat.beq src 0) K.rad (cond (Nat.beq src 1) K.pol K.sw))

/-- Minus the rounded first stage of the pressure rows with the mode coefficients `coef`: the
rows hold the stored pressure, and the operator field has the pressure with the opposite sign. -/
def pressStage (coef : ℕ → ℕ) : ℤ :=
  Int.neg (opStage K.w K.nF K.M (betaBiasE K.M) K.rp coef K.pr)

/-- `22²` times the first stage of the component `k` of the tables at the node `a`, rounded. -/
def tableStage (a k : ℕ) : ℤ :=
  zRound K.wt K.nF K.rt (Int.mul 484 (zOfBiased K.wt K.nF (packedRowCombination K.wt K.nF
    (Nat.add K.M 1) (betaBiasE K.M) (betaCoefCosT K.N K.M K.lit a) (K.tab k))))

/-- The rounded first stage of the source `src` of the profile (`0` radial, `1` polar by the
transposed stencil of the radial rows, `2` swirl) at the node `a`: the mode `sin ((2m+1)β)` for
`κ = 0`, its derivative otherwise. -/
def profStage (a src κ : ℕ) : ℤ :=
  opStage K.v K.K K.N₁
    (cond (Nat.beq src 1) (Nat.mul (Nat.add (Nat.mul 2 K.N₁) 4) (betaBias K.N₁)) (betaBias K.N₁))
    (cond (Nat.beq src 2) K.rs K.rq)
    (cond (Nat.beq src 1)
      (polTransposed (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a)
        (betaCoefDCos K.N K.N₁ K.lit a)) (betaBias K.N₁) K.N₁)
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a)))
    (cond (Nat.beq src 2) K.psw K.prad)

/-- The 23 rounded first stages at the node `a`, with the mode coefficients `cQ` of the quotient
`sin ((2m+2)β) / sin β` and `cPQ` of the quotient `cos ((2m+1)β) / cos β`:

* `0, 1, 2`: the sources of the fields with `sin ((2m+2)β)`; `3, 4, 5`: with its derivative;
  `6, 7, 8`: with its second derivative; `9, 10, 11`: with its quotient by `sin β`;
* `12`: the pressure of the operator field (minus the stored one) with `-(2m+1) sin ((2m+1)β)`;
  `13`: with the quotient `cos ((2m+1)β) / cos β`;
* `14, 15, 16`: `22²` times the components of the tables with `cos (2mβ)`;
* `17, 18, 19`: the sources of the profile with `sin ((2m+1)β)`; `20, 21, 22`: with its
  derivative. -/
def stagesOf (a : ℕ) (cQ cPQ : ℕ → ℕ) : List ℤ :=
  let cE := betaCoefSinE K.N K.M K.lit a
  let cD := betaCoefDCosE K.N K.M K.lit a
  let cDD := betaCoefDDSinE K.N K.M K.lit a
  [K.fieldStage 0 cE, K.fieldStage 1 cE, K.fieldStage 2 cE,
    K.fieldStage 0 cD, K.fieldStage 1 cD, K.fieldStage 2 cD,
    K.fieldStage 0 cDD, K.fieldStage 1 cDD, K.fieldStage 2 cDD,
    K.fieldStage 0 cQ, K.fieldStage 1 cQ, K.fieldStage 2 cQ,
    K.pressStage (betaCoefDSinNegO K.N K.M K.lit a), K.pressStage cPQ,
    K.tableStage a 0, K.tableStage a 1, K.tableStage a 2,
    K.profStage a 0 0, K.profStage a 1 0, K.profStage a 2 0,
    K.profStage a 0 1, K.profStage a 1 1, K.profStage a 2 1]

/-- The first stages at the node `a`. -/
def stageList (a : ℕ) : List ℤ :=
  K.stagesOf a (betaCoefQE K.N K.M K.lit a) (betaCoefDCO K.N K.M K.lit a)

/-! ### Node constants, on the grid `2^-62` -/

/-- The signed word of `sin β_a`. -/
def sinB (a : ℕ) : ℤ := Int.sub (Int.ofNat (sinWord K.N K.lit a)) (Int.ofNat (Nat.pow 2 63))

/-- The signed word of `cos β_a`. -/
def cosB (a : ℕ) : ℤ := Int.sub (Int.ofNat (cosWord K.N K.lit a)) (Int.ofNat (Nat.pow 2 63))

/-- `22 sin β cos β`, the scalar `0` of the rows. -/
def c0 (a : ℕ) : ℤ := zShift 62 (Int.mul 22 (Int.mul (K.sinB a) (K.cosB a)))

/-- `22 cos β`, the scalar `1` of the rows. -/
def c1 (a : ℕ) : ℤ := Int.mul 22 (K.cosB a)

/-- `11 cos β`, the scalar `4` of the rows. -/
def c4 (a : ℕ) : ℤ := Int.mul 11 (K.cosB a)

/-- `22² coefU 22 β = -242 sin β cos β + 3 sin β cos³ β`. -/
def cu (a : ℕ) : ℤ :=
  zShift 186 (Int.add (Int.mul (Int.mul (-242) (Int.mul (K.sinB a) (K.cosB a)))
      (Int.ofNat (Nat.pow 2 124)))
    (Int.mul 3 (Int.mul (K.sinB a) (Int.mul (K.cosB a) (Int.mul (K.cosB a) (K.cosB a))))))

/-- `22² coefD1 22 β = -242 sin² β - 2 cos⁴ β + 2 sin² β cos² β`. -/
def cd1 (a : ℕ) : ℤ :=
  zShift 186 (Int.sub (Int.mul (Int.mul (-242) (Int.mul (K.sinB a) (K.sinB a)))
      (Int.ofNat (Nat.pow 2 124)))
    (Int.mul 2 (Int.mul (Int.mul (K.cosB a) (K.cosB a))
      (Int.sub (Int.mul (K.cosB a) (K.cosB a)) (Int.mul (K.sinB a) (K.sinB a))))))

/-- `22² coefD2 22 β = -sin β cos³ β`. -/
def cd2 (a : ℕ) : ℤ :=
  zShift 186 (Int.neg (Int.mul (K.sinB a)
    (Int.mul (K.cosB a) (Int.mul (K.cosB a) (K.cosB a)))))

/-- `sin² β`. -/
def sinSq (a : ℕ) : ℤ := zShift 62 (Int.mul (K.sinB a) (K.sinB a))

/-! ### Scalars -/

/-- The scalars of a weighted derivative `cos β ∂_β U - sin β U` from the first stages `d` of the
derivative and `e` of the values, on `n` slots of width `w`. -/
def weightedVec (w n : ℕ) (cb sb d e : ℤ) : ℤ :=
  zRound w n 62 (Int.sub (Int.mul cb d) (Int.mul sb e))

/-- The combination `cu U + cd1 ∂U + cd2 ∂²U` of three first stages. -/
def driftVec (cu cd1 cd2 e d dd : ℤ) : ℤ :=
  Int.add (Int.add (Int.mul cu e) (Int.mul cd1 d)) (Int.mul cd2 dd)

/-- The 23 vectors of scalars at the node `a` from the first stages `st` (`stagesOf`), on the
grid of the rounded first stages. With `e_k`, `d_k`, `dd_k`, `q_k` the first stages of the source
`k` of the fields (values, first and second derivative, quotient by `sin β`):

* `0, 1, 2`: `e_k`, the scalars of the tables `U_k`;
* `3, 4, 5`: `cos β d_k - sin β e_k`, the scalars of the weighted derivatives;
* `6`: `cu e₀ + cd1 d₀ + cd2 dd₀ + 2 cos β q₀ + cos β q₁ / 2`, the radial field-only part on the
  scalar rows; `7`: `cos β q₀`, its part on the scalar rows times the eigenvalue;
* `8`: `cu e₁ + cd1 d₁ + cd2 dd₁`, the polar field-only part on the polar rows; `9`:
  `cos β (q₁ + 8 q₀)`, its part on the polar rows times the eigenvalue;
* `10`: `cu e₂ + cd1 d₂ + cd2 dd₂`, the swirl field-only part on the swirl rows; `11`:
  `-cos β q₂`, its part on the rows of the angular Laplacian;
* `12, 13, 14`: `22²` times the first stages of the tables;
* `15`: `sin β π' - sin² β q`, `22` times the scalars of the radial reduced pressure gradient;
  `16`: the quotient stage `q` of the pressure, `22` times those of the polar one;
* `17, 18, 19`: the first stages of the profile; `20, 21, 22`: its weighted derivatives. -/
def scalarsOf (a : ℕ) (st : List ℤ) : List ℤ :=
  let sb := K.sinB a
  let cb := K.cosB a
  let cu := K.cu a
  let cd1 := K.cd1 a
  let cd2 := K.cd2 a
  let q0 := st.getD 9 0
  let q1 := st.getD 10 0
  [st.getD 0 0, st.getD 1 0, st.getD 2 0,
    weightedVec K.w K.nF cb sb (st.getD 3 0) (st.getD 0 0),
    weightedVec K.w K.nF cb sb (st.getD 4 0) (st.getD 1 0),
    weightedVec K.w K.nF cb sb (st.getD 5 0) (st.getD 2 0),
    zRound K.w K.nF 63 (Int.add
      (Int.mul 2 (driftVec cu cd1 cd2 (st.getD 0 0) (st.getD 3 0) (st.getD 6 0)))
      (Int.mul cb (Int.add (Int.mul 4 q0) q1))),
    zRound K.w K.nF 62 (Int.mul cb q0),
    zRound K.w K.nF 62 (driftVec cu cd1 cd2 (st.getD 1 0) (st.getD 4 0) (st.getD 7 0)),
    zRound K.w K.nF 62 (Int.mul cb (Int.add q1 (Int.mul 8 q0))),
    zRound K.w K.nF 62 (driftVec cu cd1 cd2 (st.getD 2 0) (st.getD 5 0) (st.getD 8 0)),
    zRound K.w K.nF 62 (Int.neg (Int.mul cb (st.getD 11 0))),
    st.getD 14 0, st.getD 15 0, st.getD 16 0,
    zRound K.w K.nF 62 (Int.sub (Int.mul sb (st.getD 12 0))
      (Int.mul (K.sinSq a) (st.getD 13 0))),
    st.getD 13 0,
    st.getD 17 0, st.getD 18 0, st.getD 19 0,
    weightedVec K.v K.K cb sb (st.getD 20 0) (st.getD 17 0),
    weightedVec K.v K.K cb sb (st.getD 21 0) (st.getD 18 0),
    weightedVec K.v K.K cb sb (st.getD 22 0) (st.getD 19 0)]

/-- The scalars at the node `a`. -/
def scalars (a : ℕ) : List ℤ := K.scalarsOf a (K.stageList a)

/-! ### Series and leaves -/

/-- The biased row of the scalars of the field `j` in a signed vector `x` over all fields, in
slots of width `w`. -/
def window (w : ℕ) (x : ℤ) (j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (Int.toNat (Int.add x (zBias w K.nF)))
    (Nat.mul (Nat.mul w K.L) j)) (slotMask (Nat.mul w K.L))

/-- The series of a field with the biased row `win` of scalars, in slots of width `w`, on the
angular rows of the family `f`. -/
def seriesWin (w f win : ℕ) : ℤ :=
  zOfBiased K.W₂ K.nA (packedRowCombination K.W₂ K.nA K.L (slotBias w)
    (fun l ↦ slot w l win) (K.lam f))

/-- The series of the field `j` with the scalars `x`, in slots of width `w`, on the angular rows
of the family `f`. -/
def seriesOf (w f : ℕ) (x : ℤ) (j : ℕ) : ℤ := K.seriesWin w f (K.window w x j)

/-- The series of the field `j` with scalars in the slots of the fields. -/
def series (f : ℕ) (x : ℤ) (j : ℕ) : ℤ := K.seriesOf K.w f x j

/-- The series of the profile with the biased row `win` of scalars on the angular rows of the
family `f`. -/
def pseriesWin (f win : ℕ) : ℤ :=
  zOfBiased K.W₂ K.nP (packedRowCombination K.W₂ K.nP K.K (slotBias K.v)
    (fun l ↦ slot K.v l win) (K.plam f))

/-- The series of the profile with the scalars `x` on the angular rows of the family `f`. -/
def pseries (f : ℕ) (x : ℤ) : ℤ := K.pseriesWin f (Int.toNat (Int.add x (zBias K.v K.K)))

/-- A series of `n` slots rounded and spread to the slots of the rows. -/
def leafU (n : ℕ) (x : ℤ) : ℤ := zSpread K.W₂ K.W K.lg n (zRound K.W₂ n K.r₂ x)

/-- A series of `n` slots spread to the slots of the rows and moved up by `62` bits. -/
def leafF (n : ℕ) (x : ℤ) : ℤ :=
  Int.mul (Int.ofNat (Nat.pow 2 62)) (zSpread K.W₂ K.W K.lg n x)

/-- The ten leaves `13, …, 22` of the profile from the scalars `s`. Profile families: `0`
scalar rows, `1` their derivatives, `2` polar rows over the polar scale, `3` their derivatives,
`4` swirl rows, `5` their derivatives, `6` their quotients by `sin θ`. -/
def profLeaves (s : List ℤ) : List ℤ :=
  [K.leafU K.nP (K.pseries 0 (s.getD 17 0)), K.leafU K.nP (K.pseries 2 (s.getD 18 0)),
    K.leafU K.nP (K.pseries 4 (s.getD 19 0)), K.leafU K.nP (K.pseries 0 (s.getD 20 0)),
    K.leafU K.nP (K.pseries 2 (s.getD 21 0)), K.leafU K.nP (K.pseries 4 (s.getD 22 0)),
    K.leafU K.nP (K.pseries 1 (s.getD 17 0)), K.leafU K.nP (K.pseries 3 (s.getD 18 0)),
    K.leafU K.nP (K.pseries 5 (s.getD 19 0)), K.leafU K.nP (K.pseries 6 (s.getD 19 0))]

/-- The 27 leaves of the expressions `velExpr0`, `velExpr1`, `velExpr2` for the field `j`, from
the scalars `s` and the leaves `P` of the profile. Field families: `0` scalar rows, `1` their
derivatives, `2` scalar rows times the eigenvalue, `3` polar rows over the polar scale, `4`
their derivatives, `5` polar rows times the eigenvalue over the polar scale, `6` swirl rows, `7`
their derivatives, `8` their quotients by `sin θ`, `9` their angular Laplacian, `10` the rows
`cos 2lθ`, `11` the rows `sin 2lθ`, `12` the rows `-2l sin 2lθ`. -/
def leafList (j : ℕ) (s P : List ℤ) : List ℤ :=
  [K.leafF K.nA (Int.add (K.series 0 (s.getD 6 0) j) (K.series 2 (s.getD 7 0) j)),
    K.leafF K.nA (Int.add (K.series 3 (s.getD 8 0) j) (K.series 5 (s.getD 9 0) j)),
    K.leafF K.nA (Int.add (K.series 6 (s.getD 10 0) j) (K.series 9 (s.getD 11 0) j)),
    K.leafU K.nA (K.series 0 (s.getD 0 0) j), K.leafU K.nA (K.series 3 (s.getD 1 0) j),
    K.leafU K.nA (K.series 6 (s.getD 2 0) j), K.leafU K.nA (K.series 0 (s.getD 3 0) j),
    K.leafU K.nA (K.series 3 (s.getD 4 0) j), K.leafU K.nA (K.series 6 (s.getD 5 0) j),
    K.leafU K.nA (K.series 1 (s.getD 0 0) j), K.leafU K.nA (K.series 4 (s.getD 1 0) j),
    K.leafU K.nA (K.series 7 (s.getD 2 0) j), K.leafU K.nA (K.series 8 (s.getD 2 0) j)] ++ P ++
  [Int.ofNat (Nat.add 1 (Nat.pow 2 (Nat.mul 2 K.W))),
    K.leafF K.nA (K.seriesOf K.wt 10 (s.getD 12 0) j),
    K.leafF K.nA (K.seriesOf K.wt 11 (s.getD 13 0) j),
    K.leafF K.nA (K.seriesOf K.wt 6 (s.getD 14 0) j)]

/-- The leaf `i` of the field `j` at the node `a`. -/
def leaf (a j i : ℕ) : ℤ :=
  List.getD (K.leafList j (K.scalars a) (K.profLeaves (K.scalars a))) i 0

/-- The scalar `k` of the expressions at the node `a`: `22 sin β cos β`, `22 cos β`, `-1`, `2`,
`11 cos β`. -/
def scal (a k : ℕ) : ℤ := List.getD [K.c0 a, K.c1 a, -1, 2, K.c4 a] k 0

/-- `22²` times the velocity row `k` of the field `j` at the node `a`, less the table. -/
def velRow (a j k : ℕ) : ℤ :=
  RowExpr.pack K.W (K.leaf a j) (K.scal a)
    (cond (Nat.beq k 0) (velExpr0 K.K) (cond (Nat.beq k 1) (velExpr1 K.K) (velExpr2 K.K)))

/-- `22` times the reduced pressure gradient row `k` (`0` radial, else polar) of the field `j`
from the scalars `s`, on the grid of the velocity rows. -/
def pressRowOf (s : List ℤ) (j k : ℕ) : ℤ :=
  cond (Nat.beq k 0) (K.leafF K.nA (K.series 10 (s.getD 15 0) j))
    (K.leafF K.nA (K.series 12 (s.getD 16 0) j))

/-- `22` times the reduced pressure gradient row `k` of the field `j` at the node `a`. -/
def pressRow (a j k : ℕ) : ℤ := K.pressRowOf (K.scalars a) j k

/-! ### Forms -/

/-- The slot `k` of the product of two rows and the moment row, read with the bias row `b`. -/
def rowFormAt (b : ℤ) (k : ℕ) (x y : ℤ) : ℤ :=
  Int.subNatNat (slot K.W k (Int.toNat (Int.add (Int.mul (Int.mul x y) K.moment) b)))
    (Nat.pow 2 (Nat.sub K.W 1))

/-- The number of slots that the product of two rows with the half windows `Tx`, `Ty` and the
moment row is read with. -/
def formSlots (Tx Ty : ℕ) : ℕ := Nat.add (Nat.mul 2 (Nat.add (Nat.add K.Tm Tx) Ty)) 4

/-- The moment form of two rows with the half windows `Tx`, `Ty`: the slot `Tm + Tx + Ty` of the
product of the two rows and the moment row. -/
def rowForm (Tx Ty : ℕ) (x y : ℤ) : ℤ :=
  K.rowFormAt (zBias K.W (K.formSlots Tx Ty)) (Nat.add (Nat.add K.Tm Tx) Ty) x y

/-- The half window of a velocity row. -/
def tX : ℕ := Nat.add (Nat.mul 2 (Nat.add K.L K.K)) 1

/-- The half window of a pressure row. -/
def tY : ℕ := Nat.mul 2 K.L

/-- The three forms of a field from its velocity rows `x0`, `x1`, `x2` and its pressure rows
`y0`, `y1`, read with the bias rows `bX`, `bY`, `bXY`: velocity with velocity, pressure with
pressure, velocity with pressure. A cosine row enters with the sign `+`, a sine row with `-`. -/
def formsAt (bX bY bXY x0 x1 x2 y0 y1 : ℤ) : ℤ × ℤ × ℤ :=
  let kX := Nat.add (Nat.add K.Tm K.tX) K.tX
  let kY := Nat.add (Nat.add K.Tm K.tY) K.tY
  let kXY := Nat.add (Nat.add K.Tm K.tX) K.tY
  (Int.sub (Int.sub (K.rowFormAt bX kX x0 x0) (K.rowFormAt bX kX x1 x1)) (K.rowFormAt bX kX x2 x2),
    Int.sub (K.rowFormAt bY kY y0 y0) (K.rowFormAt bY kY y1 y1),
    Int.sub (K.rowFormAt bXY kXY x0 y0) (K.rowFormAt bXY kXY x1 y1))

/-- The three forms of a field from its rows. -/
def formsOf (x0 x1 x2 y0 y1 : ℤ) : ℤ × ℤ × ℤ :=
  K.formsAt (zBias K.W (K.formSlots K.tX K.tX)) (zBias K.W (K.formSlots K.tY K.tY))
    (zBias K.W (K.formSlots K.tX K.tY)) x0 x1 x2 y0 y1

/-- The three forms of the field `j` at the node `a`. -/
def forms (a j : ℕ) : ℤ × ℤ × ℤ :=
  K.formsOf (K.velRow a j 0) (K.velRow a j 1) (K.velRow a j 2) (K.pressRow a j 0)
    (K.pressRow a j 1)

/-! ### The check of a row -/

/-- The guards of the scalars at the node `a`: every slot of the fourteen vectors of the
fields, of the three of the tables and of the six of the profile fits its guard width `gS i`. -/
def scalarGuards (a : ℕ) : Bool :=
  natAll 17 (fun i ↦ zGuard (cond (Nat.ble 12 i && Nat.ble i 14) K.wt K.w) K.nF (K.gS i)
      ((K.scalars a).getD i 0)) &&
    natAll 6 (fun i ↦ zGuard K.v K.K (K.gS (Nat.add 17 i))
      ((K.scalars a).getD (Nat.add 17 i) 0))

/-- The sums of absolute values of the leaves and of the rows of the field `j` at the node `a`
are at most their caps. -/
def sizeGuards (a j : ℕ) : Bool :=
  natAll 27 (fun i ↦ Nat.ble (zAbsSum K.W K.nX (K.leaf a j i)) (K.cap i)) &&
    natAll 3 (fun k ↦ Nat.ble (zAbsSum K.W K.nX (K.velRow a j k)) K.capX) &&
    natAll 2 (fun k ↦ Nat.ble (zAbsSum K.W K.nX (K.pressRow a j k)) K.capY)

/-- The stored integer `s` is the form `V` divided by `2 ^ r₃` and rounded up:
`2 ^ r₃ (s - 1) < V ≤ 2 ^ r₃ s`. -/
def storedOk (r₃ : ℕ) (V s : ℤ) : Bool :=
  decide (V ≤ Int.mul (Int.ofNat (Nat.pow 2 r₃)) s) &&
    decide (Int.mul (Int.ofNat (Nat.pow 2 r₃)) (Int.sub s 1) < V)

/-- **The check of the row `a` against a stored value `S`**: the guards of the scalars, the caps
of the leaves and of the rows of every field, and for every field `j` the three forms against
the signed slots `3j`, `3j + 1`, `3j + 2` of width `256` of `S`. -/
def opRowCheck (a S : ℕ) : Bool :=
  K.scalarGuards a && natAll K.F (fun j ↦ K.sizeGuards a j &&
    storedOk K.r₃ (K.forms a j).1 (signedSlot 256 (Nat.mul 3 j) S) &&
    storedOk K.r₃ (K.forms a j).2.1 (signedSlot 256 (Nat.add (Nat.mul 3 j) 1) S) &&
    storedOk K.r₃ (K.forms a j).2.2 (signedSlot 256 (Nat.add (Nat.mul 3 j) 2) S))

/-! ### The stored value, for compiled code -/

/-- `betaCoefQE` with its row of prefix sums `P` formed once. -/
def coefQOfPrefix (M P m : ℕ) : ℕ := betaBiasE M + slot 80 m P - (2 * m + 2) * 2 ^ 63

/-- `betaCoefDCO` with its two rows of prefix sums `P0`, `P1` formed once. -/
def coefDCOOfPrefix (M P0 P1 m : ℕ) : ℕ :=
  cond (Nat.beq (m % 2) 0)
    (betaBiasE M + slot 80 (m / 2) P0 -
      (cond (Nat.beq m 0) 0 (slot 80 (m / 2 - 1) P1) + 2 ^ 63))
    (betaBiasE M + slot 80 (m / 2) P1 - (slot 80 (m / 2) P0 + 2 ^ 63))

/-- `V` divided by `2 ^ r₃` and rounded up. -/
def ceilShift (r₃ : ℕ) (V : ℤ) : ℤ :=
  Int.neg (Int.fdiv (Int.neg V) (Int.ofNat (Nat.pow 2 r₃)))

/-- The three forms of the field `j`, divided by `2 ^ r₃` and rounded up, from the scalars `s`,
the leaves `P` of the profile, the scalars `sc` of the expressions and the three bias rows.
Every leaf and every row is formed once. -/
def fieldSums (s P sc : List ℤ) (bX bY bXY : ℤ) (j : ℕ) : ℤ × ℤ × ℤ :=
  let lf := (K.leafList j s P).toArray
  let leafOf : ℕ → ℤ := fun i ↦ lf.getD i 0
  let scalOf : ℕ → ℤ := fun k ↦ sc.getD k 0
  let x0 := RowExpr.pack K.W leafOf scalOf (velExpr0 K.K)
  let x1 := RowExpr.pack K.W leafOf scalOf (velExpr1 K.K)
  let x2 := RowExpr.pack K.W leafOf scalOf (velExpr2 K.K)
  let t := K.formsAt bX bY bXY x0 x1 x2 (K.pressRowOf s j 0) (K.pressRowOf s j 1)
  (ceilShift K.r₃ t.1, ceilShift K.r₃ t.2.1, ceilShift K.r₃ t.2.2)

/-- **The stored value of the row `a`**, for compiled code: the three forms of every field
divided by `2 ^ r₃` and rounded up, at the signed slots `3j`, `3j + 1`, `3j + 2` of width `256`.
The rows of prefix sums of the two quotient modes, the scalars, the leaves of the profile and
the bias rows are formed once. It is the value that `opRowCheck` accepts when the guards pass;
nothing is proved about it. -/
def opRowSums (a : ℕ) : ℕ :=
  let P := betaQuotientPrefixE K.N K.M K.lit a
  let P0 := betaAlternatingPrefixO K.N K.M K.lit 0 a
  let P1 := betaAlternatingPrefixO K.N K.M K.lit 1 a
  let s := K.scalarsOf a (K.stagesOf a (coefQOfPrefix K.M P) (coefDCOOfPrefix K.M P0 P1))
  let Pr := K.profLeaves s
  let sc : List ℤ := [K.c0 a, K.c1 a, -1, 2, K.c4 a]
  let bX := zBias K.W (K.formSlots K.tX K.tX)
  let bY := zBias K.W (K.formSlots K.tY K.tY)
  let bXY := zBias K.W (K.formSlots K.tX K.tY)
  let vals : Array (ℤ × ℤ × ℤ) :=
    Array.ofFn (n := K.F) fun j ↦ K.fieldSums s Pr sc bX bY bXY j.val
  biasedPack 256 (Nat.mul 3 K.F) fun p ↦
    let t := vals.getD (p / 3) (0, 0, 0)
    cond (Nat.beq (p % 3) 0) t.1 (cond (Nat.beq (p % 3) 1) t.2.1 t.2.2)

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
