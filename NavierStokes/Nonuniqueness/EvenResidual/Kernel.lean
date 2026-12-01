/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualKernel

/-!
# The even residual kernel: the field half of the program at one `β` node

The even residual kernel is a `ResidualKernel` whose field data are those of the 19 stored even
fields (seven sources: radial, doubled polar stencil and swirl in the even sines
`sin ((2m+2)β)`, the paper pressure in the odd cosines `cos ((2m+1)β)`, and the three components
of the subtracted table in the cosines `cos (2mβ)`) and whose profile half is the one of the
residual kernel of the odd fields. The even fields have the angular parities of the profile, so
their field program reads the profile families, with six further rows (`Families`). The field
half of the node program for these data consists of:

* the mode values of the even transforms (`evModeNat`): `sin ((2m+2)β)`, `(2m+2) cos ((2m+2)β)`,
  `-(2m+2)² sin ((2m+2)β)` rounded to `2^50`, the quotients `sin ((2m+2)β) / sin β =
  ∑_{i ≤ m} 2 cos ((2i+1)β)` (so the angular Laplacian needs no division by `sin β`, and the
  node `β = 0` no special case), `-(2m+1) sin ((2m+1)β)`, the quotients
  `cos ((2m+1)β) / cos β`, and `cos (2mβ)`;
* the seventeen first-stage vectors (`evStage1`) and the node constants (`evNodeConst`, adding
  `-cos β / 22²` to those of `nodeConst`);
* the sixteen field series by the passes of the residual kernel, with the scalars rounded to `2^64`
  (`evGroupScalars`), so the series are at `2^116`: `0` the field-only part of the radial residual
  less the radial component of the table, `1` `U_0`, `2` `cos β ∂_β U_0 - sin β U_0`, `3` the polar
  field-only part, `4` `U_1`, `5` its weighted derivative, `6` `∂_θ U_0`, `7` `∂_θ U_1`, `8` and `9`
  the swirl field-only part (drift and radial Laplacian less the table, angular Laplacian), `10`
  `U_2`, `11` its weighted derivative, `12` `∂_θ U_2`, `13` `U_2 / sin θ`, `14` and `15` the reduced
  pressure gradients.

The angular Laplacian keeps the diagonal form of the odd program: with the stencil `Z_l = -2μ_l
Π_l` of the polar coefficients `Π_l`, `N_0 = -∑ (μ_l R_l + 2 R_l - Z_l) S_l` and
`N_1 = ∑ (4 R_l - Z_l) (-P_l / 2)`, on the quotients by `sin β`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant



open NavierStokes.Nonuniqueness.Determinant.ResidualKernel (rDiv PassGroup coefAbsSum)

variable (K : NavierStokes.Nonuniqueness.Determinant.ResidualKernel)

/-- The number of data rows of an even source: `M + 1` for the stencil and the components of the
table (`1`, `4`, `5`, `6`), `M` for the radial, swirl and pressure sources. -/
def evNrows (src : ℕ) : ℕ := cond (Nat.beq src 1 || Nat.ble 4 src) (K.M + 1) K.M

/-- The biased mode values `κ_m + α` of the even transforms at the node `j`: `0` the even sines,
`1` `(2m+2)` times the even cosines, `2` minus `(2m+2)²` times the even sines rounded to `2^50`,
`3` the quotients of the even sines by `sin β`, `4` minus `(2m+1)` times the odd sines, `5` the
quotients of the odd cosines by `cos β`, `6` the cosines `cos (2mβ)`. -/
def evModeNat (tr j m : ℕ) : ℕ :=
  cond (Nat.beq tr 0) (K.modeNat 3 j m) <|
  cond (Nat.beq tr 1) (K.modeNat 4 j m) <|
  cond (Nat.beq tr 2) (Nat.div (Nat.sub (Nat.add (Nat.mul ((2 * m + 2) ^ 2) (2 ^ 63)) (Nat.add (2 ^
      11) (Nat.mul K.α (2 ^ 12)))) (Nat.mul ((2 * m + 2) ^ 2) (K.rawTrig 1 (2 * m + 2) j))) (2 ^
      12)) <|
  cond (Nat.beq tr 3) (sinQuotNat K j m) <|
  cond (Nat.beq tr 4) (K.modeNat 1 j m) <|
  cond (Nat.beq tr 5) (cosQuotNat K j m) <|
  Nat.add (K.rawTrig 0 (2 * m) j) (Nat.sub K.α (2 ^ 63))
where
  /-- The biased quotient recursion `D_0 = 2 c_1`, `D_{m+1} = D_m + 2 c_{2m+3}`. -/
  sinQuotNat (K : NavierStokes.Nonuniqueness.Determinant.ResidualKernel) (j : ℕ) : ℕ → ℕ
    | 0 => Nat.sub (Nat.add (Nat.mul 2 (K.rawTrig 0 1 j)) K.α) (2 ^ 64)
    | m + 1 => Nat.sub (Nat.add (sinQuotNat K j m) (Nat.mul 2 (K.rawTrig 0 (2 * m + 3) j)))
        (2 ^ 64)
  /-- The biased quotient recursion `Q_0 = 1`, `Q_{m+1} = -Q_m + 2 c_{2m+2}`. -/
  cosQuotNat (K : NavierStokes.Nonuniqueness.Determinant.ResidualKernel) (j : ℕ) : ℕ → ℕ
    | 0 => Nat.add K.α (2 ^ 62)
    | m + 1 => Nat.sub (Nat.add (Nat.mul 2 K.α) (Nat.mul 2 (K.rawTrig 0 (2 * m + 2) j)))
        (Nat.add (cosQuotNat K j m) (2 ^ 64))

/-- The combination of the data rows of the source `src` with the mode values `tr`. -/
def evStageComb (src tr j : ℕ) : ℕ :=
  packedRevComb K.w₁ (K.F * K.L) (evNrows K src) K.α (evModeNat K tr j) (K.data src)
    (K.dataSum src)

/-- The field first-stage vector `v` at the node `j`: source `v / 4` and transform `v % 4` for the
velocity sources `v < 12`, the pressure transforms `4`, `5` for `v = 12, 13`, and the components
of the table in the cosines for `v = 14, 15, 16`, with literal source and transform indices. -/
def evStage1 (v j : ℕ) : ℕ :=
  cond (Nat.beq v 0) (evStageComb K 0 0 j) <|
  cond (Nat.beq v 1) (evStageComb K 0 1 j) <|
  cond (Nat.beq v 2) (evStageComb K 0 2 j) <|
  cond (Nat.beq v 3) (evStageComb K 0 3 j) <|
  cond (Nat.beq v 4) (evStageComb K 1 0 j) <|
  cond (Nat.beq v 5) (evStageComb K 1 1 j) <|
  cond (Nat.beq v 6) (evStageComb K 1 2 j) <|
  cond (Nat.beq v 7) (evStageComb K 1 3 j) <|
  cond (Nat.beq v 8) (evStageComb K 2 0 j) <|
  cond (Nat.beq v 9) (evStageComb K 2 1 j) <|
  cond (Nat.beq v 10) (evStageComb K 2 2 j) <|
  cond (Nat.beq v 11) (evStageComb K 2 3 j) <|
  cond (Nat.beq v 12) (evStageComb K 3 4 j) <|
  cond (Nat.beq v 13) (evStageComb K 3 5 j) <|
  cond (Nat.beq v 14) (evStageComb K 4 6 j) <|
  cond (Nat.beq v 15) (evStageComb K 5 6 j) <|
  evStageComb K 6 6 j

/-- The node constants at `2^48`: those of `nodeConst`, and `13` the coefficient
`-cos β / 22²` of the angular Laplacian on the quotients by `sin β`. -/
def evNodeConst (j n : ℕ) : ℤ :=
  cond (Nat.beq n 13) (rDiv (-(K.nodeCos j)) (484 * 2 ^ 14)) (K.nodeConst j n)

/-- The segment of the field `a` in the first-stage vector `v`, spread to slots of width `Ws`,
by literal indices. -/
def evFieldVec (st : ℕ → ℕ) (a v : ℕ) : ℕ :=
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
  cond (Nat.beq v 14) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 14))) <|
  cond (Nat.beq v 15) (spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 15))) <|
  spread K.w₁ K.Ws K.lg (slot (K.w₁ * K.L) a (st 16))

/-- The scalars of a field pass group, rounded from `2^(83+64)` to `2^64` and offset by `β₀`: the
precision `2^-65` of the scalars keeps the rounding error small against the factors `μ_l` of the
weighted families. -/
def evGroupScalars (st : ℕ → ℕ) (a : ℕ) (cs : List (ℤ × ℕ)) : ℕ :=
  packedRoundComb K.Ws K.w₁ K.L 83 K.β₀
    (cs.map fun c ↦ (c.1.toNat, (-c.1).toNat, evFieldVec K st a c.2))

/-- The row of a field pass group: its scalars on the rows of its family. -/
def evGroupRow (st : ℕ → ℕ) (a : ℕ) (g : PassGroup) : ℕ :=
  packedSlotComb K.W (K.famLen g.2 + 1) K.L K.β₀ K.Ws (evGroupScalars K st a g.1) (K.fam g.2)
    (K.famSum g.2)

/-- The groups of the even field series `p` at the node `j` (families: `0` `S_l`, `1`
`-P_l / (2μ_l)`, `2` its `θ` derivative, `3` `sin ((2l+1)θ)`, `4` its angular Laplacian rows,
`5` its derivative, `6` its quotient by `sin θ`, `7` `cos (2lθ)`, `8` its derivative, `9`
`μ_l S_l`, `10` `-P_l / 2`, `11` `sin (2lθ)`). The table is subtracted from the field-only parts
`0`, `3`, `8` (vectors `14`, `15`, `16` on the families `7`, `11`, `3`). -/
def evFieldProgram (j p : ℕ) : List PassGroup :=
  let one : ℤ := ((2 ^ 48 : ℕ) : ℤ)
  let d2 : ℤ := ((2 ^ 12 : ℕ) : ℤ)
  cond (Nat.beq p 0) ([([(evNodeConst K j 4, 0), (evNodeConst K j 5, 1),
      (evNodeConst K j 6 * d2, 2), (-2 * evNodeConst K j 13, 3), (evNodeConst K j 13, 7)], 0),
      ([(-evNodeConst K j 13, 3)], 9), ([(-one, 14)], 7)]) <|
  cond (Nat.beq p 1) ([([(one, 0)], 0)]) <|
  cond (Nat.beq p 2) ([([(evNodeConst K j 1, 1), (-evNodeConst K j 0, 0)], 0)]) <|
  cond (Nat.beq p 3) ([([(evNodeConst K j 4, 4), (evNodeConst K j 5, 5),
      (evNodeConst K j 6 * d2, 6)], 1), ([(-evNodeConst K j 13, 7),
      (4 * evNodeConst K j 13, 3)], 10), ([(-one, 15)], 11)]) <|
  cond (Nat.beq p 4) ([([(one, 4)], 1)]) <|
  cond (Nat.beq p 5) ([([(evNodeConst K j 1, 5), (-evNodeConst K j 0, 4)], 1)]) <|
  cond (Nat.beq p 6) ([([(2 * one, 0)], 10)]) <|
  cond (Nat.beq p 7) ([([(one, 4)], 2)]) <|
  cond (Nat.beq p 8) ([([(evNodeConst K j 4, 8), (evNodeConst K j 5, 9),
      (evNodeConst K j 6 * d2, 10), (-one, 16)], 3)]) <|
  cond (Nat.beq p 9) ([([(evNodeConst K j 13, 11)], 4)]) <|
  cond (Nat.beq p 10) ([([(one, 8)], 3)]) <|
  cond (Nat.beq p 11) ([([(evNodeConst K j 1, 9), (-evNodeConst K j 0, 8)], 3)]) <|
  cond (Nat.beq p 12) ([([(one, 8)], 5)]) <|
  cond (Nat.beq p 13) ([([(one, 8)], 6)]) <|
  cond (Nat.beq p 14) ([([(evNodeConst K j 10, 12), (-evNodeConst K j 11, 13)], 7)]) <|
  [([(evNodeConst K j 12, 13)], 8)]

/-- The family of the first group of the even field series `p`. -/
def evSeriesFam (j p : ℕ) : ℕ := ((evFieldProgram K j p).headD ([], 0)).2

/-- The even field series `p` of the field `a` at the node `j` from the first-stage vectors
`st`: the sum of its group rows. -/
def evFieldSeriesOf (st : ℕ → ℕ) (a j p : ℕ) : ℕ :=
  biasedRowsSum K.W (K.famLen (evSeriesFam K j p) + 1)
    ((evFieldProgram K j p).map (evGroupRow K st a))

/-- The coefficients of every even field group at the node `j` sum to at most `2^54` in absolute
value and those of all groups of a series to at most `2^55`, and those of every profile group to
at most `2^52`. -/
def evCoefsOK (j : ℕ) : Bool :=
  ((List.range 16).all fun p ↦ ((evFieldProgram K j p).all fun g ↦
      Nat.ble (coefAbsSum g.1) (2 ^ 54)) &&
    Nat.ble (((evFieldProgram K j p).map fun g ↦ coefAbsSum g.1).sum) (2 ^ 55))
    && (List.range 11).all fun p ↦ Nat.ble (coefAbsSum (K.profProgram j p).1) (2 ^ 52)



end NavierStokes.Nonuniqueness.EvenResidual
