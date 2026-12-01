/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualFamilies

/-!
# The angular rows of the odd family for the row program of the residual

## Motivation

A series of the row program of the residual of a stored odd field (`RowPrograms.lean`) is a
vector of scalars, one a column `l`, times stored rows in `θ` of the angular part of the
column. The program reads these rows by family, in the numbering of the even program. Which
integers are the rows of the odd family: the zonal harmonics of odd degree, the polar angular
basis, the even sines and the odd cosines of the pressure?

## The idea

Level 8 has the entries of these rows for 150 columns on the window `300` as exact fractions
`resNum f l t / resDen f l` (`Determinant.resNum`, `resDen`, `resFamExact_eq`), which it rounds
to the grid `2^-52` (`resRowInt`). The row program reads rows on the grid `2^-80`, and it
reads the polar rows over `4 μ_l`, `μ_l = (2l+1)(2l+2)`, where level 8 has them over
`-2 μ_l`. So an entry here is level 8's fraction times `2^80`, or times `2^79` with the other
sign or `2^81` where a factor `2` and a sign move, rounded to the nearest integer: half a unit
of `2^-80` from the exact row. Level 8's rounded rows moved up by `28` bits would be `2^-53`
from the exact rows. By an estimate, which is not measured, that distance, summed against the
scalars of a second derivative, gives a row error of about `10⁻⁸` in units of the table, more
than a rule for (4.78) can carry. By family `κ`:

* `0`: the zonal harmonics `P_(2l+1)(cos θ)`; `1`: their derivatives in `θ`; `2`: the
  harmonics times `μ_l`;
* `3`: the polar angular basis over `4 μ_l`; `4`: its derivative over `4 μ_l`; `5`: the polar
  angular basis over `4`;
* `6`: `sin ((2l+2)θ)`; `7`: its derivative; `8`: its quotient by `sin θ`; `9`: its angular
  Laplacian rows;
* `10`: `cos ((2l+1)θ)`; `12`: `-(2l+1) sin ((2l+1)θ)`.

The families `11` and those past `12` are zero: the odd program does not read them.

## Main results

Definitions only (scope: the 150 columns and the window `300` of level 8's rows, all families).

* `oddAngEntry κ l t`: the entry at the slot `t` of the row of the column `l` of the family
  `κ`, on the grid `2^-80`.
* `oddAngRow W κ l`: the row as `601` signed slots of width `W`.

## Relations

`Determinant.resNum`, `resDen`, `symRound` (`Determinant/ResidualFamilies.lean`,
`Determinant/EnergyRowTables.lean`), whose exact rows are `Determinant.resFamExact`
(`Determinant/ResidualFamilyValues.lean`): `scalarLaurent`,
`polarLaurent`, `polarDerivLaurent`, `swirlLaurent`, `swirlDerivLaurent`, `swirlDivLaurent`,
`swirlLapLaurent`, `pressureLaurent`, `pressureDerivLaurent`. The rows of the even family are
`InverseResidual.angEntry`, `angRow` (`Exact/InverseResidual/AngularRowPrograms.lean`), with
the same numbering. The stored rows of the November record are in
`ExactCert/OddPrograms/AngularRows.lean`. The statements about these entries are
`oddAngEntry_parity` (the slots of the nonzero entries), `abs_oddAngEntry_div_sub_le` (the
distance `1 / 2^81` from the exact rows, for the 150 columns) and `signedSlot_oddAngRow` (the
slots of a packed row), in `AngularRowSound.lean`.

## What stays open

Nothing here: a definition proves nothing. The statements are in `AngularRowSound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics NavierStokes.Nonuniqueness.Determinant

/-- The entry at the slot `t` of the row of the column `l` of the family `κ` of the odd fields,
on the grid `2^-80`: level 8's exact fraction `resNum f l t / resDen f l`, for the family `f`
that holds the row or a multiple of it, times `2^80` and the factor of the multiple, rounded
to the nearest integer, with the sign of the multiple. -/
def oddAngEntry (κ l t : ℕ) : ℤ :=
  let up (e : ℕ) (f : ℕ) : ℤ := symRound (((2 ^ e : ℕ) : ℤ) * resNum f l t) (resDen f l)
  cond (Nat.beq κ 0) (up 80 0) <|
  cond (Nat.beq κ 1) (up 81 10) <|
  cond (Nat.beq κ 2) (up 80 9) <|
  cond (Nat.beq κ 3) (Int.neg (up 79 1)) <|
  cond (Nat.beq κ 4) (Int.neg (up 79 2)) <|
  cond (Nat.beq κ 5) (Int.neg (up 79 10)) <|
  cond (Nat.beq κ 6) (up 80 3) <|
  cond (Nat.beq κ 7) (up 80 5) <|
  cond (Nat.beq κ 8) (up 80 6) <|
  cond (Nat.beq κ 9) (up 80 4) <|
  cond (Nat.beq κ 10) (up 80 7) <|
  cond (Nat.beq κ 12) (up 80 8) 0

/-- The biased row of the column `l` of the family `κ` of the odd fields: `601` slots of width
`W`. -/
def oddAngRow (W κ l : ℕ) : ℕ := biasedPack W 601 (oddAngEntry κ l)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
