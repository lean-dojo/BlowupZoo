/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.RowPrograms

/-!
# The kernel program of the rows of the weighted velocity of stored odd fields

## Motivation

A pairing of a residual with a stored odd field `v`, as the pairing `⟨E, v̄⟩` behind the number
`λ̄` and the pairings of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43), is a sum
over the nodes `β` of a rule of integrals in `θ` of products of two rows: a row of the
residual and a row of the weighted velocity `sin β / cos² β ⟨frame, v⟩` at the radius
`22 tan β`. The rows of the residual are those of `RowPrograms.lean`. Which program gives the
rows of the weighted velocity?

## The idea

The weighted velocity table of a field is `sin β` times the quotient by `cos β` of its velocity
table. The row program of the residual already forms the first stage of the quotient by
`cos β` of each of the three sources, for its eigenvalue term. Here the stage is multiplied by
the word of `sin β` and rounded, and the series of the result on the angular rows of the
component (the zonal harmonics, the polar rows over `4 μ_l`, the rows `sin ((2l+2)θ)`) is
rounded to the grid `2^-80`: the same steps as for a value leaf of the residual program, with
another stage.

## Main results

Definitions only (scope: all program records with 150 angular columns, all nodes, all fields).

* `RowKernel.weightedStage a c`: `sin β` times the first stage of the quotient by `cos β` of
  the source `c`, rounded to the grid of the first stages.
* `velocityFamily c`: the angular family of the component `c`.
* `RowKernel.weightedVelocityRow a j c`: the row of the component `c` of the weighted velocity
  of the field `j` at the node `a`, on the grid `2^-80`, `4L + 1` slots.
* `RowKernel.weightedVelocityCheck a j`: the check of a node and a field.

## Relations

`RowKernel.fieldStage` (`RowPrograms.lean`); `OperatorKernel.series`, `leafU`, `sinB`
(`Exact/InverseResidual/OperatorRowPrograms.lean`). The real rows that these rows stand for
are `massRow B c β` (`ExactLeaves.lean`), whose series are the values of
`B.weightedVelocityTrig c` (`FieldOnlyValues.lean`); the proposition that the rows have to
satisfy is `VelocityRowsNear` (`RowsNear.lean`). That the rows of the program satisfy it, under
hypotheses on the record, on its data and on the node, is
`RowKernel.weightedVelocityRowsNear` (`VelocityRowSound.lean`).

## What stays open

Nothing here: a definition proves nothing. No theorem about these programs is in this module;
the soundness of the program is in `VelocityRowSound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The angular family of the rows of the component `c` of a velocity: `0` the zonal harmonics
of odd degree (radial), `3` the polar rows over `4 μ_l` (polar), `6` the rows `sin ((2l+2)θ)`
(azimuthal). -/
def velocityFamily (c : ℕ) : ℕ := cond (Nat.beq c 0) 0 (cond (Nat.beq c 1) 3 6)

namespace RowKernel

variable (K : RowKernel)

/-- `sin β` times the first stage of the quotient by `cos β` of the source `c` of all fields
at the node `a`, rounded to the grid of the first stages: the scalars of the weighted
velocity. For the polar source the stage is `4 μ_l` times the column sum, as in the residual
program. -/
def weightedStage (a c : ℕ) : ℤ :=
  zRound K.base.w K.base.nF 62 (Int.mul (K.base.sinB a) (K.fieldStage a c 4))

/-- **The row of the component `c` of the weighted velocity of the field `j` at the node
`a`**, on the grid `2^-80`: the series of the scalars `weightedStage a c` on the angular rows
of the family `velocityFamily c`, rounded. `4L + 1` slots of width `base.W`. -/
def weightedVelocityRow (a j c : ℕ) : ℤ :=
  K.base.leafU K.base.nA (K.base.series (velocityFamily c) (K.weightedStage a c) j)

/-- **The check of the weighted velocity rows of the field `j` at the node `a`**: every slot of
the three vectors of scalars fits the guard width of the vector of the eigenvalue term of the
same source, and the sums of absolute values of the three rows are at most the cap
`base.capY`. -/
def weightedVelocityCheck (a j : ℕ) : Bool :=
  natAll 3 (fun c ↦ zGuard K.base.w K.base.nF (K.base.gS (Nat.add 12 c))
      (K.weightedStage a c)) &&
    natAll 3 (fun c ↦ Nat.ble (zAbsSum K.base.W K.base.nA (K.weightedVelocityRow a j c))
      K.base.capY)

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
