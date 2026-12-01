/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallConvPrograms
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddConvRows
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.BallConvPrograms
public meta import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddConvRows

/-!
# The conversion columns of the odd layout on the grid of the cross family

## Motivation

The cross matrix `X_ij = ∫ ⟨q_i, Φ_j⟩` behind the bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) needs the stored odd fields `Φ_j` as
trigonometric rows at the nodes of the ball. The kernel turns the `150` degrees of a field into
angular modes by one packed product with stored columns. Which columns?

## The idea

The columns are the conversion numbers of the odd layout on the grid `2^-60`, rounded toward zero.
They are computed once, when this module is elaborated, from the exact numerators over `2^600`
that the tree stores, and kept as three literals. No kernel check ties a literal to the program
that wrote it: `ConvCheck.lean` tests the columns against the exact numerators.

## Main results

Definitions only (one example).

* `crossConvLit0`, `crossConvLit1`, `crossConvLit2`: the columns of the three components.
* `crossConvCol c l`: the column `l` of component `c`.

## Relations

`ballConvColsOf`, `ballConvColAt` are of `Exact/OddFields/BallConvPrograms.lean`; `oddConvRows` is
of `ExactCert/EigenResidual/OddConvRows.lean`, with the slot width `840` of `oddTables`
(`ExactCert/EigenResidual/Instance.lean`). `Exact/OddFields/BallCrossPrograms.lean` passes
`crossConvCol` to `ballTableRows`.

## What stays open

Nothing is proved here. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.OddFields
open NavierStokes.Nonuniqueness.Exact.EigenResidual

/-- The `150` conversion columns of component `0` (`0` radial, `1` polar, `2` swirl) on the grid
`2^-60`, in one number: the column `l` in the slot `l` of width `368 * 150`. Computed during
elaboration from the exact conversion numerators. -/
def crossConvLit0 : ℕ :=
  computed_nat% (ballConvColsOf 60 840 368 oddConvRows 0)

/-- The `150` conversion columns of component `1` (`0` radial, `1` polar, `2` swirl) on the grid
`2^-60`, in one number: the column `l` in the slot `l` of width `368 * 150`. Computed during
elaboration from the exact conversion numerators. -/
def crossConvLit1 : ℕ :=
  computed_nat% (ballConvColsOf 60 840 368 oddConvRows 1)

/-- The `150` conversion columns of component `2` (`0` radial, `1` polar, `2` swirl) on the grid
`2^-60`, in one number: the column `l` in the slot `l` of width `368 * 150`. Computed during
elaboration from the exact conversion numerators. -/
def crossConvLit2 : ℕ :=
  computed_nat% (ballConvColsOf 60 840 368 oddConvRows 2)

/-- **The conversion columns of the cross family**: the column `l` of component `c`, `150` signed
slots of width `368`, the integer of the angular mode `j` in the slot `149 - j`. -/
def crossConvCol (c l : ℕ) : ℕ :=
  ballConvColAt 368 crossConvLit0 crossConvLit1 crossConvLit2 c l

end NavierStokes.Nonuniqueness.Exact.November
