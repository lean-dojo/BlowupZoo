/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import CAS.Numerics.CompactRows
public import CAS.Numerics.Binary64

/-!
# The stored table of the inverse residuals in wide slots

## Motivation

The program of the table rows at a node of the ball rule combines the stored rows with the
radial modes of the node in one packed step, which needs room in every slot. Which rows does it
read?

## The idea

The rows of `Rows.lean` are read from the same files into signed slots of width `144` (biased
by `2 ^ 143`): a slot then holds a sum over `m ≤ 300` of a coefficient of `34` bits
times a mode below `2 ^ 100`.

## Main results

Definitions only (one example, the stored table).

* `inverseTableWide0`, `inverseTableWide1`, `inverseTableWide2`, `inverseTableWideRow k m`.

## Relations

Level 8's twin is `intermediateWideRow` (`Profile/FiniteRank/IntermediateTableWide.lean`), with
slots of `135` bits. The programs `tableFirstStage`, `tableCoefRows`
(`Exact/InverseResidual/TableRowPrograms.lean`) take these rows as an argument, in
`inverseBallOut` (`Exact/InverseResidual/BallPrograms.lean`). `WideCheck.lean` checks them
against the rows of `Rows.lean`.

## What stays open

Nothing here: a definition proves nothing.
Written by `Computation/Exact/generate-residual-ball.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics

/-- The radial coefficients in slots of width `144`. -/
def inverseTableWide0 : Binary64WordTree 301 :=
  hex_rows% 144 2700 (include_str "Data/inverse-table-c0.hex")

/-- The polar coefficients in slots of width `144`. -/
def inverseTableWide1 : Binary64WordTree 301 :=
  hex_rows% 144 2700 (include_str "Data/inverse-table-c1.hex")

/-- The swirl coefficients in slots of width `144`. -/
def inverseTableWide2 : Binary64WordTree 301 :=
  hex_rows% 144 2700 (include_str "Data/inverse-table-c2.hex")

/-- The wide packed row `m` of the component `k`. -/
def inverseTableWideRow (k : Fin 3) (m : ℕ) : ℕ :=
  cond (Nat.beq k.val 0) (inverseTableWide0.getNat m) <|
  cond (Nat.beq k.val 1) (inverseTableWide1.getNat m) (inverseTableWide2.getNat m)

end NavierStokes.Nonuniqueness.Exact.November
