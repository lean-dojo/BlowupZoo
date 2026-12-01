/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 8 to 15 of the panel 2 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `2`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 2 + i`, `8 ≤ i ≤ 15` (one example each): the literals
`solveBallTab{n}` and `solveBallNodeOut{n}` with the checks `solveBallRowsCheck_node{n}` and
`solveBallOutputCheck_node{n}`.

## Relations

`solveBallGroup`, `solveBallRowsCheck`, `solveBallBlock`, `solveBallOutputCheck` are of
`BallNodeCheck.lean`, the programs behind them of `BallBlockPrograms.lean`, and `kernel_nat%`
of `Upstream/SymLean/Numerics/KernelLiteral.lean`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-solve-ball.py`; do not edit.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.AuxSolve

open CAS.Numerics

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab72 : ℕ := kernel_nat% (solveBallGroup 2 8)

/-- At the node `8` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node72 : solveBallRowsCheck 2 8 solveBallTab72 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut72 : ℕ :=
  kernel_nat% (solveBallBlock 2 8 solveBallTab72)

/-- At the node `8` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node72 :
    solveBallOutputCheck 2 8 solveBallTab72 solveBallNodeOut72 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab73 : ℕ := kernel_nat% (solveBallGroup 2 9)

/-- At the node `9` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node73 : solveBallRowsCheck 2 9 solveBallTab73 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut73 : ℕ :=
  kernel_nat% (solveBallBlock 2 9 solveBallTab73)

/-- At the node `9` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node73 :
    solveBallOutputCheck 2 9 solveBallTab73 solveBallNodeOut73 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab74 : ℕ := kernel_nat% (solveBallGroup 2 10)

/-- At the node `10` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node74 : solveBallRowsCheck 2 10 solveBallTab74 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut74 : ℕ :=
  kernel_nat% (solveBallBlock 2 10 solveBallTab74)

/-- At the node `10` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node74 :
    solveBallOutputCheck 2 10 solveBallTab74 solveBallNodeOut74 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab75 : ℕ := kernel_nat% (solveBallGroup 2 11)

/-- At the node `11` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node75 : solveBallRowsCheck 2 11 solveBallTab75 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut75 : ℕ :=
  kernel_nat% (solveBallBlock 2 11 solveBallTab75)

/-- At the node `11` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node75 :
    solveBallOutputCheck 2 11 solveBallTab75 solveBallNodeOut75 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab76 : ℕ := kernel_nat% (solveBallGroup 2 12)

/-- At the node `12` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node76 : solveBallRowsCheck 2 12 solveBallTab76 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut76 : ℕ :=
  kernel_nat% (solveBallBlock 2 12 solveBallTab76)

/-- At the node `12` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node76 :
    solveBallOutputCheck 2 12 solveBallTab76 solveBallNodeOut76 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab77 : ℕ := kernel_nat% (solveBallGroup 2 13)

/-- At the node `13` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node77 : solveBallRowsCheck 2 13 solveBallTab77 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut77 : ℕ :=
  kernel_nat% (solveBallBlock 2 13 solveBallTab77)

/-- At the node `13` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node77 :
    solveBallOutputCheck 2 13 solveBallTab77 solveBallNodeOut77 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab78 : ℕ := kernel_nat% (solveBallGroup 2 14)

/-- At the node `14` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node78 : solveBallRowsCheck 2 14 solveBallTab78 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut78 : ℕ :=
  kernel_nat% (solveBallBlock 2 14 solveBallTab78)

/-- At the node `14` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node78 :
    solveBallOutputCheck 2 14 solveBallTab78 solveBallNodeOut78 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab79 : ℕ := kernel_nat% (solveBallGroup 2 15)

/-- At the node `15` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node79 : solveBallRowsCheck 2 15 solveBallTab79 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut79 : ℕ :=
  kernel_nat% (solveBallBlock 2 15 solveBallTab79)

/-- At the node `15` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node79 :
    solveBallOutputCheck 2 15 solveBallTab79 solveBallNodeOut79 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
