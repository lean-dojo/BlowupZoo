/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes41

/-!
# The nodes 8 to 15 of the panel 13 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `13`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `41` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 13 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab424 : ℕ := kernel_nat% (solveBallGroup 13 8)

/-- At the node `8` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node424 : solveBallRowsCheck 13 8 solveBallTab424 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut424 : ℕ :=
  kernel_nat% (solveBallBlock 13 8 solveBallTab424)

/-- At the node `8` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node424 :
    solveBallOutputCheck 13 8 solveBallTab424 solveBallNodeOut424 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab425 : ℕ := kernel_nat% (solveBallGroup 13 9)

/-- At the node `9` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node425 : solveBallRowsCheck 13 9 solveBallTab425 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut425 : ℕ :=
  kernel_nat% (solveBallBlock 13 9 solveBallTab425)

/-- At the node `9` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node425 :
    solveBallOutputCheck 13 9 solveBallTab425 solveBallNodeOut425 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab426 : ℕ := kernel_nat% (solveBallGroup 13 10)

/-- At the node `10` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node426 : solveBallRowsCheck 13 10 solveBallTab426 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut426 : ℕ :=
  kernel_nat% (solveBallBlock 13 10 solveBallTab426)

/-- At the node `10` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node426 :
    solveBallOutputCheck 13 10 solveBallTab426 solveBallNodeOut426 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab427 : ℕ := kernel_nat% (solveBallGroup 13 11)

/-- At the node `11` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node427 : solveBallRowsCheck 13 11 solveBallTab427 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut427 : ℕ :=
  kernel_nat% (solveBallBlock 13 11 solveBallTab427)

/-- At the node `11` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node427 :
    solveBallOutputCheck 13 11 solveBallTab427 solveBallNodeOut427 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab428 : ℕ := kernel_nat% (solveBallGroup 13 12)

/-- At the node `12` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node428 : solveBallRowsCheck 13 12 solveBallTab428 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut428 : ℕ :=
  kernel_nat% (solveBallBlock 13 12 solveBallTab428)

/-- At the node `12` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node428 :
    solveBallOutputCheck 13 12 solveBallTab428 solveBallNodeOut428 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab429 : ℕ := kernel_nat% (solveBallGroup 13 13)

/-- At the node `13` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node429 : solveBallRowsCheck 13 13 solveBallTab429 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut429 : ℕ :=
  kernel_nat% (solveBallBlock 13 13 solveBallTab429)

/-- At the node `13` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node429 :
    solveBallOutputCheck 13 13 solveBallTab429 solveBallNodeOut429 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab430 : ℕ := kernel_nat% (solveBallGroup 13 14)

/-- At the node `14` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node430 : solveBallRowsCheck 13 14 solveBallTab430 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut430 : ℕ :=
  kernel_nat% (solveBallBlock 13 14 solveBallTab430)

/-- At the node `14` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node430 :
    solveBallOutputCheck 13 14 solveBallTab430 solveBallNodeOut430 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab431 : ℕ := kernel_nat% (solveBallGroup 13 15)

/-- At the node `15` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node431 : solveBallRowsCheck 13 15 solveBallTab431 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut431 : ℕ :=
  kernel_nat% (solveBallBlock 13 15 solveBallTab431)

/-- At the node `15` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node431 :
    solveBallOutputCheck 13 15 solveBallTab431 solveBallNodeOut431 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
