/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes27

/-!
# The nodes 24 to 31 of the panel 9 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `9`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `27` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 9 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab312 : ℕ := kernel_nat% (solveBallGroup 9 24)

/-- At the node `24` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node312 : solveBallRowsCheck 9 24 solveBallTab312 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut312 : ℕ :=
  kernel_nat% (solveBallBlock 9 24 solveBallTab312)

/-- At the node `24` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node312 :
    solveBallOutputCheck 9 24 solveBallTab312 solveBallNodeOut312 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab313 : ℕ := kernel_nat% (solveBallGroup 9 25)

/-- At the node `25` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node313 : solveBallRowsCheck 9 25 solveBallTab313 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut313 : ℕ :=
  kernel_nat% (solveBallBlock 9 25 solveBallTab313)

/-- At the node `25` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node313 :
    solveBallOutputCheck 9 25 solveBallTab313 solveBallNodeOut313 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab314 : ℕ := kernel_nat% (solveBallGroup 9 26)

/-- At the node `26` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node314 : solveBallRowsCheck 9 26 solveBallTab314 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut314 : ℕ :=
  kernel_nat% (solveBallBlock 9 26 solveBallTab314)

/-- At the node `26` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node314 :
    solveBallOutputCheck 9 26 solveBallTab314 solveBallNodeOut314 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab315 : ℕ := kernel_nat% (solveBallGroup 9 27)

/-- At the node `27` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node315 : solveBallRowsCheck 9 27 solveBallTab315 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut315 : ℕ :=
  kernel_nat% (solveBallBlock 9 27 solveBallTab315)

/-- At the node `27` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node315 :
    solveBallOutputCheck 9 27 solveBallTab315 solveBallNodeOut315 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab316 : ℕ := kernel_nat% (solveBallGroup 9 28)

/-- At the node `28` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node316 : solveBallRowsCheck 9 28 solveBallTab316 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut316 : ℕ :=
  kernel_nat% (solveBallBlock 9 28 solveBallTab316)

/-- At the node `28` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node316 :
    solveBallOutputCheck 9 28 solveBallTab316 solveBallNodeOut316 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab317 : ℕ := kernel_nat% (solveBallGroup 9 29)

/-- At the node `29` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node317 : solveBallRowsCheck 9 29 solveBallTab317 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut317 : ℕ :=
  kernel_nat% (solveBallBlock 9 29 solveBallTab317)

/-- At the node `29` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node317 :
    solveBallOutputCheck 9 29 solveBallTab317 solveBallNodeOut317 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab318 : ℕ := kernel_nat% (solveBallGroup 9 30)

/-- At the node `30` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node318 : solveBallRowsCheck 9 30 solveBallTab318 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut318 : ℕ :=
  kernel_nat% (solveBallBlock 9 30 solveBallTab318)

/-- At the node `30` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node318 :
    solveBallOutputCheck 9 30 solveBallTab318 solveBallNodeOut318 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab319 : ℕ := kernel_nat% (solveBallGroup 9 31)

/-- At the node `31` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node319 : solveBallRowsCheck 9 31 solveBallTab319 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut319 : ℕ :=
  kernel_nat% (solveBallBlock 9 31 solveBallTab319)

/-- At the node `31` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node319 :
    solveBallOutputCheck 9 31 solveBallTab319 solveBallNodeOut319 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
