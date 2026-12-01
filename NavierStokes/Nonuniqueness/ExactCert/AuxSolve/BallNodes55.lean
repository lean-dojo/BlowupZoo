/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes43

/-!
# The nodes 24 to 31 of the panel 13 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `43` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 13 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab440 : ℕ := kernel_nat% (solveBallGroup 13 24)

/-- At the node `24` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node440 : solveBallRowsCheck 13 24 solveBallTab440 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut440 : ℕ :=
  kernel_nat% (solveBallBlock 13 24 solveBallTab440)

/-- At the node `24` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node440 :
    solveBallOutputCheck 13 24 solveBallTab440 solveBallNodeOut440 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab441 : ℕ := kernel_nat% (solveBallGroup 13 25)

/-- At the node `25` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node441 : solveBallRowsCheck 13 25 solveBallTab441 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut441 : ℕ :=
  kernel_nat% (solveBallBlock 13 25 solveBallTab441)

/-- At the node `25` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node441 :
    solveBallOutputCheck 13 25 solveBallTab441 solveBallNodeOut441 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab442 : ℕ := kernel_nat% (solveBallGroup 13 26)

/-- At the node `26` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node442 : solveBallRowsCheck 13 26 solveBallTab442 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut442 : ℕ :=
  kernel_nat% (solveBallBlock 13 26 solveBallTab442)

/-- At the node `26` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node442 :
    solveBallOutputCheck 13 26 solveBallTab442 solveBallNodeOut442 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab443 : ℕ := kernel_nat% (solveBallGroup 13 27)

/-- At the node `27` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node443 : solveBallRowsCheck 13 27 solveBallTab443 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut443 : ℕ :=
  kernel_nat% (solveBallBlock 13 27 solveBallTab443)

/-- At the node `27` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node443 :
    solveBallOutputCheck 13 27 solveBallTab443 solveBallNodeOut443 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab444 : ℕ := kernel_nat% (solveBallGroup 13 28)

/-- At the node `28` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node444 : solveBallRowsCheck 13 28 solveBallTab444 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut444 : ℕ :=
  kernel_nat% (solveBallBlock 13 28 solveBallTab444)

/-- At the node `28` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node444 :
    solveBallOutputCheck 13 28 solveBallTab444 solveBallNodeOut444 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab445 : ℕ := kernel_nat% (solveBallGroup 13 29)

/-- At the node `29` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node445 : solveBallRowsCheck 13 29 solveBallTab445 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut445 : ℕ :=
  kernel_nat% (solveBallBlock 13 29 solveBallTab445)

/-- At the node `29` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node445 :
    solveBallOutputCheck 13 29 solveBallTab445 solveBallNodeOut445 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab446 : ℕ := kernel_nat% (solveBallGroup 13 30)

/-- At the node `30` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node446 : solveBallRowsCheck 13 30 solveBallTab446 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut446 : ℕ :=
  kernel_nat% (solveBallBlock 13 30 solveBallTab446)

/-- At the node `30` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node446 :
    solveBallOutputCheck 13 30 solveBallTab446 solveBallNodeOut446 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `13`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab447 : ℕ := kernel_nat% (solveBallGroup 13 31)

/-- At the node `31` of the panel `13` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node447 : solveBallRowsCheck 13 31 solveBallTab447 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `13` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut447 : ℕ :=
  kernel_nat% (solveBallBlock 13 31 solveBallTab447)

/-- At the node `31` of the panel `13` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node447 :
    solveBallOutputCheck 13 31 solveBallTab447 solveBallNodeOut447 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
