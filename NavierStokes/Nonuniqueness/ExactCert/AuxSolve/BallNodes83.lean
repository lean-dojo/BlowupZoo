/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes71

/-!
# The nodes 24 to 31 of the panel 20 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `20`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `71` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 20 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab664 : ℕ := kernel_nat% (solveBallGroup 20 24)

/-- At the node `24` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node664 : solveBallRowsCheck 20 24 solveBallTab664 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut664 : ℕ :=
  kernel_nat% (solveBallBlock 20 24 solveBallTab664)

/-- At the node `24` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node664 :
    solveBallOutputCheck 20 24 solveBallTab664 solveBallNodeOut664 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab665 : ℕ := kernel_nat% (solveBallGroup 20 25)

/-- At the node `25` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node665 : solveBallRowsCheck 20 25 solveBallTab665 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut665 : ℕ :=
  kernel_nat% (solveBallBlock 20 25 solveBallTab665)

/-- At the node `25` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node665 :
    solveBallOutputCheck 20 25 solveBallTab665 solveBallNodeOut665 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab666 : ℕ := kernel_nat% (solveBallGroup 20 26)

/-- At the node `26` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node666 : solveBallRowsCheck 20 26 solveBallTab666 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut666 : ℕ :=
  kernel_nat% (solveBallBlock 20 26 solveBallTab666)

/-- At the node `26` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node666 :
    solveBallOutputCheck 20 26 solveBallTab666 solveBallNodeOut666 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab667 : ℕ := kernel_nat% (solveBallGroup 20 27)

/-- At the node `27` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node667 : solveBallRowsCheck 20 27 solveBallTab667 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut667 : ℕ :=
  kernel_nat% (solveBallBlock 20 27 solveBallTab667)

/-- At the node `27` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node667 :
    solveBallOutputCheck 20 27 solveBallTab667 solveBallNodeOut667 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab668 : ℕ := kernel_nat% (solveBallGroup 20 28)

/-- At the node `28` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node668 : solveBallRowsCheck 20 28 solveBallTab668 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut668 : ℕ :=
  kernel_nat% (solveBallBlock 20 28 solveBallTab668)

/-- At the node `28` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node668 :
    solveBallOutputCheck 20 28 solveBallTab668 solveBallNodeOut668 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab669 : ℕ := kernel_nat% (solveBallGroup 20 29)

/-- At the node `29` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node669 : solveBallRowsCheck 20 29 solveBallTab669 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut669 : ℕ :=
  kernel_nat% (solveBallBlock 20 29 solveBallTab669)

/-- At the node `29` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node669 :
    solveBallOutputCheck 20 29 solveBallTab669 solveBallNodeOut669 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab670 : ℕ := kernel_nat% (solveBallGroup 20 30)

/-- At the node `30` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node670 : solveBallRowsCheck 20 30 solveBallTab670 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut670 : ℕ :=
  kernel_nat% (solveBallBlock 20 30 solveBallTab670)

/-- At the node `30` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node670 :
    solveBallOutputCheck 20 30 solveBallTab670 solveBallNodeOut670 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab671 : ℕ := kernel_nat% (solveBallGroup 20 31)

/-- At the node `31` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node671 : solveBallRowsCheck 20 31 solveBallTab671 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut671 : ℕ :=
  kernel_nat% (solveBallBlock 20 31 solveBallTab671)

/-- At the node `31` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node671 :
    solveBallOutputCheck 20 31 solveBallTab671 solveBallNodeOut671 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
