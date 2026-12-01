/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes51

/-!
# The nodes 24 to 31 of the panel 15 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `15`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `51` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 15 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab504 : ℕ := kernel_nat% (solveBallGroup 15 24)

/-- At the node `24` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node504 : solveBallRowsCheck 15 24 solveBallTab504 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut504 : ℕ :=
  kernel_nat% (solveBallBlock 15 24 solveBallTab504)

/-- At the node `24` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node504 :
    solveBallOutputCheck 15 24 solveBallTab504 solveBallNodeOut504 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab505 : ℕ := kernel_nat% (solveBallGroup 15 25)

/-- At the node `25` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node505 : solveBallRowsCheck 15 25 solveBallTab505 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut505 : ℕ :=
  kernel_nat% (solveBallBlock 15 25 solveBallTab505)

/-- At the node `25` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node505 :
    solveBallOutputCheck 15 25 solveBallTab505 solveBallNodeOut505 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab506 : ℕ := kernel_nat% (solveBallGroup 15 26)

/-- At the node `26` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node506 : solveBallRowsCheck 15 26 solveBallTab506 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut506 : ℕ :=
  kernel_nat% (solveBallBlock 15 26 solveBallTab506)

/-- At the node `26` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node506 :
    solveBallOutputCheck 15 26 solveBallTab506 solveBallNodeOut506 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab507 : ℕ := kernel_nat% (solveBallGroup 15 27)

/-- At the node `27` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node507 : solveBallRowsCheck 15 27 solveBallTab507 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut507 : ℕ :=
  kernel_nat% (solveBallBlock 15 27 solveBallTab507)

/-- At the node `27` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node507 :
    solveBallOutputCheck 15 27 solveBallTab507 solveBallNodeOut507 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab508 : ℕ := kernel_nat% (solveBallGroup 15 28)

/-- At the node `28` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node508 : solveBallRowsCheck 15 28 solveBallTab508 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut508 : ℕ :=
  kernel_nat% (solveBallBlock 15 28 solveBallTab508)

/-- At the node `28` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node508 :
    solveBallOutputCheck 15 28 solveBallTab508 solveBallNodeOut508 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab509 : ℕ := kernel_nat% (solveBallGroup 15 29)

/-- At the node `29` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node509 : solveBallRowsCheck 15 29 solveBallTab509 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut509 : ℕ :=
  kernel_nat% (solveBallBlock 15 29 solveBallTab509)

/-- At the node `29` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node509 :
    solveBallOutputCheck 15 29 solveBallTab509 solveBallNodeOut509 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab510 : ℕ := kernel_nat% (solveBallGroup 15 30)

/-- At the node `30` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node510 : solveBallRowsCheck 15 30 solveBallTab510 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut510 : ℕ :=
  kernel_nat% (solveBallBlock 15 30 solveBallTab510)

/-- At the node `30` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node510 :
    solveBallOutputCheck 15 30 solveBallTab510 solveBallNodeOut510 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `15`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab511 : ℕ := kernel_nat% (solveBallGroup 15 31)

/-- At the node `31` of the panel `15` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node511 : solveBallRowsCheck 15 31 solveBallTab511 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `15` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut511 : ℕ :=
  kernel_nat% (solveBallBlock 15 31 solveBallTab511)

/-- At the node `31` of the panel `15` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node511 :
    solveBallOutputCheck 15 31 solveBallTab511 solveBallNodeOut511 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
