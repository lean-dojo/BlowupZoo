/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes101

/-!
# The nodes 8 to 15 of the panel 28 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `28`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `101` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 28 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab904 : ℕ := kernel_nat% (solveBallGroup 28 8)

/-- At the node `8` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node904 : solveBallRowsCheck 28 8 solveBallTab904 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut904 : ℕ :=
  kernel_nat% (solveBallBlock 28 8 solveBallTab904)

/-- At the node `8` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node904 :
    solveBallOutputCheck 28 8 solveBallTab904 solveBallNodeOut904 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab905 : ℕ := kernel_nat% (solveBallGroup 28 9)

/-- At the node `9` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node905 : solveBallRowsCheck 28 9 solveBallTab905 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut905 : ℕ :=
  kernel_nat% (solveBallBlock 28 9 solveBallTab905)

/-- At the node `9` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node905 :
    solveBallOutputCheck 28 9 solveBallTab905 solveBallNodeOut905 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab906 : ℕ := kernel_nat% (solveBallGroup 28 10)

/-- At the node `10` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node906 : solveBallRowsCheck 28 10 solveBallTab906 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut906 : ℕ :=
  kernel_nat% (solveBallBlock 28 10 solveBallTab906)

/-- At the node `10` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node906 :
    solveBallOutputCheck 28 10 solveBallTab906 solveBallNodeOut906 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab907 : ℕ := kernel_nat% (solveBallGroup 28 11)

/-- At the node `11` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node907 : solveBallRowsCheck 28 11 solveBallTab907 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut907 : ℕ :=
  kernel_nat% (solveBallBlock 28 11 solveBallTab907)

/-- At the node `11` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node907 :
    solveBallOutputCheck 28 11 solveBallTab907 solveBallNodeOut907 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab908 : ℕ := kernel_nat% (solveBallGroup 28 12)

/-- At the node `12` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node908 : solveBallRowsCheck 28 12 solveBallTab908 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut908 : ℕ :=
  kernel_nat% (solveBallBlock 28 12 solveBallTab908)

/-- At the node `12` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node908 :
    solveBallOutputCheck 28 12 solveBallTab908 solveBallNodeOut908 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab909 : ℕ := kernel_nat% (solveBallGroup 28 13)

/-- At the node `13` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node909 : solveBallRowsCheck 28 13 solveBallTab909 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut909 : ℕ :=
  kernel_nat% (solveBallBlock 28 13 solveBallTab909)

/-- At the node `13` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node909 :
    solveBallOutputCheck 28 13 solveBallTab909 solveBallNodeOut909 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab910 : ℕ := kernel_nat% (solveBallGroup 28 14)

/-- At the node `14` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node910 : solveBallRowsCheck 28 14 solveBallTab910 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut910 : ℕ :=
  kernel_nat% (solveBallBlock 28 14 solveBallTab910)

/-- At the node `14` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node910 :
    solveBallOutputCheck 28 14 solveBallTab910 solveBallNodeOut910 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab911 : ℕ := kernel_nat% (solveBallGroup 28 15)

/-- At the node `15` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node911 : solveBallRowsCheck 28 15 solveBallTab911 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut911 : ℕ :=
  kernel_nat% (solveBallBlock 28 15 solveBallTab911)

/-- At the node `15` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node911 :
    solveBallOutputCheck 28 15 solveBallTab911 solveBallNodeOut911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
