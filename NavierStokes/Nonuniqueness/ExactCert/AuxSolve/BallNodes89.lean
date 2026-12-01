/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes77

/-!
# The nodes 8 to 15 of the panel 22 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `22`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `77` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 22 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab712 : ℕ := kernel_nat% (solveBallGroup 22 8)

/-- At the node `8` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node712 : solveBallRowsCheck 22 8 solveBallTab712 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut712 : ℕ :=
  kernel_nat% (solveBallBlock 22 8 solveBallTab712)

/-- At the node `8` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node712 :
    solveBallOutputCheck 22 8 solveBallTab712 solveBallNodeOut712 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab713 : ℕ := kernel_nat% (solveBallGroup 22 9)

/-- At the node `9` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node713 : solveBallRowsCheck 22 9 solveBallTab713 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut713 : ℕ :=
  kernel_nat% (solveBallBlock 22 9 solveBallTab713)

/-- At the node `9` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node713 :
    solveBallOutputCheck 22 9 solveBallTab713 solveBallNodeOut713 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab714 : ℕ := kernel_nat% (solveBallGroup 22 10)

/-- At the node `10` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node714 : solveBallRowsCheck 22 10 solveBallTab714 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut714 : ℕ :=
  kernel_nat% (solveBallBlock 22 10 solveBallTab714)

/-- At the node `10` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node714 :
    solveBallOutputCheck 22 10 solveBallTab714 solveBallNodeOut714 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab715 : ℕ := kernel_nat% (solveBallGroup 22 11)

/-- At the node `11` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node715 : solveBallRowsCheck 22 11 solveBallTab715 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut715 : ℕ :=
  kernel_nat% (solveBallBlock 22 11 solveBallTab715)

/-- At the node `11` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node715 :
    solveBallOutputCheck 22 11 solveBallTab715 solveBallNodeOut715 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab716 : ℕ := kernel_nat% (solveBallGroup 22 12)

/-- At the node `12` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node716 : solveBallRowsCheck 22 12 solveBallTab716 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut716 : ℕ :=
  kernel_nat% (solveBallBlock 22 12 solveBallTab716)

/-- At the node `12` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node716 :
    solveBallOutputCheck 22 12 solveBallTab716 solveBallNodeOut716 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab717 : ℕ := kernel_nat% (solveBallGroup 22 13)

/-- At the node `13` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node717 : solveBallRowsCheck 22 13 solveBallTab717 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut717 : ℕ :=
  kernel_nat% (solveBallBlock 22 13 solveBallTab717)

/-- At the node `13` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node717 :
    solveBallOutputCheck 22 13 solveBallTab717 solveBallNodeOut717 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab718 : ℕ := kernel_nat% (solveBallGroup 22 14)

/-- At the node `14` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node718 : solveBallRowsCheck 22 14 solveBallTab718 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut718 : ℕ :=
  kernel_nat% (solveBallBlock 22 14 solveBallTab718)

/-- At the node `14` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node718 :
    solveBallOutputCheck 22 14 solveBallTab718 solveBallNodeOut718 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab719 : ℕ := kernel_nat% (solveBallGroup 22 15)

/-- At the node `15` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node719 : solveBallRowsCheck 22 15 solveBallTab719 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut719 : ℕ :=
  kernel_nat% (solveBallBlock 22 15 solveBallTab719)

/-- At the node `15` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node719 :
    solveBallOutputCheck 22 15 solveBallTab719 solveBallNodeOut719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
