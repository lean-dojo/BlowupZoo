/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes81

/-!
# The nodes 8 to 15 of the panel 23 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `23`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `81` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 23 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab744 : ℕ := kernel_nat% (solveBallGroup 23 8)

/-- At the node `8` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node744 : solveBallRowsCheck 23 8 solveBallTab744 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut744 : ℕ :=
  kernel_nat% (solveBallBlock 23 8 solveBallTab744)

/-- At the node `8` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node744 :
    solveBallOutputCheck 23 8 solveBallTab744 solveBallNodeOut744 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab745 : ℕ := kernel_nat% (solveBallGroup 23 9)

/-- At the node `9` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node745 : solveBallRowsCheck 23 9 solveBallTab745 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut745 : ℕ :=
  kernel_nat% (solveBallBlock 23 9 solveBallTab745)

/-- At the node `9` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node745 :
    solveBallOutputCheck 23 9 solveBallTab745 solveBallNodeOut745 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab746 : ℕ := kernel_nat% (solveBallGroup 23 10)

/-- At the node `10` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node746 : solveBallRowsCheck 23 10 solveBallTab746 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut746 : ℕ :=
  kernel_nat% (solveBallBlock 23 10 solveBallTab746)

/-- At the node `10` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node746 :
    solveBallOutputCheck 23 10 solveBallTab746 solveBallNodeOut746 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab747 : ℕ := kernel_nat% (solveBallGroup 23 11)

/-- At the node `11` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node747 : solveBallRowsCheck 23 11 solveBallTab747 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut747 : ℕ :=
  kernel_nat% (solveBallBlock 23 11 solveBallTab747)

/-- At the node `11` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node747 :
    solveBallOutputCheck 23 11 solveBallTab747 solveBallNodeOut747 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab748 : ℕ := kernel_nat% (solveBallGroup 23 12)

/-- At the node `12` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node748 : solveBallRowsCheck 23 12 solveBallTab748 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut748 : ℕ :=
  kernel_nat% (solveBallBlock 23 12 solveBallTab748)

/-- At the node `12` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node748 :
    solveBallOutputCheck 23 12 solveBallTab748 solveBallNodeOut748 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab749 : ℕ := kernel_nat% (solveBallGroup 23 13)

/-- At the node `13` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node749 : solveBallRowsCheck 23 13 solveBallTab749 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut749 : ℕ :=
  kernel_nat% (solveBallBlock 23 13 solveBallTab749)

/-- At the node `13` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node749 :
    solveBallOutputCheck 23 13 solveBallTab749 solveBallNodeOut749 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab750 : ℕ := kernel_nat% (solveBallGroup 23 14)

/-- At the node `14` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node750 : solveBallRowsCheck 23 14 solveBallTab750 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut750 : ℕ :=
  kernel_nat% (solveBallBlock 23 14 solveBallTab750)

/-- At the node `14` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node750 :
    solveBallOutputCheck 23 14 solveBallTab750 solveBallNodeOut750 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab751 : ℕ := kernel_nat% (solveBallGroup 23 15)

/-- At the node `15` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node751 : solveBallRowsCheck 23 15 solveBallTab751 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut751 : ℕ :=
  kernel_nat% (solveBallBlock 23 15 solveBallTab751)

/-- At the node `15` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node751 :
    solveBallOutputCheck 23 15 solveBallTab751 solveBallNodeOut751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
