/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes88

/-!
# The nodes 0 to 7 of the panel 25 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `25`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `88` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 25 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab800 : ℕ := kernel_nat% (solveBallGroup 25 0)

/-- At the node `0` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node800 : solveBallRowsCheck 25 0 solveBallTab800 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut800 : ℕ :=
  kernel_nat% (solveBallBlock 25 0 solveBallTab800)

/-- At the node `0` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node800 :
    solveBallOutputCheck 25 0 solveBallTab800 solveBallNodeOut800 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab801 : ℕ := kernel_nat% (solveBallGroup 25 1)

/-- At the node `1` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node801 : solveBallRowsCheck 25 1 solveBallTab801 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut801 : ℕ :=
  kernel_nat% (solveBallBlock 25 1 solveBallTab801)

/-- At the node `1` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node801 :
    solveBallOutputCheck 25 1 solveBallTab801 solveBallNodeOut801 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab802 : ℕ := kernel_nat% (solveBallGroup 25 2)

/-- At the node `2` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node802 : solveBallRowsCheck 25 2 solveBallTab802 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut802 : ℕ :=
  kernel_nat% (solveBallBlock 25 2 solveBallTab802)

/-- At the node `2` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node802 :
    solveBallOutputCheck 25 2 solveBallTab802 solveBallNodeOut802 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab803 : ℕ := kernel_nat% (solveBallGroup 25 3)

/-- At the node `3` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node803 : solveBallRowsCheck 25 3 solveBallTab803 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut803 : ℕ :=
  kernel_nat% (solveBallBlock 25 3 solveBallTab803)

/-- At the node `3` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node803 :
    solveBallOutputCheck 25 3 solveBallTab803 solveBallNodeOut803 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab804 : ℕ := kernel_nat% (solveBallGroup 25 4)

/-- At the node `4` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node804 : solveBallRowsCheck 25 4 solveBallTab804 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut804 : ℕ :=
  kernel_nat% (solveBallBlock 25 4 solveBallTab804)

/-- At the node `4` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node804 :
    solveBallOutputCheck 25 4 solveBallTab804 solveBallNodeOut804 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab805 : ℕ := kernel_nat% (solveBallGroup 25 5)

/-- At the node `5` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node805 : solveBallRowsCheck 25 5 solveBallTab805 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut805 : ℕ :=
  kernel_nat% (solveBallBlock 25 5 solveBallTab805)

/-- At the node `5` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node805 :
    solveBallOutputCheck 25 5 solveBallTab805 solveBallNodeOut805 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab806 : ℕ := kernel_nat% (solveBallGroup 25 6)

/-- At the node `6` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node806 : solveBallRowsCheck 25 6 solveBallTab806 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut806 : ℕ :=
  kernel_nat% (solveBallBlock 25 6 solveBallTab806)

/-- At the node `6` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node806 :
    solveBallOutputCheck 25 6 solveBallTab806 solveBallNodeOut806 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab807 : ℕ := kernel_nat% (solveBallGroup 25 7)

/-- At the node `7` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node807 : solveBallRowsCheck 25 7 solveBallTab807 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut807 : ℕ :=
  kernel_nat% (solveBallBlock 25 7 solveBallTab807)

/-- At the node `7` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node807 :
    solveBallOutputCheck 25 7 solveBallTab807 solveBallNodeOut807 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
