/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes92

/-!
# The nodes 0 to 7 of the panel 26 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `26`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `92` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 26 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab832 : ℕ := kernel_nat% (solveBallGroup 26 0)

/-- At the node `0` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node832 : solveBallRowsCheck 26 0 solveBallTab832 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut832 : ℕ :=
  kernel_nat% (solveBallBlock 26 0 solveBallTab832)

/-- At the node `0` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node832 :
    solveBallOutputCheck 26 0 solveBallTab832 solveBallNodeOut832 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab833 : ℕ := kernel_nat% (solveBallGroup 26 1)

/-- At the node `1` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node833 : solveBallRowsCheck 26 1 solveBallTab833 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut833 : ℕ :=
  kernel_nat% (solveBallBlock 26 1 solveBallTab833)

/-- At the node `1` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node833 :
    solveBallOutputCheck 26 1 solveBallTab833 solveBallNodeOut833 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab834 : ℕ := kernel_nat% (solveBallGroup 26 2)

/-- At the node `2` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node834 : solveBallRowsCheck 26 2 solveBallTab834 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut834 : ℕ :=
  kernel_nat% (solveBallBlock 26 2 solveBallTab834)

/-- At the node `2` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node834 :
    solveBallOutputCheck 26 2 solveBallTab834 solveBallNodeOut834 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab835 : ℕ := kernel_nat% (solveBallGroup 26 3)

/-- At the node `3` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node835 : solveBallRowsCheck 26 3 solveBallTab835 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut835 : ℕ :=
  kernel_nat% (solveBallBlock 26 3 solveBallTab835)

/-- At the node `3` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node835 :
    solveBallOutputCheck 26 3 solveBallTab835 solveBallNodeOut835 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab836 : ℕ := kernel_nat% (solveBallGroup 26 4)

/-- At the node `4` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node836 : solveBallRowsCheck 26 4 solveBallTab836 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut836 : ℕ :=
  kernel_nat% (solveBallBlock 26 4 solveBallTab836)

/-- At the node `4` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node836 :
    solveBallOutputCheck 26 4 solveBallTab836 solveBallNodeOut836 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab837 : ℕ := kernel_nat% (solveBallGroup 26 5)

/-- At the node `5` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node837 : solveBallRowsCheck 26 5 solveBallTab837 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut837 : ℕ :=
  kernel_nat% (solveBallBlock 26 5 solveBallTab837)

/-- At the node `5` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node837 :
    solveBallOutputCheck 26 5 solveBallTab837 solveBallNodeOut837 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab838 : ℕ := kernel_nat% (solveBallGroup 26 6)

/-- At the node `6` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node838 : solveBallRowsCheck 26 6 solveBallTab838 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut838 : ℕ :=
  kernel_nat% (solveBallBlock 26 6 solveBallTab838)

/-- At the node `6` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node838 :
    solveBallOutputCheck 26 6 solveBallTab838 solveBallNodeOut838 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab839 : ℕ := kernel_nat% (solveBallGroup 26 7)

/-- At the node `7` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node839 : solveBallRowsCheck 26 7 solveBallTab839 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut839 : ℕ :=
  kernel_nat% (solveBallBlock 26 7 solveBallTab839)

/-- At the node `7` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node839 :
    solveBallOutputCheck 26 7 solveBallTab839 solveBallNodeOut839 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
