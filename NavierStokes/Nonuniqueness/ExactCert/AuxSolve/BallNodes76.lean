/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes64

/-!
# The nodes 0 to 7 of the panel 19 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `19`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `64` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 19 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab608 : ℕ := kernel_nat% (solveBallGroup 19 0)

/-- At the node `0` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node608 : solveBallRowsCheck 19 0 solveBallTab608 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut608 : ℕ :=
  kernel_nat% (solveBallBlock 19 0 solveBallTab608)

/-- At the node `0` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node608 :
    solveBallOutputCheck 19 0 solveBallTab608 solveBallNodeOut608 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab609 : ℕ := kernel_nat% (solveBallGroup 19 1)

/-- At the node `1` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node609 : solveBallRowsCheck 19 1 solveBallTab609 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut609 : ℕ :=
  kernel_nat% (solveBallBlock 19 1 solveBallTab609)

/-- At the node `1` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node609 :
    solveBallOutputCheck 19 1 solveBallTab609 solveBallNodeOut609 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab610 : ℕ := kernel_nat% (solveBallGroup 19 2)

/-- At the node `2` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node610 : solveBallRowsCheck 19 2 solveBallTab610 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut610 : ℕ :=
  kernel_nat% (solveBallBlock 19 2 solveBallTab610)

/-- At the node `2` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node610 :
    solveBallOutputCheck 19 2 solveBallTab610 solveBallNodeOut610 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab611 : ℕ := kernel_nat% (solveBallGroup 19 3)

/-- At the node `3` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node611 : solveBallRowsCheck 19 3 solveBallTab611 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut611 : ℕ :=
  kernel_nat% (solveBallBlock 19 3 solveBallTab611)

/-- At the node `3` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node611 :
    solveBallOutputCheck 19 3 solveBallTab611 solveBallNodeOut611 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab612 : ℕ := kernel_nat% (solveBallGroup 19 4)

/-- At the node `4` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node612 : solveBallRowsCheck 19 4 solveBallTab612 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut612 : ℕ :=
  kernel_nat% (solveBallBlock 19 4 solveBallTab612)

/-- At the node `4` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node612 :
    solveBallOutputCheck 19 4 solveBallTab612 solveBallNodeOut612 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab613 : ℕ := kernel_nat% (solveBallGroup 19 5)

/-- At the node `5` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node613 : solveBallRowsCheck 19 5 solveBallTab613 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut613 : ℕ :=
  kernel_nat% (solveBallBlock 19 5 solveBallTab613)

/-- At the node `5` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node613 :
    solveBallOutputCheck 19 5 solveBallTab613 solveBallNodeOut613 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab614 : ℕ := kernel_nat% (solveBallGroup 19 6)

/-- At the node `6` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node614 : solveBallRowsCheck 19 6 solveBallTab614 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut614 : ℕ :=
  kernel_nat% (solveBallBlock 19 6 solveBallTab614)

/-- At the node `6` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node614 :
    solveBallOutputCheck 19 6 solveBallTab614 solveBallNodeOut614 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab615 : ℕ := kernel_nat% (solveBallGroup 19 7)

/-- At the node `7` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node615 : solveBallRowsCheck 19 7 solveBallTab615 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut615 : ℕ :=
  kernel_nat% (solveBallBlock 19 7 solveBallTab615)

/-- At the node `7` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node615 :
    solveBallOutputCheck 19 7 solveBallTab615 solveBallNodeOut615 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
