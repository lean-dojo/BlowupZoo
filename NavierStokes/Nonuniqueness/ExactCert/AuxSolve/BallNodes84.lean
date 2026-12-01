/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes72

/-!
# The nodes 0 to 7 of the panel 21 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `21`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `72` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 21 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab672 : ℕ := kernel_nat% (solveBallGroup 21 0)

/-- At the node `0` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node672 : solveBallRowsCheck 21 0 solveBallTab672 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut672 : ℕ :=
  kernel_nat% (solveBallBlock 21 0 solveBallTab672)

/-- At the node `0` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node672 :
    solveBallOutputCheck 21 0 solveBallTab672 solveBallNodeOut672 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab673 : ℕ := kernel_nat% (solveBallGroup 21 1)

/-- At the node `1` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node673 : solveBallRowsCheck 21 1 solveBallTab673 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut673 : ℕ :=
  kernel_nat% (solveBallBlock 21 1 solveBallTab673)

/-- At the node `1` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node673 :
    solveBallOutputCheck 21 1 solveBallTab673 solveBallNodeOut673 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab674 : ℕ := kernel_nat% (solveBallGroup 21 2)

/-- At the node `2` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node674 : solveBallRowsCheck 21 2 solveBallTab674 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut674 : ℕ :=
  kernel_nat% (solveBallBlock 21 2 solveBallTab674)

/-- At the node `2` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node674 :
    solveBallOutputCheck 21 2 solveBallTab674 solveBallNodeOut674 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab675 : ℕ := kernel_nat% (solveBallGroup 21 3)

/-- At the node `3` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node675 : solveBallRowsCheck 21 3 solveBallTab675 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut675 : ℕ :=
  kernel_nat% (solveBallBlock 21 3 solveBallTab675)

/-- At the node `3` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node675 :
    solveBallOutputCheck 21 3 solveBallTab675 solveBallNodeOut675 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab676 : ℕ := kernel_nat% (solveBallGroup 21 4)

/-- At the node `4` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node676 : solveBallRowsCheck 21 4 solveBallTab676 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut676 : ℕ :=
  kernel_nat% (solveBallBlock 21 4 solveBallTab676)

/-- At the node `4` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node676 :
    solveBallOutputCheck 21 4 solveBallTab676 solveBallNodeOut676 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab677 : ℕ := kernel_nat% (solveBallGroup 21 5)

/-- At the node `5` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node677 : solveBallRowsCheck 21 5 solveBallTab677 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut677 : ℕ :=
  kernel_nat% (solveBallBlock 21 5 solveBallTab677)

/-- At the node `5` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node677 :
    solveBallOutputCheck 21 5 solveBallTab677 solveBallNodeOut677 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab678 : ℕ := kernel_nat% (solveBallGroup 21 6)

/-- At the node `6` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node678 : solveBallRowsCheck 21 6 solveBallTab678 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut678 : ℕ :=
  kernel_nat% (solveBallBlock 21 6 solveBallTab678)

/-- At the node `6` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node678 :
    solveBallOutputCheck 21 6 solveBallTab678 solveBallNodeOut678 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab679 : ℕ := kernel_nat% (solveBallGroup 21 7)

/-- At the node `7` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node679 : solveBallRowsCheck 21 7 solveBallTab679 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut679 : ℕ :=
  kernel_nat% (solveBallBlock 21 7 solveBallTab679)

/-- At the node `7` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node679 :
    solveBallOutputCheck 21 7 solveBallTab679 solveBallNodeOut679 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
