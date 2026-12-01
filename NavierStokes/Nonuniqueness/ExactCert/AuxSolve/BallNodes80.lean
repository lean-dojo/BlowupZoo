/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes68

/-!
# The nodes 0 to 7 of the panel 20 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `68` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 20 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab640 : ℕ := kernel_nat% (solveBallGroup 20 0)

/-- At the node `0` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node640 : solveBallRowsCheck 20 0 solveBallTab640 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut640 : ℕ :=
  kernel_nat% (solveBallBlock 20 0 solveBallTab640)

/-- At the node `0` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node640 :
    solveBallOutputCheck 20 0 solveBallTab640 solveBallNodeOut640 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab641 : ℕ := kernel_nat% (solveBallGroup 20 1)

/-- At the node `1` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node641 : solveBallRowsCheck 20 1 solveBallTab641 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut641 : ℕ :=
  kernel_nat% (solveBallBlock 20 1 solveBallTab641)

/-- At the node `1` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node641 :
    solveBallOutputCheck 20 1 solveBallTab641 solveBallNodeOut641 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab642 : ℕ := kernel_nat% (solveBallGroup 20 2)

/-- At the node `2` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node642 : solveBallRowsCheck 20 2 solveBallTab642 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut642 : ℕ :=
  kernel_nat% (solveBallBlock 20 2 solveBallTab642)

/-- At the node `2` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node642 :
    solveBallOutputCheck 20 2 solveBallTab642 solveBallNodeOut642 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab643 : ℕ := kernel_nat% (solveBallGroup 20 3)

/-- At the node `3` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node643 : solveBallRowsCheck 20 3 solveBallTab643 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut643 : ℕ :=
  kernel_nat% (solveBallBlock 20 3 solveBallTab643)

/-- At the node `3` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node643 :
    solveBallOutputCheck 20 3 solveBallTab643 solveBallNodeOut643 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab644 : ℕ := kernel_nat% (solveBallGroup 20 4)

/-- At the node `4` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node644 : solveBallRowsCheck 20 4 solveBallTab644 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut644 : ℕ :=
  kernel_nat% (solveBallBlock 20 4 solveBallTab644)

/-- At the node `4` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node644 :
    solveBallOutputCheck 20 4 solveBallTab644 solveBallNodeOut644 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab645 : ℕ := kernel_nat% (solveBallGroup 20 5)

/-- At the node `5` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node645 : solveBallRowsCheck 20 5 solveBallTab645 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut645 : ℕ :=
  kernel_nat% (solveBallBlock 20 5 solveBallTab645)

/-- At the node `5` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node645 :
    solveBallOutputCheck 20 5 solveBallTab645 solveBallNodeOut645 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab646 : ℕ := kernel_nat% (solveBallGroup 20 6)

/-- At the node `6` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node646 : solveBallRowsCheck 20 6 solveBallTab646 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut646 : ℕ :=
  kernel_nat% (solveBallBlock 20 6 solveBallTab646)

/-- At the node `6` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node646 :
    solveBallOutputCheck 20 6 solveBallTab646 solveBallNodeOut646 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `20`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab647 : ℕ := kernel_nat% (solveBallGroup 20 7)

/-- At the node `7` of the panel `20` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node647 : solveBallRowsCheck 20 7 solveBallTab647 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `20` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut647 : ℕ :=
  kernel_nat% (solveBallBlock 20 7 solveBallTab647)

/-- At the node `7` of the panel `20` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node647 :
    solveBallOutputCheck 20 7 solveBallTab647 solveBallNodeOut647 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
