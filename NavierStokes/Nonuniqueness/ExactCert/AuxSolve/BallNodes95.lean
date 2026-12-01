/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes83

/-!
# The nodes 24 to 31 of the panel 23 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `83` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 23 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab760 : ℕ := kernel_nat% (solveBallGroup 23 24)

/-- At the node `24` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node760 : solveBallRowsCheck 23 24 solveBallTab760 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut760 : ℕ :=
  kernel_nat% (solveBallBlock 23 24 solveBallTab760)

/-- At the node `24` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node760 :
    solveBallOutputCheck 23 24 solveBallTab760 solveBallNodeOut760 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab761 : ℕ := kernel_nat% (solveBallGroup 23 25)

/-- At the node `25` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node761 : solveBallRowsCheck 23 25 solveBallTab761 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut761 : ℕ :=
  kernel_nat% (solveBallBlock 23 25 solveBallTab761)

/-- At the node `25` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node761 :
    solveBallOutputCheck 23 25 solveBallTab761 solveBallNodeOut761 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab762 : ℕ := kernel_nat% (solveBallGroup 23 26)

/-- At the node `26` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node762 : solveBallRowsCheck 23 26 solveBallTab762 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut762 : ℕ :=
  kernel_nat% (solveBallBlock 23 26 solveBallTab762)

/-- At the node `26` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node762 :
    solveBallOutputCheck 23 26 solveBallTab762 solveBallNodeOut762 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab763 : ℕ := kernel_nat% (solveBallGroup 23 27)

/-- At the node `27` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node763 : solveBallRowsCheck 23 27 solveBallTab763 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut763 : ℕ :=
  kernel_nat% (solveBallBlock 23 27 solveBallTab763)

/-- At the node `27` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node763 :
    solveBallOutputCheck 23 27 solveBallTab763 solveBallNodeOut763 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab764 : ℕ := kernel_nat% (solveBallGroup 23 28)

/-- At the node `28` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node764 : solveBallRowsCheck 23 28 solveBallTab764 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut764 : ℕ :=
  kernel_nat% (solveBallBlock 23 28 solveBallTab764)

/-- At the node `28` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node764 :
    solveBallOutputCheck 23 28 solveBallTab764 solveBallNodeOut764 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab765 : ℕ := kernel_nat% (solveBallGroup 23 29)

/-- At the node `29` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node765 : solveBallRowsCheck 23 29 solveBallTab765 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut765 : ℕ :=
  kernel_nat% (solveBallBlock 23 29 solveBallTab765)

/-- At the node `29` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node765 :
    solveBallOutputCheck 23 29 solveBallTab765 solveBallNodeOut765 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab766 : ℕ := kernel_nat% (solveBallGroup 23 30)

/-- At the node `30` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node766 : solveBallRowsCheck 23 30 solveBallTab766 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut766 : ℕ :=
  kernel_nat% (solveBallBlock 23 30 solveBallTab766)

/-- At the node `30` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node766 :
    solveBallOutputCheck 23 30 solveBallTab766 solveBallNodeOut766 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `23`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab767 : ℕ := kernel_nat% (solveBallGroup 23 31)

/-- At the node `31` of the panel `23` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node767 : solveBallRowsCheck 23 31 solveBallTab767 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `23` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut767 : ℕ :=
  kernel_nat% (solveBallBlock 23 31 solveBallTab767)

/-- At the node `31` of the panel `23` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node767 :
    solveBallOutputCheck 23 31 solveBallTab767 solveBallNodeOut767 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
