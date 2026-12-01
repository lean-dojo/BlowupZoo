/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes87

/-!
# The nodes 24 to 31 of the panel 24 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `24`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `87` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 24 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab792 : ℕ := kernel_nat% (solveBallGroup 24 24)

/-- At the node `24` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node792 : solveBallRowsCheck 24 24 solveBallTab792 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut792 : ℕ :=
  kernel_nat% (solveBallBlock 24 24 solveBallTab792)

/-- At the node `24` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node792 :
    solveBallOutputCheck 24 24 solveBallTab792 solveBallNodeOut792 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab793 : ℕ := kernel_nat% (solveBallGroup 24 25)

/-- At the node `25` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node793 : solveBallRowsCheck 24 25 solveBallTab793 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut793 : ℕ :=
  kernel_nat% (solveBallBlock 24 25 solveBallTab793)

/-- At the node `25` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node793 :
    solveBallOutputCheck 24 25 solveBallTab793 solveBallNodeOut793 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab794 : ℕ := kernel_nat% (solveBallGroup 24 26)

/-- At the node `26` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node794 : solveBallRowsCheck 24 26 solveBallTab794 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut794 : ℕ :=
  kernel_nat% (solveBallBlock 24 26 solveBallTab794)

/-- At the node `26` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node794 :
    solveBallOutputCheck 24 26 solveBallTab794 solveBallNodeOut794 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab795 : ℕ := kernel_nat% (solveBallGroup 24 27)

/-- At the node `27` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node795 : solveBallRowsCheck 24 27 solveBallTab795 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut795 : ℕ :=
  kernel_nat% (solveBallBlock 24 27 solveBallTab795)

/-- At the node `27` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node795 :
    solveBallOutputCheck 24 27 solveBallTab795 solveBallNodeOut795 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab796 : ℕ := kernel_nat% (solveBallGroup 24 28)

/-- At the node `28` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node796 : solveBallRowsCheck 24 28 solveBallTab796 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut796 : ℕ :=
  kernel_nat% (solveBallBlock 24 28 solveBallTab796)

/-- At the node `28` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node796 :
    solveBallOutputCheck 24 28 solveBallTab796 solveBallNodeOut796 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab797 : ℕ := kernel_nat% (solveBallGroup 24 29)

/-- At the node `29` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node797 : solveBallRowsCheck 24 29 solveBallTab797 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut797 : ℕ :=
  kernel_nat% (solveBallBlock 24 29 solveBallTab797)

/-- At the node `29` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node797 :
    solveBallOutputCheck 24 29 solveBallTab797 solveBallNodeOut797 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab798 : ℕ := kernel_nat% (solveBallGroup 24 30)

/-- At the node `30` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node798 : solveBallRowsCheck 24 30 solveBallTab798 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut798 : ℕ :=
  kernel_nat% (solveBallBlock 24 30 solveBallTab798)

/-- At the node `30` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node798 :
    solveBallOutputCheck 24 30 solveBallTab798 solveBallNodeOut798 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab799 : ℕ := kernel_nat% (solveBallGroup 24 31)

/-- At the node `31` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node799 : solveBallRowsCheck 24 31 solveBallTab799 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut799 : ℕ :=
  kernel_nat% (solveBallBlock 24 31 solveBallTab799)

/-- At the node `31` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node799 :
    solveBallOutputCheck 24 31 solveBallTab799 solveBallNodeOut799 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
