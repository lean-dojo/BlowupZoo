/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes207

/-!
# The nodes 24 to 31 of the panel 54 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `54`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `207` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 54 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1752 : ℕ := kernel_nat% (solveBallGroup 54 24)

/-- At the node `24` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1752 : solveBallRowsCheck 54 24 solveBallTab1752 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1752 : ℕ :=
  kernel_nat% (solveBallBlock 54 24 solveBallTab1752)

/-- At the node `24` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1752 :
    solveBallOutputCheck 54 24 solveBallTab1752 solveBallNodeOut1752 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1753 : ℕ := kernel_nat% (solveBallGroup 54 25)

/-- At the node `25` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1753 : solveBallRowsCheck 54 25 solveBallTab1753 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1753 : ℕ :=
  kernel_nat% (solveBallBlock 54 25 solveBallTab1753)

/-- At the node `25` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1753 :
    solveBallOutputCheck 54 25 solveBallTab1753 solveBallNodeOut1753 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1754 : ℕ := kernel_nat% (solveBallGroup 54 26)

/-- At the node `26` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1754 : solveBallRowsCheck 54 26 solveBallTab1754 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1754 : ℕ :=
  kernel_nat% (solveBallBlock 54 26 solveBallTab1754)

/-- At the node `26` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1754 :
    solveBallOutputCheck 54 26 solveBallTab1754 solveBallNodeOut1754 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1755 : ℕ := kernel_nat% (solveBallGroup 54 27)

/-- At the node `27` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1755 : solveBallRowsCheck 54 27 solveBallTab1755 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1755 : ℕ :=
  kernel_nat% (solveBallBlock 54 27 solveBallTab1755)

/-- At the node `27` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1755 :
    solveBallOutputCheck 54 27 solveBallTab1755 solveBallNodeOut1755 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1756 : ℕ := kernel_nat% (solveBallGroup 54 28)

/-- At the node `28` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1756 : solveBallRowsCheck 54 28 solveBallTab1756 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1756 : ℕ :=
  kernel_nat% (solveBallBlock 54 28 solveBallTab1756)

/-- At the node `28` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1756 :
    solveBallOutputCheck 54 28 solveBallTab1756 solveBallNodeOut1756 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1757 : ℕ := kernel_nat% (solveBallGroup 54 29)

/-- At the node `29` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1757 : solveBallRowsCheck 54 29 solveBallTab1757 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1757 : ℕ :=
  kernel_nat% (solveBallBlock 54 29 solveBallTab1757)

/-- At the node `29` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1757 :
    solveBallOutputCheck 54 29 solveBallTab1757 solveBallNodeOut1757 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1758 : ℕ := kernel_nat% (solveBallGroup 54 30)

/-- At the node `30` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1758 : solveBallRowsCheck 54 30 solveBallTab1758 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1758 : ℕ :=
  kernel_nat% (solveBallBlock 54 30 solveBallTab1758)

/-- At the node `30` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1758 :
    solveBallOutputCheck 54 30 solveBallTab1758 solveBallNodeOut1758 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1759 : ℕ := kernel_nat% (solveBallGroup 54 31)

/-- At the node `31` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1759 : solveBallRowsCheck 54 31 solveBallTab1759 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1759 : ℕ :=
  kernel_nat% (solveBallBlock 54 31 solveBallTab1759)

/-- At the node `31` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1759 :
    solveBallOutputCheck 54 31 solveBallTab1759 solveBallNodeOut1759 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
