/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes219

/-!
# The nodes 24 to 31 of the panel 57 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `57`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `219` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 57 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1848 : ℕ := kernel_nat% (solveBallGroup 57 24)

/-- At the node `24` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1848 : solveBallRowsCheck 57 24 solveBallTab1848 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1848 : ℕ :=
  kernel_nat% (solveBallBlock 57 24 solveBallTab1848)

/-- At the node `24` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1848 :
    solveBallOutputCheck 57 24 solveBallTab1848 solveBallNodeOut1848 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1849 : ℕ := kernel_nat% (solveBallGroup 57 25)

/-- At the node `25` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1849 : solveBallRowsCheck 57 25 solveBallTab1849 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1849 : ℕ :=
  kernel_nat% (solveBallBlock 57 25 solveBallTab1849)

/-- At the node `25` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1849 :
    solveBallOutputCheck 57 25 solveBallTab1849 solveBallNodeOut1849 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1850 : ℕ := kernel_nat% (solveBallGroup 57 26)

/-- At the node `26` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1850 : solveBallRowsCheck 57 26 solveBallTab1850 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1850 : ℕ :=
  kernel_nat% (solveBallBlock 57 26 solveBallTab1850)

/-- At the node `26` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1850 :
    solveBallOutputCheck 57 26 solveBallTab1850 solveBallNodeOut1850 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1851 : ℕ := kernel_nat% (solveBallGroup 57 27)

/-- At the node `27` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1851 : solveBallRowsCheck 57 27 solveBallTab1851 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1851 : ℕ :=
  kernel_nat% (solveBallBlock 57 27 solveBallTab1851)

/-- At the node `27` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1851 :
    solveBallOutputCheck 57 27 solveBallTab1851 solveBallNodeOut1851 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1852 : ℕ := kernel_nat% (solveBallGroup 57 28)

/-- At the node `28` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1852 : solveBallRowsCheck 57 28 solveBallTab1852 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1852 : ℕ :=
  kernel_nat% (solveBallBlock 57 28 solveBallTab1852)

/-- At the node `28` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1852 :
    solveBallOutputCheck 57 28 solveBallTab1852 solveBallNodeOut1852 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1853 : ℕ := kernel_nat% (solveBallGroup 57 29)

/-- At the node `29` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1853 : solveBallRowsCheck 57 29 solveBallTab1853 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1853 : ℕ :=
  kernel_nat% (solveBallBlock 57 29 solveBallTab1853)

/-- At the node `29` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1853 :
    solveBallOutputCheck 57 29 solveBallTab1853 solveBallNodeOut1853 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1854 : ℕ := kernel_nat% (solveBallGroup 57 30)

/-- At the node `30` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1854 : solveBallRowsCheck 57 30 solveBallTab1854 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1854 : ℕ :=
  kernel_nat% (solveBallBlock 57 30 solveBallTab1854)

/-- At the node `30` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1854 :
    solveBallOutputCheck 57 30 solveBallTab1854 solveBallNodeOut1854 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1855 : ℕ := kernel_nat% (solveBallGroup 57 31)

/-- At the node `31` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1855 : solveBallRowsCheck 57 31 solveBallTab1855 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1855 : ℕ :=
  kernel_nat% (solveBallBlock 57 31 solveBallTab1855)

/-- At the node `31` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1855 :
    solveBallOutputCheck 57 31 solveBallTab1855 solveBallNodeOut1855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
