/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes220

/-!
# The nodes 0 to 7 of the panel 58 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `58`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `220` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 58 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1856 : ℕ := kernel_nat% (solveBallGroup 58 0)

/-- At the node `0` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1856 : solveBallRowsCheck 58 0 solveBallTab1856 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1856 : ℕ :=
  kernel_nat% (solveBallBlock 58 0 solveBallTab1856)

/-- At the node `0` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1856 :
    solveBallOutputCheck 58 0 solveBallTab1856 solveBallNodeOut1856 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1857 : ℕ := kernel_nat% (solveBallGroup 58 1)

/-- At the node `1` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1857 : solveBallRowsCheck 58 1 solveBallTab1857 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1857 : ℕ :=
  kernel_nat% (solveBallBlock 58 1 solveBallTab1857)

/-- At the node `1` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1857 :
    solveBallOutputCheck 58 1 solveBallTab1857 solveBallNodeOut1857 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1858 : ℕ := kernel_nat% (solveBallGroup 58 2)

/-- At the node `2` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1858 : solveBallRowsCheck 58 2 solveBallTab1858 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1858 : ℕ :=
  kernel_nat% (solveBallBlock 58 2 solveBallTab1858)

/-- At the node `2` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1858 :
    solveBallOutputCheck 58 2 solveBallTab1858 solveBallNodeOut1858 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1859 : ℕ := kernel_nat% (solveBallGroup 58 3)

/-- At the node `3` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1859 : solveBallRowsCheck 58 3 solveBallTab1859 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1859 : ℕ :=
  kernel_nat% (solveBallBlock 58 3 solveBallTab1859)

/-- At the node `3` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1859 :
    solveBallOutputCheck 58 3 solveBallTab1859 solveBallNodeOut1859 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1860 : ℕ := kernel_nat% (solveBallGroup 58 4)

/-- At the node `4` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1860 : solveBallRowsCheck 58 4 solveBallTab1860 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1860 : ℕ :=
  kernel_nat% (solveBallBlock 58 4 solveBallTab1860)

/-- At the node `4` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1860 :
    solveBallOutputCheck 58 4 solveBallTab1860 solveBallNodeOut1860 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1861 : ℕ := kernel_nat% (solveBallGroup 58 5)

/-- At the node `5` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1861 : solveBallRowsCheck 58 5 solveBallTab1861 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1861 : ℕ :=
  kernel_nat% (solveBallBlock 58 5 solveBallTab1861)

/-- At the node `5` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1861 :
    solveBallOutputCheck 58 5 solveBallTab1861 solveBallNodeOut1861 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1862 : ℕ := kernel_nat% (solveBallGroup 58 6)

/-- At the node `6` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1862 : solveBallRowsCheck 58 6 solveBallTab1862 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1862 : ℕ :=
  kernel_nat% (solveBallBlock 58 6 solveBallTab1862)

/-- At the node `6` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1862 :
    solveBallOutputCheck 58 6 solveBallTab1862 solveBallNodeOut1862 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1863 : ℕ := kernel_nat% (solveBallGroup 58 7)

/-- At the node `7` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1863 : solveBallRowsCheck 58 7 solveBallTab1863 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1863 : ℕ :=
  kernel_nat% (solveBallBlock 58 7 solveBallTab1863)

/-- At the node `7` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1863 :
    solveBallOutputCheck 58 7 solveBallTab1863 solveBallNodeOut1863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
