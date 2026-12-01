/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes223

/-!
# The nodes 24 to 31 of the panel 58 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `223` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 58 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1880 : ℕ := kernel_nat% (solveBallGroup 58 24)

/-- At the node `24` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1880 : solveBallRowsCheck 58 24 solveBallTab1880 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1880 : ℕ :=
  kernel_nat% (solveBallBlock 58 24 solveBallTab1880)

/-- At the node `24` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1880 :
    solveBallOutputCheck 58 24 solveBallTab1880 solveBallNodeOut1880 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1881 : ℕ := kernel_nat% (solveBallGroup 58 25)

/-- At the node `25` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1881 : solveBallRowsCheck 58 25 solveBallTab1881 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1881 : ℕ :=
  kernel_nat% (solveBallBlock 58 25 solveBallTab1881)

/-- At the node `25` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1881 :
    solveBallOutputCheck 58 25 solveBallTab1881 solveBallNodeOut1881 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1882 : ℕ := kernel_nat% (solveBallGroup 58 26)

/-- At the node `26` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1882 : solveBallRowsCheck 58 26 solveBallTab1882 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1882 : ℕ :=
  kernel_nat% (solveBallBlock 58 26 solveBallTab1882)

/-- At the node `26` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1882 :
    solveBallOutputCheck 58 26 solveBallTab1882 solveBallNodeOut1882 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1883 : ℕ := kernel_nat% (solveBallGroup 58 27)

/-- At the node `27` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1883 : solveBallRowsCheck 58 27 solveBallTab1883 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1883 : ℕ :=
  kernel_nat% (solveBallBlock 58 27 solveBallTab1883)

/-- At the node `27` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1883 :
    solveBallOutputCheck 58 27 solveBallTab1883 solveBallNodeOut1883 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1884 : ℕ := kernel_nat% (solveBallGroup 58 28)

/-- At the node `28` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1884 : solveBallRowsCheck 58 28 solveBallTab1884 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1884 : ℕ :=
  kernel_nat% (solveBallBlock 58 28 solveBallTab1884)

/-- At the node `28` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1884 :
    solveBallOutputCheck 58 28 solveBallTab1884 solveBallNodeOut1884 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1885 : ℕ := kernel_nat% (solveBallGroup 58 29)

/-- At the node `29` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1885 : solveBallRowsCheck 58 29 solveBallTab1885 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1885 : ℕ :=
  kernel_nat% (solveBallBlock 58 29 solveBallTab1885)

/-- At the node `29` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1885 :
    solveBallOutputCheck 58 29 solveBallTab1885 solveBallNodeOut1885 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1886 : ℕ := kernel_nat% (solveBallGroup 58 30)

/-- At the node `30` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1886 : solveBallRowsCheck 58 30 solveBallTab1886 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1886 : ℕ :=
  kernel_nat% (solveBallBlock 58 30 solveBallTab1886)

/-- At the node `30` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1886 :
    solveBallOutputCheck 58 30 solveBallTab1886 solveBallNodeOut1886 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `58`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1887 : ℕ := kernel_nat% (solveBallGroup 58 31)

/-- At the node `31` of the panel `58` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1887 : solveBallRowsCheck 58 31 solveBallTab1887 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `58` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1887 : ℕ :=
  kernel_nat% (solveBallBlock 58 31 solveBallTab1887)

/-- At the node `31` of the panel `58` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1887 :
    solveBallOutputCheck 58 31 solveBallTab1887 solveBallNodeOut1887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
