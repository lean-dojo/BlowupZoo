/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes227

/-!
# The nodes 24 to 31 of the panel 59 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `59`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `227` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 59 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1912 : ℕ := kernel_nat% (solveBallGroup 59 24)

/-- At the node `24` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1912 : solveBallRowsCheck 59 24 solveBallTab1912 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1912 : ℕ :=
  kernel_nat% (solveBallBlock 59 24 solveBallTab1912)

/-- At the node `24` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1912 :
    solveBallOutputCheck 59 24 solveBallTab1912 solveBallNodeOut1912 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1913 : ℕ := kernel_nat% (solveBallGroup 59 25)

/-- At the node `25` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1913 : solveBallRowsCheck 59 25 solveBallTab1913 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1913 : ℕ :=
  kernel_nat% (solveBallBlock 59 25 solveBallTab1913)

/-- At the node `25` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1913 :
    solveBallOutputCheck 59 25 solveBallTab1913 solveBallNodeOut1913 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1914 : ℕ := kernel_nat% (solveBallGroup 59 26)

/-- At the node `26` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1914 : solveBallRowsCheck 59 26 solveBallTab1914 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1914 : ℕ :=
  kernel_nat% (solveBallBlock 59 26 solveBallTab1914)

/-- At the node `26` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1914 :
    solveBallOutputCheck 59 26 solveBallTab1914 solveBallNodeOut1914 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1915 : ℕ := kernel_nat% (solveBallGroup 59 27)

/-- At the node `27` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1915 : solveBallRowsCheck 59 27 solveBallTab1915 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1915 : ℕ :=
  kernel_nat% (solveBallBlock 59 27 solveBallTab1915)

/-- At the node `27` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1915 :
    solveBallOutputCheck 59 27 solveBallTab1915 solveBallNodeOut1915 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1916 : ℕ := kernel_nat% (solveBallGroup 59 28)

/-- At the node `28` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1916 : solveBallRowsCheck 59 28 solveBallTab1916 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1916 : ℕ :=
  kernel_nat% (solveBallBlock 59 28 solveBallTab1916)

/-- At the node `28` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1916 :
    solveBallOutputCheck 59 28 solveBallTab1916 solveBallNodeOut1916 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1917 : ℕ := kernel_nat% (solveBallGroup 59 29)

/-- At the node `29` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1917 : solveBallRowsCheck 59 29 solveBallTab1917 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1917 : ℕ :=
  kernel_nat% (solveBallBlock 59 29 solveBallTab1917)

/-- At the node `29` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1917 :
    solveBallOutputCheck 59 29 solveBallTab1917 solveBallNodeOut1917 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1918 : ℕ := kernel_nat% (solveBallGroup 59 30)

/-- At the node `30` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1918 : solveBallRowsCheck 59 30 solveBallTab1918 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1918 : ℕ :=
  kernel_nat% (solveBallBlock 59 30 solveBallTab1918)

/-- At the node `30` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1918 :
    solveBallOutputCheck 59 30 solveBallTab1918 solveBallNodeOut1918 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1919 : ℕ := kernel_nat% (solveBallGroup 59 31)

/-- At the node `31` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1919 : solveBallRowsCheck 59 31 solveBallTab1919 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1919 : ℕ :=
  kernel_nat% (solveBallBlock 59 31 solveBallTab1919)

/-- At the node `31` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1919 :
    solveBallOutputCheck 59 31 solveBallTab1919 solveBallNodeOut1919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
