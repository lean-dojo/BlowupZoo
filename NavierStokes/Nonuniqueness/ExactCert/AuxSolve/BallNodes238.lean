/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes226

/-!
# The nodes 16 to 23 of the panel 59 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `226` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 59 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1904 : ℕ := kernel_nat% (solveBallGroup 59 16)

/-- At the node `16` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1904 : solveBallRowsCheck 59 16 solveBallTab1904 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1904 : ℕ :=
  kernel_nat% (solveBallBlock 59 16 solveBallTab1904)

/-- At the node `16` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1904 :
    solveBallOutputCheck 59 16 solveBallTab1904 solveBallNodeOut1904 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1905 : ℕ := kernel_nat% (solveBallGroup 59 17)

/-- At the node `17` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1905 : solveBallRowsCheck 59 17 solveBallTab1905 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1905 : ℕ :=
  kernel_nat% (solveBallBlock 59 17 solveBallTab1905)

/-- At the node `17` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1905 :
    solveBallOutputCheck 59 17 solveBallTab1905 solveBallNodeOut1905 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1906 : ℕ := kernel_nat% (solveBallGroup 59 18)

/-- At the node `18` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1906 : solveBallRowsCheck 59 18 solveBallTab1906 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1906 : ℕ :=
  kernel_nat% (solveBallBlock 59 18 solveBallTab1906)

/-- At the node `18` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1906 :
    solveBallOutputCheck 59 18 solveBallTab1906 solveBallNodeOut1906 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1907 : ℕ := kernel_nat% (solveBallGroup 59 19)

/-- At the node `19` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1907 : solveBallRowsCheck 59 19 solveBallTab1907 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1907 : ℕ :=
  kernel_nat% (solveBallBlock 59 19 solveBallTab1907)

/-- At the node `19` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1907 :
    solveBallOutputCheck 59 19 solveBallTab1907 solveBallNodeOut1907 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1908 : ℕ := kernel_nat% (solveBallGroup 59 20)

/-- At the node `20` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1908 : solveBallRowsCheck 59 20 solveBallTab1908 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1908 : ℕ :=
  kernel_nat% (solveBallBlock 59 20 solveBallTab1908)

/-- At the node `20` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1908 :
    solveBallOutputCheck 59 20 solveBallTab1908 solveBallNodeOut1908 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1909 : ℕ := kernel_nat% (solveBallGroup 59 21)

/-- At the node `21` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1909 : solveBallRowsCheck 59 21 solveBallTab1909 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1909 : ℕ :=
  kernel_nat% (solveBallBlock 59 21 solveBallTab1909)

/-- At the node `21` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1909 :
    solveBallOutputCheck 59 21 solveBallTab1909 solveBallNodeOut1909 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1910 : ℕ := kernel_nat% (solveBallGroup 59 22)

/-- At the node `22` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1910 : solveBallRowsCheck 59 22 solveBallTab1910 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1910 : ℕ :=
  kernel_nat% (solveBallBlock 59 22 solveBallTab1910)

/-- At the node `22` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1910 :
    solveBallOutputCheck 59 22 solveBallTab1910 solveBallNodeOut1910 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `59`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1911 : ℕ := kernel_nat% (solveBallGroup 59 23)

/-- At the node `23` of the panel `59` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1911 : solveBallRowsCheck 59 23 solveBallTab1911 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `59` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1911 : ℕ :=
  kernel_nat% (solveBallBlock 59 23 solveBallTab1911)

/-- At the node `23` of the panel `59` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1911 :
    solveBallOutputCheck 59 23 solveBallTab1911 solveBallNodeOut1911 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
