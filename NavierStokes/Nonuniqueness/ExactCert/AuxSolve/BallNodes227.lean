/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes215

/-!
# The nodes 24 to 31 of the panel 56 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `56`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `215` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 56 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1816 : ℕ := kernel_nat% (solveBallGroup 56 24)

/-- At the node `24` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1816 : solveBallRowsCheck 56 24 solveBallTab1816 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1816 : ℕ :=
  kernel_nat% (solveBallBlock 56 24 solveBallTab1816)

/-- At the node `24` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1816 :
    solveBallOutputCheck 56 24 solveBallTab1816 solveBallNodeOut1816 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1817 : ℕ := kernel_nat% (solveBallGroup 56 25)

/-- At the node `25` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1817 : solveBallRowsCheck 56 25 solveBallTab1817 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1817 : ℕ :=
  kernel_nat% (solveBallBlock 56 25 solveBallTab1817)

/-- At the node `25` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1817 :
    solveBallOutputCheck 56 25 solveBallTab1817 solveBallNodeOut1817 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1818 : ℕ := kernel_nat% (solveBallGroup 56 26)

/-- At the node `26` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1818 : solveBallRowsCheck 56 26 solveBallTab1818 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1818 : ℕ :=
  kernel_nat% (solveBallBlock 56 26 solveBallTab1818)

/-- At the node `26` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1818 :
    solveBallOutputCheck 56 26 solveBallTab1818 solveBallNodeOut1818 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1819 : ℕ := kernel_nat% (solveBallGroup 56 27)

/-- At the node `27` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1819 : solveBallRowsCheck 56 27 solveBallTab1819 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1819 : ℕ :=
  kernel_nat% (solveBallBlock 56 27 solveBallTab1819)

/-- At the node `27` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1819 :
    solveBallOutputCheck 56 27 solveBallTab1819 solveBallNodeOut1819 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1820 : ℕ := kernel_nat% (solveBallGroup 56 28)

/-- At the node `28` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1820 : solveBallRowsCheck 56 28 solveBallTab1820 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1820 : ℕ :=
  kernel_nat% (solveBallBlock 56 28 solveBallTab1820)

/-- At the node `28` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1820 :
    solveBallOutputCheck 56 28 solveBallTab1820 solveBallNodeOut1820 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1821 : ℕ := kernel_nat% (solveBallGroup 56 29)

/-- At the node `29` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1821 : solveBallRowsCheck 56 29 solveBallTab1821 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1821 : ℕ :=
  kernel_nat% (solveBallBlock 56 29 solveBallTab1821)

/-- At the node `29` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1821 :
    solveBallOutputCheck 56 29 solveBallTab1821 solveBallNodeOut1821 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1822 : ℕ := kernel_nat% (solveBallGroup 56 30)

/-- At the node `30` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1822 : solveBallRowsCheck 56 30 solveBallTab1822 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1822 : ℕ :=
  kernel_nat% (solveBallBlock 56 30 solveBallTab1822)

/-- At the node `30` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1822 :
    solveBallOutputCheck 56 30 solveBallTab1822 solveBallNodeOut1822 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1823 : ℕ := kernel_nat% (solveBallGroup 56 31)

/-- At the node `31` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1823 : solveBallRowsCheck 56 31 solveBallTab1823 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1823 : ℕ :=
  kernel_nat% (solveBallBlock 56 31 solveBallTab1823)

/-- At the node `31` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1823 :
    solveBallOutputCheck 56 31 solveBallTab1823 solveBallNodeOut1823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
