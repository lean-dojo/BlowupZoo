/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes214

/-!
# The nodes 16 to 23 of the panel 56 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `214` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 56 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1808 : ℕ := kernel_nat% (solveBallGroup 56 16)

/-- At the node `16` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1808 : solveBallRowsCheck 56 16 solveBallTab1808 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1808 : ℕ :=
  kernel_nat% (solveBallBlock 56 16 solveBallTab1808)

/-- At the node `16` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1808 :
    solveBallOutputCheck 56 16 solveBallTab1808 solveBallNodeOut1808 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1809 : ℕ := kernel_nat% (solveBallGroup 56 17)

/-- At the node `17` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1809 : solveBallRowsCheck 56 17 solveBallTab1809 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1809 : ℕ :=
  kernel_nat% (solveBallBlock 56 17 solveBallTab1809)

/-- At the node `17` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1809 :
    solveBallOutputCheck 56 17 solveBallTab1809 solveBallNodeOut1809 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1810 : ℕ := kernel_nat% (solveBallGroup 56 18)

/-- At the node `18` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1810 : solveBallRowsCheck 56 18 solveBallTab1810 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1810 : ℕ :=
  kernel_nat% (solveBallBlock 56 18 solveBallTab1810)

/-- At the node `18` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1810 :
    solveBallOutputCheck 56 18 solveBallTab1810 solveBallNodeOut1810 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1811 : ℕ := kernel_nat% (solveBallGroup 56 19)

/-- At the node `19` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1811 : solveBallRowsCheck 56 19 solveBallTab1811 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1811 : ℕ :=
  kernel_nat% (solveBallBlock 56 19 solveBallTab1811)

/-- At the node `19` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1811 :
    solveBallOutputCheck 56 19 solveBallTab1811 solveBallNodeOut1811 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1812 : ℕ := kernel_nat% (solveBallGroup 56 20)

/-- At the node `20` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1812 : solveBallRowsCheck 56 20 solveBallTab1812 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1812 : ℕ :=
  kernel_nat% (solveBallBlock 56 20 solveBallTab1812)

/-- At the node `20` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1812 :
    solveBallOutputCheck 56 20 solveBallTab1812 solveBallNodeOut1812 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1813 : ℕ := kernel_nat% (solveBallGroup 56 21)

/-- At the node `21` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1813 : solveBallRowsCheck 56 21 solveBallTab1813 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1813 : ℕ :=
  kernel_nat% (solveBallBlock 56 21 solveBallTab1813)

/-- At the node `21` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1813 :
    solveBallOutputCheck 56 21 solveBallTab1813 solveBallNodeOut1813 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1814 : ℕ := kernel_nat% (solveBallGroup 56 22)

/-- At the node `22` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1814 : solveBallRowsCheck 56 22 solveBallTab1814 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1814 : ℕ :=
  kernel_nat% (solveBallBlock 56 22 solveBallTab1814)

/-- At the node `22` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1814 :
    solveBallOutputCheck 56 22 solveBallTab1814 solveBallNodeOut1814 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `56`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1815 : ℕ := kernel_nat% (solveBallGroup 56 23)

/-- At the node `23` of the panel `56` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1815 : solveBallRowsCheck 56 23 solveBallTab1815 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `56` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1815 : ℕ :=
  kernel_nat% (solveBallBlock 56 23 solveBallTab1815)

/-- At the node `23` of the panel `56` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1815 :
    solveBallOutputCheck 56 23 solveBallTab1815 solveBallNodeOut1815 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
