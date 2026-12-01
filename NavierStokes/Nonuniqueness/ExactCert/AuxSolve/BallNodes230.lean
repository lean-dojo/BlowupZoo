/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes218

/-!
# The nodes 16 to 23 of the panel 57 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `218` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 57 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1840 : ℕ := kernel_nat% (solveBallGroup 57 16)

/-- At the node `16` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1840 : solveBallRowsCheck 57 16 solveBallTab1840 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1840 : ℕ :=
  kernel_nat% (solveBallBlock 57 16 solveBallTab1840)

/-- At the node `16` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1840 :
    solveBallOutputCheck 57 16 solveBallTab1840 solveBallNodeOut1840 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1841 : ℕ := kernel_nat% (solveBallGroup 57 17)

/-- At the node `17` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1841 : solveBallRowsCheck 57 17 solveBallTab1841 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1841 : ℕ :=
  kernel_nat% (solveBallBlock 57 17 solveBallTab1841)

/-- At the node `17` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1841 :
    solveBallOutputCheck 57 17 solveBallTab1841 solveBallNodeOut1841 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1842 : ℕ := kernel_nat% (solveBallGroup 57 18)

/-- At the node `18` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1842 : solveBallRowsCheck 57 18 solveBallTab1842 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1842 : ℕ :=
  kernel_nat% (solveBallBlock 57 18 solveBallTab1842)

/-- At the node `18` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1842 :
    solveBallOutputCheck 57 18 solveBallTab1842 solveBallNodeOut1842 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1843 : ℕ := kernel_nat% (solveBallGroup 57 19)

/-- At the node `19` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1843 : solveBallRowsCheck 57 19 solveBallTab1843 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1843 : ℕ :=
  kernel_nat% (solveBallBlock 57 19 solveBallTab1843)

/-- At the node `19` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1843 :
    solveBallOutputCheck 57 19 solveBallTab1843 solveBallNodeOut1843 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1844 : ℕ := kernel_nat% (solveBallGroup 57 20)

/-- At the node `20` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1844 : solveBallRowsCheck 57 20 solveBallTab1844 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1844 : ℕ :=
  kernel_nat% (solveBallBlock 57 20 solveBallTab1844)

/-- At the node `20` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1844 :
    solveBallOutputCheck 57 20 solveBallTab1844 solveBallNodeOut1844 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1845 : ℕ := kernel_nat% (solveBallGroup 57 21)

/-- At the node `21` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1845 : solveBallRowsCheck 57 21 solveBallTab1845 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1845 : ℕ :=
  kernel_nat% (solveBallBlock 57 21 solveBallTab1845)

/-- At the node `21` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1845 :
    solveBallOutputCheck 57 21 solveBallTab1845 solveBallNodeOut1845 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1846 : ℕ := kernel_nat% (solveBallGroup 57 22)

/-- At the node `22` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1846 : solveBallRowsCheck 57 22 solveBallTab1846 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1846 : ℕ :=
  kernel_nat% (solveBallBlock 57 22 solveBallTab1846)

/-- At the node `22` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1846 :
    solveBallOutputCheck 57 22 solveBallTab1846 solveBallNodeOut1846 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1847 : ℕ := kernel_nat% (solveBallGroup 57 23)

/-- At the node `23` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1847 : solveBallRowsCheck 57 23 solveBallTab1847 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1847 : ℕ :=
  kernel_nat% (solveBallBlock 57 23 solveBallTab1847)

/-- At the node `23` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1847 :
    solveBallOutputCheck 57 23 solveBallTab1847 solveBallNodeOut1847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
