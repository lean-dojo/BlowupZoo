/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes216

/-!
# The nodes 0 to 7 of the panel 57 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `216` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 57 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1824 : ℕ := kernel_nat% (solveBallGroup 57 0)

/-- At the node `0` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1824 : solveBallRowsCheck 57 0 solveBallTab1824 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1824 : ℕ :=
  kernel_nat% (solveBallBlock 57 0 solveBallTab1824)

/-- At the node `0` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1824 :
    solveBallOutputCheck 57 0 solveBallTab1824 solveBallNodeOut1824 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1825 : ℕ := kernel_nat% (solveBallGroup 57 1)

/-- At the node `1` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1825 : solveBallRowsCheck 57 1 solveBallTab1825 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1825 : ℕ :=
  kernel_nat% (solveBallBlock 57 1 solveBallTab1825)

/-- At the node `1` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1825 :
    solveBallOutputCheck 57 1 solveBallTab1825 solveBallNodeOut1825 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1826 : ℕ := kernel_nat% (solveBallGroup 57 2)

/-- At the node `2` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1826 : solveBallRowsCheck 57 2 solveBallTab1826 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1826 : ℕ :=
  kernel_nat% (solveBallBlock 57 2 solveBallTab1826)

/-- At the node `2` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1826 :
    solveBallOutputCheck 57 2 solveBallTab1826 solveBallNodeOut1826 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1827 : ℕ := kernel_nat% (solveBallGroup 57 3)

/-- At the node `3` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1827 : solveBallRowsCheck 57 3 solveBallTab1827 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1827 : ℕ :=
  kernel_nat% (solveBallBlock 57 3 solveBallTab1827)

/-- At the node `3` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1827 :
    solveBallOutputCheck 57 3 solveBallTab1827 solveBallNodeOut1827 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1828 : ℕ := kernel_nat% (solveBallGroup 57 4)

/-- At the node `4` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1828 : solveBallRowsCheck 57 4 solveBallTab1828 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1828 : ℕ :=
  kernel_nat% (solveBallBlock 57 4 solveBallTab1828)

/-- At the node `4` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1828 :
    solveBallOutputCheck 57 4 solveBallTab1828 solveBallNodeOut1828 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1829 : ℕ := kernel_nat% (solveBallGroup 57 5)

/-- At the node `5` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1829 : solveBallRowsCheck 57 5 solveBallTab1829 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1829 : ℕ :=
  kernel_nat% (solveBallBlock 57 5 solveBallTab1829)

/-- At the node `5` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1829 :
    solveBallOutputCheck 57 5 solveBallTab1829 solveBallNodeOut1829 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1830 : ℕ := kernel_nat% (solveBallGroup 57 6)

/-- At the node `6` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1830 : solveBallRowsCheck 57 6 solveBallTab1830 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1830 : ℕ :=
  kernel_nat% (solveBallBlock 57 6 solveBallTab1830)

/-- At the node `6` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1830 :
    solveBallOutputCheck 57 6 solveBallTab1830 solveBallNodeOut1830 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `57`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1831 : ℕ := kernel_nat% (solveBallGroup 57 7)

/-- At the node `7` of the panel `57` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1831 : solveBallRowsCheck 57 7 solveBallTab1831 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `57` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1831 : ℕ :=
  kernel_nat% (solveBallBlock 57 7 solveBallTab1831)

/-- At the node `7` of the panel `57` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1831 :
    solveBallOutputCheck 57 7 solveBallTab1831 solveBallNodeOut1831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
