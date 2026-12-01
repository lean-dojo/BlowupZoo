/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes202

/-!
# The nodes 16 to 23 of the panel 53 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `53`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `202` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 53 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1712 : ℕ := kernel_nat% (solveBallGroup 53 16)

/-- At the node `16` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1712 : solveBallRowsCheck 53 16 solveBallTab1712 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1712 : ℕ :=
  kernel_nat% (solveBallBlock 53 16 solveBallTab1712)

/-- At the node `16` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1712 :
    solveBallOutputCheck 53 16 solveBallTab1712 solveBallNodeOut1712 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1713 : ℕ := kernel_nat% (solveBallGroup 53 17)

/-- At the node `17` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1713 : solveBallRowsCheck 53 17 solveBallTab1713 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1713 : ℕ :=
  kernel_nat% (solveBallBlock 53 17 solveBallTab1713)

/-- At the node `17` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1713 :
    solveBallOutputCheck 53 17 solveBallTab1713 solveBallNodeOut1713 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1714 : ℕ := kernel_nat% (solveBallGroup 53 18)

/-- At the node `18` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1714 : solveBallRowsCheck 53 18 solveBallTab1714 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1714 : ℕ :=
  kernel_nat% (solveBallBlock 53 18 solveBallTab1714)

/-- At the node `18` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1714 :
    solveBallOutputCheck 53 18 solveBallTab1714 solveBallNodeOut1714 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1715 : ℕ := kernel_nat% (solveBallGroup 53 19)

/-- At the node `19` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1715 : solveBallRowsCheck 53 19 solveBallTab1715 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1715 : ℕ :=
  kernel_nat% (solveBallBlock 53 19 solveBallTab1715)

/-- At the node `19` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1715 :
    solveBallOutputCheck 53 19 solveBallTab1715 solveBallNodeOut1715 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1716 : ℕ := kernel_nat% (solveBallGroup 53 20)

/-- At the node `20` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1716 : solveBallRowsCheck 53 20 solveBallTab1716 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1716 : ℕ :=
  kernel_nat% (solveBallBlock 53 20 solveBallTab1716)

/-- At the node `20` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1716 :
    solveBallOutputCheck 53 20 solveBallTab1716 solveBallNodeOut1716 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1717 : ℕ := kernel_nat% (solveBallGroup 53 21)

/-- At the node `21` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1717 : solveBallRowsCheck 53 21 solveBallTab1717 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1717 : ℕ :=
  kernel_nat% (solveBallBlock 53 21 solveBallTab1717)

/-- At the node `21` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1717 :
    solveBallOutputCheck 53 21 solveBallTab1717 solveBallNodeOut1717 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1718 : ℕ := kernel_nat% (solveBallGroup 53 22)

/-- At the node `22` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1718 : solveBallRowsCheck 53 22 solveBallTab1718 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1718 : ℕ :=
  kernel_nat% (solveBallBlock 53 22 solveBallTab1718)

/-- At the node `22` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1718 :
    solveBallOutputCheck 53 22 solveBallTab1718 solveBallNodeOut1718 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `53`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1719 : ℕ := kernel_nat% (solveBallGroup 53 23)

/-- At the node `23` of the panel `53` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1719 : solveBallRowsCheck 53 23 solveBallTab1719 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `53` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1719 : ℕ :=
  kernel_nat% (solveBallBlock 53 23 solveBallTab1719)

/-- At the node `23` of the panel `53` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1719 :
    solveBallOutputCheck 53 23 solveBallTab1719 solveBallNodeOut1719 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
