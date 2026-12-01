/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes206

/-!
# The nodes 16 to 23 of the panel 54 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `54`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `206` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 54 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1744 : ℕ := kernel_nat% (solveBallGroup 54 16)

/-- At the node `16` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1744 : solveBallRowsCheck 54 16 solveBallTab1744 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1744 : ℕ :=
  kernel_nat% (solveBallBlock 54 16 solveBallTab1744)

/-- At the node `16` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1744 :
    solveBallOutputCheck 54 16 solveBallTab1744 solveBallNodeOut1744 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1745 : ℕ := kernel_nat% (solveBallGroup 54 17)

/-- At the node `17` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1745 : solveBallRowsCheck 54 17 solveBallTab1745 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1745 : ℕ :=
  kernel_nat% (solveBallBlock 54 17 solveBallTab1745)

/-- At the node `17` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1745 :
    solveBallOutputCheck 54 17 solveBallTab1745 solveBallNodeOut1745 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1746 : ℕ := kernel_nat% (solveBallGroup 54 18)

/-- At the node `18` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1746 : solveBallRowsCheck 54 18 solveBallTab1746 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1746 : ℕ :=
  kernel_nat% (solveBallBlock 54 18 solveBallTab1746)

/-- At the node `18` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1746 :
    solveBallOutputCheck 54 18 solveBallTab1746 solveBallNodeOut1746 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1747 : ℕ := kernel_nat% (solveBallGroup 54 19)

/-- At the node `19` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1747 : solveBallRowsCheck 54 19 solveBallTab1747 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1747 : ℕ :=
  kernel_nat% (solveBallBlock 54 19 solveBallTab1747)

/-- At the node `19` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1747 :
    solveBallOutputCheck 54 19 solveBallTab1747 solveBallNodeOut1747 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1748 : ℕ := kernel_nat% (solveBallGroup 54 20)

/-- At the node `20` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1748 : solveBallRowsCheck 54 20 solveBallTab1748 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1748 : ℕ :=
  kernel_nat% (solveBallBlock 54 20 solveBallTab1748)

/-- At the node `20` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1748 :
    solveBallOutputCheck 54 20 solveBallTab1748 solveBallNodeOut1748 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1749 : ℕ := kernel_nat% (solveBallGroup 54 21)

/-- At the node `21` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1749 : solveBallRowsCheck 54 21 solveBallTab1749 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1749 : ℕ :=
  kernel_nat% (solveBallBlock 54 21 solveBallTab1749)

/-- At the node `21` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1749 :
    solveBallOutputCheck 54 21 solveBallTab1749 solveBallNodeOut1749 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1750 : ℕ := kernel_nat% (solveBallGroup 54 22)

/-- At the node `22` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1750 : solveBallRowsCheck 54 22 solveBallTab1750 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1750 : ℕ :=
  kernel_nat% (solveBallBlock 54 22 solveBallTab1750)

/-- At the node `22` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1750 :
    solveBallOutputCheck 54 22 solveBallTab1750 solveBallNodeOut1750 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `54`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1751 : ℕ := kernel_nat% (solveBallGroup 54 23)

/-- At the node `23` of the panel `54` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1751 : solveBallRowsCheck 54 23 solveBallTab1751 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `54` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1751 : ℕ :=
  kernel_nat% (solveBallBlock 54 23 solveBallTab1751)

/-- At the node `23` of the panel `54` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1751 :
    solveBallOutputCheck 54 23 solveBallTab1751 solveBallNodeOut1751 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
