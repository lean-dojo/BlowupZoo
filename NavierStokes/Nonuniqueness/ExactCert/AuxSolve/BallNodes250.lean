/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes238

/-!
# The nodes 16 to 23 of the panel 62 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `62`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `238` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 62 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2000 : ℕ := kernel_nat% (solveBallGroup 62 16)

/-- At the node `16` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2000 : solveBallRowsCheck 62 16 solveBallTab2000 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2000 : ℕ :=
  kernel_nat% (solveBallBlock 62 16 solveBallTab2000)

/-- At the node `16` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2000 :
    solveBallOutputCheck 62 16 solveBallTab2000 solveBallNodeOut2000 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2001 : ℕ := kernel_nat% (solveBallGroup 62 17)

/-- At the node `17` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2001 : solveBallRowsCheck 62 17 solveBallTab2001 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2001 : ℕ :=
  kernel_nat% (solveBallBlock 62 17 solveBallTab2001)

/-- At the node `17` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2001 :
    solveBallOutputCheck 62 17 solveBallTab2001 solveBallNodeOut2001 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2002 : ℕ := kernel_nat% (solveBallGroup 62 18)

/-- At the node `18` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2002 : solveBallRowsCheck 62 18 solveBallTab2002 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2002 : ℕ :=
  kernel_nat% (solveBallBlock 62 18 solveBallTab2002)

/-- At the node `18` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2002 :
    solveBallOutputCheck 62 18 solveBallTab2002 solveBallNodeOut2002 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2003 : ℕ := kernel_nat% (solveBallGroup 62 19)

/-- At the node `19` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2003 : solveBallRowsCheck 62 19 solveBallTab2003 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2003 : ℕ :=
  kernel_nat% (solveBallBlock 62 19 solveBallTab2003)

/-- At the node `19` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2003 :
    solveBallOutputCheck 62 19 solveBallTab2003 solveBallNodeOut2003 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2004 : ℕ := kernel_nat% (solveBallGroup 62 20)

/-- At the node `20` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2004 : solveBallRowsCheck 62 20 solveBallTab2004 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2004 : ℕ :=
  kernel_nat% (solveBallBlock 62 20 solveBallTab2004)

/-- At the node `20` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2004 :
    solveBallOutputCheck 62 20 solveBallTab2004 solveBallNodeOut2004 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2005 : ℕ := kernel_nat% (solveBallGroup 62 21)

/-- At the node `21` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2005 : solveBallRowsCheck 62 21 solveBallTab2005 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2005 : ℕ :=
  kernel_nat% (solveBallBlock 62 21 solveBallTab2005)

/-- At the node `21` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2005 :
    solveBallOutputCheck 62 21 solveBallTab2005 solveBallNodeOut2005 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2006 : ℕ := kernel_nat% (solveBallGroup 62 22)

/-- At the node `22` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2006 : solveBallRowsCheck 62 22 solveBallTab2006 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2006 : ℕ :=
  kernel_nat% (solveBallBlock 62 22 solveBallTab2006)

/-- At the node `22` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2006 :
    solveBallOutputCheck 62 22 solveBallTab2006 solveBallNodeOut2006 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `62`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2007 : ℕ := kernel_nat% (solveBallGroup 62 23)

/-- At the node `23` of the panel `62` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2007 : solveBallRowsCheck 62 23 solveBallTab2007 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `62` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2007 : ℕ :=
  kernel_nat% (solveBallBlock 62 23 solveBallTab2007)

/-- At the node `23` of the panel `62` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2007 :
    solveBallOutputCheck 62 23 solveBallTab2007 solveBallNodeOut2007 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
