/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes86

/-!
# The nodes 16 to 23 of the panel 24 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `24`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `86` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 24 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab784 : ℕ := kernel_nat% (solveBallGroup 24 16)

/-- At the node `16` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node784 : solveBallRowsCheck 24 16 solveBallTab784 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut784 : ℕ :=
  kernel_nat% (solveBallBlock 24 16 solveBallTab784)

/-- At the node `16` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node784 :
    solveBallOutputCheck 24 16 solveBallTab784 solveBallNodeOut784 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab785 : ℕ := kernel_nat% (solveBallGroup 24 17)

/-- At the node `17` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node785 : solveBallRowsCheck 24 17 solveBallTab785 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut785 : ℕ :=
  kernel_nat% (solveBallBlock 24 17 solveBallTab785)

/-- At the node `17` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node785 :
    solveBallOutputCheck 24 17 solveBallTab785 solveBallNodeOut785 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab786 : ℕ := kernel_nat% (solveBallGroup 24 18)

/-- At the node `18` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node786 : solveBallRowsCheck 24 18 solveBallTab786 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut786 : ℕ :=
  kernel_nat% (solveBallBlock 24 18 solveBallTab786)

/-- At the node `18` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node786 :
    solveBallOutputCheck 24 18 solveBallTab786 solveBallNodeOut786 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab787 : ℕ := kernel_nat% (solveBallGroup 24 19)

/-- At the node `19` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node787 : solveBallRowsCheck 24 19 solveBallTab787 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut787 : ℕ :=
  kernel_nat% (solveBallBlock 24 19 solveBallTab787)

/-- At the node `19` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node787 :
    solveBallOutputCheck 24 19 solveBallTab787 solveBallNodeOut787 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab788 : ℕ := kernel_nat% (solveBallGroup 24 20)

/-- At the node `20` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node788 : solveBallRowsCheck 24 20 solveBallTab788 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut788 : ℕ :=
  kernel_nat% (solveBallBlock 24 20 solveBallTab788)

/-- At the node `20` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node788 :
    solveBallOutputCheck 24 20 solveBallTab788 solveBallNodeOut788 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab789 : ℕ := kernel_nat% (solveBallGroup 24 21)

/-- At the node `21` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node789 : solveBallRowsCheck 24 21 solveBallTab789 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut789 : ℕ :=
  kernel_nat% (solveBallBlock 24 21 solveBallTab789)

/-- At the node `21` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node789 :
    solveBallOutputCheck 24 21 solveBallTab789 solveBallNodeOut789 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab790 : ℕ := kernel_nat% (solveBallGroup 24 22)

/-- At the node `22` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node790 : solveBallRowsCheck 24 22 solveBallTab790 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut790 : ℕ :=
  kernel_nat% (solveBallBlock 24 22 solveBallTab790)

/-- At the node `22` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node790 :
    solveBallOutputCheck 24 22 solveBallTab790 solveBallNodeOut790 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab791 : ℕ := kernel_nat% (solveBallGroup 24 23)

/-- At the node `23` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node791 : solveBallRowsCheck 24 23 solveBallTab791 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut791 : ℕ :=
  kernel_nat% (solveBallBlock 24 23 solveBallTab791)

/-- At the node `23` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node791 :
    solveBallOutputCheck 24 23 solveBallTab791 solveBallNodeOut791 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
