/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes78

/-!
# The nodes 16 to 23 of the panel 22 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `22`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `78` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 22 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab720 : ℕ := kernel_nat% (solveBallGroup 22 16)

/-- At the node `16` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node720 : solveBallRowsCheck 22 16 solveBallTab720 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut720 : ℕ :=
  kernel_nat% (solveBallBlock 22 16 solveBallTab720)

/-- At the node `16` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node720 :
    solveBallOutputCheck 22 16 solveBallTab720 solveBallNodeOut720 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab721 : ℕ := kernel_nat% (solveBallGroup 22 17)

/-- At the node `17` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node721 : solveBallRowsCheck 22 17 solveBallTab721 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut721 : ℕ :=
  kernel_nat% (solveBallBlock 22 17 solveBallTab721)

/-- At the node `17` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node721 :
    solveBallOutputCheck 22 17 solveBallTab721 solveBallNodeOut721 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab722 : ℕ := kernel_nat% (solveBallGroup 22 18)

/-- At the node `18` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node722 : solveBallRowsCheck 22 18 solveBallTab722 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut722 : ℕ :=
  kernel_nat% (solveBallBlock 22 18 solveBallTab722)

/-- At the node `18` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node722 :
    solveBallOutputCheck 22 18 solveBallTab722 solveBallNodeOut722 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab723 : ℕ := kernel_nat% (solveBallGroup 22 19)

/-- At the node `19` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node723 : solveBallRowsCheck 22 19 solveBallTab723 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut723 : ℕ :=
  kernel_nat% (solveBallBlock 22 19 solveBallTab723)

/-- At the node `19` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node723 :
    solveBallOutputCheck 22 19 solveBallTab723 solveBallNodeOut723 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab724 : ℕ := kernel_nat% (solveBallGroup 22 20)

/-- At the node `20` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node724 : solveBallRowsCheck 22 20 solveBallTab724 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut724 : ℕ :=
  kernel_nat% (solveBallBlock 22 20 solveBallTab724)

/-- At the node `20` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node724 :
    solveBallOutputCheck 22 20 solveBallTab724 solveBallNodeOut724 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab725 : ℕ := kernel_nat% (solveBallGroup 22 21)

/-- At the node `21` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node725 : solveBallRowsCheck 22 21 solveBallTab725 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut725 : ℕ :=
  kernel_nat% (solveBallBlock 22 21 solveBallTab725)

/-- At the node `21` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node725 :
    solveBallOutputCheck 22 21 solveBallTab725 solveBallNodeOut725 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab726 : ℕ := kernel_nat% (solveBallGroup 22 22)

/-- At the node `22` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node726 : solveBallRowsCheck 22 22 solveBallTab726 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut726 : ℕ :=
  kernel_nat% (solveBallBlock 22 22 solveBallTab726)

/-- At the node `22` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node726 :
    solveBallOutputCheck 22 22 solveBallTab726 solveBallNodeOut726 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `22`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab727 : ℕ := kernel_nat% (solveBallGroup 22 23)

/-- At the node `23` of the panel `22` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node727 : solveBallRowsCheck 22 23 solveBallTab727 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `22` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut727 : ℕ :=
  kernel_nat% (solveBallBlock 22 23 solveBallTab727)

/-- At the node `23` of the panel `22` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node727 :
    solveBallOutputCheck 22 23 solveBallTab727 solveBallNodeOut727 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
