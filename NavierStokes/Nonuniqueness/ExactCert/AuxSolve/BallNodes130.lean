/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes118

/-!
# The nodes 16 to 23 of the panel 32 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `32`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `118` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 32 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1040 : ℕ := kernel_nat% (solveBallGroup 32 16)

/-- At the node `16` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1040 : solveBallRowsCheck 32 16 solveBallTab1040 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1040 : ℕ :=
  kernel_nat% (solveBallBlock 32 16 solveBallTab1040)

/-- At the node `16` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1040 :
    solveBallOutputCheck 32 16 solveBallTab1040 solveBallNodeOut1040 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1041 : ℕ := kernel_nat% (solveBallGroup 32 17)

/-- At the node `17` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1041 : solveBallRowsCheck 32 17 solveBallTab1041 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1041 : ℕ :=
  kernel_nat% (solveBallBlock 32 17 solveBallTab1041)

/-- At the node `17` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1041 :
    solveBallOutputCheck 32 17 solveBallTab1041 solveBallNodeOut1041 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1042 : ℕ := kernel_nat% (solveBallGroup 32 18)

/-- At the node `18` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1042 : solveBallRowsCheck 32 18 solveBallTab1042 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1042 : ℕ :=
  kernel_nat% (solveBallBlock 32 18 solveBallTab1042)

/-- At the node `18` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1042 :
    solveBallOutputCheck 32 18 solveBallTab1042 solveBallNodeOut1042 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1043 : ℕ := kernel_nat% (solveBallGroup 32 19)

/-- At the node `19` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1043 : solveBallRowsCheck 32 19 solveBallTab1043 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1043 : ℕ :=
  kernel_nat% (solveBallBlock 32 19 solveBallTab1043)

/-- At the node `19` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1043 :
    solveBallOutputCheck 32 19 solveBallTab1043 solveBallNodeOut1043 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1044 : ℕ := kernel_nat% (solveBallGroup 32 20)

/-- At the node `20` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1044 : solveBallRowsCheck 32 20 solveBallTab1044 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1044 : ℕ :=
  kernel_nat% (solveBallBlock 32 20 solveBallTab1044)

/-- At the node `20` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1044 :
    solveBallOutputCheck 32 20 solveBallTab1044 solveBallNodeOut1044 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1045 : ℕ := kernel_nat% (solveBallGroup 32 21)

/-- At the node `21` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1045 : solveBallRowsCheck 32 21 solveBallTab1045 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1045 : ℕ :=
  kernel_nat% (solveBallBlock 32 21 solveBallTab1045)

/-- At the node `21` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1045 :
    solveBallOutputCheck 32 21 solveBallTab1045 solveBallNodeOut1045 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1046 : ℕ := kernel_nat% (solveBallGroup 32 22)

/-- At the node `22` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1046 : solveBallRowsCheck 32 22 solveBallTab1046 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1046 : ℕ :=
  kernel_nat% (solveBallBlock 32 22 solveBallTab1046)

/-- At the node `22` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1046 :
    solveBallOutputCheck 32 22 solveBallTab1046 solveBallNodeOut1046 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `32`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1047 : ℕ := kernel_nat% (solveBallGroup 32 23)

/-- At the node `23` of the panel `32` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1047 : solveBallRowsCheck 32 23 solveBallTab1047 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `32` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1047 : ℕ :=
  kernel_nat% (solveBallBlock 32 23 solveBallTab1047)

/-- At the node `23` of the panel `32` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1047 :
    solveBallOutputCheck 32 23 solveBallTab1047 solveBallNodeOut1047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
