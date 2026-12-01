/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes122

/-!
# The nodes 16 to 23 of the panel 33 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `33`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `122` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 33 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1072 : ℕ := kernel_nat% (solveBallGroup 33 16)

/-- At the node `16` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1072 : solveBallRowsCheck 33 16 solveBallTab1072 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1072 : ℕ :=
  kernel_nat% (solveBallBlock 33 16 solveBallTab1072)

/-- At the node `16` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1072 :
    solveBallOutputCheck 33 16 solveBallTab1072 solveBallNodeOut1072 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1073 : ℕ := kernel_nat% (solveBallGroup 33 17)

/-- At the node `17` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1073 : solveBallRowsCheck 33 17 solveBallTab1073 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1073 : ℕ :=
  kernel_nat% (solveBallBlock 33 17 solveBallTab1073)

/-- At the node `17` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1073 :
    solveBallOutputCheck 33 17 solveBallTab1073 solveBallNodeOut1073 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1074 : ℕ := kernel_nat% (solveBallGroup 33 18)

/-- At the node `18` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1074 : solveBallRowsCheck 33 18 solveBallTab1074 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1074 : ℕ :=
  kernel_nat% (solveBallBlock 33 18 solveBallTab1074)

/-- At the node `18` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1074 :
    solveBallOutputCheck 33 18 solveBallTab1074 solveBallNodeOut1074 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1075 : ℕ := kernel_nat% (solveBallGroup 33 19)

/-- At the node `19` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1075 : solveBallRowsCheck 33 19 solveBallTab1075 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1075 : ℕ :=
  kernel_nat% (solveBallBlock 33 19 solveBallTab1075)

/-- At the node `19` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1075 :
    solveBallOutputCheck 33 19 solveBallTab1075 solveBallNodeOut1075 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1076 : ℕ := kernel_nat% (solveBallGroup 33 20)

/-- At the node `20` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1076 : solveBallRowsCheck 33 20 solveBallTab1076 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1076 : ℕ :=
  kernel_nat% (solveBallBlock 33 20 solveBallTab1076)

/-- At the node `20` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1076 :
    solveBallOutputCheck 33 20 solveBallTab1076 solveBallNodeOut1076 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1077 : ℕ := kernel_nat% (solveBallGroup 33 21)

/-- At the node `21` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1077 : solveBallRowsCheck 33 21 solveBallTab1077 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1077 : ℕ :=
  kernel_nat% (solveBallBlock 33 21 solveBallTab1077)

/-- At the node `21` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1077 :
    solveBallOutputCheck 33 21 solveBallTab1077 solveBallNodeOut1077 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1078 : ℕ := kernel_nat% (solveBallGroup 33 22)

/-- At the node `22` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1078 : solveBallRowsCheck 33 22 solveBallTab1078 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1078 : ℕ :=
  kernel_nat% (solveBallBlock 33 22 solveBallTab1078)

/-- At the node `22` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1078 :
    solveBallOutputCheck 33 22 solveBallTab1078 solveBallNodeOut1078 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1079 : ℕ := kernel_nat% (solveBallGroup 33 23)

/-- At the node `23` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1079 : solveBallRowsCheck 33 23 solveBallTab1079 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1079 : ℕ :=
  kernel_nat% (solveBallBlock 33 23 solveBallTab1079)

/-- At the node `23` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1079 :
    solveBallOutputCheck 33 23 solveBallTab1079 solveBallNodeOut1079 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
