/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes130

/-!
# The nodes 16 to 23 of the panel 35 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `35`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `130` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 35 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1136 : ℕ := kernel_nat% (solveBallGroup 35 16)

/-- At the node `16` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1136 : solveBallRowsCheck 35 16 solveBallTab1136 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1136 : ℕ :=
  kernel_nat% (solveBallBlock 35 16 solveBallTab1136)

/-- At the node `16` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1136 :
    solveBallOutputCheck 35 16 solveBallTab1136 solveBallNodeOut1136 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1137 : ℕ := kernel_nat% (solveBallGroup 35 17)

/-- At the node `17` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1137 : solveBallRowsCheck 35 17 solveBallTab1137 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1137 : ℕ :=
  kernel_nat% (solveBallBlock 35 17 solveBallTab1137)

/-- At the node `17` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1137 :
    solveBallOutputCheck 35 17 solveBallTab1137 solveBallNodeOut1137 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1138 : ℕ := kernel_nat% (solveBallGroup 35 18)

/-- At the node `18` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1138 : solveBallRowsCheck 35 18 solveBallTab1138 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1138 : ℕ :=
  kernel_nat% (solveBallBlock 35 18 solveBallTab1138)

/-- At the node `18` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1138 :
    solveBallOutputCheck 35 18 solveBallTab1138 solveBallNodeOut1138 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1139 : ℕ := kernel_nat% (solveBallGroup 35 19)

/-- At the node `19` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1139 : solveBallRowsCheck 35 19 solveBallTab1139 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1139 : ℕ :=
  kernel_nat% (solveBallBlock 35 19 solveBallTab1139)

/-- At the node `19` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1139 :
    solveBallOutputCheck 35 19 solveBallTab1139 solveBallNodeOut1139 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1140 : ℕ := kernel_nat% (solveBallGroup 35 20)

/-- At the node `20` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1140 : solveBallRowsCheck 35 20 solveBallTab1140 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1140 : ℕ :=
  kernel_nat% (solveBallBlock 35 20 solveBallTab1140)

/-- At the node `20` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1140 :
    solveBallOutputCheck 35 20 solveBallTab1140 solveBallNodeOut1140 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1141 : ℕ := kernel_nat% (solveBallGroup 35 21)

/-- At the node `21` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1141 : solveBallRowsCheck 35 21 solveBallTab1141 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1141 : ℕ :=
  kernel_nat% (solveBallBlock 35 21 solveBallTab1141)

/-- At the node `21` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1141 :
    solveBallOutputCheck 35 21 solveBallTab1141 solveBallNodeOut1141 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1142 : ℕ := kernel_nat% (solveBallGroup 35 22)

/-- At the node `22` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1142 : solveBallRowsCheck 35 22 solveBallTab1142 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1142 : ℕ :=
  kernel_nat% (solveBallBlock 35 22 solveBallTab1142)

/-- At the node `22` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1142 :
    solveBallOutputCheck 35 22 solveBallTab1142 solveBallNodeOut1142 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1143 : ℕ := kernel_nat% (solveBallGroup 35 23)

/-- At the node `23` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1143 : solveBallRowsCheck 35 23 solveBallTab1143 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1143 : ℕ :=
  kernel_nat% (solveBallBlock 35 23 solveBallTab1143)

/-- At the node `23` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1143 :
    solveBallOutputCheck 35 23 solveBallTab1143 solveBallNodeOut1143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
