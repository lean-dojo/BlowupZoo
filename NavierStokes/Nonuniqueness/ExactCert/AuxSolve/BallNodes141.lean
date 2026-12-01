/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes129

/-!
# The nodes 8 to 15 of the panel 35 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `129` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 35 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1128 : ℕ := kernel_nat% (solveBallGroup 35 8)

/-- At the node `8` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1128 : solveBallRowsCheck 35 8 solveBallTab1128 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1128 : ℕ :=
  kernel_nat% (solveBallBlock 35 8 solveBallTab1128)

/-- At the node `8` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1128 :
    solveBallOutputCheck 35 8 solveBallTab1128 solveBallNodeOut1128 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1129 : ℕ := kernel_nat% (solveBallGroup 35 9)

/-- At the node `9` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1129 : solveBallRowsCheck 35 9 solveBallTab1129 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1129 : ℕ :=
  kernel_nat% (solveBallBlock 35 9 solveBallTab1129)

/-- At the node `9` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1129 :
    solveBallOutputCheck 35 9 solveBallTab1129 solveBallNodeOut1129 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1130 : ℕ := kernel_nat% (solveBallGroup 35 10)

/-- At the node `10` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1130 : solveBallRowsCheck 35 10 solveBallTab1130 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1130 : ℕ :=
  kernel_nat% (solveBallBlock 35 10 solveBallTab1130)

/-- At the node `10` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1130 :
    solveBallOutputCheck 35 10 solveBallTab1130 solveBallNodeOut1130 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1131 : ℕ := kernel_nat% (solveBallGroup 35 11)

/-- At the node `11` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1131 : solveBallRowsCheck 35 11 solveBallTab1131 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1131 : ℕ :=
  kernel_nat% (solveBallBlock 35 11 solveBallTab1131)

/-- At the node `11` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1131 :
    solveBallOutputCheck 35 11 solveBallTab1131 solveBallNodeOut1131 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1132 : ℕ := kernel_nat% (solveBallGroup 35 12)

/-- At the node `12` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1132 : solveBallRowsCheck 35 12 solveBallTab1132 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1132 : ℕ :=
  kernel_nat% (solveBallBlock 35 12 solveBallTab1132)

/-- At the node `12` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1132 :
    solveBallOutputCheck 35 12 solveBallTab1132 solveBallNodeOut1132 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1133 : ℕ := kernel_nat% (solveBallGroup 35 13)

/-- At the node `13` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1133 : solveBallRowsCheck 35 13 solveBallTab1133 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1133 : ℕ :=
  kernel_nat% (solveBallBlock 35 13 solveBallTab1133)

/-- At the node `13` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1133 :
    solveBallOutputCheck 35 13 solveBallTab1133 solveBallNodeOut1133 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1134 : ℕ := kernel_nat% (solveBallGroup 35 14)

/-- At the node `14` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1134 : solveBallRowsCheck 35 14 solveBallTab1134 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1134 : ℕ :=
  kernel_nat% (solveBallBlock 35 14 solveBallTab1134)

/-- At the node `14` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1134 :
    solveBallOutputCheck 35 14 solveBallTab1134 solveBallNodeOut1134 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `35`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1135 : ℕ := kernel_nat% (solveBallGroup 35 15)

/-- At the node `15` of the panel `35` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1135 : solveBallRowsCheck 35 15 solveBallTab1135 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `35` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1135 : ℕ :=
  kernel_nat% (solveBallBlock 35 15 solveBallTab1135)

/-- At the node `15` of the panel `35` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1135 :
    solveBallOutputCheck 35 15 solveBallTab1135 solveBallNodeOut1135 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
