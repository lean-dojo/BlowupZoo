/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes121

/-!
# The nodes 8 to 15 of the panel 33 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `121` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 33 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1064 : ℕ := kernel_nat% (solveBallGroup 33 8)

/-- At the node `8` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1064 : solveBallRowsCheck 33 8 solveBallTab1064 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1064 : ℕ :=
  kernel_nat% (solveBallBlock 33 8 solveBallTab1064)

/-- At the node `8` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1064 :
    solveBallOutputCheck 33 8 solveBallTab1064 solveBallNodeOut1064 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1065 : ℕ := kernel_nat% (solveBallGroup 33 9)

/-- At the node `9` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1065 : solveBallRowsCheck 33 9 solveBallTab1065 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1065 : ℕ :=
  kernel_nat% (solveBallBlock 33 9 solveBallTab1065)

/-- At the node `9` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1065 :
    solveBallOutputCheck 33 9 solveBallTab1065 solveBallNodeOut1065 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1066 : ℕ := kernel_nat% (solveBallGroup 33 10)

/-- At the node `10` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1066 : solveBallRowsCheck 33 10 solveBallTab1066 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1066 : ℕ :=
  kernel_nat% (solveBallBlock 33 10 solveBallTab1066)

/-- At the node `10` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1066 :
    solveBallOutputCheck 33 10 solveBallTab1066 solveBallNodeOut1066 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1067 : ℕ := kernel_nat% (solveBallGroup 33 11)

/-- At the node `11` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1067 : solveBallRowsCheck 33 11 solveBallTab1067 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1067 : ℕ :=
  kernel_nat% (solveBallBlock 33 11 solveBallTab1067)

/-- At the node `11` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1067 :
    solveBallOutputCheck 33 11 solveBallTab1067 solveBallNodeOut1067 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1068 : ℕ := kernel_nat% (solveBallGroup 33 12)

/-- At the node `12` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1068 : solveBallRowsCheck 33 12 solveBallTab1068 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1068 : ℕ :=
  kernel_nat% (solveBallBlock 33 12 solveBallTab1068)

/-- At the node `12` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1068 :
    solveBallOutputCheck 33 12 solveBallTab1068 solveBallNodeOut1068 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1069 : ℕ := kernel_nat% (solveBallGroup 33 13)

/-- At the node `13` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1069 : solveBallRowsCheck 33 13 solveBallTab1069 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1069 : ℕ :=
  kernel_nat% (solveBallBlock 33 13 solveBallTab1069)

/-- At the node `13` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1069 :
    solveBallOutputCheck 33 13 solveBallTab1069 solveBallNodeOut1069 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1070 : ℕ := kernel_nat% (solveBallGroup 33 14)

/-- At the node `14` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1070 : solveBallRowsCheck 33 14 solveBallTab1070 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1070 : ℕ :=
  kernel_nat% (solveBallBlock 33 14 solveBallTab1070)

/-- At the node `14` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1070 :
    solveBallOutputCheck 33 14 solveBallTab1070 solveBallNodeOut1070 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1071 : ℕ := kernel_nat% (solveBallGroup 33 15)

/-- At the node `15` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1071 : solveBallRowsCheck 33 15 solveBallTab1071 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1071 : ℕ :=
  kernel_nat% (solveBallBlock 33 15 solveBallTab1071)

/-- At the node `15` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1071 :
    solveBallOutputCheck 33 15 solveBallTab1071 solveBallNodeOut1071 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
