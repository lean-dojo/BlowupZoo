/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes123

/-!
# The nodes 24 to 31 of the panel 33 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `123` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 33 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1080 : ℕ := kernel_nat% (solveBallGroup 33 24)

/-- At the node `24` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1080 : solveBallRowsCheck 33 24 solveBallTab1080 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1080 : ℕ :=
  kernel_nat% (solveBallBlock 33 24 solveBallTab1080)

/-- At the node `24` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1080 :
    solveBallOutputCheck 33 24 solveBallTab1080 solveBallNodeOut1080 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1081 : ℕ := kernel_nat% (solveBallGroup 33 25)

/-- At the node `25` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1081 : solveBallRowsCheck 33 25 solveBallTab1081 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1081 : ℕ :=
  kernel_nat% (solveBallBlock 33 25 solveBallTab1081)

/-- At the node `25` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1081 :
    solveBallOutputCheck 33 25 solveBallTab1081 solveBallNodeOut1081 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1082 : ℕ := kernel_nat% (solveBallGroup 33 26)

/-- At the node `26` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1082 : solveBallRowsCheck 33 26 solveBallTab1082 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1082 : ℕ :=
  kernel_nat% (solveBallBlock 33 26 solveBallTab1082)

/-- At the node `26` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1082 :
    solveBallOutputCheck 33 26 solveBallTab1082 solveBallNodeOut1082 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1083 : ℕ := kernel_nat% (solveBallGroup 33 27)

/-- At the node `27` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1083 : solveBallRowsCheck 33 27 solveBallTab1083 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1083 : ℕ :=
  kernel_nat% (solveBallBlock 33 27 solveBallTab1083)

/-- At the node `27` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1083 :
    solveBallOutputCheck 33 27 solveBallTab1083 solveBallNodeOut1083 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1084 : ℕ := kernel_nat% (solveBallGroup 33 28)

/-- At the node `28` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1084 : solveBallRowsCheck 33 28 solveBallTab1084 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1084 : ℕ :=
  kernel_nat% (solveBallBlock 33 28 solveBallTab1084)

/-- At the node `28` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1084 :
    solveBallOutputCheck 33 28 solveBallTab1084 solveBallNodeOut1084 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1085 : ℕ := kernel_nat% (solveBallGroup 33 29)

/-- At the node `29` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1085 : solveBallRowsCheck 33 29 solveBallTab1085 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1085 : ℕ :=
  kernel_nat% (solveBallBlock 33 29 solveBallTab1085)

/-- At the node `29` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1085 :
    solveBallOutputCheck 33 29 solveBallTab1085 solveBallNodeOut1085 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1086 : ℕ := kernel_nat% (solveBallGroup 33 30)

/-- At the node `30` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1086 : solveBallRowsCheck 33 30 solveBallTab1086 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1086 : ℕ :=
  kernel_nat% (solveBallBlock 33 30 solveBallTab1086)

/-- At the node `30` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1086 :
    solveBallOutputCheck 33 30 solveBallTab1086 solveBallNodeOut1086 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `33`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1087 : ℕ := kernel_nat% (solveBallGroup 33 31)

/-- At the node `31` of the panel `33` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1087 : solveBallRowsCheck 33 31 solveBallTab1087 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `33` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1087 : ℕ :=
  kernel_nat% (solveBallBlock 33 31 solveBallTab1087)

/-- At the node `31` of the panel `33` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1087 :
    solveBallOutputCheck 33 31 solveBallTab1087 solveBallNodeOut1087 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
