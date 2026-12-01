/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes135

/-!
# The nodes 24 to 31 of the panel 36 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `36`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `135` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 36 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1176 : ℕ := kernel_nat% (solveBallGroup 36 24)

/-- At the node `24` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1176 : solveBallRowsCheck 36 24 solveBallTab1176 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1176 : ℕ :=
  kernel_nat% (solveBallBlock 36 24 solveBallTab1176)

/-- At the node `24` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1176 :
    solveBallOutputCheck 36 24 solveBallTab1176 solveBallNodeOut1176 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1177 : ℕ := kernel_nat% (solveBallGroup 36 25)

/-- At the node `25` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1177 : solveBallRowsCheck 36 25 solveBallTab1177 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1177 : ℕ :=
  kernel_nat% (solveBallBlock 36 25 solveBallTab1177)

/-- At the node `25` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1177 :
    solveBallOutputCheck 36 25 solveBallTab1177 solveBallNodeOut1177 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1178 : ℕ := kernel_nat% (solveBallGroup 36 26)

/-- At the node `26` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1178 : solveBallRowsCheck 36 26 solveBallTab1178 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1178 : ℕ :=
  kernel_nat% (solveBallBlock 36 26 solveBallTab1178)

/-- At the node `26` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1178 :
    solveBallOutputCheck 36 26 solveBallTab1178 solveBallNodeOut1178 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1179 : ℕ := kernel_nat% (solveBallGroup 36 27)

/-- At the node `27` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1179 : solveBallRowsCheck 36 27 solveBallTab1179 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1179 : ℕ :=
  kernel_nat% (solveBallBlock 36 27 solveBallTab1179)

/-- At the node `27` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1179 :
    solveBallOutputCheck 36 27 solveBallTab1179 solveBallNodeOut1179 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1180 : ℕ := kernel_nat% (solveBallGroup 36 28)

/-- At the node `28` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1180 : solveBallRowsCheck 36 28 solveBallTab1180 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1180 : ℕ :=
  kernel_nat% (solveBallBlock 36 28 solveBallTab1180)

/-- At the node `28` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1180 :
    solveBallOutputCheck 36 28 solveBallTab1180 solveBallNodeOut1180 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1181 : ℕ := kernel_nat% (solveBallGroup 36 29)

/-- At the node `29` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1181 : solveBallRowsCheck 36 29 solveBallTab1181 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1181 : ℕ :=
  kernel_nat% (solveBallBlock 36 29 solveBallTab1181)

/-- At the node `29` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1181 :
    solveBallOutputCheck 36 29 solveBallTab1181 solveBallNodeOut1181 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1182 : ℕ := kernel_nat% (solveBallGroup 36 30)

/-- At the node `30` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1182 : solveBallRowsCheck 36 30 solveBallTab1182 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1182 : ℕ :=
  kernel_nat% (solveBallBlock 36 30 solveBallTab1182)

/-- At the node `30` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1182 :
    solveBallOutputCheck 36 30 solveBallTab1182 solveBallNodeOut1182 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `36`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1183 : ℕ := kernel_nat% (solveBallGroup 36 31)

/-- At the node `31` of the panel `36` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1183 : solveBallRowsCheck 36 31 solveBallTab1183 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `36` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1183 : ℕ :=
  kernel_nat% (solveBallBlock 36 31 solveBallTab1183)

/-- At the node `31` of the panel `36` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1183 :
    solveBallOutputCheck 36 31 solveBallTab1183 solveBallNodeOut1183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
