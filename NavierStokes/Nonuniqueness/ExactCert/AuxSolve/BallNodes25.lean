/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes13

/-!
# The nodes 8 to 15 of the panel 6 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `6`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `13` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 6 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab200 : ℕ := kernel_nat% (solveBallGroup 6 8)

/-- At the node `8` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node200 : solveBallRowsCheck 6 8 solveBallTab200 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut200 : ℕ :=
  kernel_nat% (solveBallBlock 6 8 solveBallTab200)

/-- At the node `8` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node200 :
    solveBallOutputCheck 6 8 solveBallTab200 solveBallNodeOut200 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab201 : ℕ := kernel_nat% (solveBallGroup 6 9)

/-- At the node `9` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node201 : solveBallRowsCheck 6 9 solveBallTab201 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut201 : ℕ :=
  kernel_nat% (solveBallBlock 6 9 solveBallTab201)

/-- At the node `9` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node201 :
    solveBallOutputCheck 6 9 solveBallTab201 solveBallNodeOut201 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab202 : ℕ := kernel_nat% (solveBallGroup 6 10)

/-- At the node `10` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node202 : solveBallRowsCheck 6 10 solveBallTab202 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut202 : ℕ :=
  kernel_nat% (solveBallBlock 6 10 solveBallTab202)

/-- At the node `10` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node202 :
    solveBallOutputCheck 6 10 solveBallTab202 solveBallNodeOut202 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab203 : ℕ := kernel_nat% (solveBallGroup 6 11)

/-- At the node `11` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node203 : solveBallRowsCheck 6 11 solveBallTab203 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut203 : ℕ :=
  kernel_nat% (solveBallBlock 6 11 solveBallTab203)

/-- At the node `11` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node203 :
    solveBallOutputCheck 6 11 solveBallTab203 solveBallNodeOut203 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab204 : ℕ := kernel_nat% (solveBallGroup 6 12)

/-- At the node `12` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node204 : solveBallRowsCheck 6 12 solveBallTab204 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut204 : ℕ :=
  kernel_nat% (solveBallBlock 6 12 solveBallTab204)

/-- At the node `12` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node204 :
    solveBallOutputCheck 6 12 solveBallTab204 solveBallNodeOut204 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab205 : ℕ := kernel_nat% (solveBallGroup 6 13)

/-- At the node `13` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node205 : solveBallRowsCheck 6 13 solveBallTab205 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut205 : ℕ :=
  kernel_nat% (solveBallBlock 6 13 solveBallTab205)

/-- At the node `13` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node205 :
    solveBallOutputCheck 6 13 solveBallTab205 solveBallNodeOut205 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab206 : ℕ := kernel_nat% (solveBallGroup 6 14)

/-- At the node `14` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node206 : solveBallRowsCheck 6 14 solveBallTab206 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut206 : ℕ :=
  kernel_nat% (solveBallBlock 6 14 solveBallTab206)

/-- At the node `14` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node206 :
    solveBallOutputCheck 6 14 solveBallTab206 solveBallNodeOut206 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab207 : ℕ := kernel_nat% (solveBallGroup 6 15)

/-- At the node `15` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node207 : solveBallRowsCheck 6 15 solveBallTab207 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut207 : ℕ :=
  kernel_nat% (solveBallBlock 6 15 solveBallTab207)

/-- At the node `15` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node207 :
    solveBallOutputCheck 6 15 solveBallTab207 solveBallNodeOut207 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
