/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes5

/-!
# The nodes 8 to 15 of the panel 4 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `4`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `5` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 4 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab136 : ℕ := kernel_nat% (solveBallGroup 4 8)

/-- At the node `8` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node136 : solveBallRowsCheck 4 8 solveBallTab136 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut136 : ℕ :=
  kernel_nat% (solveBallBlock 4 8 solveBallTab136)

/-- At the node `8` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node136 :
    solveBallOutputCheck 4 8 solveBallTab136 solveBallNodeOut136 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab137 : ℕ := kernel_nat% (solveBallGroup 4 9)

/-- At the node `9` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node137 : solveBallRowsCheck 4 9 solveBallTab137 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut137 : ℕ :=
  kernel_nat% (solveBallBlock 4 9 solveBallTab137)

/-- At the node `9` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node137 :
    solveBallOutputCheck 4 9 solveBallTab137 solveBallNodeOut137 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab138 : ℕ := kernel_nat% (solveBallGroup 4 10)

/-- At the node `10` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node138 : solveBallRowsCheck 4 10 solveBallTab138 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut138 : ℕ :=
  kernel_nat% (solveBallBlock 4 10 solveBallTab138)

/-- At the node `10` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node138 :
    solveBallOutputCheck 4 10 solveBallTab138 solveBallNodeOut138 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab139 : ℕ := kernel_nat% (solveBallGroup 4 11)

/-- At the node `11` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node139 : solveBallRowsCheck 4 11 solveBallTab139 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut139 : ℕ :=
  kernel_nat% (solveBallBlock 4 11 solveBallTab139)

/-- At the node `11` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node139 :
    solveBallOutputCheck 4 11 solveBallTab139 solveBallNodeOut139 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab140 : ℕ := kernel_nat% (solveBallGroup 4 12)

/-- At the node `12` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node140 : solveBallRowsCheck 4 12 solveBallTab140 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut140 : ℕ :=
  kernel_nat% (solveBallBlock 4 12 solveBallTab140)

/-- At the node `12` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node140 :
    solveBallOutputCheck 4 12 solveBallTab140 solveBallNodeOut140 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab141 : ℕ := kernel_nat% (solveBallGroup 4 13)

/-- At the node `13` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node141 : solveBallRowsCheck 4 13 solveBallTab141 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut141 : ℕ :=
  kernel_nat% (solveBallBlock 4 13 solveBallTab141)

/-- At the node `13` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node141 :
    solveBallOutputCheck 4 13 solveBallTab141 solveBallNodeOut141 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab142 : ℕ := kernel_nat% (solveBallGroup 4 14)

/-- At the node `14` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node142 : solveBallRowsCheck 4 14 solveBallTab142 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut142 : ℕ :=
  kernel_nat% (solveBallBlock 4 14 solveBallTab142)

/-- At the node `14` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node142 :
    solveBallOutputCheck 4 14 solveBallTab142 solveBallNodeOut142 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab143 : ℕ := kernel_nat% (solveBallGroup 4 15)

/-- At the node `15` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node143 : solveBallRowsCheck 4 15 solveBallTab143 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut143 : ℕ :=
  kernel_nat% (solveBallBlock 4 15 solveBallTab143)

/-- At the node `15` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node143 :
    solveBallOutputCheck 4 15 solveBallTab143 solveBallNodeOut143 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
