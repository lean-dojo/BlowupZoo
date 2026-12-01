/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 8 to 15 of the panel 1 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `1`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 1 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab40 : ℕ := kernel_nat% (solveBallGroup 1 8)

/-- At the node `8` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node40 : solveBallRowsCheck 1 8 solveBallTab40 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut40 : ℕ :=
  kernel_nat% (solveBallBlock 1 8 solveBallTab40)

/-- At the node `8` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node40 :
    solveBallOutputCheck 1 8 solveBallTab40 solveBallNodeOut40 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab41 : ℕ := kernel_nat% (solveBallGroup 1 9)

/-- At the node `9` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node41 : solveBallRowsCheck 1 9 solveBallTab41 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut41 : ℕ :=
  kernel_nat% (solveBallBlock 1 9 solveBallTab41)

/-- At the node `9` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node41 :
    solveBallOutputCheck 1 9 solveBallTab41 solveBallNodeOut41 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab42 : ℕ := kernel_nat% (solveBallGroup 1 10)

/-- At the node `10` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node42 : solveBallRowsCheck 1 10 solveBallTab42 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut42 : ℕ :=
  kernel_nat% (solveBallBlock 1 10 solveBallTab42)

/-- At the node `10` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node42 :
    solveBallOutputCheck 1 10 solveBallTab42 solveBallNodeOut42 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab43 : ℕ := kernel_nat% (solveBallGroup 1 11)

/-- At the node `11` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node43 : solveBallRowsCheck 1 11 solveBallTab43 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut43 : ℕ :=
  kernel_nat% (solveBallBlock 1 11 solveBallTab43)

/-- At the node `11` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node43 :
    solveBallOutputCheck 1 11 solveBallTab43 solveBallNodeOut43 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab44 : ℕ := kernel_nat% (solveBallGroup 1 12)

/-- At the node `12` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node44 : solveBallRowsCheck 1 12 solveBallTab44 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut44 : ℕ :=
  kernel_nat% (solveBallBlock 1 12 solveBallTab44)

/-- At the node `12` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node44 :
    solveBallOutputCheck 1 12 solveBallTab44 solveBallNodeOut44 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab45 : ℕ := kernel_nat% (solveBallGroup 1 13)

/-- At the node `13` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node45 : solveBallRowsCheck 1 13 solveBallTab45 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut45 : ℕ :=
  kernel_nat% (solveBallBlock 1 13 solveBallTab45)

/-- At the node `13` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node45 :
    solveBallOutputCheck 1 13 solveBallTab45 solveBallNodeOut45 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab46 : ℕ := kernel_nat% (solveBallGroup 1 14)

/-- At the node `14` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node46 : solveBallRowsCheck 1 14 solveBallTab46 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut46 : ℕ :=
  kernel_nat% (solveBallBlock 1 14 solveBallTab46)

/-- At the node `14` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node46 :
    solveBallOutputCheck 1 14 solveBallTab46 solveBallNodeOut46 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab47 : ℕ := kernel_nat% (solveBallGroup 1 15)

/-- At the node `15` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node47 : solveBallRowsCheck 1 15 solveBallTab47 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut47 : ℕ :=
  kernel_nat% (solveBallBlock 1 15 solveBallTab47)

/-- At the node `15` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node47 :
    solveBallOutputCheck 1 15 solveBallTab47 solveBallNodeOut47 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
