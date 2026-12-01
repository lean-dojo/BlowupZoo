/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 24 to 31 of the panel 2 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `2`?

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

For each node `n = 32 · 2 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab88 : ℕ := kernel_nat% (solveBallGroup 2 24)

/-- At the node `24` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node88 : solveBallRowsCheck 2 24 solveBallTab88 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut88 : ℕ :=
  kernel_nat% (solveBallBlock 2 24 solveBallTab88)

/-- At the node `24` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node88 :
    solveBallOutputCheck 2 24 solveBallTab88 solveBallNodeOut88 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab89 : ℕ := kernel_nat% (solveBallGroup 2 25)

/-- At the node `25` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node89 : solveBallRowsCheck 2 25 solveBallTab89 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut89 : ℕ :=
  kernel_nat% (solveBallBlock 2 25 solveBallTab89)

/-- At the node `25` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node89 :
    solveBallOutputCheck 2 25 solveBallTab89 solveBallNodeOut89 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab90 : ℕ := kernel_nat% (solveBallGroup 2 26)

/-- At the node `26` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node90 : solveBallRowsCheck 2 26 solveBallTab90 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut90 : ℕ :=
  kernel_nat% (solveBallBlock 2 26 solveBallTab90)

/-- At the node `26` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node90 :
    solveBallOutputCheck 2 26 solveBallTab90 solveBallNodeOut90 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab91 : ℕ := kernel_nat% (solveBallGroup 2 27)

/-- At the node `27` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node91 : solveBallRowsCheck 2 27 solveBallTab91 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut91 : ℕ :=
  kernel_nat% (solveBallBlock 2 27 solveBallTab91)

/-- At the node `27` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node91 :
    solveBallOutputCheck 2 27 solveBallTab91 solveBallNodeOut91 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab92 : ℕ := kernel_nat% (solveBallGroup 2 28)

/-- At the node `28` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node92 : solveBallRowsCheck 2 28 solveBallTab92 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut92 : ℕ :=
  kernel_nat% (solveBallBlock 2 28 solveBallTab92)

/-- At the node `28` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node92 :
    solveBallOutputCheck 2 28 solveBallTab92 solveBallNodeOut92 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab93 : ℕ := kernel_nat% (solveBallGroup 2 29)

/-- At the node `29` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node93 : solveBallRowsCheck 2 29 solveBallTab93 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut93 : ℕ :=
  kernel_nat% (solveBallBlock 2 29 solveBallTab93)

/-- At the node `29` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node93 :
    solveBallOutputCheck 2 29 solveBallTab93 solveBallNodeOut93 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab94 : ℕ := kernel_nat% (solveBallGroup 2 30)

/-- At the node `30` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node94 : solveBallRowsCheck 2 30 solveBallTab94 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut94 : ℕ :=
  kernel_nat% (solveBallBlock 2 30 solveBallTab94)

/-- At the node `30` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node94 :
    solveBallOutputCheck 2 30 solveBallTab94 solveBallNodeOut94 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `2`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab95 : ℕ := kernel_nat% (solveBallGroup 2 31)

/-- At the node `31` of the panel `2` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node95 : solveBallRowsCheck 2 31 solveBallTab95 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `2` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut95 : ℕ :=
  kernel_nat% (solveBallBlock 2 31 solveBallTab95)

/-- At the node `31` of the panel `2` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node95 :
    solveBallOutputCheck 2 31 solveBallTab95 solveBallNodeOut95 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
