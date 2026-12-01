/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes75

/-!
# The nodes 24 to 31 of the panel 21 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `21`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `75` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 21 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab696 : ℕ := kernel_nat% (solveBallGroup 21 24)

/-- At the node `24` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node696 : solveBallRowsCheck 21 24 solveBallTab696 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut696 : ℕ :=
  kernel_nat% (solveBallBlock 21 24 solveBallTab696)

/-- At the node `24` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node696 :
    solveBallOutputCheck 21 24 solveBallTab696 solveBallNodeOut696 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab697 : ℕ := kernel_nat% (solveBallGroup 21 25)

/-- At the node `25` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node697 : solveBallRowsCheck 21 25 solveBallTab697 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut697 : ℕ :=
  kernel_nat% (solveBallBlock 21 25 solveBallTab697)

/-- At the node `25` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node697 :
    solveBallOutputCheck 21 25 solveBallTab697 solveBallNodeOut697 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab698 : ℕ := kernel_nat% (solveBallGroup 21 26)

/-- At the node `26` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node698 : solveBallRowsCheck 21 26 solveBallTab698 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut698 : ℕ :=
  kernel_nat% (solveBallBlock 21 26 solveBallTab698)

/-- At the node `26` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node698 :
    solveBallOutputCheck 21 26 solveBallTab698 solveBallNodeOut698 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab699 : ℕ := kernel_nat% (solveBallGroup 21 27)

/-- At the node `27` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node699 : solveBallRowsCheck 21 27 solveBallTab699 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut699 : ℕ :=
  kernel_nat% (solveBallBlock 21 27 solveBallTab699)

/-- At the node `27` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node699 :
    solveBallOutputCheck 21 27 solveBallTab699 solveBallNodeOut699 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab700 : ℕ := kernel_nat% (solveBallGroup 21 28)

/-- At the node `28` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node700 : solveBallRowsCheck 21 28 solveBallTab700 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut700 : ℕ :=
  kernel_nat% (solveBallBlock 21 28 solveBallTab700)

/-- At the node `28` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node700 :
    solveBallOutputCheck 21 28 solveBallTab700 solveBallNodeOut700 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab701 : ℕ := kernel_nat% (solveBallGroup 21 29)

/-- At the node `29` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node701 : solveBallRowsCheck 21 29 solveBallTab701 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut701 : ℕ :=
  kernel_nat% (solveBallBlock 21 29 solveBallTab701)

/-- At the node `29` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node701 :
    solveBallOutputCheck 21 29 solveBallTab701 solveBallNodeOut701 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab702 : ℕ := kernel_nat% (solveBallGroup 21 30)

/-- At the node `30` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node702 : solveBallRowsCheck 21 30 solveBallTab702 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut702 : ℕ :=
  kernel_nat% (solveBallBlock 21 30 solveBallTab702)

/-- At the node `30` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node702 :
    solveBallOutputCheck 21 30 solveBallTab702 solveBallNodeOut702 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `21`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab703 : ℕ := kernel_nat% (solveBallGroup 21 31)

/-- At the node `31` of the panel `21` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node703 : solveBallRowsCheck 21 31 solveBallTab703 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `21` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut703 : ℕ :=
  kernel_nat% (solveBallBlock 21 31 solveBallTab703)

/-- At the node `31` of the panel `21` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node703 :
    solveBallOutputCheck 21 31 solveBallTab703 solveBallNodeOut703 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
