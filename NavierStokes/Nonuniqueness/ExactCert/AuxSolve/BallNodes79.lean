/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes67

/-!
# The nodes 24 to 31 of the panel 19 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `19`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `67` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 19 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab632 : ℕ := kernel_nat% (solveBallGroup 19 24)

/-- At the node `24` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node632 : solveBallRowsCheck 19 24 solveBallTab632 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut632 : ℕ :=
  kernel_nat% (solveBallBlock 19 24 solveBallTab632)

/-- At the node `24` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node632 :
    solveBallOutputCheck 19 24 solveBallTab632 solveBallNodeOut632 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab633 : ℕ := kernel_nat% (solveBallGroup 19 25)

/-- At the node `25` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node633 : solveBallRowsCheck 19 25 solveBallTab633 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut633 : ℕ :=
  kernel_nat% (solveBallBlock 19 25 solveBallTab633)

/-- At the node `25` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node633 :
    solveBallOutputCheck 19 25 solveBallTab633 solveBallNodeOut633 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab634 : ℕ := kernel_nat% (solveBallGroup 19 26)

/-- At the node `26` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node634 : solveBallRowsCheck 19 26 solveBallTab634 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut634 : ℕ :=
  kernel_nat% (solveBallBlock 19 26 solveBallTab634)

/-- At the node `26` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node634 :
    solveBallOutputCheck 19 26 solveBallTab634 solveBallNodeOut634 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab635 : ℕ := kernel_nat% (solveBallGroup 19 27)

/-- At the node `27` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node635 : solveBallRowsCheck 19 27 solveBallTab635 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut635 : ℕ :=
  kernel_nat% (solveBallBlock 19 27 solveBallTab635)

/-- At the node `27` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node635 :
    solveBallOutputCheck 19 27 solveBallTab635 solveBallNodeOut635 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab636 : ℕ := kernel_nat% (solveBallGroup 19 28)

/-- At the node `28` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node636 : solveBallRowsCheck 19 28 solveBallTab636 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut636 : ℕ :=
  kernel_nat% (solveBallBlock 19 28 solveBallTab636)

/-- At the node `28` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node636 :
    solveBallOutputCheck 19 28 solveBallTab636 solveBallNodeOut636 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab637 : ℕ := kernel_nat% (solveBallGroup 19 29)

/-- At the node `29` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node637 : solveBallRowsCheck 19 29 solveBallTab637 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut637 : ℕ :=
  kernel_nat% (solveBallBlock 19 29 solveBallTab637)

/-- At the node `29` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node637 :
    solveBallOutputCheck 19 29 solveBallTab637 solveBallNodeOut637 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab638 : ℕ := kernel_nat% (solveBallGroup 19 30)

/-- At the node `30` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node638 : solveBallRowsCheck 19 30 solveBallTab638 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut638 : ℕ :=
  kernel_nat% (solveBallBlock 19 30 solveBallTab638)

/-- At the node `30` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node638 :
    solveBallOutputCheck 19 30 solveBallTab638 solveBallNodeOut638 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `19`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab639 : ℕ := kernel_nat% (solveBallGroup 19 31)

/-- At the node `31` of the panel `19` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node639 : solveBallRowsCheck 19 31 solveBallTab639 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `19` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut639 : ℕ :=
  kernel_nat% (solveBallBlock 19 31 solveBallTab639)

/-- At the node `31` of the panel `19` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node639 :
    solveBallOutputCheck 19 31 solveBallTab639 solveBallNodeOut639 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
