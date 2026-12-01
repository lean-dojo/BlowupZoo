/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 24 to 31 of the panel 1 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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

For each node `n = 32 · 1 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab56 : ℕ := kernel_nat% (solveBallGroup 1 24)

/-- At the node `24` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node56 : solveBallRowsCheck 1 24 solveBallTab56 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut56 : ℕ :=
  kernel_nat% (solveBallBlock 1 24 solveBallTab56)

/-- At the node `24` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node56 :
    solveBallOutputCheck 1 24 solveBallTab56 solveBallNodeOut56 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab57 : ℕ := kernel_nat% (solveBallGroup 1 25)

/-- At the node `25` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node57 : solveBallRowsCheck 1 25 solveBallTab57 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut57 : ℕ :=
  kernel_nat% (solveBallBlock 1 25 solveBallTab57)

/-- At the node `25` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node57 :
    solveBallOutputCheck 1 25 solveBallTab57 solveBallNodeOut57 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab58 : ℕ := kernel_nat% (solveBallGroup 1 26)

/-- At the node `26` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node58 : solveBallRowsCheck 1 26 solveBallTab58 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut58 : ℕ :=
  kernel_nat% (solveBallBlock 1 26 solveBallTab58)

/-- At the node `26` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node58 :
    solveBallOutputCheck 1 26 solveBallTab58 solveBallNodeOut58 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab59 : ℕ := kernel_nat% (solveBallGroup 1 27)

/-- At the node `27` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node59 : solveBallRowsCheck 1 27 solveBallTab59 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut59 : ℕ :=
  kernel_nat% (solveBallBlock 1 27 solveBallTab59)

/-- At the node `27` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node59 :
    solveBallOutputCheck 1 27 solveBallTab59 solveBallNodeOut59 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab60 : ℕ := kernel_nat% (solveBallGroup 1 28)

/-- At the node `28` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node60 : solveBallRowsCheck 1 28 solveBallTab60 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut60 : ℕ :=
  kernel_nat% (solveBallBlock 1 28 solveBallTab60)

/-- At the node `28` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node60 :
    solveBallOutputCheck 1 28 solveBallTab60 solveBallNodeOut60 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab61 : ℕ := kernel_nat% (solveBallGroup 1 29)

/-- At the node `29` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node61 : solveBallRowsCheck 1 29 solveBallTab61 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut61 : ℕ :=
  kernel_nat% (solveBallBlock 1 29 solveBallTab61)

/-- At the node `29` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node61 :
    solveBallOutputCheck 1 29 solveBallTab61 solveBallNodeOut61 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab62 : ℕ := kernel_nat% (solveBallGroup 1 30)

/-- At the node `30` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node62 : solveBallRowsCheck 1 30 solveBallTab62 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut62 : ℕ :=
  kernel_nat% (solveBallBlock 1 30 solveBallTab62)

/-- At the node `30` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node62 :
    solveBallOutputCheck 1 30 solveBallTab62 solveBallNodeOut62 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `1`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab63 : ℕ := kernel_nat% (solveBallGroup 1 31)

/-- At the node `31` of the panel `1` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node63 : solveBallRowsCheck 1 31 solveBallTab63 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `1` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut63 : ℕ :=
  kernel_nat% (solveBallBlock 1 31 solveBallTab63)

/-- At the node `31` of the panel `1` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node63 :
    solveBallOutputCheck 1 31 solveBallTab63 solveBallNodeOut63 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
