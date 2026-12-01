/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes103

/-!
# The nodes 24 to 31 of the panel 28 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `28`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `103` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 28 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab920 : ℕ := kernel_nat% (solveBallGroup 28 24)

/-- At the node `24` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node920 : solveBallRowsCheck 28 24 solveBallTab920 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut920 : ℕ :=
  kernel_nat% (solveBallBlock 28 24 solveBallTab920)

/-- At the node `24` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node920 :
    solveBallOutputCheck 28 24 solveBallTab920 solveBallNodeOut920 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab921 : ℕ := kernel_nat% (solveBallGroup 28 25)

/-- At the node `25` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node921 : solveBallRowsCheck 28 25 solveBallTab921 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut921 : ℕ :=
  kernel_nat% (solveBallBlock 28 25 solveBallTab921)

/-- At the node `25` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node921 :
    solveBallOutputCheck 28 25 solveBallTab921 solveBallNodeOut921 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab922 : ℕ := kernel_nat% (solveBallGroup 28 26)

/-- At the node `26` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node922 : solveBallRowsCheck 28 26 solveBallTab922 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut922 : ℕ :=
  kernel_nat% (solveBallBlock 28 26 solveBallTab922)

/-- At the node `26` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node922 :
    solveBallOutputCheck 28 26 solveBallTab922 solveBallNodeOut922 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab923 : ℕ := kernel_nat% (solveBallGroup 28 27)

/-- At the node `27` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node923 : solveBallRowsCheck 28 27 solveBallTab923 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut923 : ℕ :=
  kernel_nat% (solveBallBlock 28 27 solveBallTab923)

/-- At the node `27` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node923 :
    solveBallOutputCheck 28 27 solveBallTab923 solveBallNodeOut923 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab924 : ℕ := kernel_nat% (solveBallGroup 28 28)

/-- At the node `28` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node924 : solveBallRowsCheck 28 28 solveBallTab924 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut924 : ℕ :=
  kernel_nat% (solveBallBlock 28 28 solveBallTab924)

/-- At the node `28` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node924 :
    solveBallOutputCheck 28 28 solveBallTab924 solveBallNodeOut924 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab925 : ℕ := kernel_nat% (solveBallGroup 28 29)

/-- At the node `29` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node925 : solveBallRowsCheck 28 29 solveBallTab925 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut925 : ℕ :=
  kernel_nat% (solveBallBlock 28 29 solveBallTab925)

/-- At the node `29` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node925 :
    solveBallOutputCheck 28 29 solveBallTab925 solveBallNodeOut925 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab926 : ℕ := kernel_nat% (solveBallGroup 28 30)

/-- At the node `30` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node926 : solveBallRowsCheck 28 30 solveBallTab926 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut926 : ℕ :=
  kernel_nat% (solveBallBlock 28 30 solveBallTab926)

/-- At the node `30` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node926 :
    solveBallOutputCheck 28 30 solveBallTab926 solveBallNodeOut926 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab927 : ℕ := kernel_nat% (solveBallGroup 28 31)

/-- At the node `31` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node927 : solveBallRowsCheck 28 31 solveBallTab927 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut927 : ℕ :=
  kernel_nat% (solveBallBlock 28 31 solveBallTab927)

/-- At the node `31` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node927 :
    solveBallOutputCheck 28 31 solveBallTab927 solveBallNodeOut927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
