/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes91

/-!
# The nodes 24 to 31 of the panel 25 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `25`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `91` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 25 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab824 : ℕ := kernel_nat% (solveBallGroup 25 24)

/-- At the node `24` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node824 : solveBallRowsCheck 25 24 solveBallTab824 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut824 : ℕ :=
  kernel_nat% (solveBallBlock 25 24 solveBallTab824)

/-- At the node `24` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node824 :
    solveBallOutputCheck 25 24 solveBallTab824 solveBallNodeOut824 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab825 : ℕ := kernel_nat% (solveBallGroup 25 25)

/-- At the node `25` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node825 : solveBallRowsCheck 25 25 solveBallTab825 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut825 : ℕ :=
  kernel_nat% (solveBallBlock 25 25 solveBallTab825)

/-- At the node `25` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node825 :
    solveBallOutputCheck 25 25 solveBallTab825 solveBallNodeOut825 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab826 : ℕ := kernel_nat% (solveBallGroup 25 26)

/-- At the node `26` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node826 : solveBallRowsCheck 25 26 solveBallTab826 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut826 : ℕ :=
  kernel_nat% (solveBallBlock 25 26 solveBallTab826)

/-- At the node `26` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node826 :
    solveBallOutputCheck 25 26 solveBallTab826 solveBallNodeOut826 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab827 : ℕ := kernel_nat% (solveBallGroup 25 27)

/-- At the node `27` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node827 : solveBallRowsCheck 25 27 solveBallTab827 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut827 : ℕ :=
  kernel_nat% (solveBallBlock 25 27 solveBallTab827)

/-- At the node `27` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node827 :
    solveBallOutputCheck 25 27 solveBallTab827 solveBallNodeOut827 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab828 : ℕ := kernel_nat% (solveBallGroup 25 28)

/-- At the node `28` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node828 : solveBallRowsCheck 25 28 solveBallTab828 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut828 : ℕ :=
  kernel_nat% (solveBallBlock 25 28 solveBallTab828)

/-- At the node `28` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node828 :
    solveBallOutputCheck 25 28 solveBallTab828 solveBallNodeOut828 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab829 : ℕ := kernel_nat% (solveBallGroup 25 29)

/-- At the node `29` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node829 : solveBallRowsCheck 25 29 solveBallTab829 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut829 : ℕ :=
  kernel_nat% (solveBallBlock 25 29 solveBallTab829)

/-- At the node `29` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node829 :
    solveBallOutputCheck 25 29 solveBallTab829 solveBallNodeOut829 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab830 : ℕ := kernel_nat% (solveBallGroup 25 30)

/-- At the node `30` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node830 : solveBallRowsCheck 25 30 solveBallTab830 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut830 : ℕ :=
  kernel_nat% (solveBallBlock 25 30 solveBallTab830)

/-- At the node `30` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node830 :
    solveBallOutputCheck 25 30 solveBallTab830 solveBallNodeOut830 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab831 : ℕ := kernel_nat% (solveBallGroup 25 31)

/-- At the node `31` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node831 : solveBallRowsCheck 25 31 solveBallTab831 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut831 : ℕ :=
  kernel_nat% (solveBallBlock 25 31 solveBallTab831)

/-- At the node `31` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node831 :
    solveBallOutputCheck 25 31 solveBallTab831 solveBallNodeOut831 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
