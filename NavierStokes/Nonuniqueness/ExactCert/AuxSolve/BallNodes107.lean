/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes95

/-!
# The nodes 24 to 31 of the panel 26 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `26`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `95` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 26 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab856 : ℕ := kernel_nat% (solveBallGroup 26 24)

/-- At the node `24` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node856 : solveBallRowsCheck 26 24 solveBallTab856 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut856 : ℕ :=
  kernel_nat% (solveBallBlock 26 24 solveBallTab856)

/-- At the node `24` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node856 :
    solveBallOutputCheck 26 24 solveBallTab856 solveBallNodeOut856 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab857 : ℕ := kernel_nat% (solveBallGroup 26 25)

/-- At the node `25` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node857 : solveBallRowsCheck 26 25 solveBallTab857 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut857 : ℕ :=
  kernel_nat% (solveBallBlock 26 25 solveBallTab857)

/-- At the node `25` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node857 :
    solveBallOutputCheck 26 25 solveBallTab857 solveBallNodeOut857 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab858 : ℕ := kernel_nat% (solveBallGroup 26 26)

/-- At the node `26` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node858 : solveBallRowsCheck 26 26 solveBallTab858 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut858 : ℕ :=
  kernel_nat% (solveBallBlock 26 26 solveBallTab858)

/-- At the node `26` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node858 :
    solveBallOutputCheck 26 26 solveBallTab858 solveBallNodeOut858 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab859 : ℕ := kernel_nat% (solveBallGroup 26 27)

/-- At the node `27` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node859 : solveBallRowsCheck 26 27 solveBallTab859 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut859 : ℕ :=
  kernel_nat% (solveBallBlock 26 27 solveBallTab859)

/-- At the node `27` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node859 :
    solveBallOutputCheck 26 27 solveBallTab859 solveBallNodeOut859 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab860 : ℕ := kernel_nat% (solveBallGroup 26 28)

/-- At the node `28` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node860 : solveBallRowsCheck 26 28 solveBallTab860 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut860 : ℕ :=
  kernel_nat% (solveBallBlock 26 28 solveBallTab860)

/-- At the node `28` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node860 :
    solveBallOutputCheck 26 28 solveBallTab860 solveBallNodeOut860 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab861 : ℕ := kernel_nat% (solveBallGroup 26 29)

/-- At the node `29` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node861 : solveBallRowsCheck 26 29 solveBallTab861 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut861 : ℕ :=
  kernel_nat% (solveBallBlock 26 29 solveBallTab861)

/-- At the node `29` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node861 :
    solveBallOutputCheck 26 29 solveBallTab861 solveBallNodeOut861 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab862 : ℕ := kernel_nat% (solveBallGroup 26 30)

/-- At the node `30` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node862 : solveBallRowsCheck 26 30 solveBallTab862 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut862 : ℕ :=
  kernel_nat% (solveBallBlock 26 30 solveBallTab862)

/-- At the node `30` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node862 :
    solveBallOutputCheck 26 30 solveBallTab862 solveBallNodeOut862 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab863 : ℕ := kernel_nat% (solveBallGroup 26 31)

/-- At the node `31` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node863 : solveBallRowsCheck 26 31 solveBallTab863 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut863 : ℕ :=
  kernel_nat% (solveBallBlock 26 31 solveBallTab863)

/-- At the node `31` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node863 :
    solveBallOutputCheck 26 31 solveBallTab863 solveBallNodeOut863 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
