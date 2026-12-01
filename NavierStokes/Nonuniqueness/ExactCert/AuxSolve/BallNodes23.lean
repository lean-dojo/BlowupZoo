/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes11

/-!
# The nodes 24 to 31 of the panel 5 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `5`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `11` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 5 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab184 : ℕ := kernel_nat% (solveBallGroup 5 24)

/-- At the node `24` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node184 : solveBallRowsCheck 5 24 solveBallTab184 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut184 : ℕ :=
  kernel_nat% (solveBallBlock 5 24 solveBallTab184)

/-- At the node `24` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node184 :
    solveBallOutputCheck 5 24 solveBallTab184 solveBallNodeOut184 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab185 : ℕ := kernel_nat% (solveBallGroup 5 25)

/-- At the node `25` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node185 : solveBallRowsCheck 5 25 solveBallTab185 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut185 : ℕ :=
  kernel_nat% (solveBallBlock 5 25 solveBallTab185)

/-- At the node `25` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node185 :
    solveBallOutputCheck 5 25 solveBallTab185 solveBallNodeOut185 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab186 : ℕ := kernel_nat% (solveBallGroup 5 26)

/-- At the node `26` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node186 : solveBallRowsCheck 5 26 solveBallTab186 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut186 : ℕ :=
  kernel_nat% (solveBallBlock 5 26 solveBallTab186)

/-- At the node `26` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node186 :
    solveBallOutputCheck 5 26 solveBallTab186 solveBallNodeOut186 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab187 : ℕ := kernel_nat% (solveBallGroup 5 27)

/-- At the node `27` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node187 : solveBallRowsCheck 5 27 solveBallTab187 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut187 : ℕ :=
  kernel_nat% (solveBallBlock 5 27 solveBallTab187)

/-- At the node `27` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node187 :
    solveBallOutputCheck 5 27 solveBallTab187 solveBallNodeOut187 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab188 : ℕ := kernel_nat% (solveBallGroup 5 28)

/-- At the node `28` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node188 : solveBallRowsCheck 5 28 solveBallTab188 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut188 : ℕ :=
  kernel_nat% (solveBallBlock 5 28 solveBallTab188)

/-- At the node `28` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node188 :
    solveBallOutputCheck 5 28 solveBallTab188 solveBallNodeOut188 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab189 : ℕ := kernel_nat% (solveBallGroup 5 29)

/-- At the node `29` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node189 : solveBallRowsCheck 5 29 solveBallTab189 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut189 : ℕ :=
  kernel_nat% (solveBallBlock 5 29 solveBallTab189)

/-- At the node `29` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node189 :
    solveBallOutputCheck 5 29 solveBallTab189 solveBallNodeOut189 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab190 : ℕ := kernel_nat% (solveBallGroup 5 30)

/-- At the node `30` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node190 : solveBallRowsCheck 5 30 solveBallTab190 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut190 : ℕ :=
  kernel_nat% (solveBallBlock 5 30 solveBallTab190)

/-- At the node `30` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node190 :
    solveBallOutputCheck 5 30 solveBallTab190 solveBallNodeOut190 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab191 : ℕ := kernel_nat% (solveBallGroup 5 31)

/-- At the node `31` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node191 : solveBallRowsCheck 5 31 solveBallTab191 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut191 : ℕ :=
  kernel_nat% (solveBallBlock 5 31 solveBallTab191)

/-- At the node `31` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node191 :
    solveBallOutputCheck 5 31 solveBallTab191 solveBallNodeOut191 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
