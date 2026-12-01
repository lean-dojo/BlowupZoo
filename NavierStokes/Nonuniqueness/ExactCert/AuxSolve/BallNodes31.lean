/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes19

/-!
# The nodes 24 to 31 of the panel 7 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `7`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `19` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 7 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab248 : ℕ := kernel_nat% (solveBallGroup 7 24)

/-- At the node `24` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node248 : solveBallRowsCheck 7 24 solveBallTab248 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut248 : ℕ :=
  kernel_nat% (solveBallBlock 7 24 solveBallTab248)

/-- At the node `24` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node248 :
    solveBallOutputCheck 7 24 solveBallTab248 solveBallNodeOut248 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab249 : ℕ := kernel_nat% (solveBallGroup 7 25)

/-- At the node `25` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node249 : solveBallRowsCheck 7 25 solveBallTab249 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut249 : ℕ :=
  kernel_nat% (solveBallBlock 7 25 solveBallTab249)

/-- At the node `25` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node249 :
    solveBallOutputCheck 7 25 solveBallTab249 solveBallNodeOut249 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab250 : ℕ := kernel_nat% (solveBallGroup 7 26)

/-- At the node `26` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node250 : solveBallRowsCheck 7 26 solveBallTab250 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut250 : ℕ :=
  kernel_nat% (solveBallBlock 7 26 solveBallTab250)

/-- At the node `26` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node250 :
    solveBallOutputCheck 7 26 solveBallTab250 solveBallNodeOut250 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab251 : ℕ := kernel_nat% (solveBallGroup 7 27)

/-- At the node `27` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node251 : solveBallRowsCheck 7 27 solveBallTab251 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut251 : ℕ :=
  kernel_nat% (solveBallBlock 7 27 solveBallTab251)

/-- At the node `27` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node251 :
    solveBallOutputCheck 7 27 solveBallTab251 solveBallNodeOut251 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab252 : ℕ := kernel_nat% (solveBallGroup 7 28)

/-- At the node `28` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node252 : solveBallRowsCheck 7 28 solveBallTab252 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut252 : ℕ :=
  kernel_nat% (solveBallBlock 7 28 solveBallTab252)

/-- At the node `28` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node252 :
    solveBallOutputCheck 7 28 solveBallTab252 solveBallNodeOut252 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab253 : ℕ := kernel_nat% (solveBallGroup 7 29)

/-- At the node `29` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node253 : solveBallRowsCheck 7 29 solveBallTab253 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut253 : ℕ :=
  kernel_nat% (solveBallBlock 7 29 solveBallTab253)

/-- At the node `29` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node253 :
    solveBallOutputCheck 7 29 solveBallTab253 solveBallNodeOut253 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab254 : ℕ := kernel_nat% (solveBallGroup 7 30)

/-- At the node `30` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node254 : solveBallRowsCheck 7 30 solveBallTab254 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut254 : ℕ :=
  kernel_nat% (solveBallBlock 7 30 solveBallTab254)

/-- At the node `30` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node254 :
    solveBallOutputCheck 7 30 solveBallTab254 solveBallNodeOut254 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `7`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab255 : ℕ := kernel_nat% (solveBallGroup 7 31)

/-- At the node `31` of the panel `7` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node255 : solveBallRowsCheck 7 31 solveBallTab255 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `7` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut255 : ℕ :=
  kernel_nat% (solveBallBlock 7 31 solveBallTab255)

/-- At the node `31` of the panel `7` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node255 :
    solveBallOutputCheck 7 31 solveBallTab255 solveBallNodeOut255 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
