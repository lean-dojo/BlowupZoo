/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes15

/-!
# The nodes 24 to 31 of the panel 6 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `6`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `15` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 6 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab216 : ℕ := kernel_nat% (solveBallGroup 6 24)

/-- At the node `24` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node216 : solveBallRowsCheck 6 24 solveBallTab216 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut216 : ℕ :=
  kernel_nat% (solveBallBlock 6 24 solveBallTab216)

/-- At the node `24` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node216 :
    solveBallOutputCheck 6 24 solveBallTab216 solveBallNodeOut216 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab217 : ℕ := kernel_nat% (solveBallGroup 6 25)

/-- At the node `25` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node217 : solveBallRowsCheck 6 25 solveBallTab217 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut217 : ℕ :=
  kernel_nat% (solveBallBlock 6 25 solveBallTab217)

/-- At the node `25` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node217 :
    solveBallOutputCheck 6 25 solveBallTab217 solveBallNodeOut217 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab218 : ℕ := kernel_nat% (solveBallGroup 6 26)

/-- At the node `26` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node218 : solveBallRowsCheck 6 26 solveBallTab218 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut218 : ℕ :=
  kernel_nat% (solveBallBlock 6 26 solveBallTab218)

/-- At the node `26` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node218 :
    solveBallOutputCheck 6 26 solveBallTab218 solveBallNodeOut218 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab219 : ℕ := kernel_nat% (solveBallGroup 6 27)

/-- At the node `27` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node219 : solveBallRowsCheck 6 27 solveBallTab219 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut219 : ℕ :=
  kernel_nat% (solveBallBlock 6 27 solveBallTab219)

/-- At the node `27` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node219 :
    solveBallOutputCheck 6 27 solveBallTab219 solveBallNodeOut219 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab220 : ℕ := kernel_nat% (solveBallGroup 6 28)

/-- At the node `28` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node220 : solveBallRowsCheck 6 28 solveBallTab220 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut220 : ℕ :=
  kernel_nat% (solveBallBlock 6 28 solveBallTab220)

/-- At the node `28` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node220 :
    solveBallOutputCheck 6 28 solveBallTab220 solveBallNodeOut220 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab221 : ℕ := kernel_nat% (solveBallGroup 6 29)

/-- At the node `29` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node221 : solveBallRowsCheck 6 29 solveBallTab221 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut221 : ℕ :=
  kernel_nat% (solveBallBlock 6 29 solveBallTab221)

/-- At the node `29` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node221 :
    solveBallOutputCheck 6 29 solveBallTab221 solveBallNodeOut221 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab222 : ℕ := kernel_nat% (solveBallGroup 6 30)

/-- At the node `30` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node222 : solveBallRowsCheck 6 30 solveBallTab222 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut222 : ℕ :=
  kernel_nat% (solveBallBlock 6 30 solveBallTab222)

/-- At the node `30` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node222 :
    solveBallOutputCheck 6 30 solveBallTab222 solveBallNodeOut222 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab223 : ℕ := kernel_nat% (solveBallGroup 6 31)

/-- At the node `31` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node223 : solveBallRowsCheck 6 31 solveBallTab223 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut223 : ℕ :=
  kernel_nat% (solveBallBlock 6 31 solveBallTab223)

/-- At the node `31` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node223 :
    solveBallOutputCheck 6 31 solveBallTab223 solveBallNodeOut223 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
