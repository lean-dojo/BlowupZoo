/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes32

/-!
# The nodes 0 to 7 of the panel 11 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `11`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `32` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 11 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `0` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab352 : ℕ := kernel_nat% (solveBallGroup 11 0)

/-- At the node `0` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node352 : solveBallRowsCheck 11 0 solveBallTab352 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut352 : ℕ :=
  kernel_nat% (solveBallBlock 11 0 solveBallTab352)

/-- At the node `0` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node352 :
    solveBallOutputCheck 11 0 solveBallTab352 solveBallNodeOut352 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab353 : ℕ := kernel_nat% (solveBallGroup 11 1)

/-- At the node `1` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node353 : solveBallRowsCheck 11 1 solveBallTab353 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut353 : ℕ :=
  kernel_nat% (solveBallBlock 11 1 solveBallTab353)

/-- At the node `1` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node353 :
    solveBallOutputCheck 11 1 solveBallTab353 solveBallNodeOut353 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab354 : ℕ := kernel_nat% (solveBallGroup 11 2)

/-- At the node `2` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node354 : solveBallRowsCheck 11 2 solveBallTab354 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut354 : ℕ :=
  kernel_nat% (solveBallBlock 11 2 solveBallTab354)

/-- At the node `2` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node354 :
    solveBallOutputCheck 11 2 solveBallTab354 solveBallNodeOut354 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab355 : ℕ := kernel_nat% (solveBallGroup 11 3)

/-- At the node `3` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node355 : solveBallRowsCheck 11 3 solveBallTab355 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut355 : ℕ :=
  kernel_nat% (solveBallBlock 11 3 solveBallTab355)

/-- At the node `3` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node355 :
    solveBallOutputCheck 11 3 solveBallTab355 solveBallNodeOut355 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab356 : ℕ := kernel_nat% (solveBallGroup 11 4)

/-- At the node `4` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node356 : solveBallRowsCheck 11 4 solveBallTab356 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut356 : ℕ :=
  kernel_nat% (solveBallBlock 11 4 solveBallTab356)

/-- At the node `4` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node356 :
    solveBallOutputCheck 11 4 solveBallTab356 solveBallNodeOut356 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab357 : ℕ := kernel_nat% (solveBallGroup 11 5)

/-- At the node `5` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node357 : solveBallRowsCheck 11 5 solveBallTab357 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut357 : ℕ :=
  kernel_nat% (solveBallBlock 11 5 solveBallTab357)

/-- At the node `5` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node357 :
    solveBallOutputCheck 11 5 solveBallTab357 solveBallNodeOut357 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab358 : ℕ := kernel_nat% (solveBallGroup 11 6)

/-- At the node `6` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node358 : solveBallRowsCheck 11 6 solveBallTab358 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut358 : ℕ :=
  kernel_nat% (solveBallBlock 11 6 solveBallTab358)

/-- At the node `6` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node358 :
    solveBallOutputCheck 11 6 solveBallTab358 solveBallNodeOut358 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `11`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab359 : ℕ := kernel_nat% (solveBallGroup 11 7)

/-- At the node `7` of the panel `11` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node359 : solveBallRowsCheck 11 7 solveBallTab359 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `11` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut359 : ℕ :=
  kernel_nat% (solveBallBlock 11 7 solveBallTab359)

/-- At the node `7` of the panel `11` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node359 :
    solveBallOutputCheck 11 7 solveBallTab359 solveBallNodeOut359 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
