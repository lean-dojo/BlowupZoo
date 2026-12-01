/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes25

/-!
# The nodes 8 to 15 of the panel 9 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `9`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `25` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 9 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `8` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab296 : ℕ := kernel_nat% (solveBallGroup 9 8)

/-- At the node `8` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node296 : solveBallRowsCheck 9 8 solveBallTab296 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut296 : ℕ :=
  kernel_nat% (solveBallBlock 9 8 solveBallTab296)

/-- At the node `8` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node296 :
    solveBallOutputCheck 9 8 solveBallTab296 solveBallNodeOut296 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab297 : ℕ := kernel_nat% (solveBallGroup 9 9)

/-- At the node `9` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node297 : solveBallRowsCheck 9 9 solveBallTab297 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut297 : ℕ :=
  kernel_nat% (solveBallBlock 9 9 solveBallTab297)

/-- At the node `9` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node297 :
    solveBallOutputCheck 9 9 solveBallTab297 solveBallNodeOut297 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab298 : ℕ := kernel_nat% (solveBallGroup 9 10)

/-- At the node `10` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node298 : solveBallRowsCheck 9 10 solveBallTab298 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut298 : ℕ :=
  kernel_nat% (solveBallBlock 9 10 solveBallTab298)

/-- At the node `10` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node298 :
    solveBallOutputCheck 9 10 solveBallTab298 solveBallNodeOut298 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab299 : ℕ := kernel_nat% (solveBallGroup 9 11)

/-- At the node `11` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node299 : solveBallRowsCheck 9 11 solveBallTab299 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut299 : ℕ :=
  kernel_nat% (solveBallBlock 9 11 solveBallTab299)

/-- At the node `11` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node299 :
    solveBallOutputCheck 9 11 solveBallTab299 solveBallNodeOut299 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab300 : ℕ := kernel_nat% (solveBallGroup 9 12)

/-- At the node `12` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node300 : solveBallRowsCheck 9 12 solveBallTab300 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut300 : ℕ :=
  kernel_nat% (solveBallBlock 9 12 solveBallTab300)

/-- At the node `12` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node300 :
    solveBallOutputCheck 9 12 solveBallTab300 solveBallNodeOut300 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab301 : ℕ := kernel_nat% (solveBallGroup 9 13)

/-- At the node `13` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node301 : solveBallRowsCheck 9 13 solveBallTab301 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut301 : ℕ :=
  kernel_nat% (solveBallBlock 9 13 solveBallTab301)

/-- At the node `13` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node301 :
    solveBallOutputCheck 9 13 solveBallTab301 solveBallNodeOut301 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab302 : ℕ := kernel_nat% (solveBallGroup 9 14)

/-- At the node `14` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node302 : solveBallRowsCheck 9 14 solveBallTab302 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut302 : ℕ :=
  kernel_nat% (solveBallBlock 9 14 solveBallTab302)

/-- At the node `14` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node302 :
    solveBallOutputCheck 9 14 solveBallTab302 solveBallNodeOut302 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `9`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab303 : ℕ := kernel_nat% (solveBallGroup 9 15)

/-- At the node `15` of the panel `9` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node303 : solveBallRowsCheck 9 15 solveBallTab303 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `9` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut303 : ℕ :=
  kernel_nat% (solveBallBlock 9 15 solveBallTab303)

/-- At the node `15` of the panel `9` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node303 :
    solveBallOutputCheck 9 15 solveBallTab303 solveBallNodeOut303 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
