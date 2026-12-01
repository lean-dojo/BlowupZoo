/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes14

/-!
# The nodes 16 to 23 of the panel 6 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `14` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 6 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab208 : ℕ := kernel_nat% (solveBallGroup 6 16)

/-- At the node `16` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node208 : solveBallRowsCheck 6 16 solveBallTab208 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut208 : ℕ :=
  kernel_nat% (solveBallBlock 6 16 solveBallTab208)

/-- At the node `16` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node208 :
    solveBallOutputCheck 6 16 solveBallTab208 solveBallNodeOut208 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab209 : ℕ := kernel_nat% (solveBallGroup 6 17)

/-- At the node `17` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node209 : solveBallRowsCheck 6 17 solveBallTab209 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut209 : ℕ :=
  kernel_nat% (solveBallBlock 6 17 solveBallTab209)

/-- At the node `17` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node209 :
    solveBallOutputCheck 6 17 solveBallTab209 solveBallNodeOut209 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab210 : ℕ := kernel_nat% (solveBallGroup 6 18)

/-- At the node `18` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node210 : solveBallRowsCheck 6 18 solveBallTab210 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut210 : ℕ :=
  kernel_nat% (solveBallBlock 6 18 solveBallTab210)

/-- At the node `18` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node210 :
    solveBallOutputCheck 6 18 solveBallTab210 solveBallNodeOut210 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab211 : ℕ := kernel_nat% (solveBallGroup 6 19)

/-- At the node `19` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node211 : solveBallRowsCheck 6 19 solveBallTab211 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut211 : ℕ :=
  kernel_nat% (solveBallBlock 6 19 solveBallTab211)

/-- At the node `19` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node211 :
    solveBallOutputCheck 6 19 solveBallTab211 solveBallNodeOut211 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab212 : ℕ := kernel_nat% (solveBallGroup 6 20)

/-- At the node `20` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node212 : solveBallRowsCheck 6 20 solveBallTab212 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut212 : ℕ :=
  kernel_nat% (solveBallBlock 6 20 solveBallTab212)

/-- At the node `20` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node212 :
    solveBallOutputCheck 6 20 solveBallTab212 solveBallNodeOut212 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab213 : ℕ := kernel_nat% (solveBallGroup 6 21)

/-- At the node `21` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node213 : solveBallRowsCheck 6 21 solveBallTab213 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut213 : ℕ :=
  kernel_nat% (solveBallBlock 6 21 solveBallTab213)

/-- At the node `21` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node213 :
    solveBallOutputCheck 6 21 solveBallTab213 solveBallNodeOut213 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab214 : ℕ := kernel_nat% (solveBallGroup 6 22)

/-- At the node `22` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node214 : solveBallRowsCheck 6 22 solveBallTab214 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut214 : ℕ :=
  kernel_nat% (solveBallBlock 6 22 solveBallTab214)

/-- At the node `22` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node214 :
    solveBallOutputCheck 6 22 solveBallTab214 solveBallNodeOut214 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `6`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab215 : ℕ := kernel_nat% (solveBallGroup 6 23)

/-- At the node `23` of the panel `6` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node215 : solveBallRowsCheck 6 23 solveBallTab215 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `6` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut215 : ℕ :=
  kernel_nat% (solveBallBlock 6 23 solveBallTab215)

/-- At the node `23` of the panel `6` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node215 :
    solveBallOutputCheck 6 23 solveBallTab215 solveBallNodeOut215 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
