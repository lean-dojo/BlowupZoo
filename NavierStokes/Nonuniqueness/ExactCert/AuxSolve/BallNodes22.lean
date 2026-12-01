/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes10

/-!
# The nodes 16 to 23 of the panel 5 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `10` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 5 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab176 : ℕ := kernel_nat% (solveBallGroup 5 16)

/-- At the node `16` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node176 : solveBallRowsCheck 5 16 solveBallTab176 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut176 : ℕ :=
  kernel_nat% (solveBallBlock 5 16 solveBallTab176)

/-- At the node `16` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node176 :
    solveBallOutputCheck 5 16 solveBallTab176 solveBallNodeOut176 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab177 : ℕ := kernel_nat% (solveBallGroup 5 17)

/-- At the node `17` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node177 : solveBallRowsCheck 5 17 solveBallTab177 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut177 : ℕ :=
  kernel_nat% (solveBallBlock 5 17 solveBallTab177)

/-- At the node `17` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node177 :
    solveBallOutputCheck 5 17 solveBallTab177 solveBallNodeOut177 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab178 : ℕ := kernel_nat% (solveBallGroup 5 18)

/-- At the node `18` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node178 : solveBallRowsCheck 5 18 solveBallTab178 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut178 : ℕ :=
  kernel_nat% (solveBallBlock 5 18 solveBallTab178)

/-- At the node `18` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node178 :
    solveBallOutputCheck 5 18 solveBallTab178 solveBallNodeOut178 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab179 : ℕ := kernel_nat% (solveBallGroup 5 19)

/-- At the node `19` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node179 : solveBallRowsCheck 5 19 solveBallTab179 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut179 : ℕ :=
  kernel_nat% (solveBallBlock 5 19 solveBallTab179)

/-- At the node `19` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node179 :
    solveBallOutputCheck 5 19 solveBallTab179 solveBallNodeOut179 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab180 : ℕ := kernel_nat% (solveBallGroup 5 20)

/-- At the node `20` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node180 : solveBallRowsCheck 5 20 solveBallTab180 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut180 : ℕ :=
  kernel_nat% (solveBallBlock 5 20 solveBallTab180)

/-- At the node `20` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node180 :
    solveBallOutputCheck 5 20 solveBallTab180 solveBallNodeOut180 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab181 : ℕ := kernel_nat% (solveBallGroup 5 21)

/-- At the node `21` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node181 : solveBallRowsCheck 5 21 solveBallTab181 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut181 : ℕ :=
  kernel_nat% (solveBallBlock 5 21 solveBallTab181)

/-- At the node `21` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node181 :
    solveBallOutputCheck 5 21 solveBallTab181 solveBallNodeOut181 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab182 : ℕ := kernel_nat% (solveBallGroup 5 22)

/-- At the node `22` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node182 : solveBallRowsCheck 5 22 solveBallTab182 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut182 : ℕ :=
  kernel_nat% (solveBallBlock 5 22 solveBallTab182)

/-- At the node `22` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node182 :
    solveBallOutputCheck 5 22 solveBallTab182 solveBallNodeOut182 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `5`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab183 : ℕ := kernel_nat% (solveBallGroup 5 23)

/-- At the node `23` of the panel `5` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node183 : solveBallRowsCheck 5 23 solveBallTab183 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `5` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut183 : ℕ :=
  kernel_nat% (solveBallBlock 5 23 solveBallTab183)

/-- At the node `23` of the panel `5` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node183 :
    solveBallOutputCheck 5 23 solveBallTab183 solveBallNodeOut183 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
