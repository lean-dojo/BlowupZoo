/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes6

/-!
# The nodes 16 to 23 of the panel 4 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `4`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `6` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 4 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab144 : ℕ := kernel_nat% (solveBallGroup 4 16)

/-- At the node `16` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node144 : solveBallRowsCheck 4 16 solveBallTab144 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut144 : ℕ :=
  kernel_nat% (solveBallBlock 4 16 solveBallTab144)

/-- At the node `16` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node144 :
    solveBallOutputCheck 4 16 solveBallTab144 solveBallNodeOut144 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab145 : ℕ := kernel_nat% (solveBallGroup 4 17)

/-- At the node `17` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node145 : solveBallRowsCheck 4 17 solveBallTab145 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut145 : ℕ :=
  kernel_nat% (solveBallBlock 4 17 solveBallTab145)

/-- At the node `17` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node145 :
    solveBallOutputCheck 4 17 solveBallTab145 solveBallNodeOut145 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab146 : ℕ := kernel_nat% (solveBallGroup 4 18)

/-- At the node `18` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node146 : solveBallRowsCheck 4 18 solveBallTab146 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut146 : ℕ :=
  kernel_nat% (solveBallBlock 4 18 solveBallTab146)

/-- At the node `18` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node146 :
    solveBallOutputCheck 4 18 solveBallTab146 solveBallNodeOut146 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab147 : ℕ := kernel_nat% (solveBallGroup 4 19)

/-- At the node `19` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node147 : solveBallRowsCheck 4 19 solveBallTab147 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut147 : ℕ :=
  kernel_nat% (solveBallBlock 4 19 solveBallTab147)

/-- At the node `19` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node147 :
    solveBallOutputCheck 4 19 solveBallTab147 solveBallNodeOut147 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab148 : ℕ := kernel_nat% (solveBallGroup 4 20)

/-- At the node `20` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node148 : solveBallRowsCheck 4 20 solveBallTab148 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut148 : ℕ :=
  kernel_nat% (solveBallBlock 4 20 solveBallTab148)

/-- At the node `20` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node148 :
    solveBallOutputCheck 4 20 solveBallTab148 solveBallNodeOut148 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab149 : ℕ := kernel_nat% (solveBallGroup 4 21)

/-- At the node `21` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node149 : solveBallRowsCheck 4 21 solveBallTab149 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut149 : ℕ :=
  kernel_nat% (solveBallBlock 4 21 solveBallTab149)

/-- At the node `21` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node149 :
    solveBallOutputCheck 4 21 solveBallTab149 solveBallNodeOut149 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab150 : ℕ := kernel_nat% (solveBallGroup 4 22)

/-- At the node `22` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node150 : solveBallRowsCheck 4 22 solveBallTab150 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut150 : ℕ :=
  kernel_nat% (solveBallBlock 4 22 solveBallTab150)

/-- At the node `22` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node150 :
    solveBallOutputCheck 4 22 solveBallTab150 solveBallNodeOut150 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `4`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab151 : ℕ := kernel_nat% (solveBallGroup 4 23)

/-- At the node `23` of the panel `4` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node151 : solveBallRowsCheck 4 23 solveBallTab151 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `4` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut151 : ℕ :=
  kernel_nat% (solveBallBlock 4 23 solveBallTab151)

/-- At the node `23` of the panel `4` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node151 :
    solveBallOutputCheck 4 23 solveBallTab151 solveBallNodeOut151 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
