/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 16 to 23 of the panel 0 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `0`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.

## Main results

For each node `n = 32 · 0 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab16 : ℕ := kernel_nat% (solveBallGroup 0 16)

/-- At the node `16` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node16 : solveBallRowsCheck 0 16 solveBallTab16 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut16 : ℕ :=
  kernel_nat% (solveBallBlock 0 16 solveBallTab16)

/-- At the node `16` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node16 :
    solveBallOutputCheck 0 16 solveBallTab16 solveBallNodeOut16 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab17 : ℕ := kernel_nat% (solveBallGroup 0 17)

/-- At the node `17` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node17 : solveBallRowsCheck 0 17 solveBallTab17 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut17 : ℕ :=
  kernel_nat% (solveBallBlock 0 17 solveBallTab17)

/-- At the node `17` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node17 :
    solveBallOutputCheck 0 17 solveBallTab17 solveBallNodeOut17 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab18 : ℕ := kernel_nat% (solveBallGroup 0 18)

/-- At the node `18` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node18 : solveBallRowsCheck 0 18 solveBallTab18 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut18 : ℕ :=
  kernel_nat% (solveBallBlock 0 18 solveBallTab18)

/-- At the node `18` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node18 :
    solveBallOutputCheck 0 18 solveBallTab18 solveBallNodeOut18 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab19 : ℕ := kernel_nat% (solveBallGroup 0 19)

/-- At the node `19` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node19 : solveBallRowsCheck 0 19 solveBallTab19 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut19 : ℕ :=
  kernel_nat% (solveBallBlock 0 19 solveBallTab19)

/-- At the node `19` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node19 :
    solveBallOutputCheck 0 19 solveBallTab19 solveBallNodeOut19 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab20 : ℕ := kernel_nat% (solveBallGroup 0 20)

/-- At the node `20` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node20 : solveBallRowsCheck 0 20 solveBallTab20 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut20 : ℕ :=
  kernel_nat% (solveBallBlock 0 20 solveBallTab20)

/-- At the node `20` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node20 :
    solveBallOutputCheck 0 20 solveBallTab20 solveBallNodeOut20 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab21 : ℕ := kernel_nat% (solveBallGroup 0 21)

/-- At the node `21` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node21 : solveBallRowsCheck 0 21 solveBallTab21 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut21 : ℕ :=
  kernel_nat% (solveBallBlock 0 21 solveBallTab21)

/-- At the node `21` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node21 :
    solveBallOutputCheck 0 21 solveBallTab21 solveBallNodeOut21 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab22 : ℕ := kernel_nat% (solveBallGroup 0 22)

/-- At the node `22` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node22 : solveBallRowsCheck 0 22 solveBallTab22 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut22 : ℕ :=
  kernel_nat% (solveBallBlock 0 22 solveBallTab22)

/-- At the node `22` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node22 :
    solveBallOutputCheck 0 22 solveBallTab22 solveBallNodeOut22 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab23 : ℕ := kernel_nat% (solveBallGroup 0 23)

/-- At the node `23` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node23 : solveBallRowsCheck 0 23 solveBallTab23 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut23 : ℕ :=
  kernel_nat% (solveBallBlock 0 23 solveBallTab23)

/-- At the node `23` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node23 :
    solveBallOutputCheck 0 23 solveBallTab23 solveBallNodeOut23 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
