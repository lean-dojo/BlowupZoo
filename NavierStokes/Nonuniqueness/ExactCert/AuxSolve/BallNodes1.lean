/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral

/-!
# The nodes 8 to 15 of the panel 0 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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

For each node `n = 32 · 0 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab8 : ℕ := kernel_nat% (solveBallGroup 0 8)

/-- At the node `8` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node8 : solveBallRowsCheck 0 8 solveBallTab8 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut8 : ℕ :=
  kernel_nat% (solveBallBlock 0 8 solveBallTab8)

/-- At the node `8` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node8 :
    solveBallOutputCheck 0 8 solveBallTab8 solveBallNodeOut8 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab9 : ℕ := kernel_nat% (solveBallGroup 0 9)

/-- At the node `9` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node9 : solveBallRowsCheck 0 9 solveBallTab9 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut9 : ℕ :=
  kernel_nat% (solveBallBlock 0 9 solveBallTab9)

/-- At the node `9` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node9 :
    solveBallOutputCheck 0 9 solveBallTab9 solveBallNodeOut9 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab10 : ℕ := kernel_nat% (solveBallGroup 0 10)

/-- At the node `10` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node10 : solveBallRowsCheck 0 10 solveBallTab10 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut10 : ℕ :=
  kernel_nat% (solveBallBlock 0 10 solveBallTab10)

/-- At the node `10` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node10 :
    solveBallOutputCheck 0 10 solveBallTab10 solveBallNodeOut10 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab11 : ℕ := kernel_nat% (solveBallGroup 0 11)

/-- At the node `11` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node11 : solveBallRowsCheck 0 11 solveBallTab11 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut11 : ℕ :=
  kernel_nat% (solveBallBlock 0 11 solveBallTab11)

/-- At the node `11` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node11 :
    solveBallOutputCheck 0 11 solveBallTab11 solveBallNodeOut11 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab12 : ℕ := kernel_nat% (solveBallGroup 0 12)

/-- At the node `12` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node12 : solveBallRowsCheck 0 12 solveBallTab12 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut12 : ℕ :=
  kernel_nat% (solveBallBlock 0 12 solveBallTab12)

/-- At the node `12` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node12 :
    solveBallOutputCheck 0 12 solveBallTab12 solveBallNodeOut12 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab13 : ℕ := kernel_nat% (solveBallGroup 0 13)

/-- At the node `13` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node13 : solveBallRowsCheck 0 13 solveBallTab13 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut13 : ℕ :=
  kernel_nat% (solveBallBlock 0 13 solveBallTab13)

/-- At the node `13` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node13 :
    solveBallOutputCheck 0 13 solveBallTab13 solveBallNodeOut13 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab14 : ℕ := kernel_nat% (solveBallGroup 0 14)

/-- At the node `14` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node14 : solveBallRowsCheck 0 14 solveBallTab14 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut14 : ℕ :=
  kernel_nat% (solveBallBlock 0 14 solveBallTab14)

/-- At the node `14` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node14 :
    solveBallOutputCheck 0 14 solveBallTab14 solveBallNodeOut14 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `0`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab15 : ℕ := kernel_nat% (solveBallGroup 0 15)

/-- At the node `15` of the panel `0` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node15 : solveBallRowsCheck 0 15 solveBallTab15 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `0` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut15 : ℕ :=
  kernel_nat% (solveBallBlock 0 15 solveBallTab15)

/-- At the node `15` of the panel `0` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node15 :
    solveBallOutputCheck 0 15 solveBallTab15 solveBallNodeOut15 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
