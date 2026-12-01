/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes20

/-!
# The nodes 0 to 7 of the panel 8 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `8`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `20` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 8 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab256 : ℕ := kernel_nat% (solveBallGroup 8 0)

/-- At the node `0` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node256 : solveBallRowsCheck 8 0 solveBallTab256 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut256 : ℕ :=
  kernel_nat% (solveBallBlock 8 0 solveBallTab256)

/-- At the node `0` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node256 :
    solveBallOutputCheck 8 0 solveBallTab256 solveBallNodeOut256 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab257 : ℕ := kernel_nat% (solveBallGroup 8 1)

/-- At the node `1` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node257 : solveBallRowsCheck 8 1 solveBallTab257 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut257 : ℕ :=
  kernel_nat% (solveBallBlock 8 1 solveBallTab257)

/-- At the node `1` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node257 :
    solveBallOutputCheck 8 1 solveBallTab257 solveBallNodeOut257 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab258 : ℕ := kernel_nat% (solveBallGroup 8 2)

/-- At the node `2` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node258 : solveBallRowsCheck 8 2 solveBallTab258 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut258 : ℕ :=
  kernel_nat% (solveBallBlock 8 2 solveBallTab258)

/-- At the node `2` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node258 :
    solveBallOutputCheck 8 2 solveBallTab258 solveBallNodeOut258 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab259 : ℕ := kernel_nat% (solveBallGroup 8 3)

/-- At the node `3` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node259 : solveBallRowsCheck 8 3 solveBallTab259 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut259 : ℕ :=
  kernel_nat% (solveBallBlock 8 3 solveBallTab259)

/-- At the node `3` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node259 :
    solveBallOutputCheck 8 3 solveBallTab259 solveBallNodeOut259 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab260 : ℕ := kernel_nat% (solveBallGroup 8 4)

/-- At the node `4` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node260 : solveBallRowsCheck 8 4 solveBallTab260 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut260 : ℕ :=
  kernel_nat% (solveBallBlock 8 4 solveBallTab260)

/-- At the node `4` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node260 :
    solveBallOutputCheck 8 4 solveBallTab260 solveBallNodeOut260 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab261 : ℕ := kernel_nat% (solveBallGroup 8 5)

/-- At the node `5` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node261 : solveBallRowsCheck 8 5 solveBallTab261 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut261 : ℕ :=
  kernel_nat% (solveBallBlock 8 5 solveBallTab261)

/-- At the node `5` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node261 :
    solveBallOutputCheck 8 5 solveBallTab261 solveBallNodeOut261 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab262 : ℕ := kernel_nat% (solveBallGroup 8 6)

/-- At the node `6` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node262 : solveBallRowsCheck 8 6 solveBallTab262 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut262 : ℕ :=
  kernel_nat% (solveBallBlock 8 6 solveBallTab262)

/-- At the node `6` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node262 :
    solveBallOutputCheck 8 6 solveBallTab262 solveBallNodeOut262 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `8`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab263 : ℕ := kernel_nat% (solveBallGroup 8 7)

/-- At the node `7` of the panel `8` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node263 : solveBallRowsCheck 8 7 solveBallTab263 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `8` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut263 : ℕ :=
  kernel_nat% (solveBallBlock 8 7 solveBallTab263)

/-- At the node `7` of the panel `8` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node263 :
    solveBallOutputCheck 8 7 solveBallTab263 solveBallNodeOut263 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
