/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes54

/-!
# The nodes 16 to 23 of the panel 16 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `16`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `54` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 16 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab528 : ℕ := kernel_nat% (solveBallGroup 16 16)

/-- At the node `16` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node528 : solveBallRowsCheck 16 16 solveBallTab528 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut528 : ℕ :=
  kernel_nat% (solveBallBlock 16 16 solveBallTab528)

/-- At the node `16` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node528 :
    solveBallOutputCheck 16 16 solveBallTab528 solveBallNodeOut528 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab529 : ℕ := kernel_nat% (solveBallGroup 16 17)

/-- At the node `17` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node529 : solveBallRowsCheck 16 17 solveBallTab529 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut529 : ℕ :=
  kernel_nat% (solveBallBlock 16 17 solveBallTab529)

/-- At the node `17` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node529 :
    solveBallOutputCheck 16 17 solveBallTab529 solveBallNodeOut529 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab530 : ℕ := kernel_nat% (solveBallGroup 16 18)

/-- At the node `18` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node530 : solveBallRowsCheck 16 18 solveBallTab530 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut530 : ℕ :=
  kernel_nat% (solveBallBlock 16 18 solveBallTab530)

/-- At the node `18` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node530 :
    solveBallOutputCheck 16 18 solveBallTab530 solveBallNodeOut530 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab531 : ℕ := kernel_nat% (solveBallGroup 16 19)

/-- At the node `19` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node531 : solveBallRowsCheck 16 19 solveBallTab531 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut531 : ℕ :=
  kernel_nat% (solveBallBlock 16 19 solveBallTab531)

/-- At the node `19` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node531 :
    solveBallOutputCheck 16 19 solveBallTab531 solveBallNodeOut531 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab532 : ℕ := kernel_nat% (solveBallGroup 16 20)

/-- At the node `20` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node532 : solveBallRowsCheck 16 20 solveBallTab532 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut532 : ℕ :=
  kernel_nat% (solveBallBlock 16 20 solveBallTab532)

/-- At the node `20` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node532 :
    solveBallOutputCheck 16 20 solveBallTab532 solveBallNodeOut532 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab533 : ℕ := kernel_nat% (solveBallGroup 16 21)

/-- At the node `21` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node533 : solveBallRowsCheck 16 21 solveBallTab533 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut533 : ℕ :=
  kernel_nat% (solveBallBlock 16 21 solveBallTab533)

/-- At the node `21` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node533 :
    solveBallOutputCheck 16 21 solveBallTab533 solveBallNodeOut533 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab534 : ℕ := kernel_nat% (solveBallGroup 16 22)

/-- At the node `22` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node534 : solveBallRowsCheck 16 22 solveBallTab534 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut534 : ℕ :=
  kernel_nat% (solveBallBlock 16 22 solveBallTab534)

/-- At the node `22` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node534 :
    solveBallOutputCheck 16 22 solveBallTab534 solveBallNodeOut534 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `16`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab535 : ℕ := kernel_nat% (solveBallGroup 16 23)

/-- At the node `23` of the panel `16` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node535 : solveBallRowsCheck 16 23 solveBallTab535 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `16` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut535 : ℕ :=
  kernel_nat% (solveBallBlock 16 23 solveBallTab535)

/-- At the node `23` of the panel `16` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node535 :
    solveBallOutputCheck 16 23 solveBallTab535 solveBallNodeOut535 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
