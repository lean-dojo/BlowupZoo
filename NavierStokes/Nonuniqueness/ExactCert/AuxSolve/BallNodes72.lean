/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes60

/-!
# The nodes 0 to 7 of the panel 18 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `18`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `60` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 18 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab576 : ℕ := kernel_nat% (solveBallGroup 18 0)

/-- At the node `0` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node576 : solveBallRowsCheck 18 0 solveBallTab576 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut576 : ℕ :=
  kernel_nat% (solveBallBlock 18 0 solveBallTab576)

/-- At the node `0` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node576 :
    solveBallOutputCheck 18 0 solveBallTab576 solveBallNodeOut576 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab577 : ℕ := kernel_nat% (solveBallGroup 18 1)

/-- At the node `1` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node577 : solveBallRowsCheck 18 1 solveBallTab577 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut577 : ℕ :=
  kernel_nat% (solveBallBlock 18 1 solveBallTab577)

/-- At the node `1` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node577 :
    solveBallOutputCheck 18 1 solveBallTab577 solveBallNodeOut577 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab578 : ℕ := kernel_nat% (solveBallGroup 18 2)

/-- At the node `2` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node578 : solveBallRowsCheck 18 2 solveBallTab578 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut578 : ℕ :=
  kernel_nat% (solveBallBlock 18 2 solveBallTab578)

/-- At the node `2` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node578 :
    solveBallOutputCheck 18 2 solveBallTab578 solveBallNodeOut578 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab579 : ℕ := kernel_nat% (solveBallGroup 18 3)

/-- At the node `3` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node579 : solveBallRowsCheck 18 3 solveBallTab579 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut579 : ℕ :=
  kernel_nat% (solveBallBlock 18 3 solveBallTab579)

/-- At the node `3` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node579 :
    solveBallOutputCheck 18 3 solveBallTab579 solveBallNodeOut579 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab580 : ℕ := kernel_nat% (solveBallGroup 18 4)

/-- At the node `4` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node580 : solveBallRowsCheck 18 4 solveBallTab580 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut580 : ℕ :=
  kernel_nat% (solveBallBlock 18 4 solveBallTab580)

/-- At the node `4` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node580 :
    solveBallOutputCheck 18 4 solveBallTab580 solveBallNodeOut580 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab581 : ℕ := kernel_nat% (solveBallGroup 18 5)

/-- At the node `5` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node581 : solveBallRowsCheck 18 5 solveBallTab581 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut581 : ℕ :=
  kernel_nat% (solveBallBlock 18 5 solveBallTab581)

/-- At the node `5` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node581 :
    solveBallOutputCheck 18 5 solveBallTab581 solveBallNodeOut581 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab582 : ℕ := kernel_nat% (solveBallGroup 18 6)

/-- At the node `6` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node582 : solveBallRowsCheck 18 6 solveBallTab582 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut582 : ℕ :=
  kernel_nat% (solveBallBlock 18 6 solveBallTab582)

/-- At the node `6` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node582 :
    solveBallOutputCheck 18 6 solveBallTab582 solveBallNodeOut582 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `18`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab583 : ℕ := kernel_nat% (solveBallGroup 18 7)

/-- At the node `7` of the panel `18` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node583 : solveBallRowsCheck 18 7 solveBallTab583 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `18` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut583 : ℕ :=
  kernel_nat% (solveBallBlock 18 7 solveBallTab583)

/-- At the node `7` of the panel `18` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node583 :
    solveBallOutputCheck 18 7 solveBallTab583 solveBallNodeOut583 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
