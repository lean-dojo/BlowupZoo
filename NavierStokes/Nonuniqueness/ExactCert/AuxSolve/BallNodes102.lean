/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes90

/-!
# The nodes 16 to 23 of the panel 25 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `25`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `90` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 25 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab816 : ℕ := kernel_nat% (solveBallGroup 25 16)

/-- At the node `16` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node816 : solveBallRowsCheck 25 16 solveBallTab816 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut816 : ℕ :=
  kernel_nat% (solveBallBlock 25 16 solveBallTab816)

/-- At the node `16` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node816 :
    solveBallOutputCheck 25 16 solveBallTab816 solveBallNodeOut816 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab817 : ℕ := kernel_nat% (solveBallGroup 25 17)

/-- At the node `17` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node817 : solveBallRowsCheck 25 17 solveBallTab817 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut817 : ℕ :=
  kernel_nat% (solveBallBlock 25 17 solveBallTab817)

/-- At the node `17` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node817 :
    solveBallOutputCheck 25 17 solveBallTab817 solveBallNodeOut817 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab818 : ℕ := kernel_nat% (solveBallGroup 25 18)

/-- At the node `18` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node818 : solveBallRowsCheck 25 18 solveBallTab818 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut818 : ℕ :=
  kernel_nat% (solveBallBlock 25 18 solveBallTab818)

/-- At the node `18` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node818 :
    solveBallOutputCheck 25 18 solveBallTab818 solveBallNodeOut818 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab819 : ℕ := kernel_nat% (solveBallGroup 25 19)

/-- At the node `19` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node819 : solveBallRowsCheck 25 19 solveBallTab819 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut819 : ℕ :=
  kernel_nat% (solveBallBlock 25 19 solveBallTab819)

/-- At the node `19` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node819 :
    solveBallOutputCheck 25 19 solveBallTab819 solveBallNodeOut819 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab820 : ℕ := kernel_nat% (solveBallGroup 25 20)

/-- At the node `20` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node820 : solveBallRowsCheck 25 20 solveBallTab820 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut820 : ℕ :=
  kernel_nat% (solveBallBlock 25 20 solveBallTab820)

/-- At the node `20` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node820 :
    solveBallOutputCheck 25 20 solveBallTab820 solveBallNodeOut820 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab821 : ℕ := kernel_nat% (solveBallGroup 25 21)

/-- At the node `21` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node821 : solveBallRowsCheck 25 21 solveBallTab821 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut821 : ℕ :=
  kernel_nat% (solveBallBlock 25 21 solveBallTab821)

/-- At the node `21` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node821 :
    solveBallOutputCheck 25 21 solveBallTab821 solveBallNodeOut821 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab822 : ℕ := kernel_nat% (solveBallGroup 25 22)

/-- At the node `22` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node822 : solveBallRowsCheck 25 22 solveBallTab822 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut822 : ℕ :=
  kernel_nat% (solveBallBlock 25 22 solveBallTab822)

/-- At the node `22` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node822 :
    solveBallOutputCheck 25 22 solveBallTab822 solveBallNodeOut822 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `25`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab823 : ℕ := kernel_nat% (solveBallGroup 25 23)

/-- At the node `23` of the panel `25` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node823 : solveBallRowsCheck 25 23 solveBallTab823 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `25` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut823 : ℕ :=
  kernel_nat% (solveBallBlock 25 23 solveBallTab823)

/-- At the node `23` of the panel `25` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node823 :
    solveBallOutputCheck 25 23 solveBallTab823 solveBallNodeOut823 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
