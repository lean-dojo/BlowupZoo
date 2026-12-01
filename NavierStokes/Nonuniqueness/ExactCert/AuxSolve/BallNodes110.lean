/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes98

/-!
# The nodes 16 to 23 of the panel 27 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `27`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `98` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 27 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab880 : ℕ := kernel_nat% (solveBallGroup 27 16)

/-- At the node `16` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node880 : solveBallRowsCheck 27 16 solveBallTab880 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut880 : ℕ :=
  kernel_nat% (solveBallBlock 27 16 solveBallTab880)

/-- At the node `16` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node880 :
    solveBallOutputCheck 27 16 solveBallTab880 solveBallNodeOut880 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab881 : ℕ := kernel_nat% (solveBallGroup 27 17)

/-- At the node `17` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node881 : solveBallRowsCheck 27 17 solveBallTab881 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut881 : ℕ :=
  kernel_nat% (solveBallBlock 27 17 solveBallTab881)

/-- At the node `17` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node881 :
    solveBallOutputCheck 27 17 solveBallTab881 solveBallNodeOut881 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab882 : ℕ := kernel_nat% (solveBallGroup 27 18)

/-- At the node `18` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node882 : solveBallRowsCheck 27 18 solveBallTab882 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut882 : ℕ :=
  kernel_nat% (solveBallBlock 27 18 solveBallTab882)

/-- At the node `18` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node882 :
    solveBallOutputCheck 27 18 solveBallTab882 solveBallNodeOut882 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab883 : ℕ := kernel_nat% (solveBallGroup 27 19)

/-- At the node `19` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node883 : solveBallRowsCheck 27 19 solveBallTab883 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut883 : ℕ :=
  kernel_nat% (solveBallBlock 27 19 solveBallTab883)

/-- At the node `19` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node883 :
    solveBallOutputCheck 27 19 solveBallTab883 solveBallNodeOut883 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab884 : ℕ := kernel_nat% (solveBallGroup 27 20)

/-- At the node `20` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node884 : solveBallRowsCheck 27 20 solveBallTab884 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut884 : ℕ :=
  kernel_nat% (solveBallBlock 27 20 solveBallTab884)

/-- At the node `20` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node884 :
    solveBallOutputCheck 27 20 solveBallTab884 solveBallNodeOut884 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab885 : ℕ := kernel_nat% (solveBallGroup 27 21)

/-- At the node `21` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node885 : solveBallRowsCheck 27 21 solveBallTab885 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut885 : ℕ :=
  kernel_nat% (solveBallBlock 27 21 solveBallTab885)

/-- At the node `21` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node885 :
    solveBallOutputCheck 27 21 solveBallTab885 solveBallNodeOut885 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab886 : ℕ := kernel_nat% (solveBallGroup 27 22)

/-- At the node `22` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node886 : solveBallRowsCheck 27 22 solveBallTab886 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut886 : ℕ :=
  kernel_nat% (solveBallBlock 27 22 solveBallTab886)

/-- At the node `22` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node886 :
    solveBallOutputCheck 27 22 solveBallTab886 solveBallNodeOut886 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab887 : ℕ := kernel_nat% (solveBallGroup 27 23)

/-- At the node `23` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node887 : solveBallRowsCheck 27 23 solveBallTab887 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut887 : ℕ :=
  kernel_nat% (solveBallBlock 27 23 solveBallTab887)

/-- At the node `23` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node887 :
    solveBallOutputCheck 27 23 solveBallTab887 solveBallNodeOut887 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
