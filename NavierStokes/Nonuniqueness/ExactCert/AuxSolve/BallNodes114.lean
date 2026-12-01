/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes102

/-!
# The nodes 16 to 23 of the panel 28 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `28`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `102` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 28 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab912 : ℕ := kernel_nat% (solveBallGroup 28 16)

/-- At the node `16` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node912 : solveBallRowsCheck 28 16 solveBallTab912 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut912 : ℕ :=
  kernel_nat% (solveBallBlock 28 16 solveBallTab912)

/-- At the node `16` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node912 :
    solveBallOutputCheck 28 16 solveBallTab912 solveBallNodeOut912 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab913 : ℕ := kernel_nat% (solveBallGroup 28 17)

/-- At the node `17` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node913 : solveBallRowsCheck 28 17 solveBallTab913 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut913 : ℕ :=
  kernel_nat% (solveBallBlock 28 17 solveBallTab913)

/-- At the node `17` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node913 :
    solveBallOutputCheck 28 17 solveBallTab913 solveBallNodeOut913 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab914 : ℕ := kernel_nat% (solveBallGroup 28 18)

/-- At the node `18` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node914 : solveBallRowsCheck 28 18 solveBallTab914 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut914 : ℕ :=
  kernel_nat% (solveBallBlock 28 18 solveBallTab914)

/-- At the node `18` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node914 :
    solveBallOutputCheck 28 18 solveBallTab914 solveBallNodeOut914 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab915 : ℕ := kernel_nat% (solveBallGroup 28 19)

/-- At the node `19` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node915 : solveBallRowsCheck 28 19 solveBallTab915 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut915 : ℕ :=
  kernel_nat% (solveBallBlock 28 19 solveBallTab915)

/-- At the node `19` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node915 :
    solveBallOutputCheck 28 19 solveBallTab915 solveBallNodeOut915 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab916 : ℕ := kernel_nat% (solveBallGroup 28 20)

/-- At the node `20` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node916 : solveBallRowsCheck 28 20 solveBallTab916 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut916 : ℕ :=
  kernel_nat% (solveBallBlock 28 20 solveBallTab916)

/-- At the node `20` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node916 :
    solveBallOutputCheck 28 20 solveBallTab916 solveBallNodeOut916 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab917 : ℕ := kernel_nat% (solveBallGroup 28 21)

/-- At the node `21` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node917 : solveBallRowsCheck 28 21 solveBallTab917 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut917 : ℕ :=
  kernel_nat% (solveBallBlock 28 21 solveBallTab917)

/-- At the node `21` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node917 :
    solveBallOutputCheck 28 21 solveBallTab917 solveBallNodeOut917 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab918 : ℕ := kernel_nat% (solveBallGroup 28 22)

/-- At the node `22` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node918 : solveBallRowsCheck 28 22 solveBallTab918 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut918 : ℕ :=
  kernel_nat% (solveBallBlock 28 22 solveBallTab918)

/-- At the node `22` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node918 :
    solveBallOutputCheck 28 22 solveBallTab918 solveBallNodeOut918 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `28`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab919 : ℕ := kernel_nat% (solveBallGroup 28 23)

/-- At the node `23` of the panel `28` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node919 : solveBallRowsCheck 28 23 solveBallTab919 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `28` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut919 : ℕ :=
  kernel_nat% (solveBallBlock 28 23 solveBallTab919)

/-- At the node `23` of the panel `28` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node919 :
    solveBallOutputCheck 28 23 solveBallTab919 solveBallNodeOut919 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
