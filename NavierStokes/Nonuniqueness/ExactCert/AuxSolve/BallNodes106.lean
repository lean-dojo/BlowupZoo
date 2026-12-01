/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes94

/-!
# The nodes 16 to 23 of the panel 26 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
panel `26`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `94` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 26 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab848 : ℕ := kernel_nat% (solveBallGroup 26 16)

/-- At the node `16` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node848 : solveBallRowsCheck 26 16 solveBallTab848 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut848 : ℕ :=
  kernel_nat% (solveBallBlock 26 16 solveBallTab848)

/-- At the node `16` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node848 :
    solveBallOutputCheck 26 16 solveBallTab848 solveBallNodeOut848 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab849 : ℕ := kernel_nat% (solveBallGroup 26 17)

/-- At the node `17` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node849 : solveBallRowsCheck 26 17 solveBallTab849 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut849 : ℕ :=
  kernel_nat% (solveBallBlock 26 17 solveBallTab849)

/-- At the node `17` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node849 :
    solveBallOutputCheck 26 17 solveBallTab849 solveBallNodeOut849 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab850 : ℕ := kernel_nat% (solveBallGroup 26 18)

/-- At the node `18` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node850 : solveBallRowsCheck 26 18 solveBallTab850 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut850 : ℕ :=
  kernel_nat% (solveBallBlock 26 18 solveBallTab850)

/-- At the node `18` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node850 :
    solveBallOutputCheck 26 18 solveBallTab850 solveBallNodeOut850 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab851 : ℕ := kernel_nat% (solveBallGroup 26 19)

/-- At the node `19` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node851 : solveBallRowsCheck 26 19 solveBallTab851 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut851 : ℕ :=
  kernel_nat% (solveBallBlock 26 19 solveBallTab851)

/-- At the node `19` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node851 :
    solveBallOutputCheck 26 19 solveBallTab851 solveBallNodeOut851 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab852 : ℕ := kernel_nat% (solveBallGroup 26 20)

/-- At the node `20` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node852 : solveBallRowsCheck 26 20 solveBallTab852 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut852 : ℕ :=
  kernel_nat% (solveBallBlock 26 20 solveBallTab852)

/-- At the node `20` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node852 :
    solveBallOutputCheck 26 20 solveBallTab852 solveBallNodeOut852 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab853 : ℕ := kernel_nat% (solveBallGroup 26 21)

/-- At the node `21` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node853 : solveBallRowsCheck 26 21 solveBallTab853 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut853 : ℕ :=
  kernel_nat% (solveBallBlock 26 21 solveBallTab853)

/-- At the node `21` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node853 :
    solveBallOutputCheck 26 21 solveBallTab853 solveBallNodeOut853 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab854 : ℕ := kernel_nat% (solveBallGroup 26 22)

/-- At the node `22` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node854 : solveBallRowsCheck 26 22 solveBallTab854 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut854 : ℕ :=
  kernel_nat% (solveBallBlock 26 22 solveBallTab854)

/-- At the node `22` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node854 :
    solveBallOutputCheck 26 22 solveBallTab854 solveBallNodeOut854 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab855 : ℕ := kernel_nat% (solveBallGroup 26 23)

/-- At the node `23` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node855 : solveBallRowsCheck 26 23 solveBallTab855 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut855 : ℕ :=
  kernel_nat% (solveBallBlock 26 23 solveBallTab855)

/-- At the node `23` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node855 :
    solveBallOutputCheck 26 23 solveBallTab855 solveBallNodeOut855 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
