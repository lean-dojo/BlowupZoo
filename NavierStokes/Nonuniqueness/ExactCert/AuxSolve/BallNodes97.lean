/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes85

/-!
# The nodes 8 to 15 of the panel 24 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `24`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `85` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 24 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab776 : ℕ := kernel_nat% (solveBallGroup 24 8)

/-- At the node `8` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node776 : solveBallRowsCheck 24 8 solveBallTab776 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut776 : ℕ :=
  kernel_nat% (solveBallBlock 24 8 solveBallTab776)

/-- At the node `8` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node776 :
    solveBallOutputCheck 24 8 solveBallTab776 solveBallNodeOut776 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab777 : ℕ := kernel_nat% (solveBallGroup 24 9)

/-- At the node `9` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node777 : solveBallRowsCheck 24 9 solveBallTab777 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut777 : ℕ :=
  kernel_nat% (solveBallBlock 24 9 solveBallTab777)

/-- At the node `9` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node777 :
    solveBallOutputCheck 24 9 solveBallTab777 solveBallNodeOut777 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab778 : ℕ := kernel_nat% (solveBallGroup 24 10)

/-- At the node `10` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node778 : solveBallRowsCheck 24 10 solveBallTab778 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut778 : ℕ :=
  kernel_nat% (solveBallBlock 24 10 solveBallTab778)

/-- At the node `10` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node778 :
    solveBallOutputCheck 24 10 solveBallTab778 solveBallNodeOut778 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab779 : ℕ := kernel_nat% (solveBallGroup 24 11)

/-- At the node `11` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node779 : solveBallRowsCheck 24 11 solveBallTab779 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut779 : ℕ :=
  kernel_nat% (solveBallBlock 24 11 solveBallTab779)

/-- At the node `11` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node779 :
    solveBallOutputCheck 24 11 solveBallTab779 solveBallNodeOut779 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab780 : ℕ := kernel_nat% (solveBallGroup 24 12)

/-- At the node `12` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node780 : solveBallRowsCheck 24 12 solveBallTab780 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut780 : ℕ :=
  kernel_nat% (solveBallBlock 24 12 solveBallTab780)

/-- At the node `12` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node780 :
    solveBallOutputCheck 24 12 solveBallTab780 solveBallNodeOut780 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab781 : ℕ := kernel_nat% (solveBallGroup 24 13)

/-- At the node `13` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node781 : solveBallRowsCheck 24 13 solveBallTab781 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut781 : ℕ :=
  kernel_nat% (solveBallBlock 24 13 solveBallTab781)

/-- At the node `13` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node781 :
    solveBallOutputCheck 24 13 solveBallTab781 solveBallNodeOut781 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab782 : ℕ := kernel_nat% (solveBallGroup 24 14)

/-- At the node `14` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node782 : solveBallRowsCheck 24 14 solveBallTab782 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut782 : ℕ :=
  kernel_nat% (solveBallBlock 24 14 solveBallTab782)

/-- At the node `14` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node782 :
    solveBallOutputCheck 24 14 solveBallTab782 solveBallNodeOut782 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab783 : ℕ := kernel_nat% (solveBallGroup 24 15)

/-- At the node `15` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node783 : solveBallRowsCheck 24 15 solveBallTab783 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut783 : ℕ :=
  kernel_nat% (solveBallBlock 24 15 solveBallTab783)

/-- At the node `15` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node783 :
    solveBallOutputCheck 24 15 solveBallTab783 solveBallNodeOut783 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
