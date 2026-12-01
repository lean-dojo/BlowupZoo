/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes93

/-!
# The nodes 8 to 15 of the panel 26 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `93` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 26 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab840 : ℕ := kernel_nat% (solveBallGroup 26 8)

/-- At the node `8` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node840 : solveBallRowsCheck 26 8 solveBallTab840 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut840 : ℕ :=
  kernel_nat% (solveBallBlock 26 8 solveBallTab840)

/-- At the node `8` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node840 :
    solveBallOutputCheck 26 8 solveBallTab840 solveBallNodeOut840 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab841 : ℕ := kernel_nat% (solveBallGroup 26 9)

/-- At the node `9` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node841 : solveBallRowsCheck 26 9 solveBallTab841 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut841 : ℕ :=
  kernel_nat% (solveBallBlock 26 9 solveBallTab841)

/-- At the node `9` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node841 :
    solveBallOutputCheck 26 9 solveBallTab841 solveBallNodeOut841 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab842 : ℕ := kernel_nat% (solveBallGroup 26 10)

/-- At the node `10` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node842 : solveBallRowsCheck 26 10 solveBallTab842 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut842 : ℕ :=
  kernel_nat% (solveBallBlock 26 10 solveBallTab842)

/-- At the node `10` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node842 :
    solveBallOutputCheck 26 10 solveBallTab842 solveBallNodeOut842 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab843 : ℕ := kernel_nat% (solveBallGroup 26 11)

/-- At the node `11` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node843 : solveBallRowsCheck 26 11 solveBallTab843 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut843 : ℕ :=
  kernel_nat% (solveBallBlock 26 11 solveBallTab843)

/-- At the node `11` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node843 :
    solveBallOutputCheck 26 11 solveBallTab843 solveBallNodeOut843 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab844 : ℕ := kernel_nat% (solveBallGroup 26 12)

/-- At the node `12` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node844 : solveBallRowsCheck 26 12 solveBallTab844 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut844 : ℕ :=
  kernel_nat% (solveBallBlock 26 12 solveBallTab844)

/-- At the node `12` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node844 :
    solveBallOutputCheck 26 12 solveBallTab844 solveBallNodeOut844 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab845 : ℕ := kernel_nat% (solveBallGroup 26 13)

/-- At the node `13` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node845 : solveBallRowsCheck 26 13 solveBallTab845 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut845 : ℕ :=
  kernel_nat% (solveBallBlock 26 13 solveBallTab845)

/-- At the node `13` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node845 :
    solveBallOutputCheck 26 13 solveBallTab845 solveBallNodeOut845 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab846 : ℕ := kernel_nat% (solveBallGroup 26 14)

/-- At the node `14` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node846 : solveBallRowsCheck 26 14 solveBallTab846 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut846 : ℕ :=
  kernel_nat% (solveBallBlock 26 14 solveBallTab846)

/-- At the node `14` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node846 :
    solveBallOutputCheck 26 14 solveBallTab846 solveBallNodeOut846 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `26`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab847 : ℕ := kernel_nat% (solveBallGroup 26 15)

/-- At the node `15` of the panel `26` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node847 : solveBallRowsCheck 26 15 solveBallTab847 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `26` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut847 : ℕ :=
  kernel_nat% (solveBallBlock 26 15 solveBallTab847)

/-- At the node `15` of the panel `26` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node847 :
    solveBallOutputCheck 26 15 solveBallTab847 solveBallNodeOut847 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
