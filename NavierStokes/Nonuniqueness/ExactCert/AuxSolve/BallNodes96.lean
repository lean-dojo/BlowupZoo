/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes84

/-!
# The nodes 0 to 7 of the panel 24 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `84` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 24 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab768 : ℕ := kernel_nat% (solveBallGroup 24 0)

/-- At the node `0` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node768 : solveBallRowsCheck 24 0 solveBallTab768 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut768 : ℕ :=
  kernel_nat% (solveBallBlock 24 0 solveBallTab768)

/-- At the node `0` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node768 :
    solveBallOutputCheck 24 0 solveBallTab768 solveBallNodeOut768 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab769 : ℕ := kernel_nat% (solveBallGroup 24 1)

/-- At the node `1` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node769 : solveBallRowsCheck 24 1 solveBallTab769 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut769 : ℕ :=
  kernel_nat% (solveBallBlock 24 1 solveBallTab769)

/-- At the node `1` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node769 :
    solveBallOutputCheck 24 1 solveBallTab769 solveBallNodeOut769 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab770 : ℕ := kernel_nat% (solveBallGroup 24 2)

/-- At the node `2` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node770 : solveBallRowsCheck 24 2 solveBallTab770 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut770 : ℕ :=
  kernel_nat% (solveBallBlock 24 2 solveBallTab770)

/-- At the node `2` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node770 :
    solveBallOutputCheck 24 2 solveBallTab770 solveBallNodeOut770 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab771 : ℕ := kernel_nat% (solveBallGroup 24 3)

/-- At the node `3` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node771 : solveBallRowsCheck 24 3 solveBallTab771 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut771 : ℕ :=
  kernel_nat% (solveBallBlock 24 3 solveBallTab771)

/-- At the node `3` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node771 :
    solveBallOutputCheck 24 3 solveBallTab771 solveBallNodeOut771 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab772 : ℕ := kernel_nat% (solveBallGroup 24 4)

/-- At the node `4` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node772 : solveBallRowsCheck 24 4 solveBallTab772 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut772 : ℕ :=
  kernel_nat% (solveBallBlock 24 4 solveBallTab772)

/-- At the node `4` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node772 :
    solveBallOutputCheck 24 4 solveBallTab772 solveBallNodeOut772 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab773 : ℕ := kernel_nat% (solveBallGroup 24 5)

/-- At the node `5` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node773 : solveBallRowsCheck 24 5 solveBallTab773 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut773 : ℕ :=
  kernel_nat% (solveBallBlock 24 5 solveBallTab773)

/-- At the node `5` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node773 :
    solveBallOutputCheck 24 5 solveBallTab773 solveBallNodeOut773 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab774 : ℕ := kernel_nat% (solveBallGroup 24 6)

/-- At the node `6` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node774 : solveBallRowsCheck 24 6 solveBallTab774 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut774 : ℕ :=
  kernel_nat% (solveBallBlock 24 6 solveBallTab774)

/-- At the node `6` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node774 :
    solveBallOutputCheck 24 6 solveBallTab774 solveBallNodeOut774 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `24`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab775 : ℕ := kernel_nat% (solveBallGroup 24 7)

/-- At the node `7` of the panel `24` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node775 : solveBallRowsCheck 24 7 solveBallTab775 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `24` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut775 : ℕ :=
  kernel_nat% (solveBallBlock 24 7 solveBallTab775)

/-- At the node `7` of the panel `24` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node775 :
    solveBallOutputCheck 24 7 solveBallTab775 solveBallNodeOut775 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
