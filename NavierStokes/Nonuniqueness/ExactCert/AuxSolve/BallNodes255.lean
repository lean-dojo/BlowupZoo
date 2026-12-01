/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes243

/-!
# The nodes 24 to 31 of the panel 63 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `63`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `243` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 63 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `24` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2040 : ℕ := kernel_nat% (solveBallGroup 63 24)

/-- At the node `24` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2040 : solveBallRowsCheck 63 24 solveBallTab2040 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2040 : ℕ :=
  kernel_nat% (solveBallBlock 63 24 solveBallTab2040)

/-- At the node `24` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2040 :
    solveBallOutputCheck 63 24 solveBallTab2040 solveBallNodeOut2040 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2041 : ℕ := kernel_nat% (solveBallGroup 63 25)

/-- At the node `25` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2041 : solveBallRowsCheck 63 25 solveBallTab2041 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2041 : ℕ :=
  kernel_nat% (solveBallBlock 63 25 solveBallTab2041)

/-- At the node `25` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2041 :
    solveBallOutputCheck 63 25 solveBallTab2041 solveBallNodeOut2041 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2042 : ℕ := kernel_nat% (solveBallGroup 63 26)

/-- At the node `26` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2042 : solveBallRowsCheck 63 26 solveBallTab2042 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2042 : ℕ :=
  kernel_nat% (solveBallBlock 63 26 solveBallTab2042)

/-- At the node `26` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2042 :
    solveBallOutputCheck 63 26 solveBallTab2042 solveBallNodeOut2042 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2043 : ℕ := kernel_nat% (solveBallGroup 63 27)

/-- At the node `27` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2043 : solveBallRowsCheck 63 27 solveBallTab2043 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2043 : ℕ :=
  kernel_nat% (solveBallBlock 63 27 solveBallTab2043)

/-- At the node `27` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2043 :
    solveBallOutputCheck 63 27 solveBallTab2043 solveBallNodeOut2043 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2044 : ℕ := kernel_nat% (solveBallGroup 63 28)

/-- At the node `28` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2044 : solveBallRowsCheck 63 28 solveBallTab2044 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2044 : ℕ :=
  kernel_nat% (solveBallBlock 63 28 solveBallTab2044)

/-- At the node `28` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2044 :
    solveBallOutputCheck 63 28 solveBallTab2044 solveBallNodeOut2044 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2045 : ℕ := kernel_nat% (solveBallGroup 63 29)

/-- At the node `29` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2045 : solveBallRowsCheck 63 29 solveBallTab2045 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2045 : ℕ :=
  kernel_nat% (solveBallBlock 63 29 solveBallTab2045)

/-- At the node `29` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2045 :
    solveBallOutputCheck 63 29 solveBallTab2045 solveBallNodeOut2045 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2046 : ℕ := kernel_nat% (solveBallGroup 63 30)

/-- At the node `30` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2046 : solveBallRowsCheck 63 30 solveBallTab2046 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2046 : ℕ :=
  kernel_nat% (solveBallBlock 63 30 solveBallTab2046)

/-- At the node `30` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2046 :
    solveBallOutputCheck 63 30 solveBallTab2046 solveBallNodeOut2046 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2047 : ℕ := kernel_nat% (solveBallGroup 63 31)

/-- At the node `31` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2047 : solveBallRowsCheck 63 31 solveBallTab2047 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2047 : ℕ :=
  kernel_nat% (solveBallBlock 63 31 solveBallTab2047)

/-- At the node `31` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2047 :
    solveBallOutputCheck 63 31 solveBallTab2047 solveBallNodeOut2047 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
