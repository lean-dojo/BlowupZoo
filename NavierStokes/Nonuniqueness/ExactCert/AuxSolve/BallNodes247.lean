/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes235

/-!
# The nodes 24 to 31 of the panel 61 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `61`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `235` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 61 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1976 : ℕ := kernel_nat% (solveBallGroup 61 24)

/-- At the node `24` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1976 : solveBallRowsCheck 61 24 solveBallTab1976 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1976 : ℕ :=
  kernel_nat% (solveBallBlock 61 24 solveBallTab1976)

/-- At the node `24` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1976 :
    solveBallOutputCheck 61 24 solveBallTab1976 solveBallNodeOut1976 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1977 : ℕ := kernel_nat% (solveBallGroup 61 25)

/-- At the node `25` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1977 : solveBallRowsCheck 61 25 solveBallTab1977 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1977 : ℕ :=
  kernel_nat% (solveBallBlock 61 25 solveBallTab1977)

/-- At the node `25` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1977 :
    solveBallOutputCheck 61 25 solveBallTab1977 solveBallNodeOut1977 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1978 : ℕ := kernel_nat% (solveBallGroup 61 26)

/-- At the node `26` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1978 : solveBallRowsCheck 61 26 solveBallTab1978 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1978 : ℕ :=
  kernel_nat% (solveBallBlock 61 26 solveBallTab1978)

/-- At the node `26` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1978 :
    solveBallOutputCheck 61 26 solveBallTab1978 solveBallNodeOut1978 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1979 : ℕ := kernel_nat% (solveBallGroup 61 27)

/-- At the node `27` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1979 : solveBallRowsCheck 61 27 solveBallTab1979 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1979 : ℕ :=
  kernel_nat% (solveBallBlock 61 27 solveBallTab1979)

/-- At the node `27` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1979 :
    solveBallOutputCheck 61 27 solveBallTab1979 solveBallNodeOut1979 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1980 : ℕ := kernel_nat% (solveBallGroup 61 28)

/-- At the node `28` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1980 : solveBallRowsCheck 61 28 solveBallTab1980 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1980 : ℕ :=
  kernel_nat% (solveBallBlock 61 28 solveBallTab1980)

/-- At the node `28` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1980 :
    solveBallOutputCheck 61 28 solveBallTab1980 solveBallNodeOut1980 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1981 : ℕ := kernel_nat% (solveBallGroup 61 29)

/-- At the node `29` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1981 : solveBallRowsCheck 61 29 solveBallTab1981 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1981 : ℕ :=
  kernel_nat% (solveBallBlock 61 29 solveBallTab1981)

/-- At the node `29` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1981 :
    solveBallOutputCheck 61 29 solveBallTab1981 solveBallNodeOut1981 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1982 : ℕ := kernel_nat% (solveBallGroup 61 30)

/-- At the node `30` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1982 : solveBallRowsCheck 61 30 solveBallTab1982 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1982 : ℕ :=
  kernel_nat% (solveBallBlock 61 30 solveBallTab1982)

/-- At the node `30` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1982 :
    solveBallOutputCheck 61 30 solveBallTab1982 solveBallNodeOut1982 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1983 : ℕ := kernel_nat% (solveBallGroup 61 31)

/-- At the node `31` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1983 : solveBallRowsCheck 61 31 solveBallTab1983 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1983 : ℕ :=
  kernel_nat% (solveBallBlock 61 31 solveBallTab1983)

/-- At the node `31` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1983 :
    solveBallOutputCheck 61 31 solveBallTab1983 solveBallNodeOut1983 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
