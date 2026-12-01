/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes115

/-!
# The nodes 24 to 31 of the panel 31 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `31`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `115` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 31 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1016 : ℕ := kernel_nat% (solveBallGroup 31 24)

/-- At the node `24` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1016 : solveBallRowsCheck 31 24 solveBallTab1016 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1016 : ℕ :=
  kernel_nat% (solveBallBlock 31 24 solveBallTab1016)

/-- At the node `24` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1016 :
    solveBallOutputCheck 31 24 solveBallTab1016 solveBallNodeOut1016 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1017 : ℕ := kernel_nat% (solveBallGroup 31 25)

/-- At the node `25` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1017 : solveBallRowsCheck 31 25 solveBallTab1017 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1017 : ℕ :=
  kernel_nat% (solveBallBlock 31 25 solveBallTab1017)

/-- At the node `25` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1017 :
    solveBallOutputCheck 31 25 solveBallTab1017 solveBallNodeOut1017 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1018 : ℕ := kernel_nat% (solveBallGroup 31 26)

/-- At the node `26` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1018 : solveBallRowsCheck 31 26 solveBallTab1018 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1018 : ℕ :=
  kernel_nat% (solveBallBlock 31 26 solveBallTab1018)

/-- At the node `26` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1018 :
    solveBallOutputCheck 31 26 solveBallTab1018 solveBallNodeOut1018 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1019 : ℕ := kernel_nat% (solveBallGroup 31 27)

/-- At the node `27` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1019 : solveBallRowsCheck 31 27 solveBallTab1019 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1019 : ℕ :=
  kernel_nat% (solveBallBlock 31 27 solveBallTab1019)

/-- At the node `27` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1019 :
    solveBallOutputCheck 31 27 solveBallTab1019 solveBallNodeOut1019 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1020 : ℕ := kernel_nat% (solveBallGroup 31 28)

/-- At the node `28` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1020 : solveBallRowsCheck 31 28 solveBallTab1020 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1020 : ℕ :=
  kernel_nat% (solveBallBlock 31 28 solveBallTab1020)

/-- At the node `28` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1020 :
    solveBallOutputCheck 31 28 solveBallTab1020 solveBallNodeOut1020 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1021 : ℕ := kernel_nat% (solveBallGroup 31 29)

/-- At the node `29` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1021 : solveBallRowsCheck 31 29 solveBallTab1021 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1021 : ℕ :=
  kernel_nat% (solveBallBlock 31 29 solveBallTab1021)

/-- At the node `29` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1021 :
    solveBallOutputCheck 31 29 solveBallTab1021 solveBallNodeOut1021 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1022 : ℕ := kernel_nat% (solveBallGroup 31 30)

/-- At the node `30` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1022 : solveBallRowsCheck 31 30 solveBallTab1022 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1022 : ℕ :=
  kernel_nat% (solveBallBlock 31 30 solveBallTab1022)

/-- At the node `30` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1022 :
    solveBallOutputCheck 31 30 solveBallTab1022 solveBallNodeOut1022 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `31`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1023 : ℕ := kernel_nat% (solveBallGroup 31 31)

/-- At the node `31` of the panel `31` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1023 : solveBallRowsCheck 31 31 solveBallTab1023 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `31` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1023 : ℕ :=
  kernel_nat% (solveBallBlock 31 31 solveBallTab1023)

/-- At the node `31` of the panel `31` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1023 :
    solveBallOutputCheck 31 31 solveBallTab1023 solveBallNodeOut1023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
