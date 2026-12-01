/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes109

/-!
# The nodes 8 to 15 of the panel 30 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
panel `30`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `109` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 30 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab968 : ℕ := kernel_nat% (solveBallGroup 30 8)

/-- At the node `8` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node968 : solveBallRowsCheck 30 8 solveBallTab968 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut968 : ℕ :=
  kernel_nat% (solveBallBlock 30 8 solveBallTab968)

/-- At the node `8` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node968 :
    solveBallOutputCheck 30 8 solveBallTab968 solveBallNodeOut968 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab969 : ℕ := kernel_nat% (solveBallGroup 30 9)

/-- At the node `9` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node969 : solveBallRowsCheck 30 9 solveBallTab969 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut969 : ℕ :=
  kernel_nat% (solveBallBlock 30 9 solveBallTab969)

/-- At the node `9` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node969 :
    solveBallOutputCheck 30 9 solveBallTab969 solveBallNodeOut969 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab970 : ℕ := kernel_nat% (solveBallGroup 30 10)

/-- At the node `10` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node970 : solveBallRowsCheck 30 10 solveBallTab970 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut970 : ℕ :=
  kernel_nat% (solveBallBlock 30 10 solveBallTab970)

/-- At the node `10` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node970 :
    solveBallOutputCheck 30 10 solveBallTab970 solveBallNodeOut970 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab971 : ℕ := kernel_nat% (solveBallGroup 30 11)

/-- At the node `11` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node971 : solveBallRowsCheck 30 11 solveBallTab971 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut971 : ℕ :=
  kernel_nat% (solveBallBlock 30 11 solveBallTab971)

/-- At the node `11` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node971 :
    solveBallOutputCheck 30 11 solveBallTab971 solveBallNodeOut971 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab972 : ℕ := kernel_nat% (solveBallGroup 30 12)

/-- At the node `12` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node972 : solveBallRowsCheck 30 12 solveBallTab972 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut972 : ℕ :=
  kernel_nat% (solveBallBlock 30 12 solveBallTab972)

/-- At the node `12` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node972 :
    solveBallOutputCheck 30 12 solveBallTab972 solveBallNodeOut972 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab973 : ℕ := kernel_nat% (solveBallGroup 30 13)

/-- At the node `13` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node973 : solveBallRowsCheck 30 13 solveBallTab973 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut973 : ℕ :=
  kernel_nat% (solveBallBlock 30 13 solveBallTab973)

/-- At the node `13` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node973 :
    solveBallOutputCheck 30 13 solveBallTab973 solveBallNodeOut973 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab974 : ℕ := kernel_nat% (solveBallGroup 30 14)

/-- At the node `14` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node974 : solveBallRowsCheck 30 14 solveBallTab974 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut974 : ℕ :=
  kernel_nat% (solveBallBlock 30 14 solveBallTab974)

/-- At the node `14` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node974 :
    solveBallOutputCheck 30 14 solveBallTab974 solveBallNodeOut974 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `30`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab975 : ℕ := kernel_nat% (solveBallGroup 30 15)

/-- At the node `15` of the panel `30` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node975 : solveBallRowsCheck 30 15 solveBallTab975 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `30` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut975 : ℕ :=
  kernel_nat% (solveBallBlock 30 15 solveBallTab975)

/-- At the node `15` of the panel `30` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node975 :
    solveBallOutputCheck 30 15 solveBallTab975 solveBallNodeOut975 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
