/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes97

/-!
# The nodes 8 to 15 of the panel 27 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `97` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 27 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab872 : ℕ := kernel_nat% (solveBallGroup 27 8)

/-- At the node `8` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node872 : solveBallRowsCheck 27 8 solveBallTab872 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut872 : ℕ :=
  kernel_nat% (solveBallBlock 27 8 solveBallTab872)

/-- At the node `8` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node872 :
    solveBallOutputCheck 27 8 solveBallTab872 solveBallNodeOut872 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab873 : ℕ := kernel_nat% (solveBallGroup 27 9)

/-- At the node `9` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node873 : solveBallRowsCheck 27 9 solveBallTab873 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut873 : ℕ :=
  kernel_nat% (solveBallBlock 27 9 solveBallTab873)

/-- At the node `9` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node873 :
    solveBallOutputCheck 27 9 solveBallTab873 solveBallNodeOut873 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab874 : ℕ := kernel_nat% (solveBallGroup 27 10)

/-- At the node `10` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node874 : solveBallRowsCheck 27 10 solveBallTab874 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut874 : ℕ :=
  kernel_nat% (solveBallBlock 27 10 solveBallTab874)

/-- At the node `10` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node874 :
    solveBallOutputCheck 27 10 solveBallTab874 solveBallNodeOut874 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab875 : ℕ := kernel_nat% (solveBallGroup 27 11)

/-- At the node `11` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node875 : solveBallRowsCheck 27 11 solveBallTab875 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut875 : ℕ :=
  kernel_nat% (solveBallBlock 27 11 solveBallTab875)

/-- At the node `11` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node875 :
    solveBallOutputCheck 27 11 solveBallTab875 solveBallNodeOut875 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab876 : ℕ := kernel_nat% (solveBallGroup 27 12)

/-- At the node `12` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node876 : solveBallRowsCheck 27 12 solveBallTab876 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut876 : ℕ :=
  kernel_nat% (solveBallBlock 27 12 solveBallTab876)

/-- At the node `12` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node876 :
    solveBallOutputCheck 27 12 solveBallTab876 solveBallNodeOut876 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab877 : ℕ := kernel_nat% (solveBallGroup 27 13)

/-- At the node `13` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node877 : solveBallRowsCheck 27 13 solveBallTab877 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut877 : ℕ :=
  kernel_nat% (solveBallBlock 27 13 solveBallTab877)

/-- At the node `13` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node877 :
    solveBallOutputCheck 27 13 solveBallTab877 solveBallNodeOut877 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab878 : ℕ := kernel_nat% (solveBallGroup 27 14)

/-- At the node `14` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node878 : solveBallRowsCheck 27 14 solveBallTab878 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut878 : ℕ :=
  kernel_nat% (solveBallBlock 27 14 solveBallTab878)

/-- At the node `14` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node878 :
    solveBallOutputCheck 27 14 solveBallTab878 solveBallNodeOut878 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab879 : ℕ := kernel_nat% (solveBallGroup 27 15)

/-- At the node `15` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node879 : solveBallRowsCheck 27 15 solveBallTab879 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut879 : ℕ :=
  kernel_nat% (solveBallBlock 27 15 solveBallTab879)

/-- At the node `15` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node879 :
    solveBallOutputCheck 27 15 solveBallTab879 solveBallNodeOut879 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
