/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes233

/-!
# The nodes 8 to 15 of the panel 61 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `233` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 61 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1960 : ℕ := kernel_nat% (solveBallGroup 61 8)

/-- At the node `8` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1960 : solveBallRowsCheck 61 8 solveBallTab1960 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1960 : ℕ :=
  kernel_nat% (solveBallBlock 61 8 solveBallTab1960)

/-- At the node `8` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1960 :
    solveBallOutputCheck 61 8 solveBallTab1960 solveBallNodeOut1960 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1961 : ℕ := kernel_nat% (solveBallGroup 61 9)

/-- At the node `9` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1961 : solveBallRowsCheck 61 9 solveBallTab1961 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1961 : ℕ :=
  kernel_nat% (solveBallBlock 61 9 solveBallTab1961)

/-- At the node `9` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1961 :
    solveBallOutputCheck 61 9 solveBallTab1961 solveBallNodeOut1961 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1962 : ℕ := kernel_nat% (solveBallGroup 61 10)

/-- At the node `10` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1962 : solveBallRowsCheck 61 10 solveBallTab1962 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1962 : ℕ :=
  kernel_nat% (solveBallBlock 61 10 solveBallTab1962)

/-- At the node `10` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1962 :
    solveBallOutputCheck 61 10 solveBallTab1962 solveBallNodeOut1962 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1963 : ℕ := kernel_nat% (solveBallGroup 61 11)

/-- At the node `11` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1963 : solveBallRowsCheck 61 11 solveBallTab1963 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1963 : ℕ :=
  kernel_nat% (solveBallBlock 61 11 solveBallTab1963)

/-- At the node `11` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1963 :
    solveBallOutputCheck 61 11 solveBallTab1963 solveBallNodeOut1963 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1964 : ℕ := kernel_nat% (solveBallGroup 61 12)

/-- At the node `12` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1964 : solveBallRowsCheck 61 12 solveBallTab1964 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1964 : ℕ :=
  kernel_nat% (solveBallBlock 61 12 solveBallTab1964)

/-- At the node `12` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1964 :
    solveBallOutputCheck 61 12 solveBallTab1964 solveBallNodeOut1964 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1965 : ℕ := kernel_nat% (solveBallGroup 61 13)

/-- At the node `13` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1965 : solveBallRowsCheck 61 13 solveBallTab1965 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1965 : ℕ :=
  kernel_nat% (solveBallBlock 61 13 solveBallTab1965)

/-- At the node `13` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1965 :
    solveBallOutputCheck 61 13 solveBallTab1965 solveBallNodeOut1965 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1966 : ℕ := kernel_nat% (solveBallGroup 61 14)

/-- At the node `14` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1966 : solveBallRowsCheck 61 14 solveBallTab1966 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1966 : ℕ :=
  kernel_nat% (solveBallBlock 61 14 solveBallTab1966)

/-- At the node `14` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1966 :
    solveBallOutputCheck 61 14 solveBallTab1966 solveBallNodeOut1966 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1967 : ℕ := kernel_nat% (solveBallGroup 61 15)

/-- At the node `15` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1967 : solveBallRowsCheck 61 15 solveBallTab1967 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1967 : ℕ :=
  kernel_nat% (solveBallBlock 61 15 solveBallTab1967)

/-- At the node `15` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1967 :
    solveBallOutputCheck 61 15 solveBallTab1967 solveBallNodeOut1967 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
