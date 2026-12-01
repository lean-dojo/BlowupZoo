/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes241

/-!
# The nodes 8 to 15 of the panel 63 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `241` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 63 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2024 : ℕ := kernel_nat% (solveBallGroup 63 8)

/-- At the node `8` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2024 : solveBallRowsCheck 63 8 solveBallTab2024 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2024 : ℕ :=
  kernel_nat% (solveBallBlock 63 8 solveBallTab2024)

/-- At the node `8` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2024 :
    solveBallOutputCheck 63 8 solveBallTab2024 solveBallNodeOut2024 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2025 : ℕ := kernel_nat% (solveBallGroup 63 9)

/-- At the node `9` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2025 : solveBallRowsCheck 63 9 solveBallTab2025 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2025 : ℕ :=
  kernel_nat% (solveBallBlock 63 9 solveBallTab2025)

/-- At the node `9` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2025 :
    solveBallOutputCheck 63 9 solveBallTab2025 solveBallNodeOut2025 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2026 : ℕ := kernel_nat% (solveBallGroup 63 10)

/-- At the node `10` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2026 : solveBallRowsCheck 63 10 solveBallTab2026 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2026 : ℕ :=
  kernel_nat% (solveBallBlock 63 10 solveBallTab2026)

/-- At the node `10` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2026 :
    solveBallOutputCheck 63 10 solveBallTab2026 solveBallNodeOut2026 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2027 : ℕ := kernel_nat% (solveBallGroup 63 11)

/-- At the node `11` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2027 : solveBallRowsCheck 63 11 solveBallTab2027 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2027 : ℕ :=
  kernel_nat% (solveBallBlock 63 11 solveBallTab2027)

/-- At the node `11` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2027 :
    solveBallOutputCheck 63 11 solveBallTab2027 solveBallNodeOut2027 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2028 : ℕ := kernel_nat% (solveBallGroup 63 12)

/-- At the node `12` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2028 : solveBallRowsCheck 63 12 solveBallTab2028 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2028 : ℕ :=
  kernel_nat% (solveBallBlock 63 12 solveBallTab2028)

/-- At the node `12` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2028 :
    solveBallOutputCheck 63 12 solveBallTab2028 solveBallNodeOut2028 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2029 : ℕ := kernel_nat% (solveBallGroup 63 13)

/-- At the node `13` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2029 : solveBallRowsCheck 63 13 solveBallTab2029 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2029 : ℕ :=
  kernel_nat% (solveBallBlock 63 13 solveBallTab2029)

/-- At the node `13` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2029 :
    solveBallOutputCheck 63 13 solveBallTab2029 solveBallNodeOut2029 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2030 : ℕ := kernel_nat% (solveBallGroup 63 14)

/-- At the node `14` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2030 : solveBallRowsCheck 63 14 solveBallTab2030 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2030 : ℕ :=
  kernel_nat% (solveBallBlock 63 14 solveBallTab2030)

/-- At the node `14` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2030 :
    solveBallOutputCheck 63 14 solveBallTab2030 solveBallNodeOut2030 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2031 : ℕ := kernel_nat% (solveBallGroup 63 15)

/-- At the node `15` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2031 : solveBallRowsCheck 63 15 solveBallTab2031 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2031 : ℕ :=
  kernel_nat% (solveBallBlock 63 15 solveBallTab2031)

/-- At the node `15` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2031 :
    solveBallOutputCheck 63 15 solveBallTab2031 solveBallNodeOut2031 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
