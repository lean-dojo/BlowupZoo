/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes242

/-!
# The nodes 16 to 23 of the panel 63 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `242` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 63 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `16` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2032 : ℕ := kernel_nat% (solveBallGroup 63 16)

/-- At the node `16` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2032 : solveBallRowsCheck 63 16 solveBallTab2032 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2032 : ℕ :=
  kernel_nat% (solveBallBlock 63 16 solveBallTab2032)

/-- At the node `16` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2032 :
    solveBallOutputCheck 63 16 solveBallTab2032 solveBallNodeOut2032 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2033 : ℕ := kernel_nat% (solveBallGroup 63 17)

/-- At the node `17` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2033 : solveBallRowsCheck 63 17 solveBallTab2033 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2033 : ℕ :=
  kernel_nat% (solveBallBlock 63 17 solveBallTab2033)

/-- At the node `17` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2033 :
    solveBallOutputCheck 63 17 solveBallTab2033 solveBallNodeOut2033 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2034 : ℕ := kernel_nat% (solveBallGroup 63 18)

/-- At the node `18` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2034 : solveBallRowsCheck 63 18 solveBallTab2034 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2034 : ℕ :=
  kernel_nat% (solveBallBlock 63 18 solveBallTab2034)

/-- At the node `18` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2034 :
    solveBallOutputCheck 63 18 solveBallTab2034 solveBallNodeOut2034 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2035 : ℕ := kernel_nat% (solveBallGroup 63 19)

/-- At the node `19` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2035 : solveBallRowsCheck 63 19 solveBallTab2035 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2035 : ℕ :=
  kernel_nat% (solveBallBlock 63 19 solveBallTab2035)

/-- At the node `19` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2035 :
    solveBallOutputCheck 63 19 solveBallTab2035 solveBallNodeOut2035 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2036 : ℕ := kernel_nat% (solveBallGroup 63 20)

/-- At the node `20` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2036 : solveBallRowsCheck 63 20 solveBallTab2036 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2036 : ℕ :=
  kernel_nat% (solveBallBlock 63 20 solveBallTab2036)

/-- At the node `20` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2036 :
    solveBallOutputCheck 63 20 solveBallTab2036 solveBallNodeOut2036 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2037 : ℕ := kernel_nat% (solveBallGroup 63 21)

/-- At the node `21` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2037 : solveBallRowsCheck 63 21 solveBallTab2037 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2037 : ℕ :=
  kernel_nat% (solveBallBlock 63 21 solveBallTab2037)

/-- At the node `21` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2037 :
    solveBallOutputCheck 63 21 solveBallTab2037 solveBallNodeOut2037 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2038 : ℕ := kernel_nat% (solveBallGroup 63 22)

/-- At the node `22` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2038 : solveBallRowsCheck 63 22 solveBallTab2038 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2038 : ℕ :=
  kernel_nat% (solveBallBlock 63 22 solveBallTab2038)

/-- At the node `22` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2038 :
    solveBallOutputCheck 63 22 solveBallTab2038 solveBallNodeOut2038 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2039 : ℕ := kernel_nat% (solveBallGroup 63 23)

/-- At the node `23` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2039 : solveBallRowsCheck 63 23 solveBallTab2039 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2039 : ℕ :=
  kernel_nat% (solveBallBlock 63 23 solveBallTab2039)

/-- At the node `23` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2039 :
    solveBallOutputCheck 63 23 solveBallTab2039 solveBallNodeOut2039 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
