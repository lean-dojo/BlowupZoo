/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes240

/-!
# The nodes 0 to 7 of the panel 63 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `240` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 63 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2016 : ℕ := kernel_nat% (solveBallGroup 63 0)

/-- At the node `0` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2016 : solveBallRowsCheck 63 0 solveBallTab2016 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2016 : ℕ :=
  kernel_nat% (solveBallBlock 63 0 solveBallTab2016)

/-- At the node `0` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2016 :
    solveBallOutputCheck 63 0 solveBallTab2016 solveBallNodeOut2016 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2017 : ℕ := kernel_nat% (solveBallGroup 63 1)

/-- At the node `1` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2017 : solveBallRowsCheck 63 1 solveBallTab2017 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2017 : ℕ :=
  kernel_nat% (solveBallBlock 63 1 solveBallTab2017)

/-- At the node `1` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2017 :
    solveBallOutputCheck 63 1 solveBallTab2017 solveBallNodeOut2017 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2018 : ℕ := kernel_nat% (solveBallGroup 63 2)

/-- At the node `2` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2018 : solveBallRowsCheck 63 2 solveBallTab2018 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2018 : ℕ :=
  kernel_nat% (solveBallBlock 63 2 solveBallTab2018)

/-- At the node `2` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2018 :
    solveBallOutputCheck 63 2 solveBallTab2018 solveBallNodeOut2018 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2019 : ℕ := kernel_nat% (solveBallGroup 63 3)

/-- At the node `3` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2019 : solveBallRowsCheck 63 3 solveBallTab2019 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2019 : ℕ :=
  kernel_nat% (solveBallBlock 63 3 solveBallTab2019)

/-- At the node `3` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2019 :
    solveBallOutputCheck 63 3 solveBallTab2019 solveBallNodeOut2019 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2020 : ℕ := kernel_nat% (solveBallGroup 63 4)

/-- At the node `4` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2020 : solveBallRowsCheck 63 4 solveBallTab2020 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2020 : ℕ :=
  kernel_nat% (solveBallBlock 63 4 solveBallTab2020)

/-- At the node `4` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2020 :
    solveBallOutputCheck 63 4 solveBallTab2020 solveBallNodeOut2020 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2021 : ℕ := kernel_nat% (solveBallGroup 63 5)

/-- At the node `5` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2021 : solveBallRowsCheck 63 5 solveBallTab2021 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2021 : ℕ :=
  kernel_nat% (solveBallBlock 63 5 solveBallTab2021)

/-- At the node `5` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2021 :
    solveBallOutputCheck 63 5 solveBallTab2021 solveBallNodeOut2021 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2022 : ℕ := kernel_nat% (solveBallGroup 63 6)

/-- At the node `6` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2022 : solveBallRowsCheck 63 6 solveBallTab2022 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2022 : ℕ :=
  kernel_nat% (solveBallBlock 63 6 solveBallTab2022)

/-- At the node `6` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2022 :
    solveBallOutputCheck 63 6 solveBallTab2022 solveBallNodeOut2022 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `63`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab2023 : ℕ := kernel_nat% (solveBallGroup 63 7)

/-- At the node `7` of the panel `63` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node2023 : solveBallRowsCheck 63 7 solveBallTab2023 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `63` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut2023 : ℕ :=
  kernel_nat% (solveBallBlock 63 7 solveBallTab2023)

/-- At the node `7` of the panel `63` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node2023 :
    solveBallOutputCheck 63 7 solveBallTab2023 solveBallNodeOut2023 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
