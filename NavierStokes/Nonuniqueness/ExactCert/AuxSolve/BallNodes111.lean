/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes99

/-!
# The nodes 24 to 31 of the panel 27 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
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
This module imports the module of the block `99` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 27 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab888 : ℕ := kernel_nat% (solveBallGroup 27 24)

/-- At the node `24` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node888 : solveBallRowsCheck 27 24 solveBallTab888 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut888 : ℕ :=
  kernel_nat% (solveBallBlock 27 24 solveBallTab888)

/-- At the node `24` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node888 :
    solveBallOutputCheck 27 24 solveBallTab888 solveBallNodeOut888 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab889 : ℕ := kernel_nat% (solveBallGroup 27 25)

/-- At the node `25` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node889 : solveBallRowsCheck 27 25 solveBallTab889 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut889 : ℕ :=
  kernel_nat% (solveBallBlock 27 25 solveBallTab889)

/-- At the node `25` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node889 :
    solveBallOutputCheck 27 25 solveBallTab889 solveBallNodeOut889 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab890 : ℕ := kernel_nat% (solveBallGroup 27 26)

/-- At the node `26` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node890 : solveBallRowsCheck 27 26 solveBallTab890 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut890 : ℕ :=
  kernel_nat% (solveBallBlock 27 26 solveBallTab890)

/-- At the node `26` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node890 :
    solveBallOutputCheck 27 26 solveBallTab890 solveBallNodeOut890 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab891 : ℕ := kernel_nat% (solveBallGroup 27 27)

/-- At the node `27` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node891 : solveBallRowsCheck 27 27 solveBallTab891 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut891 : ℕ :=
  kernel_nat% (solveBallBlock 27 27 solveBallTab891)

/-- At the node `27` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node891 :
    solveBallOutputCheck 27 27 solveBallTab891 solveBallNodeOut891 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab892 : ℕ := kernel_nat% (solveBallGroup 27 28)

/-- At the node `28` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node892 : solveBallRowsCheck 27 28 solveBallTab892 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut892 : ℕ :=
  kernel_nat% (solveBallBlock 27 28 solveBallTab892)

/-- At the node `28` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node892 :
    solveBallOutputCheck 27 28 solveBallTab892 solveBallNodeOut892 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab893 : ℕ := kernel_nat% (solveBallGroup 27 29)

/-- At the node `29` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node893 : solveBallRowsCheck 27 29 solveBallTab893 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut893 : ℕ :=
  kernel_nat% (solveBallBlock 27 29 solveBallTab893)

/-- At the node `29` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node893 :
    solveBallOutputCheck 27 29 solveBallTab893 solveBallNodeOut893 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab894 : ℕ := kernel_nat% (solveBallGroup 27 30)

/-- At the node `30` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node894 : solveBallRowsCheck 27 30 solveBallTab894 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut894 : ℕ :=
  kernel_nat% (solveBallBlock 27 30 solveBallTab894)

/-- At the node `30` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node894 :
    solveBallOutputCheck 27 30 solveBallTab894 solveBallNodeOut894 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `27`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab895 : ℕ := kernel_nat% (solveBallGroup 27 31)

/-- At the node `31` of the panel `27` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node895 : solveBallRowsCheck 27 31 solveBallTab895 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `27` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut895 : ℕ :=
  kernel_nat% (solveBallBlock 27 31 solveBallTab895)

/-- At the node `31` of the panel `27` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node895 :
    solveBallOutputCheck 27 31 solveBallTab895 solveBallNodeOut895 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
