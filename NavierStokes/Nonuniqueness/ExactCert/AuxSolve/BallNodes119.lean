/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes107

/-!
# The nodes 24 to 31 of the panel 29 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `24` to `31` of the
panel `29`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `107` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 29 + i`, `24 ≤ i ≤ 31` (one example each): the literals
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
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab952 : ℕ := kernel_nat% (solveBallGroup 29 24)

/-- At the node `24` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node952 : solveBallRowsCheck 29 24 solveBallTab952 = true := by
  cega

/-- The output of the block of the solve at the node `24` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut952 : ℕ :=
  kernel_nat% (solveBallBlock 29 24 solveBallTab952)

/-- At the node `24` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node952 :
    solveBallOutputCheck 29 24 solveBallTab952 solveBallNodeOut952 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `25` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab953 : ℕ := kernel_nat% (solveBallGroup 29 25)

/-- At the node `25` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node953 : solveBallRowsCheck 29 25 solveBallTab953 = true := by
  cega

/-- The output of the block of the solve at the node `25` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut953 : ℕ :=
  kernel_nat% (solveBallBlock 29 25 solveBallTab953)

/-- At the node `25` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node953 :
    solveBallOutputCheck 29 25 solveBallTab953 solveBallNodeOut953 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `26` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab954 : ℕ := kernel_nat% (solveBallGroup 29 26)

/-- At the node `26` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node954 : solveBallRowsCheck 29 26 solveBallTab954 = true := by
  cega

/-- The output of the block of the solve at the node `26` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut954 : ℕ :=
  kernel_nat% (solveBallBlock 29 26 solveBallTab954)

/-- At the node `26` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node954 :
    solveBallOutputCheck 29 26 solveBallTab954 solveBallNodeOut954 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `27` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab955 : ℕ := kernel_nat% (solveBallGroup 29 27)

/-- At the node `27` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node955 : solveBallRowsCheck 29 27 solveBallTab955 = true := by
  cega

/-- The output of the block of the solve at the node `27` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut955 : ℕ :=
  kernel_nat% (solveBallBlock 29 27 solveBallTab955)

/-- At the node `27` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node955 :
    solveBallOutputCheck 29 27 solveBallTab955 solveBallNodeOut955 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `28` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab956 : ℕ := kernel_nat% (solveBallGroup 29 28)

/-- At the node `28` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node956 : solveBallRowsCheck 29 28 solveBallTab956 = true := by
  cega

/-- The output of the block of the solve at the node `28` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut956 : ℕ :=
  kernel_nat% (solveBallBlock 29 28 solveBallTab956)

/-- At the node `28` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node956 :
    solveBallOutputCheck 29 28 solveBallTab956 solveBallNodeOut956 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `29` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab957 : ℕ := kernel_nat% (solveBallGroup 29 29)

/-- At the node `29` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node957 : solveBallRowsCheck 29 29 solveBallTab957 = true := by
  cega

/-- The output of the block of the solve at the node `29` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut957 : ℕ :=
  kernel_nat% (solveBallBlock 29 29 solveBallTab957)

/-- At the node `29` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node957 :
    solveBallOutputCheck 29 29 solveBallTab957 solveBallNodeOut957 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `30` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab958 : ℕ := kernel_nat% (solveBallGroup 29 30)

/-- At the node `30` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node958 : solveBallRowsCheck 29 30 solveBallTab958 = true := by
  cega

/-- The output of the block of the solve at the node `30` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut958 : ℕ :=
  kernel_nat% (solveBallBlock 29 30 solveBallTab958)

/-- At the node `30` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node958 :
    solveBallOutputCheck 29 30 solveBallTab958 solveBallNodeOut958 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `31` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab959 : ℕ := kernel_nat% (solveBallGroup 29 31)

/-- At the node `31` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node959 : solveBallRowsCheck 29 31 solveBallTab959 = true := by
  cega

/-- The output of the block of the solve at the node `31` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut959 : ℕ :=
  kernel_nat% (solveBallBlock 29 31 solveBallTab959)

/-- At the node `31` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node959 :
    solveBallOutputCheck 29 31 solveBallTab959 solveBallNodeOut959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
