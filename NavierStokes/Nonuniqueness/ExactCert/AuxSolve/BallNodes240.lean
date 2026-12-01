/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes228

/-!
# The nodes 0 to 7 of the panel 60 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
panel `60`?

## The idea

A node is checked in two pieces. The fifteen stored rows of the group `0` of the block of the
solve (the table of `T⁰` in the place of the column `0`, zero rows elsewhere) are a literal
that the kernel's evaluator computed when the definition was elaborated, and
`solveBallRowsCheck` runs the row programs a second time: their leaf checks, guards and caps,
the sums of the table rows, and the rows against the literal. The output of the block on
these rows is a second literal, and `solveBallOutputCheck` runs the block a second time: the
output against the literal, the entry rows, and the flag of the kernel. Nothing but the kernel
is trusted.
This module imports the module of the block `228` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 60 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1920 : ℕ := kernel_nat% (solveBallGroup 60 0)

/-- At the node `0` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1920 : solveBallRowsCheck 60 0 solveBallTab1920 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1920 : ℕ :=
  kernel_nat% (solveBallBlock 60 0 solveBallTab1920)

/-- At the node `0` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1920 :
    solveBallOutputCheck 60 0 solveBallTab1920 solveBallNodeOut1920 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1921 : ℕ := kernel_nat% (solveBallGroup 60 1)

/-- At the node `1` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1921 : solveBallRowsCheck 60 1 solveBallTab1921 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1921 : ℕ :=
  kernel_nat% (solveBallBlock 60 1 solveBallTab1921)

/-- At the node `1` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1921 :
    solveBallOutputCheck 60 1 solveBallTab1921 solveBallNodeOut1921 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1922 : ℕ := kernel_nat% (solveBallGroup 60 2)

/-- At the node `2` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1922 : solveBallRowsCheck 60 2 solveBallTab1922 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1922 : ℕ :=
  kernel_nat% (solveBallBlock 60 2 solveBallTab1922)

/-- At the node `2` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1922 :
    solveBallOutputCheck 60 2 solveBallTab1922 solveBallNodeOut1922 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1923 : ℕ := kernel_nat% (solveBallGroup 60 3)

/-- At the node `3` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1923 : solveBallRowsCheck 60 3 solveBallTab1923 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1923 : ℕ :=
  kernel_nat% (solveBallBlock 60 3 solveBallTab1923)

/-- At the node `3` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1923 :
    solveBallOutputCheck 60 3 solveBallTab1923 solveBallNodeOut1923 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1924 : ℕ := kernel_nat% (solveBallGroup 60 4)

/-- At the node `4` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1924 : solveBallRowsCheck 60 4 solveBallTab1924 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1924 : ℕ :=
  kernel_nat% (solveBallBlock 60 4 solveBallTab1924)

/-- At the node `4` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1924 :
    solveBallOutputCheck 60 4 solveBallTab1924 solveBallNodeOut1924 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1925 : ℕ := kernel_nat% (solveBallGroup 60 5)

/-- At the node `5` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1925 : solveBallRowsCheck 60 5 solveBallTab1925 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1925 : ℕ :=
  kernel_nat% (solveBallBlock 60 5 solveBallTab1925)

/-- At the node `5` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1925 :
    solveBallOutputCheck 60 5 solveBallTab1925 solveBallNodeOut1925 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1926 : ℕ := kernel_nat% (solveBallGroup 60 6)

/-- At the node `6` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1926 : solveBallRowsCheck 60 6 solveBallTab1926 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1926 : ℕ :=
  kernel_nat% (solveBallBlock 60 6 solveBallTab1926)

/-- At the node `6` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1926 :
    solveBallOutputCheck 60 6 solveBallTab1926 solveBallNodeOut1926 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1927 : ℕ := kernel_nat% (solveBallGroup 60 7)

/-- At the node `7` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1927 : solveBallRowsCheck 60 7 solveBallTab1927 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1927 : ℕ :=
  kernel_nat% (solveBallBlock 60 7 solveBallTab1927)

/-- At the node `7` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1927 :
    solveBallOutputCheck 60 7 solveBallTab1927 solveBallNodeOut1927 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
