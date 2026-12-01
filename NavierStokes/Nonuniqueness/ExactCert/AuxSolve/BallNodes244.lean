/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes232

/-!
# The nodes 0 to 7 of the panel 61 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `0` to `7` of the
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
This module imports the module of the block `232` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 61 + i`, `0 ≤ i ≤ 7` (one example each): the literals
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
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1952 : ℕ := kernel_nat% (solveBallGroup 61 0)

/-- At the node `0` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1952 : solveBallRowsCheck 61 0 solveBallTab1952 = true := by
  cega

/-- The output of the block of the solve at the node `0` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1952 : ℕ :=
  kernel_nat% (solveBallBlock 61 0 solveBallTab1952)

/-- At the node `0` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1952 :
    solveBallOutputCheck 61 0 solveBallTab1952 solveBallNodeOut1952 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `1` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1953 : ℕ := kernel_nat% (solveBallGroup 61 1)

/-- At the node `1` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1953 : solveBallRowsCheck 61 1 solveBallTab1953 = true := by
  cega

/-- The output of the block of the solve at the node `1` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1953 : ℕ :=
  kernel_nat% (solveBallBlock 61 1 solveBallTab1953)

/-- At the node `1` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1953 :
    solveBallOutputCheck 61 1 solveBallTab1953 solveBallNodeOut1953 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `2` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1954 : ℕ := kernel_nat% (solveBallGroup 61 2)

/-- At the node `2` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1954 : solveBallRowsCheck 61 2 solveBallTab1954 = true := by
  cega

/-- The output of the block of the solve at the node `2` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1954 : ℕ :=
  kernel_nat% (solveBallBlock 61 2 solveBallTab1954)

/-- At the node `2` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1954 :
    solveBallOutputCheck 61 2 solveBallTab1954 solveBallNodeOut1954 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `3` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1955 : ℕ := kernel_nat% (solveBallGroup 61 3)

/-- At the node `3` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1955 : solveBallRowsCheck 61 3 solveBallTab1955 = true := by
  cega

/-- The output of the block of the solve at the node `3` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1955 : ℕ :=
  kernel_nat% (solveBallBlock 61 3 solveBallTab1955)

/-- At the node `3` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1955 :
    solveBallOutputCheck 61 3 solveBallTab1955 solveBallNodeOut1955 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `4` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1956 : ℕ := kernel_nat% (solveBallGroup 61 4)

/-- At the node `4` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1956 : solveBallRowsCheck 61 4 solveBallTab1956 = true := by
  cega

/-- The output of the block of the solve at the node `4` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1956 : ℕ :=
  kernel_nat% (solveBallBlock 61 4 solveBallTab1956)

/-- At the node `4` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1956 :
    solveBallOutputCheck 61 4 solveBallTab1956 solveBallNodeOut1956 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `5` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1957 : ℕ := kernel_nat% (solveBallGroup 61 5)

/-- At the node `5` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1957 : solveBallRowsCheck 61 5 solveBallTab1957 = true := by
  cega

/-- The output of the block of the solve at the node `5` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1957 : ℕ :=
  kernel_nat% (solveBallBlock 61 5 solveBallTab1957)

/-- At the node `5` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1957 :
    solveBallOutputCheck 61 5 solveBallTab1957 solveBallNodeOut1957 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `6` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1958 : ℕ := kernel_nat% (solveBallGroup 61 6)

/-- At the node `6` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1958 : solveBallRowsCheck 61 6 solveBallTab1958 = true := by
  cega

/-- The output of the block of the solve at the node `6` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1958 : ℕ :=
  kernel_nat% (solveBallBlock 61 6 solveBallTab1958)

/-- At the node `6` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1958 :
    solveBallOutputCheck 61 6 solveBallTab1958 solveBallNodeOut1958 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `7` of the
panel `61`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1959 : ℕ := kernel_nat% (solveBallGroup 61 7)

/-- At the node `7` of the panel `61` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1959 : solveBallRowsCheck 61 7 solveBallTab1959 = true := by
  cega

/-- The output of the block of the solve at the node `7` of the panel `61` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1959 : ℕ :=
  kernel_nat% (solveBallBlock 61 7 solveBallTab1959)

/-- At the node `7` of the panel `61` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1959 :
    solveBallOutputCheck 61 7 solveBallTab1959 solveBallNodeOut1959 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
