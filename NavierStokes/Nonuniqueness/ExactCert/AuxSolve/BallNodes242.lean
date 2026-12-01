/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes230

/-!
# The nodes 16 to 23 of the panel 60 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `16` to `23` of the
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
This module imports the module of the block `230` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 60 + i`, `16 ≤ i ≤ 23` (one example each): the literals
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
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1936 : ℕ := kernel_nat% (solveBallGroup 60 16)

/-- At the node `16` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1936 : solveBallRowsCheck 60 16 solveBallTab1936 = true := by
  cega

/-- The output of the block of the solve at the node `16` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1936 : ℕ :=
  kernel_nat% (solveBallBlock 60 16 solveBallTab1936)

/-- At the node `16` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1936 :
    solveBallOutputCheck 60 16 solveBallTab1936 solveBallNodeOut1936 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `17` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1937 : ℕ := kernel_nat% (solveBallGroup 60 17)

/-- At the node `17` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1937 : solveBallRowsCheck 60 17 solveBallTab1937 = true := by
  cega

/-- The output of the block of the solve at the node `17` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1937 : ℕ :=
  kernel_nat% (solveBallBlock 60 17 solveBallTab1937)

/-- At the node `17` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1937 :
    solveBallOutputCheck 60 17 solveBallTab1937 solveBallNodeOut1937 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `18` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1938 : ℕ := kernel_nat% (solveBallGroup 60 18)

/-- At the node `18` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1938 : solveBallRowsCheck 60 18 solveBallTab1938 = true := by
  cega

/-- The output of the block of the solve at the node `18` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1938 : ℕ :=
  kernel_nat% (solveBallBlock 60 18 solveBallTab1938)

/-- At the node `18` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1938 :
    solveBallOutputCheck 60 18 solveBallTab1938 solveBallNodeOut1938 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `19` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1939 : ℕ := kernel_nat% (solveBallGroup 60 19)

/-- At the node `19` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1939 : solveBallRowsCheck 60 19 solveBallTab1939 = true := by
  cega

/-- The output of the block of the solve at the node `19` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1939 : ℕ :=
  kernel_nat% (solveBallBlock 60 19 solveBallTab1939)

/-- At the node `19` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1939 :
    solveBallOutputCheck 60 19 solveBallTab1939 solveBallNodeOut1939 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `20` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1940 : ℕ := kernel_nat% (solveBallGroup 60 20)

/-- At the node `20` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1940 : solveBallRowsCheck 60 20 solveBallTab1940 = true := by
  cega

/-- The output of the block of the solve at the node `20` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1940 : ℕ :=
  kernel_nat% (solveBallBlock 60 20 solveBallTab1940)

/-- At the node `20` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1940 :
    solveBallOutputCheck 60 20 solveBallTab1940 solveBallNodeOut1940 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `21` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1941 : ℕ := kernel_nat% (solveBallGroup 60 21)

/-- At the node `21` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1941 : solveBallRowsCheck 60 21 solveBallTab1941 = true := by
  cega

/-- The output of the block of the solve at the node `21` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1941 : ℕ :=
  kernel_nat% (solveBallBlock 60 21 solveBallTab1941)

/-- At the node `21` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1941 :
    solveBallOutputCheck 60 21 solveBallTab1941 solveBallNodeOut1941 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `22` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1942 : ℕ := kernel_nat% (solveBallGroup 60 22)

/-- At the node `22` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1942 : solveBallRowsCheck 60 22 solveBallTab1942 = true := by
  cega

/-- The output of the block of the solve at the node `22` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1942 : ℕ :=
  kernel_nat% (solveBallBlock 60 22 solveBallTab1942)

/-- At the node `22` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1942 :
    solveBallOutputCheck 60 22 solveBallTab1942 solveBallNodeOut1942 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `23` of the
panel `60`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab1943 : ℕ := kernel_nat% (solveBallGroup 60 23)

/-- At the node `23` of the panel `60` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node1943 : solveBallRowsCheck 60 23 solveBallTab1943 = true := by
  cega

/-- The output of the block of the solve at the node `23` of the panel `60` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut1943 : ℕ :=
  kernel_nat% (solveBallBlock 60 23 solveBallTab1943)

/-- At the node `23` of the panel `60` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node1943 :
    solveBallOutputCheck 60 23 solveBallTab1943 solveBallNodeOut1943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
