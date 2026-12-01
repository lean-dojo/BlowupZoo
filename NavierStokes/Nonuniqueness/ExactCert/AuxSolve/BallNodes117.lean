/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodeCheck
public import Upstream.SymLean.Numerics.KernelLiteral
import NavierStokes.Nonuniqueness.ExactCert.AuxSolve.BallNodes105

/-!
# The nodes 8 to 15 of the panel 29 of the ball rule for the residual of the solve

## Motivation

The residual of the solve of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) needs the
integrals over the ball of radius `32` of the pairings of its table part `T⁰` with the 25
fields `Q ψ̄_j`, by a rule on the `2048` nodes of `64` panels of the radius. What do the row
programs of the two records and the node kernel give at the nodes `8` to `15` of the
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
This module imports the module of the block `105` only to be built after it: a build checks
at most 12 nodes at a time, one for each of the 12 chains of modules.

## Main results

For each node `n = 32 · 29 + i`, `8 ≤ i ≤ 15` (one example each): the literals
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
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab936 : ℕ := kernel_nat% (solveBallGroup 29 8)

/-- At the node `8` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node936 : solveBallRowsCheck 29 8 solveBallTab936 = true := by
  cega

/-- The output of the block of the solve at the node `8` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut936 : ℕ :=
  kernel_nat% (solveBallBlock 29 8 solveBallTab936)

/-- At the node `8` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node936 :
    solveBallOutputCheck 29 8 solveBallTab936 solveBallNodeOut936 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `9` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab937 : ℕ := kernel_nat% (solveBallGroup 29 9)

/-- At the node `9` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node937 : solveBallRowsCheck 29 9 solveBallTab937 = true := by
  cega

/-- The output of the block of the solve at the node `9` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut937 : ℕ :=
  kernel_nat% (solveBallBlock 29 9 solveBallTab937)

/-- At the node `9` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node937 :
    solveBallOutputCheck 29 9 solveBallTab937 solveBallNodeOut937 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `10` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab938 : ℕ := kernel_nat% (solveBallGroup 29 10)

/-- At the node `10` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node938 : solveBallRowsCheck 29 10 solveBallTab938 = true := by
  cega

/-- The output of the block of the solve at the node `10` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut938 : ℕ :=
  kernel_nat% (solveBallBlock 29 10 solveBallTab938)

/-- At the node `10` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node938 :
    solveBallOutputCheck 29 10 solveBallTab938 solveBallNodeOut938 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `11` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab939 : ℕ := kernel_nat% (solveBallGroup 29 11)

/-- At the node `11` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node939 : solveBallRowsCheck 29 11 solveBallTab939 = true := by
  cega

/-- The output of the block of the solve at the node `11` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut939 : ℕ :=
  kernel_nat% (solveBallBlock 29 11 solveBallTab939)

/-- At the node `11` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node939 :
    solveBallOutputCheck 29 11 solveBallTab939 solveBallNodeOut939 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `12` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab940 : ℕ := kernel_nat% (solveBallGroup 29 12)

/-- At the node `12` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node940 : solveBallRowsCheck 29 12 solveBallTab940 = true := by
  cega

/-- The output of the block of the solve at the node `12` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut940 : ℕ :=
  kernel_nat% (solveBallBlock 29 12 solveBallTab940)

/-- At the node `12` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node940 :
    solveBallOutputCheck 29 12 solveBallTab940 solveBallNodeOut940 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `13` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab941 : ℕ := kernel_nat% (solveBallGroup 29 13)

/-- At the node `13` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node941 : solveBallRowsCheck 29 13 solveBallTab941 = true := by
  cega

/-- The output of the block of the solve at the node `13` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut941 : ℕ :=
  kernel_nat% (solveBallBlock 29 13 solveBallTab941)

/-- At the node `13` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node941 :
    solveBallOutputCheck 29 13 solveBallTab941 solveBallNodeOut941 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `14` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab942 : ℕ := kernel_nat% (solveBallGroup 29 14)

/-- At the node `14` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node942 : solveBallRowsCheck 29 14 solveBallTab942 = true := by
  cega

/-- The output of the block of the solve at the node `14` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut942 : ℕ :=
  kernel_nat% (solveBallBlock 29 14 solveBallTab942)

/-- At the node `14` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node942 :
    solveBallOutputCheck 29 14 solveBallTab942 solveBallNodeOut942 = true := by
  cega

/-- The fifteen stored rows of the group `0` of the block of the solve at the node `15` of the
panel `29`, side by side, as the kernel computes them. -/
noncomputable def solveBallTab943 : ℕ := kernel_nat% (solveBallGroup 29 15)

/-- At the node `15` of the panel `29` the row programs of the two records pass their checks,
the sums of the table rows pass their test, and the rows are the stored number. -/
theorem solveBallRowsCheck_node943 : solveBallRowsCheck 29 15 solveBallTab943 = true := by
  cega

/-- The output of the block of the solve at the node `15` of the panel `29` on the stored
rows, as the kernel computes it. -/
noncomputable def solveBallNodeOut943 : ℕ :=
  kernel_nat% (solveBallBlock 29 15 solveBallTab943)

/-- At the node `15` of the panel `29` the output of the block on the stored rows is the
stored number, the unscaled entry rows fit `56` bits, and the flag of the kernel is `1`. -/
theorem solveBallOutputCheck_node943 :
    solveBallOutputCheck 29 15 solveBallTab943 solveBallNodeOut943 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.AuxSolve
