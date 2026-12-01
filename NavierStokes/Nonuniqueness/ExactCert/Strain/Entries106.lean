/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries098
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests097

/-!
# The rows 848 to 855 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `848` to `855` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next. The module imports the `Entries` module 8 places before it and the `Tests`
module 9 places before it only to be built after them: the modules form 8 chains, so a build runs at
most 8 kernel checks of rows at a time, and it tests a block of rows before it stores the next block
of its chain.

## Main results

* `entries0848` to `entries0855` (one example, the November profile): the stored
  numbers.
* `entries0848_eq` to `entries0855_eq` (one example): each stored number is
  `rowPack j`.

## Relations

`rowPack` is defined in `Strain/Nodes.lean` and `kernel_nat%` in
`Upstream/SymLean/Numerics/KernelLiteral.lean`. The `Tests` modules read the stored numbers.

## What stays open

Nothing beyond the comparison.

Written by `Computation/Exact/generate-strain-rows.py`; do not edit.
-/

@[expose] public section

-- The kernel checks the declarations one after the other, so that it releases the numbers of a
-- row before the next row.
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November.Strain

open CAS.Numerics

/-- The six rows of entries of the row `848` of the mesh, as the kernel computes them. -/
noncomputable def entries0848 : ℕ := kernel_nat% (rowPack 848)

/-- The stored number is `rowPack 848`. -/
theorem entries0848_eq : rowPack 848 = entries0848 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `849` of the mesh, as the kernel computes them. -/
noncomputable def entries0849 : ℕ := kernel_nat% (rowPack 849)

/-- The stored number is `rowPack 849`. -/
theorem entries0849_eq : rowPack 849 = entries0849 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `850` of the mesh, as the kernel computes them. -/
noncomputable def entries0850 : ℕ := kernel_nat% (rowPack 850)

/-- The stored number is `rowPack 850`. -/
theorem entries0850_eq : rowPack 850 = entries0850 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `851` of the mesh, as the kernel computes them. -/
noncomputable def entries0851 : ℕ := kernel_nat% (rowPack 851)

/-- The stored number is `rowPack 851`. -/
theorem entries0851_eq : rowPack 851 = entries0851 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `852` of the mesh, as the kernel computes them. -/
noncomputable def entries0852 : ℕ := kernel_nat% (rowPack 852)

/-- The stored number is `rowPack 852`. -/
theorem entries0852_eq : rowPack 852 = entries0852 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `853` of the mesh, as the kernel computes them. -/
noncomputable def entries0853 : ℕ := kernel_nat% (rowPack 853)

/-- The stored number is `rowPack 853`. -/
theorem entries0853_eq : rowPack 853 = entries0853 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `854` of the mesh, as the kernel computes them. -/
noncomputable def entries0854 : ℕ := kernel_nat% (rowPack 854)

/-- The stored number is `rowPack 854`. -/
theorem entries0854_eq : rowPack 854 = entries0854 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `855` of the mesh, as the kernel computes them. -/
noncomputable def entries0855 : ℕ := kernel_nat% (rowPack 855)

/-- The stored number is `rowPack 855`. -/
theorem entries0855_eq : rowPack 855 = entries0855 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
