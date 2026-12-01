/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries096
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests095

/-!
# The rows 832 to 839 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `832` to `839` of the mesh `β_j = j π / 2820`?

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

* `entries0832` to `entries0839` (one example, the November profile): the stored
  numbers.
* `entries0832_eq` to `entries0839_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `832` of the mesh, as the kernel computes them. -/
noncomputable def entries0832 : ℕ := kernel_nat% (rowPack 832)

/-- The stored number is `rowPack 832`. -/
theorem entries0832_eq : rowPack 832 = entries0832 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `833` of the mesh, as the kernel computes them. -/
noncomputable def entries0833 : ℕ := kernel_nat% (rowPack 833)

/-- The stored number is `rowPack 833`. -/
theorem entries0833_eq : rowPack 833 = entries0833 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `834` of the mesh, as the kernel computes them. -/
noncomputable def entries0834 : ℕ := kernel_nat% (rowPack 834)

/-- The stored number is `rowPack 834`. -/
theorem entries0834_eq : rowPack 834 = entries0834 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `835` of the mesh, as the kernel computes them. -/
noncomputable def entries0835 : ℕ := kernel_nat% (rowPack 835)

/-- The stored number is `rowPack 835`. -/
theorem entries0835_eq : rowPack 835 = entries0835 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `836` of the mesh, as the kernel computes them. -/
noncomputable def entries0836 : ℕ := kernel_nat% (rowPack 836)

/-- The stored number is `rowPack 836`. -/
theorem entries0836_eq : rowPack 836 = entries0836 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `837` of the mesh, as the kernel computes them. -/
noncomputable def entries0837 : ℕ := kernel_nat% (rowPack 837)

/-- The stored number is `rowPack 837`. -/
theorem entries0837_eq : rowPack 837 = entries0837 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `838` of the mesh, as the kernel computes them. -/
noncomputable def entries0838 : ℕ := kernel_nat% (rowPack 838)

/-- The stored number is `rowPack 838`. -/
theorem entries0838_eq : rowPack 838 = entries0838 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `839` of the mesh, as the kernel computes them. -/
noncomputable def entries0839 : ℕ := kernel_nat% (rowPack 839)

/-- The stored number is `rowPack 839`. -/
theorem entries0839_eq : rowPack 839 = entries0839 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
