/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries104
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests103

/-!
# The rows 896 to 903 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `896` to `903` of the mesh `β_j = j π / 2820`?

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

* `entries0896` to `entries0903` (one example, the November profile): the stored
  numbers.
* `entries0896_eq` to `entries0903_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `896` of the mesh, as the kernel computes them. -/
noncomputable def entries0896 : ℕ := kernel_nat% (rowPack 896)

/-- The stored number is `rowPack 896`. -/
theorem entries0896_eq : rowPack 896 = entries0896 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `897` of the mesh, as the kernel computes them. -/
noncomputable def entries0897 : ℕ := kernel_nat% (rowPack 897)

/-- The stored number is `rowPack 897`. -/
theorem entries0897_eq : rowPack 897 = entries0897 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `898` of the mesh, as the kernel computes them. -/
noncomputable def entries0898 : ℕ := kernel_nat% (rowPack 898)

/-- The stored number is `rowPack 898`. -/
theorem entries0898_eq : rowPack 898 = entries0898 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `899` of the mesh, as the kernel computes them. -/
noncomputable def entries0899 : ℕ := kernel_nat% (rowPack 899)

/-- The stored number is `rowPack 899`. -/
theorem entries0899_eq : rowPack 899 = entries0899 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `900` of the mesh, as the kernel computes them. -/
noncomputable def entries0900 : ℕ := kernel_nat% (rowPack 900)

/-- The stored number is `rowPack 900`. -/
theorem entries0900_eq : rowPack 900 = entries0900 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `901` of the mesh, as the kernel computes them. -/
noncomputable def entries0901 : ℕ := kernel_nat% (rowPack 901)

/-- The stored number is `rowPack 901`. -/
theorem entries0901_eq : rowPack 901 = entries0901 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `902` of the mesh, as the kernel computes them. -/
noncomputable def entries0902 : ℕ := kernel_nat% (rowPack 902)

/-- The stored number is `rowPack 902`. -/
theorem entries0902_eq : rowPack 902 = entries0902 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `903` of the mesh, as the kernel computes them. -/
noncomputable def entries0903 : ℕ := kernel_nat% (rowPack 903)

/-- The stored number is `rowPack 903`. -/
theorem entries0903_eq : rowPack 903 = entries0903 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
