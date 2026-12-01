/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries100
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests099

/-!
# The rows 864 to 871 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `864` to `871` of the mesh `β_j = j π / 2820`?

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

* `entries0864` to `entries0871` (one example, the November profile): the stored
  numbers.
* `entries0864_eq` to `entries0871_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `864` of the mesh, as the kernel computes them. -/
noncomputable def entries0864 : ℕ := kernel_nat% (rowPack 864)

/-- The stored number is `rowPack 864`. -/
theorem entries0864_eq : rowPack 864 = entries0864 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `865` of the mesh, as the kernel computes them. -/
noncomputable def entries0865 : ℕ := kernel_nat% (rowPack 865)

/-- The stored number is `rowPack 865`. -/
theorem entries0865_eq : rowPack 865 = entries0865 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `866` of the mesh, as the kernel computes them. -/
noncomputable def entries0866 : ℕ := kernel_nat% (rowPack 866)

/-- The stored number is `rowPack 866`. -/
theorem entries0866_eq : rowPack 866 = entries0866 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `867` of the mesh, as the kernel computes them. -/
noncomputable def entries0867 : ℕ := kernel_nat% (rowPack 867)

/-- The stored number is `rowPack 867`. -/
theorem entries0867_eq : rowPack 867 = entries0867 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `868` of the mesh, as the kernel computes them. -/
noncomputable def entries0868 : ℕ := kernel_nat% (rowPack 868)

/-- The stored number is `rowPack 868`. -/
theorem entries0868_eq : rowPack 868 = entries0868 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `869` of the mesh, as the kernel computes them. -/
noncomputable def entries0869 : ℕ := kernel_nat% (rowPack 869)

/-- The stored number is `rowPack 869`. -/
theorem entries0869_eq : rowPack 869 = entries0869 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `870` of the mesh, as the kernel computes them. -/
noncomputable def entries0870 : ℕ := kernel_nat% (rowPack 870)

/-- The stored number is `rowPack 870`. -/
theorem entries0870_eq : rowPack 870 = entries0870 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `871` of the mesh, as the kernel computes them. -/
noncomputable def entries0871 : ℕ := kernel_nat% (rowPack 871)

/-- The stored number is `rowPack 871`. -/
theorem entries0871_eq : rowPack 871 = entries0871 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
