/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries087
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests086

/-!
# The rows 760 to 767 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `760` to `767` of the mesh `β_j = j π / 2820`?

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

* `entries0760` to `entries0767` (one example, the November profile): the stored
  numbers.
* `entries0760_eq` to `entries0767_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `760` of the mesh, as the kernel computes them. -/
noncomputable def entries0760 : ℕ := kernel_nat% (rowPack 760)

/-- The stored number is `rowPack 760`. -/
theorem entries0760_eq : rowPack 760 = entries0760 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `761` of the mesh, as the kernel computes them. -/
noncomputable def entries0761 : ℕ := kernel_nat% (rowPack 761)

/-- The stored number is `rowPack 761`. -/
theorem entries0761_eq : rowPack 761 = entries0761 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `762` of the mesh, as the kernel computes them. -/
noncomputable def entries0762 : ℕ := kernel_nat% (rowPack 762)

/-- The stored number is `rowPack 762`. -/
theorem entries0762_eq : rowPack 762 = entries0762 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `763` of the mesh, as the kernel computes them. -/
noncomputable def entries0763 : ℕ := kernel_nat% (rowPack 763)

/-- The stored number is `rowPack 763`. -/
theorem entries0763_eq : rowPack 763 = entries0763 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `764` of the mesh, as the kernel computes them. -/
noncomputable def entries0764 : ℕ := kernel_nat% (rowPack 764)

/-- The stored number is `rowPack 764`. -/
theorem entries0764_eq : rowPack 764 = entries0764 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `765` of the mesh, as the kernel computes them. -/
noncomputable def entries0765 : ℕ := kernel_nat% (rowPack 765)

/-- The stored number is `rowPack 765`. -/
theorem entries0765_eq : rowPack 765 = entries0765 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `766` of the mesh, as the kernel computes them. -/
noncomputable def entries0766 : ℕ := kernel_nat% (rowPack 766)

/-- The stored number is `rowPack 766`. -/
theorem entries0766_eq : rowPack 766 = entries0766 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `767` of the mesh, as the kernel computes them. -/
noncomputable def entries0767 : ℕ := kernel_nat% (rowPack 767)

/-- The stored number is `rowPack 767`. -/
theorem entries0767_eq : rowPack 767 = entries0767 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
