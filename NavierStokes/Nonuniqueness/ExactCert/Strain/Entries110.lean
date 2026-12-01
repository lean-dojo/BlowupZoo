/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries102
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests101

/-!
# The rows 880 to 887 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `880` to `887` of the mesh `β_j = j π / 2820`?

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

* `entries0880` to `entries0887` (one example, the November profile): the stored
  numbers.
* `entries0880_eq` to `entries0887_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `880` of the mesh, as the kernel computes them. -/
noncomputable def entries0880 : ℕ := kernel_nat% (rowPack 880)

/-- The stored number is `rowPack 880`. -/
theorem entries0880_eq : rowPack 880 = entries0880 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `881` of the mesh, as the kernel computes them. -/
noncomputable def entries0881 : ℕ := kernel_nat% (rowPack 881)

/-- The stored number is `rowPack 881`. -/
theorem entries0881_eq : rowPack 881 = entries0881 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `882` of the mesh, as the kernel computes them. -/
noncomputable def entries0882 : ℕ := kernel_nat% (rowPack 882)

/-- The stored number is `rowPack 882`. -/
theorem entries0882_eq : rowPack 882 = entries0882 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `883` of the mesh, as the kernel computes them. -/
noncomputable def entries0883 : ℕ := kernel_nat% (rowPack 883)

/-- The stored number is `rowPack 883`. -/
theorem entries0883_eq : rowPack 883 = entries0883 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `884` of the mesh, as the kernel computes them. -/
noncomputable def entries0884 : ℕ := kernel_nat% (rowPack 884)

/-- The stored number is `rowPack 884`. -/
theorem entries0884_eq : rowPack 884 = entries0884 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `885` of the mesh, as the kernel computes them. -/
noncomputable def entries0885 : ℕ := kernel_nat% (rowPack 885)

/-- The stored number is `rowPack 885`. -/
theorem entries0885_eq : rowPack 885 = entries0885 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `886` of the mesh, as the kernel computes them. -/
noncomputable def entries0886 : ℕ := kernel_nat% (rowPack 886)

/-- The stored number is `rowPack 886`. -/
theorem entries0886_eq : rowPack 886 = entries0886 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `887` of the mesh, as the kernel computes them. -/
noncomputable def entries0887 : ℕ := kernel_nat% (rowPack 887)

/-- The stored number is `rowPack 887`. -/
theorem entries0887_eq : rowPack 887 = entries0887 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
