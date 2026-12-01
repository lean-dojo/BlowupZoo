/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries116
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests115

/-!
# The rows 992 to 999 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `992` to `999` of the mesh `β_j = j π / 2820`?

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

* `entries0992` to `entries0999` (one example, the November profile): the stored
  numbers.
* `entries0992_eq` to `entries0999_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `992` of the mesh, as the kernel computes them. -/
noncomputable def entries0992 : ℕ := kernel_nat% (rowPack 992)

/-- The stored number is `rowPack 992`. -/
theorem entries0992_eq : rowPack 992 = entries0992 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `993` of the mesh, as the kernel computes them. -/
noncomputable def entries0993 : ℕ := kernel_nat% (rowPack 993)

/-- The stored number is `rowPack 993`. -/
theorem entries0993_eq : rowPack 993 = entries0993 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `994` of the mesh, as the kernel computes them. -/
noncomputable def entries0994 : ℕ := kernel_nat% (rowPack 994)

/-- The stored number is `rowPack 994`. -/
theorem entries0994_eq : rowPack 994 = entries0994 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `995` of the mesh, as the kernel computes them. -/
noncomputable def entries0995 : ℕ := kernel_nat% (rowPack 995)

/-- The stored number is `rowPack 995`. -/
theorem entries0995_eq : rowPack 995 = entries0995 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `996` of the mesh, as the kernel computes them. -/
noncomputable def entries0996 : ℕ := kernel_nat% (rowPack 996)

/-- The stored number is `rowPack 996`. -/
theorem entries0996_eq : rowPack 996 = entries0996 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `997` of the mesh, as the kernel computes them. -/
noncomputable def entries0997 : ℕ := kernel_nat% (rowPack 997)

/-- The stored number is `rowPack 997`. -/
theorem entries0997_eq : rowPack 997 = entries0997 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `998` of the mesh, as the kernel computes them. -/
noncomputable def entries0998 : ℕ := kernel_nat% (rowPack 998)

/-- The stored number is `rowPack 998`. -/
theorem entries0998_eq : rowPack 998 = entries0998 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `999` of the mesh, as the kernel computes them. -/
noncomputable def entries0999 : ℕ := kernel_nat% (rowPack 999)

/-- The stored number is `rowPack 999`. -/
theorem entries0999_eq : rowPack 999 = entries0999 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
