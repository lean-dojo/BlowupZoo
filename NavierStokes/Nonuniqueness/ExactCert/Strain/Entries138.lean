/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries130
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests129

/-!
# The rows 1104 to 1111 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1104` to `1111` of the mesh `β_j = j π / 2820`?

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

* `entries1104` to `entries1111` (one example, the November profile): the stored
  numbers.
* `entries1104_eq` to `entries1111_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1104` of the mesh, as the kernel computes them. -/
noncomputable def entries1104 : ℕ := kernel_nat% (rowPack 1104)

/-- The stored number is `rowPack 1104`. -/
theorem entries1104_eq : rowPack 1104 = entries1104 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1105` of the mesh, as the kernel computes them. -/
noncomputable def entries1105 : ℕ := kernel_nat% (rowPack 1105)

/-- The stored number is `rowPack 1105`. -/
theorem entries1105_eq : rowPack 1105 = entries1105 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1106` of the mesh, as the kernel computes them. -/
noncomputable def entries1106 : ℕ := kernel_nat% (rowPack 1106)

/-- The stored number is `rowPack 1106`. -/
theorem entries1106_eq : rowPack 1106 = entries1106 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1107` of the mesh, as the kernel computes them. -/
noncomputable def entries1107 : ℕ := kernel_nat% (rowPack 1107)

/-- The stored number is `rowPack 1107`. -/
theorem entries1107_eq : rowPack 1107 = entries1107 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1108` of the mesh, as the kernel computes them. -/
noncomputable def entries1108 : ℕ := kernel_nat% (rowPack 1108)

/-- The stored number is `rowPack 1108`. -/
theorem entries1108_eq : rowPack 1108 = entries1108 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1109` of the mesh, as the kernel computes them. -/
noncomputable def entries1109 : ℕ := kernel_nat% (rowPack 1109)

/-- The stored number is `rowPack 1109`. -/
theorem entries1109_eq : rowPack 1109 = entries1109 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1110` of the mesh, as the kernel computes them. -/
noncomputable def entries1110 : ℕ := kernel_nat% (rowPack 1110)

/-- The stored number is `rowPack 1110`. -/
theorem entries1110_eq : rowPack 1110 = entries1110 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1111` of the mesh, as the kernel computes them. -/
noncomputable def entries1111 : ℕ := kernel_nat% (rowPack 1111)

/-- The stored number is `rowPack 1111`. -/
theorem entries1111_eq : rowPack 1111 = entries1111 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
