/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries110
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests109

/-!
# The rows 944 to 951 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `944` to `951` of the mesh `β_j = j π / 2820`?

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

* `entries0944` to `entries0951` (one example, the November profile): the stored
  numbers.
* `entries0944_eq` to `entries0951_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `944` of the mesh, as the kernel computes them. -/
noncomputable def entries0944 : ℕ := kernel_nat% (rowPack 944)

/-- The stored number is `rowPack 944`. -/
theorem entries0944_eq : rowPack 944 = entries0944 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `945` of the mesh, as the kernel computes them. -/
noncomputable def entries0945 : ℕ := kernel_nat% (rowPack 945)

/-- The stored number is `rowPack 945`. -/
theorem entries0945_eq : rowPack 945 = entries0945 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `946` of the mesh, as the kernel computes them. -/
noncomputable def entries0946 : ℕ := kernel_nat% (rowPack 946)

/-- The stored number is `rowPack 946`. -/
theorem entries0946_eq : rowPack 946 = entries0946 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `947` of the mesh, as the kernel computes them. -/
noncomputable def entries0947 : ℕ := kernel_nat% (rowPack 947)

/-- The stored number is `rowPack 947`. -/
theorem entries0947_eq : rowPack 947 = entries0947 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `948` of the mesh, as the kernel computes them. -/
noncomputable def entries0948 : ℕ := kernel_nat% (rowPack 948)

/-- The stored number is `rowPack 948`. -/
theorem entries0948_eq : rowPack 948 = entries0948 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `949` of the mesh, as the kernel computes them. -/
noncomputable def entries0949 : ℕ := kernel_nat% (rowPack 949)

/-- The stored number is `rowPack 949`. -/
theorem entries0949_eq : rowPack 949 = entries0949 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `950` of the mesh, as the kernel computes them. -/
noncomputable def entries0950 : ℕ := kernel_nat% (rowPack 950)

/-- The stored number is `rowPack 950`. -/
theorem entries0950_eq : rowPack 950 = entries0950 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `951` of the mesh, as the kernel computes them. -/
noncomputable def entries0951 : ℕ := kernel_nat% (rowPack 951)

/-- The stored number is `rowPack 951`. -/
theorem entries0951_eq : rowPack 951 = entries0951 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
