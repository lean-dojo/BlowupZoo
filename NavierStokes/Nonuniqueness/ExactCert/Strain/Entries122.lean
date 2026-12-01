/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries114
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests113

/-!
# The rows 976 to 983 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `976` to `983` of the mesh `β_j = j π / 2820`?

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

* `entries0976` to `entries0983` (one example, the November profile): the stored
  numbers.
* `entries0976_eq` to `entries0983_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `976` of the mesh, as the kernel computes them. -/
noncomputable def entries0976 : ℕ := kernel_nat% (rowPack 976)

/-- The stored number is `rowPack 976`. -/
theorem entries0976_eq : rowPack 976 = entries0976 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `977` of the mesh, as the kernel computes them. -/
noncomputable def entries0977 : ℕ := kernel_nat% (rowPack 977)

/-- The stored number is `rowPack 977`. -/
theorem entries0977_eq : rowPack 977 = entries0977 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `978` of the mesh, as the kernel computes them. -/
noncomputable def entries0978 : ℕ := kernel_nat% (rowPack 978)

/-- The stored number is `rowPack 978`. -/
theorem entries0978_eq : rowPack 978 = entries0978 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `979` of the mesh, as the kernel computes them. -/
noncomputable def entries0979 : ℕ := kernel_nat% (rowPack 979)

/-- The stored number is `rowPack 979`. -/
theorem entries0979_eq : rowPack 979 = entries0979 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `980` of the mesh, as the kernel computes them. -/
noncomputable def entries0980 : ℕ := kernel_nat% (rowPack 980)

/-- The stored number is `rowPack 980`. -/
theorem entries0980_eq : rowPack 980 = entries0980 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `981` of the mesh, as the kernel computes them. -/
noncomputable def entries0981 : ℕ := kernel_nat% (rowPack 981)

/-- The stored number is `rowPack 981`. -/
theorem entries0981_eq : rowPack 981 = entries0981 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `982` of the mesh, as the kernel computes them. -/
noncomputable def entries0982 : ℕ := kernel_nat% (rowPack 982)

/-- The stored number is `rowPack 982`. -/
theorem entries0982_eq : rowPack 982 = entries0982 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `983` of the mesh, as the kernel computes them. -/
noncomputable def entries0983 : ℕ := kernel_nat% (rowPack 983)

/-- The stored number is `rowPack 983`. -/
theorem entries0983_eq : rowPack 983 = entries0983 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
