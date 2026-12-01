/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries111
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests110

/-!
# The rows 952 to 959 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `952` to `959` of the mesh `β_j = j π / 2820`?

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

* `entries0952` to `entries0959` (one example, the November profile): the stored
  numbers.
* `entries0952_eq` to `entries0959_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `952` of the mesh, as the kernel computes them. -/
noncomputable def entries0952 : ℕ := kernel_nat% (rowPack 952)

/-- The stored number is `rowPack 952`. -/
theorem entries0952_eq : rowPack 952 = entries0952 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `953` of the mesh, as the kernel computes them. -/
noncomputable def entries0953 : ℕ := kernel_nat% (rowPack 953)

/-- The stored number is `rowPack 953`. -/
theorem entries0953_eq : rowPack 953 = entries0953 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `954` of the mesh, as the kernel computes them. -/
noncomputable def entries0954 : ℕ := kernel_nat% (rowPack 954)

/-- The stored number is `rowPack 954`. -/
theorem entries0954_eq : rowPack 954 = entries0954 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `955` of the mesh, as the kernel computes them. -/
noncomputable def entries0955 : ℕ := kernel_nat% (rowPack 955)

/-- The stored number is `rowPack 955`. -/
theorem entries0955_eq : rowPack 955 = entries0955 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `956` of the mesh, as the kernel computes them. -/
noncomputable def entries0956 : ℕ := kernel_nat% (rowPack 956)

/-- The stored number is `rowPack 956`. -/
theorem entries0956_eq : rowPack 956 = entries0956 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `957` of the mesh, as the kernel computes them. -/
noncomputable def entries0957 : ℕ := kernel_nat% (rowPack 957)

/-- The stored number is `rowPack 957`. -/
theorem entries0957_eq : rowPack 957 = entries0957 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `958` of the mesh, as the kernel computes them. -/
noncomputable def entries0958 : ℕ := kernel_nat% (rowPack 958)

/-- The stored number is `rowPack 958`. -/
theorem entries0958_eq : rowPack 958 = entries0958 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `959` of the mesh, as the kernel computes them. -/
noncomputable def entries0959 : ℕ := kernel_nat% (rowPack 959)

/-- The stored number is `rowPack 959`. -/
theorem entries0959_eq : rowPack 959 = entries0959 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
