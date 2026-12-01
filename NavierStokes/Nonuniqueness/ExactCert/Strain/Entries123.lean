/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries115
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests114

/-!
# The rows 984 to 991 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `984` to `991` of the mesh `β_j = j π / 2820`?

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

* `entries0984` to `entries0991` (one example, the November profile): the stored
  numbers.
* `entries0984_eq` to `entries0991_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `984` of the mesh, as the kernel computes them. -/
noncomputable def entries0984 : ℕ := kernel_nat% (rowPack 984)

/-- The stored number is `rowPack 984`. -/
theorem entries0984_eq : rowPack 984 = entries0984 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `985` of the mesh, as the kernel computes them. -/
noncomputable def entries0985 : ℕ := kernel_nat% (rowPack 985)

/-- The stored number is `rowPack 985`. -/
theorem entries0985_eq : rowPack 985 = entries0985 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `986` of the mesh, as the kernel computes them. -/
noncomputable def entries0986 : ℕ := kernel_nat% (rowPack 986)

/-- The stored number is `rowPack 986`. -/
theorem entries0986_eq : rowPack 986 = entries0986 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `987` of the mesh, as the kernel computes them. -/
noncomputable def entries0987 : ℕ := kernel_nat% (rowPack 987)

/-- The stored number is `rowPack 987`. -/
theorem entries0987_eq : rowPack 987 = entries0987 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `988` of the mesh, as the kernel computes them. -/
noncomputable def entries0988 : ℕ := kernel_nat% (rowPack 988)

/-- The stored number is `rowPack 988`. -/
theorem entries0988_eq : rowPack 988 = entries0988 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `989` of the mesh, as the kernel computes them. -/
noncomputable def entries0989 : ℕ := kernel_nat% (rowPack 989)

/-- The stored number is `rowPack 989`. -/
theorem entries0989_eq : rowPack 989 = entries0989 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `990` of the mesh, as the kernel computes them. -/
noncomputable def entries0990 : ℕ := kernel_nat% (rowPack 990)

/-- The stored number is `rowPack 990`. -/
theorem entries0990_eq : rowPack 990 = entries0990 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `991` of the mesh, as the kernel computes them. -/
noncomputable def entries0991 : ℕ := kernel_nat% (rowPack 991)

/-- The stored number is `rowPack 991`. -/
theorem entries0991_eq : rowPack 991 = entries0991 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
