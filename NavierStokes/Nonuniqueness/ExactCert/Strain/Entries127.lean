/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries119
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests118

/-!
# The rows 1016 to 1023 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1016` to `1023` of the mesh `β_j = j π / 2820`?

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

* `entries1016` to `entries1023` (one example, the November profile): the stored
  numbers.
* `entries1016_eq` to `entries1023_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1016` of the mesh, as the kernel computes them. -/
noncomputable def entries1016 : ℕ := kernel_nat% (rowPack 1016)

/-- The stored number is `rowPack 1016`. -/
theorem entries1016_eq : rowPack 1016 = entries1016 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1017` of the mesh, as the kernel computes them. -/
noncomputable def entries1017 : ℕ := kernel_nat% (rowPack 1017)

/-- The stored number is `rowPack 1017`. -/
theorem entries1017_eq : rowPack 1017 = entries1017 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1018` of the mesh, as the kernel computes them. -/
noncomputable def entries1018 : ℕ := kernel_nat% (rowPack 1018)

/-- The stored number is `rowPack 1018`. -/
theorem entries1018_eq : rowPack 1018 = entries1018 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1019` of the mesh, as the kernel computes them. -/
noncomputable def entries1019 : ℕ := kernel_nat% (rowPack 1019)

/-- The stored number is `rowPack 1019`. -/
theorem entries1019_eq : rowPack 1019 = entries1019 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1020` of the mesh, as the kernel computes them. -/
noncomputable def entries1020 : ℕ := kernel_nat% (rowPack 1020)

/-- The stored number is `rowPack 1020`. -/
theorem entries1020_eq : rowPack 1020 = entries1020 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1021` of the mesh, as the kernel computes them. -/
noncomputable def entries1021 : ℕ := kernel_nat% (rowPack 1021)

/-- The stored number is `rowPack 1021`. -/
theorem entries1021_eq : rowPack 1021 = entries1021 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1022` of the mesh, as the kernel computes them. -/
noncomputable def entries1022 : ℕ := kernel_nat% (rowPack 1022)

/-- The stored number is `rowPack 1022`. -/
theorem entries1022_eq : rowPack 1022 = entries1022 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1023` of the mesh, as the kernel computes them. -/
noncomputable def entries1023 : ℕ := kernel_nat% (rowPack 1023)

/-- The stored number is `rowPack 1023`. -/
theorem entries1023_eq : rowPack 1023 = entries1023 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
