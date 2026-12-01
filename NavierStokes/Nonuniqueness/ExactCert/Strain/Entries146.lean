/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries138
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests137

/-!
# The rows 1168 to 1175 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1168` to `1175` of the mesh `β_j = j π / 2820`?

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

* `entries1168` to `entries1175` (one example, the November profile): the stored
  numbers.
* `entries1168_eq` to `entries1175_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1168` of the mesh, as the kernel computes them. -/
noncomputable def entries1168 : ℕ := kernel_nat% (rowPack 1168)

/-- The stored number is `rowPack 1168`. -/
theorem entries1168_eq : rowPack 1168 = entries1168 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1169` of the mesh, as the kernel computes them. -/
noncomputable def entries1169 : ℕ := kernel_nat% (rowPack 1169)

/-- The stored number is `rowPack 1169`. -/
theorem entries1169_eq : rowPack 1169 = entries1169 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1170` of the mesh, as the kernel computes them. -/
noncomputable def entries1170 : ℕ := kernel_nat% (rowPack 1170)

/-- The stored number is `rowPack 1170`. -/
theorem entries1170_eq : rowPack 1170 = entries1170 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1171` of the mesh, as the kernel computes them. -/
noncomputable def entries1171 : ℕ := kernel_nat% (rowPack 1171)

/-- The stored number is `rowPack 1171`. -/
theorem entries1171_eq : rowPack 1171 = entries1171 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1172` of the mesh, as the kernel computes them. -/
noncomputable def entries1172 : ℕ := kernel_nat% (rowPack 1172)

/-- The stored number is `rowPack 1172`. -/
theorem entries1172_eq : rowPack 1172 = entries1172 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1173` of the mesh, as the kernel computes them. -/
noncomputable def entries1173 : ℕ := kernel_nat% (rowPack 1173)

/-- The stored number is `rowPack 1173`. -/
theorem entries1173_eq : rowPack 1173 = entries1173 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1174` of the mesh, as the kernel computes them. -/
noncomputable def entries1174 : ℕ := kernel_nat% (rowPack 1174)

/-- The stored number is `rowPack 1174`. -/
theorem entries1174_eq : rowPack 1174 = entries1174 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1175` of the mesh, as the kernel computes them. -/
noncomputable def entries1175 : ℕ := kernel_nat% (rowPack 1175)

/-- The stored number is `rowPack 1175`. -/
theorem entries1175_eq : rowPack 1175 = entries1175 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
