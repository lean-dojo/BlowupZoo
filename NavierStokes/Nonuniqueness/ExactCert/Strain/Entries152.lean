/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries144
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests143

/-!
# The rows 1216 to 1223 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1216` to `1223` of the mesh `β_j = j π / 2820`?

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

* `entries1216` to `entries1223` (one example, the November profile): the stored
  numbers.
* `entries1216_eq` to `entries1223_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1216` of the mesh, as the kernel computes them. -/
noncomputable def entries1216 : ℕ := kernel_nat% (rowPack 1216)

/-- The stored number is `rowPack 1216`. -/
theorem entries1216_eq : rowPack 1216 = entries1216 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1217` of the mesh, as the kernel computes them. -/
noncomputable def entries1217 : ℕ := kernel_nat% (rowPack 1217)

/-- The stored number is `rowPack 1217`. -/
theorem entries1217_eq : rowPack 1217 = entries1217 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1218` of the mesh, as the kernel computes them. -/
noncomputable def entries1218 : ℕ := kernel_nat% (rowPack 1218)

/-- The stored number is `rowPack 1218`. -/
theorem entries1218_eq : rowPack 1218 = entries1218 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1219` of the mesh, as the kernel computes them. -/
noncomputable def entries1219 : ℕ := kernel_nat% (rowPack 1219)

/-- The stored number is `rowPack 1219`. -/
theorem entries1219_eq : rowPack 1219 = entries1219 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1220` of the mesh, as the kernel computes them. -/
noncomputable def entries1220 : ℕ := kernel_nat% (rowPack 1220)

/-- The stored number is `rowPack 1220`. -/
theorem entries1220_eq : rowPack 1220 = entries1220 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1221` of the mesh, as the kernel computes them. -/
noncomputable def entries1221 : ℕ := kernel_nat% (rowPack 1221)

/-- The stored number is `rowPack 1221`. -/
theorem entries1221_eq : rowPack 1221 = entries1221 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1222` of the mesh, as the kernel computes them. -/
noncomputable def entries1222 : ℕ := kernel_nat% (rowPack 1222)

/-- The stored number is `rowPack 1222`. -/
theorem entries1222_eq : rowPack 1222 = entries1222 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1223` of the mesh, as the kernel computes them. -/
noncomputable def entries1223 : ℕ := kernel_nat% (rowPack 1223)

/-- The stored number is `rowPack 1223`. -/
theorem entries1223_eq : rowPack 1223 = entries1223 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
