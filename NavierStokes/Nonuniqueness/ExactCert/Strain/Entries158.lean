/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries150
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests149

/-!
# The rows 1264 to 1271 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1264` to `1271` of the mesh `β_j = j π / 2820`?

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

* `entries1264` to `entries1271` (one example, the November profile): the stored
  numbers.
* `entries1264_eq` to `entries1271_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1264` of the mesh, as the kernel computes them. -/
noncomputable def entries1264 : ℕ := kernel_nat% (rowPack 1264)

/-- The stored number is `rowPack 1264`. -/
theorem entries1264_eq : rowPack 1264 = entries1264 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1265` of the mesh, as the kernel computes them. -/
noncomputable def entries1265 : ℕ := kernel_nat% (rowPack 1265)

/-- The stored number is `rowPack 1265`. -/
theorem entries1265_eq : rowPack 1265 = entries1265 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1266` of the mesh, as the kernel computes them. -/
noncomputable def entries1266 : ℕ := kernel_nat% (rowPack 1266)

/-- The stored number is `rowPack 1266`. -/
theorem entries1266_eq : rowPack 1266 = entries1266 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1267` of the mesh, as the kernel computes them. -/
noncomputable def entries1267 : ℕ := kernel_nat% (rowPack 1267)

/-- The stored number is `rowPack 1267`. -/
theorem entries1267_eq : rowPack 1267 = entries1267 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1268` of the mesh, as the kernel computes them. -/
noncomputable def entries1268 : ℕ := kernel_nat% (rowPack 1268)

/-- The stored number is `rowPack 1268`. -/
theorem entries1268_eq : rowPack 1268 = entries1268 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1269` of the mesh, as the kernel computes them. -/
noncomputable def entries1269 : ℕ := kernel_nat% (rowPack 1269)

/-- The stored number is `rowPack 1269`. -/
theorem entries1269_eq : rowPack 1269 = entries1269 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1270` of the mesh, as the kernel computes them. -/
noncomputable def entries1270 : ℕ := kernel_nat% (rowPack 1270)

/-- The stored number is `rowPack 1270`. -/
theorem entries1270_eq : rowPack 1270 = entries1270 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1271` of the mesh, as the kernel computes them. -/
noncomputable def entries1271 : ℕ := kernel_nat% (rowPack 1271)

/-- The stored number is `rowPack 1271`. -/
theorem entries1271_eq : rowPack 1271 = entries1271 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
