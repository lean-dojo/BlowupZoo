/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries156
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests155

/-!
# The rows 1312 to 1319 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `1312` to `1319` of the mesh `β_j = j π / 2820`?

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

* `entries1312` to `entries1319` (one example, the November profile): the stored
  numbers.
* `entries1312_eq` to `entries1319_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `1312` of the mesh, as the kernel computes them. -/
noncomputable def entries1312 : ℕ := kernel_nat% (rowPack 1312)

/-- The stored number is `rowPack 1312`. -/
theorem entries1312_eq : rowPack 1312 = entries1312 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1313` of the mesh, as the kernel computes them. -/
noncomputable def entries1313 : ℕ := kernel_nat% (rowPack 1313)

/-- The stored number is `rowPack 1313`. -/
theorem entries1313_eq : rowPack 1313 = entries1313 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1314` of the mesh, as the kernel computes them. -/
noncomputable def entries1314 : ℕ := kernel_nat% (rowPack 1314)

/-- The stored number is `rowPack 1314`. -/
theorem entries1314_eq : rowPack 1314 = entries1314 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1315` of the mesh, as the kernel computes them. -/
noncomputable def entries1315 : ℕ := kernel_nat% (rowPack 1315)

/-- The stored number is `rowPack 1315`. -/
theorem entries1315_eq : rowPack 1315 = entries1315 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1316` of the mesh, as the kernel computes them. -/
noncomputable def entries1316 : ℕ := kernel_nat% (rowPack 1316)

/-- The stored number is `rowPack 1316`. -/
theorem entries1316_eq : rowPack 1316 = entries1316 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1317` of the mesh, as the kernel computes them. -/
noncomputable def entries1317 : ℕ := kernel_nat% (rowPack 1317)

/-- The stored number is `rowPack 1317`. -/
theorem entries1317_eq : rowPack 1317 = entries1317 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1318` of the mesh, as the kernel computes them. -/
noncomputable def entries1318 : ℕ := kernel_nat% (rowPack 1318)

/-- The stored number is `rowPack 1318`. -/
theorem entries1318_eq : rowPack 1318 = entries1318 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `1319` of the mesh, as the kernel computes them. -/
noncomputable def entries1319 : ℕ := kernel_nat% (rowPack 1319)

/-- The stored number is `rowPack 1319`. -/
theorem entries1319_eq : rowPack 1319 = entries1319 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
