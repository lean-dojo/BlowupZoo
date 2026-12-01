/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries037
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests036

/-!
# The rows 360 to 367 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `360` to `367` of the mesh `β_j = j π / 2820`?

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

* `entries0360` to `entries0367` (one example, the November profile): the stored
  numbers.
* `entries0360_eq` to `entries0367_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `360` of the mesh, as the kernel computes them. -/
noncomputable def entries0360 : ℕ := kernel_nat% (rowPack 360)

/-- The stored number is `rowPack 360`. -/
theorem entries0360_eq : rowPack 360 = entries0360 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `361` of the mesh, as the kernel computes them. -/
noncomputable def entries0361 : ℕ := kernel_nat% (rowPack 361)

/-- The stored number is `rowPack 361`. -/
theorem entries0361_eq : rowPack 361 = entries0361 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `362` of the mesh, as the kernel computes them. -/
noncomputable def entries0362 : ℕ := kernel_nat% (rowPack 362)

/-- The stored number is `rowPack 362`. -/
theorem entries0362_eq : rowPack 362 = entries0362 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `363` of the mesh, as the kernel computes them. -/
noncomputable def entries0363 : ℕ := kernel_nat% (rowPack 363)

/-- The stored number is `rowPack 363`. -/
theorem entries0363_eq : rowPack 363 = entries0363 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `364` of the mesh, as the kernel computes them. -/
noncomputable def entries0364 : ℕ := kernel_nat% (rowPack 364)

/-- The stored number is `rowPack 364`. -/
theorem entries0364_eq : rowPack 364 = entries0364 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `365` of the mesh, as the kernel computes them. -/
noncomputable def entries0365 : ℕ := kernel_nat% (rowPack 365)

/-- The stored number is `rowPack 365`. -/
theorem entries0365_eq : rowPack 365 = entries0365 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `366` of the mesh, as the kernel computes them. -/
noncomputable def entries0366 : ℕ := kernel_nat% (rowPack 366)

/-- The stored number is `rowPack 366`. -/
theorem entries0366_eq : rowPack 366 = entries0366 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `367` of the mesh, as the kernel computes them. -/
noncomputable def entries0367 : ℕ := kernel_nat% (rowPack 367)

/-- The stored number is `rowPack 367`. -/
theorem entries0367_eq : rowPack 367 = entries0367 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
