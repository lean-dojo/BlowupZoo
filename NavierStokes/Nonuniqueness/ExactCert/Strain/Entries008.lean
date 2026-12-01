/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries000

/-!
# The rows 64 to 71 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `64` to `71` of the mesh `β_j = j π / 2820`?

## The idea

For each row the kernel's evaluator forms 12 factor rows of the residual program at the 1411 nodes
in `θ` and the six entries of the symmetric part at every node, and packs them into one number
(`kernel_nat%`). The number is stored as a literal, and a second kernel run compares it with its
definition. A later test of the row or of a neighbour reads the literal, so each row is formed twice
and no test forms it again. One declaration holds one row, so that the kernel releases the numbers
of a row before the next. The module imports the `Entries` module 8 places before it only to be
built after it: the modules form 8 chains, so a build runs at most 8 kernel checks of rows at a
time, and it tests a block of rows before it stores the next block of its chain.

## Main results

* `entries0064` to `entries0071` (one example, the November profile): the stored
  numbers.
* `entries0064_eq` to `entries0071_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `64` of the mesh, as the kernel computes them. -/
noncomputable def entries0064 : ℕ := kernel_nat% (rowPack 64)

/-- The stored number is `rowPack 64`. -/
theorem entries0064_eq : rowPack 64 = entries0064 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `65` of the mesh, as the kernel computes them. -/
noncomputable def entries0065 : ℕ := kernel_nat% (rowPack 65)

/-- The stored number is `rowPack 65`. -/
theorem entries0065_eq : rowPack 65 = entries0065 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `66` of the mesh, as the kernel computes them. -/
noncomputable def entries0066 : ℕ := kernel_nat% (rowPack 66)

/-- The stored number is `rowPack 66`. -/
theorem entries0066_eq : rowPack 66 = entries0066 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `67` of the mesh, as the kernel computes them. -/
noncomputable def entries0067 : ℕ := kernel_nat% (rowPack 67)

/-- The stored number is `rowPack 67`. -/
theorem entries0067_eq : rowPack 67 = entries0067 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `68` of the mesh, as the kernel computes them. -/
noncomputable def entries0068 : ℕ := kernel_nat% (rowPack 68)

/-- The stored number is `rowPack 68`. -/
theorem entries0068_eq : rowPack 68 = entries0068 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `69` of the mesh, as the kernel computes them. -/
noncomputable def entries0069 : ℕ := kernel_nat% (rowPack 69)

/-- The stored number is `rowPack 69`. -/
theorem entries0069_eq : rowPack 69 = entries0069 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `70` of the mesh, as the kernel computes them. -/
noncomputable def entries0070 : ℕ := kernel_nat% (rowPack 70)

/-- The stored number is `rowPack 70`. -/
theorem entries0070_eq : rowPack 70 = entries0070 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `71` of the mesh, as the kernel computes them. -/
noncomputable def entries0071 : ℕ := kernel_nat% (rowPack 71)

/-- The stored number is `rowPack 71`. -/
theorem entries0071_eq : rowPack 71 = entries0071 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
