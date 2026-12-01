/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries006
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests005

/-!
# The rows 112 to 119 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `112` to `119` of the mesh `β_j = j π / 2820`?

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

* `entries0112` to `entries0119` (one example, the November profile): the stored
  numbers.
* `entries0112_eq` to `entries0119_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `112` of the mesh, as the kernel computes them. -/
noncomputable def entries0112 : ℕ := kernel_nat% (rowPack 112)

/-- The stored number is `rowPack 112`. -/
theorem entries0112_eq : rowPack 112 = entries0112 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `113` of the mesh, as the kernel computes them. -/
noncomputable def entries0113 : ℕ := kernel_nat% (rowPack 113)

/-- The stored number is `rowPack 113`. -/
theorem entries0113_eq : rowPack 113 = entries0113 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `114` of the mesh, as the kernel computes them. -/
noncomputable def entries0114 : ℕ := kernel_nat% (rowPack 114)

/-- The stored number is `rowPack 114`. -/
theorem entries0114_eq : rowPack 114 = entries0114 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `115` of the mesh, as the kernel computes them. -/
noncomputable def entries0115 : ℕ := kernel_nat% (rowPack 115)

/-- The stored number is `rowPack 115`. -/
theorem entries0115_eq : rowPack 115 = entries0115 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `116` of the mesh, as the kernel computes them. -/
noncomputable def entries0116 : ℕ := kernel_nat% (rowPack 116)

/-- The stored number is `rowPack 116`. -/
theorem entries0116_eq : rowPack 116 = entries0116 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `117` of the mesh, as the kernel computes them. -/
noncomputable def entries0117 : ℕ := kernel_nat% (rowPack 117)

/-- The stored number is `rowPack 117`. -/
theorem entries0117_eq : rowPack 117 = entries0117 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `118` of the mesh, as the kernel computes them. -/
noncomputable def entries0118 : ℕ := kernel_nat% (rowPack 118)

/-- The stored number is `rowPack 118`. -/
theorem entries0118_eq : rowPack 118 = entries0118 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `119` of the mesh, as the kernel computes them. -/
noncomputable def entries0119 : ℕ := kernel_nat% (rowPack 119)

/-- The stored number is `rowPack 119`. -/
theorem entries0119_eq : rowPack 119 = entries0119 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
