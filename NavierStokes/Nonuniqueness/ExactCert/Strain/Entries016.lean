/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries008
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests007

/-!
# The rows 128 to 135 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `128` to `135` of the mesh `β_j = j π / 2820`?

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

* `entries0128` to `entries0135` (one example, the November profile): the stored
  numbers.
* `entries0128_eq` to `entries0135_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `128` of the mesh, as the kernel computes them. -/
noncomputable def entries0128 : ℕ := kernel_nat% (rowPack 128)

/-- The stored number is `rowPack 128`. -/
theorem entries0128_eq : rowPack 128 = entries0128 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `129` of the mesh, as the kernel computes them. -/
noncomputable def entries0129 : ℕ := kernel_nat% (rowPack 129)

/-- The stored number is `rowPack 129`. -/
theorem entries0129_eq : rowPack 129 = entries0129 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `130` of the mesh, as the kernel computes them. -/
noncomputable def entries0130 : ℕ := kernel_nat% (rowPack 130)

/-- The stored number is `rowPack 130`. -/
theorem entries0130_eq : rowPack 130 = entries0130 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `131` of the mesh, as the kernel computes them. -/
noncomputable def entries0131 : ℕ := kernel_nat% (rowPack 131)

/-- The stored number is `rowPack 131`. -/
theorem entries0131_eq : rowPack 131 = entries0131 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `132` of the mesh, as the kernel computes them. -/
noncomputable def entries0132 : ℕ := kernel_nat% (rowPack 132)

/-- The stored number is `rowPack 132`. -/
theorem entries0132_eq : rowPack 132 = entries0132 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `133` of the mesh, as the kernel computes them. -/
noncomputable def entries0133 : ℕ := kernel_nat% (rowPack 133)

/-- The stored number is `rowPack 133`. -/
theorem entries0133_eq : rowPack 133 = entries0133 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `134` of the mesh, as the kernel computes them. -/
noncomputable def entries0134 : ℕ := kernel_nat% (rowPack 134)

/-- The stored number is `rowPack 134`. -/
theorem entries0134_eq : rowPack 134 = entries0134 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `135` of the mesh, as the kernel computes them. -/
noncomputable def entries0135 : ℕ := kernel_nat% (rowPack 135)

/-- The stored number is `rowPack 135`. -/
theorem entries0135_eq : rowPack 135 = entries0135 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
