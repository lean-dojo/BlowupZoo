/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries005
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests004

/-!
# The rows 104 to 111 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `104` to `111` of the mesh `β_j = j π / 2820`?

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

* `entries0104` to `entries0111` (one example, the November profile): the stored
  numbers.
* `entries0104_eq` to `entries0111_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `104` of the mesh, as the kernel computes them. -/
noncomputable def entries0104 : ℕ := kernel_nat% (rowPack 104)

/-- The stored number is `rowPack 104`. -/
theorem entries0104_eq : rowPack 104 = entries0104 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `105` of the mesh, as the kernel computes them. -/
noncomputable def entries0105 : ℕ := kernel_nat% (rowPack 105)

/-- The stored number is `rowPack 105`. -/
theorem entries0105_eq : rowPack 105 = entries0105 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `106` of the mesh, as the kernel computes them. -/
noncomputable def entries0106 : ℕ := kernel_nat% (rowPack 106)

/-- The stored number is `rowPack 106`. -/
theorem entries0106_eq : rowPack 106 = entries0106 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `107` of the mesh, as the kernel computes them. -/
noncomputable def entries0107 : ℕ := kernel_nat% (rowPack 107)

/-- The stored number is `rowPack 107`. -/
theorem entries0107_eq : rowPack 107 = entries0107 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `108` of the mesh, as the kernel computes them. -/
noncomputable def entries0108 : ℕ := kernel_nat% (rowPack 108)

/-- The stored number is `rowPack 108`. -/
theorem entries0108_eq : rowPack 108 = entries0108 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `109` of the mesh, as the kernel computes them. -/
noncomputable def entries0109 : ℕ := kernel_nat% (rowPack 109)

/-- The stored number is `rowPack 109`. -/
theorem entries0109_eq : rowPack 109 = entries0109 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `110` of the mesh, as the kernel computes them. -/
noncomputable def entries0110 : ℕ := kernel_nat% (rowPack 110)

/-- The stored number is `rowPack 110`. -/
theorem entries0110_eq : rowPack 110 = entries0110 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `111` of the mesh, as the kernel computes them. -/
noncomputable def entries0111 : ℕ := kernel_nat% (rowPack 111)

/-- The stored number is `rowPack 111`. -/
theorem entries0111_eq : rowPack 111 = entries0111 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
