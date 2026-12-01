/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries103
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests102

/-!
# The rows 888 to 895 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `888` to `895` of the mesh `β_j = j π / 2820`?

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

* `entries0888` to `entries0895` (one example, the November profile): the stored
  numbers.
* `entries0888_eq` to `entries0895_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `888` of the mesh, as the kernel computes them. -/
noncomputable def entries0888 : ℕ := kernel_nat% (rowPack 888)

/-- The stored number is `rowPack 888`. -/
theorem entries0888_eq : rowPack 888 = entries0888 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `889` of the mesh, as the kernel computes them. -/
noncomputable def entries0889 : ℕ := kernel_nat% (rowPack 889)

/-- The stored number is `rowPack 889`. -/
theorem entries0889_eq : rowPack 889 = entries0889 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `890` of the mesh, as the kernel computes them. -/
noncomputable def entries0890 : ℕ := kernel_nat% (rowPack 890)

/-- The stored number is `rowPack 890`. -/
theorem entries0890_eq : rowPack 890 = entries0890 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `891` of the mesh, as the kernel computes them. -/
noncomputable def entries0891 : ℕ := kernel_nat% (rowPack 891)

/-- The stored number is `rowPack 891`. -/
theorem entries0891_eq : rowPack 891 = entries0891 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `892` of the mesh, as the kernel computes them. -/
noncomputable def entries0892 : ℕ := kernel_nat% (rowPack 892)

/-- The stored number is `rowPack 892`. -/
theorem entries0892_eq : rowPack 892 = entries0892 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `893` of the mesh, as the kernel computes them. -/
noncomputable def entries0893 : ℕ := kernel_nat% (rowPack 893)

/-- The stored number is `rowPack 893`. -/
theorem entries0893_eq : rowPack 893 = entries0893 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `894` of the mesh, as the kernel computes them. -/
noncomputable def entries0894 : ℕ := kernel_nat% (rowPack 894)

/-- The stored number is `rowPack 894`. -/
theorem entries0894_eq : rowPack 894 = entries0894 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `895` of the mesh, as the kernel computes them. -/
noncomputable def entries0895 : ℕ := kernel_nat% (rowPack 895)

/-- The stored number is `rowPack 895`. -/
theorem entries0895_eq : rowPack 895 = entries0895 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
