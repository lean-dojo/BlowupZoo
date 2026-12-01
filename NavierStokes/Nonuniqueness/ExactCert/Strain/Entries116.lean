/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries108
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests107

/-!
# The rows 928 to 935 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `928` to `935` of the mesh `β_j = j π / 2820`?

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

* `entries0928` to `entries0935` (one example, the November profile): the stored
  numbers.
* `entries0928_eq` to `entries0935_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `928` of the mesh, as the kernel computes them. -/
noncomputable def entries0928 : ℕ := kernel_nat% (rowPack 928)

/-- The stored number is `rowPack 928`. -/
theorem entries0928_eq : rowPack 928 = entries0928 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `929` of the mesh, as the kernel computes them. -/
noncomputable def entries0929 : ℕ := kernel_nat% (rowPack 929)

/-- The stored number is `rowPack 929`. -/
theorem entries0929_eq : rowPack 929 = entries0929 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `930` of the mesh, as the kernel computes them. -/
noncomputable def entries0930 : ℕ := kernel_nat% (rowPack 930)

/-- The stored number is `rowPack 930`. -/
theorem entries0930_eq : rowPack 930 = entries0930 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `931` of the mesh, as the kernel computes them. -/
noncomputable def entries0931 : ℕ := kernel_nat% (rowPack 931)

/-- The stored number is `rowPack 931`. -/
theorem entries0931_eq : rowPack 931 = entries0931 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `932` of the mesh, as the kernel computes them. -/
noncomputable def entries0932 : ℕ := kernel_nat% (rowPack 932)

/-- The stored number is `rowPack 932`. -/
theorem entries0932_eq : rowPack 932 = entries0932 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `933` of the mesh, as the kernel computes them. -/
noncomputable def entries0933 : ℕ := kernel_nat% (rowPack 933)

/-- The stored number is `rowPack 933`. -/
theorem entries0933_eq : rowPack 933 = entries0933 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `934` of the mesh, as the kernel computes them. -/
noncomputable def entries0934 : ℕ := kernel_nat% (rowPack 934)

/-- The stored number is `rowPack 934`. -/
theorem entries0934_eq : rowPack 934 = entries0934 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `935` of the mesh, as the kernel computes them. -/
noncomputable def entries0935 : ℕ := kernel_nat% (rowPack 935)

/-- The stored number is `rowPack 935`. -/
theorem entries0935_eq : rowPack 935 = entries0935 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
