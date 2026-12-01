/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries106
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests105

/-!
# The rows 912 to 919 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `912` to `919` of the mesh `β_j = j π / 2820`?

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

* `entries0912` to `entries0919` (one example, the November profile): the stored
  numbers.
* `entries0912_eq` to `entries0919_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `912` of the mesh, as the kernel computes them. -/
noncomputable def entries0912 : ℕ := kernel_nat% (rowPack 912)

/-- The stored number is `rowPack 912`. -/
theorem entries0912_eq : rowPack 912 = entries0912 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `913` of the mesh, as the kernel computes them. -/
noncomputable def entries0913 : ℕ := kernel_nat% (rowPack 913)

/-- The stored number is `rowPack 913`. -/
theorem entries0913_eq : rowPack 913 = entries0913 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `914` of the mesh, as the kernel computes them. -/
noncomputable def entries0914 : ℕ := kernel_nat% (rowPack 914)

/-- The stored number is `rowPack 914`. -/
theorem entries0914_eq : rowPack 914 = entries0914 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `915` of the mesh, as the kernel computes them. -/
noncomputable def entries0915 : ℕ := kernel_nat% (rowPack 915)

/-- The stored number is `rowPack 915`. -/
theorem entries0915_eq : rowPack 915 = entries0915 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `916` of the mesh, as the kernel computes them. -/
noncomputable def entries0916 : ℕ := kernel_nat% (rowPack 916)

/-- The stored number is `rowPack 916`. -/
theorem entries0916_eq : rowPack 916 = entries0916 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `917` of the mesh, as the kernel computes them. -/
noncomputable def entries0917 : ℕ := kernel_nat% (rowPack 917)

/-- The stored number is `rowPack 917`. -/
theorem entries0917_eq : rowPack 917 = entries0917 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `918` of the mesh, as the kernel computes them. -/
noncomputable def entries0918 : ℕ := kernel_nat% (rowPack 918)

/-- The stored number is `rowPack 918`. -/
theorem entries0918_eq : rowPack 918 = entries0918 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `919` of the mesh, as the kernel computes them. -/
noncomputable def entries0919 : ℕ := kernel_nat% (rowPack 919)

/-- The stored number is `rowPack 919`. -/
theorem entries0919_eq : rowPack 919 = entries0919 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
