/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries084
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests083

/-!
# The rows 736 to 743 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `736` to `743` of the mesh `β_j = j π / 2820`?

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

* `entries0736` to `entries0743` (one example, the November profile): the stored
  numbers.
* `entries0736_eq` to `entries0743_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `736` of the mesh, as the kernel computes them. -/
noncomputable def entries0736 : ℕ := kernel_nat% (rowPack 736)

/-- The stored number is `rowPack 736`. -/
theorem entries0736_eq : rowPack 736 = entries0736 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `737` of the mesh, as the kernel computes them. -/
noncomputable def entries0737 : ℕ := kernel_nat% (rowPack 737)

/-- The stored number is `rowPack 737`. -/
theorem entries0737_eq : rowPack 737 = entries0737 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `738` of the mesh, as the kernel computes them. -/
noncomputable def entries0738 : ℕ := kernel_nat% (rowPack 738)

/-- The stored number is `rowPack 738`. -/
theorem entries0738_eq : rowPack 738 = entries0738 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `739` of the mesh, as the kernel computes them. -/
noncomputable def entries0739 : ℕ := kernel_nat% (rowPack 739)

/-- The stored number is `rowPack 739`. -/
theorem entries0739_eq : rowPack 739 = entries0739 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `740` of the mesh, as the kernel computes them. -/
noncomputable def entries0740 : ℕ := kernel_nat% (rowPack 740)

/-- The stored number is `rowPack 740`. -/
theorem entries0740_eq : rowPack 740 = entries0740 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `741` of the mesh, as the kernel computes them. -/
noncomputable def entries0741 : ℕ := kernel_nat% (rowPack 741)

/-- The stored number is `rowPack 741`. -/
theorem entries0741_eq : rowPack 741 = entries0741 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `742` of the mesh, as the kernel computes them. -/
noncomputable def entries0742 : ℕ := kernel_nat% (rowPack 742)

/-- The stored number is `rowPack 742`. -/
theorem entries0742_eq : rowPack 742 = entries0742 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `743` of the mesh, as the kernel computes them. -/
noncomputable def entries0743 : ℕ := kernel_nat% (rowPack 743)

/-- The stored number is `rowPack 743`. -/
theorem entries0743_eq : rowPack 743 = entries0743 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
