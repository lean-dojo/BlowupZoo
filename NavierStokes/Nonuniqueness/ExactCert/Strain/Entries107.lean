/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Strain.Nodes
public import Upstream.SymLean.Numerics.KernelLiteral
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Entries099
public import NavierStokes.Nonuniqueness.ExactCert.Strain.Tests098

/-!
# The rows 856 to 863 of the mesh: the stored entries of the frame matrix of `∇Ū`

## Motivation

Which numbers are the six entries of the symmetric part of the frame matrix of `∇Ū` at the
nodes of the rows `856` to `863` of the mesh `β_j = j π / 2820`?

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

* `entries0856` to `entries0863` (one example, the November profile): the stored
  numbers.
* `entries0856_eq` to `entries0863_eq` (one example): each stored number is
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

/-- The six rows of entries of the row `856` of the mesh, as the kernel computes them. -/
noncomputable def entries0856 : ℕ := kernel_nat% (rowPack 856)

/-- The stored number is `rowPack 856`. -/
theorem entries0856_eq : rowPack 856 = entries0856 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `857` of the mesh, as the kernel computes them. -/
noncomputable def entries0857 : ℕ := kernel_nat% (rowPack 857)

/-- The stored number is `rowPack 857`. -/
theorem entries0857_eq : rowPack 857 = entries0857 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `858` of the mesh, as the kernel computes them. -/
noncomputable def entries0858 : ℕ := kernel_nat% (rowPack 858)

/-- The stored number is `rowPack 858`. -/
theorem entries0858_eq : rowPack 858 = entries0858 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `859` of the mesh, as the kernel computes them. -/
noncomputable def entries0859 : ℕ := kernel_nat% (rowPack 859)

/-- The stored number is `rowPack 859`. -/
theorem entries0859_eq : rowPack 859 = entries0859 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `860` of the mesh, as the kernel computes them. -/
noncomputable def entries0860 : ℕ := kernel_nat% (rowPack 860)

/-- The stored number is `rowPack 860`. -/
theorem entries0860_eq : rowPack 860 = entries0860 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `861` of the mesh, as the kernel computes them. -/
noncomputable def entries0861 : ℕ := kernel_nat% (rowPack 861)

/-- The stored number is `rowPack 861`. -/
theorem entries0861_eq : rowPack 861 = entries0861 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `862` of the mesh, as the kernel computes them. -/
noncomputable def entries0862 : ℕ := kernel_nat% (rowPack 862)

/-- The stored number is `rowPack 862`. -/
theorem entries0862_eq : rowPack 862 = entries0862 :=
  Nat.eq_of_beq_eq_true (by cega)

/-- The six rows of entries of the row `863` of the mesh, as the kernel computes them. -/
noncomputable def entries0863 : ℕ := kernel_nat% (rowPack 863)

/-- The stored number is `rowPack 863`. -/
theorem entries0863_eq : rowPack 863 = entries0863 :=
  Nat.eq_of_beq_eq_true (by cega)

end NavierStokes.Nonuniqueness.Exact.November.Strain
