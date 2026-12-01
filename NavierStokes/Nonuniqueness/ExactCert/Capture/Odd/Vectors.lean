/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Programs
public import NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs
public import NavierStokes.Nonuniqueness.Ball.RadialModeData
public import CAS.Numerics.ComputedLiteral
public import CAS.Numerics.Tactic
public meta import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Programs
public meta import NavierStokes.Nonuniqueness.Exact.Data.BallEigenpairs
public meta import NavierStokes.Nonuniqueness.Ball.RadialModeData

/-!
# The stored odd eigenvectors and eigenvalues as exact integers

## Motivation

The test (4.75) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) uses the `25` stored odd
eigenvectors and eigenvalues of `eig.mat`. Are they integers over a power of two, and which
integers?

## The idea

Every word of the two tables is decoded by the kernel and compared with its slot: the eigenvectors
lie on the grid `2⁻⁹⁸`, the eigenvalues on the grid `2⁻⁵⁴`, and the stored slots are their
numerators. The numerator of a coordinate carries the sign of its raw mode, `-1` for an azimuthal
mode, as the authors' code does.

## Main results

All for one example, the odd eigenpairs of the November data.

* `oddVecLit`, `oddVecLit_check`, `oddValLit`, `oddValLit_check`: the rows and their tests.
* `oddK6Cnum`, `oddK6Lam`: the signed numerators (definitions).

## Relations

`gridRow`, `storedRowCheck` (`Exact/Ball/Capture/Programs.lean`), with their meaning in
`Capture/Grid.lean`; the tables are `Data.BallEigenpairs.oddVectors`, `oddValues`; the kind of a
mode is read from level 8's `oddRadialMode`. `K6.lean` relates the numerators to `oddEigenTable`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open PDE.Fluid.Stokes.Ball

/-- The numerators of the `1260` stored odd eigenvectors on the grid `2 ^ (-98)`, one row of
`25` signed slots of `96` bits for each mode, computed during elaboration. -/
def oddVecLit : ℕ :=
  computed_nat% (packSlots (96 * 25) 1260 fun k ↦
    gridRow 96 98 25 Data.BallEigenpairs.oddVectors k)

/-- Every stored row holds the exact numerators of the words of its mode. -/
theorem oddVecLit_check : ∀ k : Fin 1260,
    storedRowCheck 96 98 25 (Data.BallEigenpairs.oddVectors k)
      (slot (96 * 25) k oddVecLit) = true := by
  cega [fast, batch := 64]

/-- The numerators of the `25` stored odd eigenvalues on the grid `2 ^ (-54)`, in signed
slots of `61` bits, computed during elaboration. -/
def oddValLit : ℕ :=
  computed_nat% (gridRow 61 54 25 Data.BallEigenpairs.oddValues 0)

/-- The stored row holds the exact numerators of the eigenvalues. -/
theorem oddValLit_check : ∀ _i : Fin 1,
    storedRowCheck 61 54 25 (Data.BallEigenpairs.oddValues 0) oddValLit = true := by
  cega [fast]

/-- The numerator of the coordinate `k` of the eigenvector `j` on the grid `2 ^ (-98)`, with
the sign `-1` of the raw mode when the mode is azimuthal. -/
def oddK6Cnum (k : Fin 1260) (j : Fin 25) : ℤ :=
  (if (oddRadialMode k).kind = .azimuthal then -1 else 1) *
    signedSlot 96 j (slot (96 * 25) k oddVecLit)

/-- The numerator of the eigenvalue `j` on the grid `2 ^ (-54)`. -/
def oddK6Lam (j : Fin 25) : ℤ := signedSlot 61 j oddValLit

end NavierStokes.Nonuniqueness.Exact.November
