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
# The stored even eigenvectors and eigenvalues as exact integers

## Motivation

The test (4.74) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) uses the `18` stored even
eigenvectors and eigenvalues of `eig.mat`. Are they integers over a power of two, and which
integers?

## The idea

Every word of the two tables is decoded by the kernel and compared with its slot: the eigenvectors
lie on the grid `2⁻⁹⁷`, the eigenvalues on the grid `2⁻⁵⁴`, and the stored slots are their
numerators. The numerator of a coordinate carries the sign of its raw mode, `-1` for an azimuthal
mode, as the authors' code does.

## Main results

All for one example, the even eigenpairs of the November data.

* `evenVecLit`, `evenVecLit_check`, `evenValLit`, `evenValLit_check`: the rows and their tests.
* `evenK6Cnum`, `evenK6Lam`: the signed numerators (definitions).

## Relations

`gridRow`, `storedRowCheck` (`Exact/Ball/Capture/Programs.lean`), with their meaning in
`Capture/Grid.lean`; the tables are `Data.BallEigenpairs.evenVectors`, `evenValues`; the kind of a
mode is read from level 8's `evenRadialMode`. `K6.lean` relates the numerators to
`evenEigenTable`.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-ball-capture.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open PDE.Fluid.Stokes.Ball

/-- The numerators of the `1257` stored even eigenvectors on the grid `2 ^ (-97)`, one row of
`18` signed slots of `99` bits for each mode, computed during elaboration. -/
def evenVecLit : ℕ :=
  computed_nat% (packSlots (99 * 18) 1257 fun k ↦
    gridRow 99 97 18 Data.BallEigenpairs.evenVectors k)

/-- Every stored row holds the exact numerators of the words of its mode. -/
theorem evenVecLit_check : ∀ k : Fin 1257,
    storedRowCheck 99 97 18 (Data.BallEigenpairs.evenVectors k)
      (slot (99 * 18) k evenVecLit) = true := by
  cega [fast, batch := 64]

/-- The numerators of the `18` stored even eigenvalues on the grid `2 ^ (-54)`, in signed
slots of `59` bits, computed during elaboration. -/
def evenValLit : ℕ :=
  computed_nat% (gridRow 59 54 18 Data.BallEigenpairs.evenValues 0)

/-- The stored row holds the exact numerators of the eigenvalues. -/
theorem evenValLit_check : ∀ _i : Fin 1,
    storedRowCheck 59 54 18 (Data.BallEigenpairs.evenValues 0) evenValLit = true := by
  cega [fast]

/-- The numerator of the coordinate `k` of the eigenvector `j` on the grid `2 ^ (-97)`, with
the sign `-1` of the raw mode when the mode is azimuthal. -/
def evenK6Cnum (k : Fin 1257) (j : Fin 18) : ℤ :=
  (if (evenRadialMode k).kind = .azimuthal then -1 else 1) *
    signedSlot 99 j (slot (99 * 18) k evenVecLit)

/-- The numerator of the eigenvalue `j` on the grid `2 ^ (-54)`. -/
def evenK6Lam (j : Fin 18) : ℤ := signedSlot 59 j evenValLit

end NavierStokes.Nonuniqueness.Exact.November
