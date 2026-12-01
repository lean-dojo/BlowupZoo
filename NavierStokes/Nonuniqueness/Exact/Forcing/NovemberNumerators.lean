/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.RowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Vectors
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Vectors

/-!
# The numerators of the November eigenvectors for the kernel of the rows of the fields

## Motivation

Level 8's kernel of the rows of the fields reads the coordinates of a field on the ball modes
as integers on the grid `2⁻⁹⁶`. The eigenvectors of `eig.mat` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 6.3) are binary64 numbers. Which integers does the kernel read
for them?

## The idea

The capture certificate has decoded every word of `eig.mat` once: the even coordinates are
integers over `2⁹⁷`, the odd ones over `2⁹⁸`. All but three of the 54126 coordinates are
integers over `2⁹⁶` too. The numerators here are the stored numerators, with the sign `-1` of
the raw azimuthal modes, rounded half up to the grid `2⁻⁹⁶`: one bit is dropped in the even
sector and two in the odd one. So a numerator over `2⁹⁶` is within `2⁻⁹⁷` of the signed
coordinate, and equal to it except for one even and two odd coordinates.

## Main results

Definitions only (one example, the eigenvectors of the November data).

* `evenPsiNum k a`: the numerator of the coordinate of the even field `a < 18` on the mode
  `k < 1257`.
* `oddPsiNum k a`: the numerator of the coordinate of the odd field `a < 25` on the mode
  `k < 1260`.

## Relations

`evenVecLit`, `oddVecLit` with their tests `evenVecLit_check`, `oddVecLit_check` are of
`ExactCert/Capture/Even/Vectors.lean` and `Odd/Vectors.lean`; the unrounded signed numerators
are `evenK6Cnum`, `oddK6Cnum` there. `zShift` is SymLean's rounding. The certificate modules of
`ExactCert/Forcing/PsiData/` evaluate `rowCw evenRadialMode evenPsiNum` and
`rowCw oddRadialMode oddPsiNum`; `NovemberFieldRows.lean` proves the distance `2⁻⁹⁷` to the
coordinates of `evenEigenTable` and `oddEigenTable`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

open CAS.Numerics PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.November

/-- The numerator on the grid `2 ^ (-96)` of the coordinate of the even field `a` on the mode
`k`, with the sign `-1` of the raw mode when the mode is azimuthal: the stored numerator on the
grid `2 ^ (-97)`, rounded half up. -/
def evenPsiNum (k a : ℕ) : ℤ :=
  zShift 1 ((if (evenRadialMode k).kind = .azimuthal then -1 else 1) *
    signedSlot 99 a (slot (99 * 18) k evenVecLit))

/-- The numerator on the grid `2 ^ (-96)` of the coordinate of the odd field `a` on the mode
`k`, with the sign `-1` of the raw mode when the mode is azimuthal: the stored numerator on the
grid `2 ^ (-98)`, rounded half up. -/
def oddPsiNum (k a : ℕ) : ℤ :=
  zShift 2 ((if (oddRadialMode k).kind = .azimuthal then -1 else 1) *
    signedSlot 96 a (slot (96 * 25) k oddVecLit))

end NavierStokes.Nonuniqueness.Exact.November
