/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.EvenCw0
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.EvenCw1
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.EvenCw2
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.EvenCw3
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.EvenCw4
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.OddCw0
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.OddCw1
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.OddCw2
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.OddCw3
public import NavierStokes.Nonuniqueness.ExactCert.Forcing.PsiData.OddCw4
public import NavierStokes.Nonuniqueness.Ball.QGram.AngData

/-!
# The sector data of the rows of the fields for the November eigenvectors

## Motivation

Level 8's kernel `gramPsiSums` computes the rows of the frame components of the fields of a sector
from a `GramData`: the mode groups with their coefficient rows and angular rows. Which data are
these for the retained eigenfunctions of Hou, Wang and Yang (arXiv:2509.25116v3, Section 6.3, pp.
63-64), the eigenvectors of `eig.mat`?

## The idea

The lists hold the rows as literals, so that the kernel reads them without computing: the group
rows of the modules `EvenCw*`, `OddCw*` of this folder and level 8's angular rows. Each list is
the list `groupRows` of level 8's groups for the coefficients of the November eigenvectors, entry
by entry.

## Main results

All for one example, the eigenvectors of the November data.

* `evenPsiGroupLits`, `evenPsiData`, `evenPsiGroupLits_eq`: the even sector, `18` fields at the
  stride `20`, `96` groups.
* `oddPsiGroupLits`, `oddPsiData`, `oddPsiGroupLits_eq`: the odd sector, `25` fields at the stride
  `25`, `95` groups.

## Relations

`groupRows`, `groupEntry_eq` are of `Exact/Forcing/RowPrograms.lean`; `angCosLit`, `angSinLit`,
`angLit_eq` are level 8's (`Ball/QGram/AngData.lean`); `evenGroupList`, `oddGroupList` are of
`Ball/QMatrix/Groups.lean`. Level 8's data for its own eigenvectors are `evenGramData`,
`oddGramData` (`Ball/QGram/GramSectors.lean`). `Exact/Forcing/NovemberFieldRows.lean` shows that
the data hold the two sectors (`RowSector.Data`).

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-psi-data.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The even mode groups with the group rows of the November eigenvectors and the angular rows of
their degree, as literals. -/
def evenPsiGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [(⟨.meridional, 2, 0, 31⟩, Int.sub (evenPsiCwLit0 : ℤ) (zBias 256 (20 * 31)),
      Int.sub (angCosLit2 : ℤ) (zBias 128 199),
      Int.sub (angSinLit2 : ℤ) (zBias 128 199)),
    (⟨.meridional, 4, 31, 30⟩, Int.sub (evenPsiCwLit1 : ℤ) (zBias 256 (20 * 30)),
      Int.sub (angCosLit4 : ℤ) (zBias 128 199),
      Int.sub (angSinLit4 : ℤ) (zBias 128 199)),
    (⟨.meridional, 6, 61, 29⟩, Int.sub (evenPsiCwLit2 : ℤ) (zBias 256 (20 * 29)),
      Int.sub (angCosLit6 : ℤ) (zBias 128 199),
      Int.sub (angSinLit6 : ℤ) (zBias 128 199)),
    (⟨.meridional, 8, 90, 28⟩, Int.sub (evenPsiCwLit3 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit8 : ℤ) (zBias 128 199),
      Int.sub (angSinLit8 : ℤ) (zBias 128 199)),
    (⟨.meridional, 10, 118, 28⟩, Int.sub (evenPsiCwLit4 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit10 : ℤ) (zBias 128 199),
      Int.sub (angSinLit10 : ℤ) (zBias 128 199)),
    (⟨.meridional, 12, 146, 27⟩, Int.sub (evenPsiCwLit5 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit12 : ℤ) (zBias 128 199),
      Int.sub (angSinLit12 : ℤ) (zBias 128 199)),
    (⟨.meridional, 14, 173, 26⟩, Int.sub (evenPsiCwLit6 : ℤ) (zBias 256 (20 * 26)),
      Int.sub (angCosLit14 : ℤ) (zBias 128 199),
      Int.sub (angSinLit14 : ℤ) (zBias 128 199)),
    (⟨.meridional, 16, 199, 25⟩, Int.sub (evenPsiCwLit7 : ℤ) (zBias 256 (20 * 25)),
      Int.sub (angCosLit16 : ℤ) (zBias 128 199),
      Int.sub (angSinLit16 : ℤ) (zBias 128 199)),
    (⟨.meridional, 18, 224, 24⟩, Int.sub (evenPsiCwLit8 : ℤ) (zBias 256 (20 * 24)),
      Int.sub (angCosLit18 : ℤ) (zBias 128 199),
      Int.sub (angSinLit18 : ℤ) (zBias 128 199)),
    (⟨.meridional, 20, 248, 23⟩, Int.sub (evenPsiCwLit9 : ℤ) (zBias 256 (20 * 23)),
      Int.sub (angCosLit20 : ℤ) (zBias 128 199),
      Int.sub (angSinLit20 : ℤ) (zBias 128 199)),
    (⟨.meridional, 22, 271, 22⟩, Int.sub (evenPsiCwLit10 : ℤ) (zBias 256 (20 * 22)),
      Int.sub (angCosLit22 : ℤ) (zBias 128 199),
      Int.sub (angSinLit22 : ℤ) (zBias 128 199)),
    (⟨.meridional, 24, 293, 21⟩, Int.sub (evenPsiCwLit11 : ℤ) (zBias 256 (20 * 21)),
      Int.sub (angCosLit24 : ℤ) (zBias 128 199),
      Int.sub (angSinLit24 : ℤ) (zBias 128 199)),
    (⟨.meridional, 26, 314, 20⟩, Int.sub (evenPsiCwLit12 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit26 : ℤ) (zBias 128 199),
      Int.sub (angSinLit26 : ℤ) (zBias 128 199)),
    (⟨.meridional, 28, 334, 20⟩, Int.sub (evenPsiCwLit13 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit28 : ℤ) (zBias 128 199),
      Int.sub (angSinLit28 : ℤ) (zBias 128 199)),
    (⟨.meridional, 30, 354, 19⟩, Int.sub (evenPsiCwLit14 : ℤ) (zBias 256 (20 * 19)),
      Int.sub (angCosLit30 : ℤ) (zBias 128 199),
      Int.sub (angSinLit30 : ℤ) (zBias 128 199)),
    (⟨.meridional, 32, 373, 18⟩, Int.sub (evenPsiCwLit15 : ℤ) (zBias 256 (20 * 18)),
      Int.sub (angCosLit32 : ℤ) (zBias 128 199),
      Int.sub (angSinLit32 : ℤ) (zBias 128 199)),
    (⟨.meridional, 34, 391, 17⟩, Int.sub (evenPsiCwLit16 : ℤ) (zBias 256 (20 * 17)),
      Int.sub (angCosLit34 : ℤ) (zBias 128 199),
      Int.sub (angSinLit34 : ℤ) (zBias 128 199)),
    (⟨.meridional, 36, 408, 16⟩, Int.sub (evenPsiCwLit17 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit36 : ℤ) (zBias 128 199),
      Int.sub (angSinLit36 : ℤ) (zBias 128 199)),
    (⟨.meridional, 38, 424, 16⟩, Int.sub (evenPsiCwLit18 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit38 : ℤ) (zBias 128 199),
      Int.sub (angSinLit38 : ℤ) (zBias 128 199)),
    (⟨.meridional, 40, 440, 15⟩, Int.sub (evenPsiCwLit19 : ℤ) (zBias 256 (20 * 15)),
      Int.sub (angCosLit40 : ℤ) (zBias 128 199),
      Int.sub (angSinLit40 : ℤ) (zBias 128 199)),
    (⟨.meridional, 42, 455, 14⟩, Int.sub (evenPsiCwLit20 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit42 : ℤ) (zBias 128 199),
      Int.sub (angSinLit42 : ℤ) (zBias 128 199)),
    (⟨.meridional, 44, 469, 14⟩, Int.sub (evenPsiCwLit21 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit44 : ℤ) (zBias 128 199),
      Int.sub (angSinLit44 : ℤ) (zBias 128 199)),
    (⟨.meridional, 46, 483, 13⟩, Int.sub (evenPsiCwLit22 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit46 : ℤ) (zBias 128 199),
      Int.sub (angSinLit46 : ℤ) (zBias 128 199)),
    (⟨.meridional, 48, 496, 12⟩, Int.sub (evenPsiCwLit23 : ℤ) (zBias 256 (20 * 12)),
      Int.sub (angCosLit48 : ℤ) (zBias 128 199),
      Int.sub (angSinLit48 : ℤ) (zBias 128 199)),
    (⟨.meridional, 50, 508, 11⟩, Int.sub (evenPsiCwLit24 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit50 : ℤ) (zBias 128 199),
      Int.sub (angSinLit50 : ℤ) (zBias 128 199)),
    (⟨.meridional, 52, 519, 11⟩, Int.sub (evenPsiCwLit25 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit52 : ℤ) (zBias 128 199),
      Int.sub (angSinLit52 : ℤ) (zBias 128 199)),
    (⟨.meridional, 54, 530, 10⟩, Int.sub (evenPsiCwLit26 : ℤ) (zBias 256 (20 * 10)),
      Int.sub (angCosLit54 : ℤ) (zBias 128 199),
      Int.sub (angSinLit54 : ℤ) (zBias 128 199)),
    (⟨.meridional, 56, 540, 9⟩, Int.sub (evenPsiCwLit27 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit56 : ℤ) (zBias 128 199),
      Int.sub (angSinLit56 : ℤ) (zBias 128 199)),
    (⟨.meridional, 58, 549, 9⟩, Int.sub (evenPsiCwLit28 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit58 : ℤ) (zBias 128 199),
      Int.sub (angSinLit58 : ℤ) (zBias 128 199)),
    (⟨.meridional, 60, 558, 8⟩, Int.sub (evenPsiCwLit29 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit60 : ℤ) (zBias 128 199),
      Int.sub (angSinLit60 : ℤ) (zBias 128 199)),
    (⟨.meridional, 62, 566, 8⟩, Int.sub (evenPsiCwLit30 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit62 : ℤ) (zBias 128 199),
      Int.sub (angSinLit62 : ℤ) (zBias 128 199)),
    (⟨.meridional, 64, 574, 7⟩, Int.sub (evenPsiCwLit31 : ℤ) (zBias 256 (20 * 7)),
      Int.sub (angCosLit64 : ℤ) (zBias 128 199),
      Int.sub (angSinLit64 : ℤ) (zBias 128 199)),
    (⟨.meridional, 66, 581, 6⟩, Int.sub (evenPsiCwLit32 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit66 : ℤ) (zBias 128 199),
      Int.sub (angSinLit66 : ℤ) (zBias 128 199)),
    (⟨.meridional, 68, 587, 6⟩, Int.sub (evenPsiCwLit33 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit68 : ℤ) (zBias 128 199),
      Int.sub (angSinLit68 : ℤ) (zBias 128 199)),
    (⟨.meridional, 70, 593, 5⟩, Int.sub (evenPsiCwLit34 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit70 : ℤ) (zBias 128 199),
      Int.sub (angSinLit70 : ℤ) (zBias 128 199)),
    (⟨.meridional, 72, 598, 5⟩, Int.sub (evenPsiCwLit35 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit72 : ℤ) (zBias 128 199),
      Int.sub (angSinLit72 : ℤ) (zBias 128 199)),
    (⟨.meridional, 74, 603, 4⟩, Int.sub (evenPsiCwLit36 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit74 : ℤ) (zBias 128 199),
      Int.sub (angSinLit74 : ℤ) (zBias 128 199)),
    (⟨.meridional, 76, 607, 4⟩, Int.sub (evenPsiCwLit37 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit76 : ℤ) (zBias 128 199),
      Int.sub (angSinLit76 : ℤ) (zBias 128 199)),
    (⟨.meridional, 78, 611, 3⟩, Int.sub (evenPsiCwLit38 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit78 : ℤ) (zBias 128 199),
      Int.sub (angSinLit78 : ℤ) (zBias 128 199)),
    (⟨.meridional, 80, 614, 3⟩, Int.sub (evenPsiCwLit39 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit80 : ℤ) (zBias 128 199),
      Int.sub (angSinLit80 : ℤ) (zBias 128 199)),
    (⟨.meridional, 82, 617, 3⟩, Int.sub (evenPsiCwLit40 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit82 : ℤ) (zBias 128 199),
      Int.sub (angSinLit82 : ℤ) (zBias 128 199)),
    (⟨.meridional, 84, 620, 2⟩, Int.sub (evenPsiCwLit41 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit84 : ℤ) (zBias 128 199),
      Int.sub (angSinLit84 : ℤ) (zBias 128 199)),
    (⟨.meridional, 86, 622, 2⟩, Int.sub (evenPsiCwLit42 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit86 : ℤ) (zBias 128 199),
      Int.sub (angSinLit86 : ℤ) (zBias 128 199)),
    (⟨.meridional, 88, 624, 1⟩, Int.sub (evenPsiCwLit43 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit88 : ℤ) (zBias 128 199),
      Int.sub (angSinLit88 : ℤ) (zBias 128 199)),
    (⟨.meridional, 90, 625, 1⟩, Int.sub (evenPsiCwLit44 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit90 : ℤ) (zBias 128 199),
      Int.sub (angSinLit90 : ℤ) (zBias 128 199)),
    (⟨.meridional, 92, 626, 1⟩, Int.sub (evenPsiCwLit45 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit92 : ℤ) (zBias 128 199),
      Int.sub (angSinLit92 : ℤ) (zBias 128 199)),
    (⟨.meridional, 94, 627, 1⟩, Int.sub (evenPsiCwLit46 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit94 : ℤ) (zBias 128 199),
      Int.sub (angSinLit94 : ℤ) (zBias 128 199)),
    (⟨.meridional, 96, 628, 1⟩, Int.sub (evenPsiCwLit47 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit96 : ℤ) (zBias 128 199),
      Int.sub (angSinLit96 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 1, 629, 31⟩, Int.sub (evenPsiCwLit48 : ℤ) (zBias 256 (20 * 31)),
      Int.sub (angCosLit1 : ℤ) (zBias 128 199),
      Int.sub (angSinLit1 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 3, 660, 30⟩, Int.sub (evenPsiCwLit49 : ℤ) (zBias 256 (20 * 30)),
      Int.sub (angCosLit3 : ℤ) (zBias 128 199),
      Int.sub (angSinLit3 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 5, 690, 29⟩, Int.sub (evenPsiCwLit50 : ℤ) (zBias 256 (20 * 29)),
      Int.sub (angCosLit5 : ℤ) (zBias 128 199),
      Int.sub (angSinLit5 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 7, 719, 28⟩, Int.sub (evenPsiCwLit51 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit7 : ℤ) (zBias 128 199),
      Int.sub (angSinLit7 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 9, 747, 27⟩, Int.sub (evenPsiCwLit52 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit9 : ℤ) (zBias 128 199),
      Int.sub (angSinLit9 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 11, 774, 27⟩, Int.sub (evenPsiCwLit53 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit11 : ℤ) (zBias 128 199),
      Int.sub (angSinLit11 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 13, 801, 26⟩, Int.sub (evenPsiCwLit54 : ℤ) (zBias 256 (20 * 26)),
      Int.sub (angCosLit13 : ℤ) (zBias 128 199),
      Int.sub (angSinLit13 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 15, 827, 25⟩, Int.sub (evenPsiCwLit55 : ℤ) (zBias 256 (20 * 25)),
      Int.sub (angCosLit15 : ℤ) (zBias 128 199),
      Int.sub (angSinLit15 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 17, 852, 24⟩, Int.sub (evenPsiCwLit56 : ℤ) (zBias 256 (20 * 24)),
      Int.sub (angCosLit17 : ℤ) (zBias 128 199),
      Int.sub (angSinLit17 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 19, 876, 23⟩, Int.sub (evenPsiCwLit57 : ℤ) (zBias 256 (20 * 23)),
      Int.sub (angCosLit19 : ℤ) (zBias 128 199),
      Int.sub (angSinLit19 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 21, 899, 22⟩, Int.sub (evenPsiCwLit58 : ℤ) (zBias 256 (20 * 22)),
      Int.sub (angCosLit21 : ℤ) (zBias 128 199),
      Int.sub (angSinLit21 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 23, 921, 21⟩, Int.sub (evenPsiCwLit59 : ℤ) (zBias 256 (20 * 21)),
      Int.sub (angCosLit23 : ℤ) (zBias 128 199),
      Int.sub (angSinLit23 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 25, 942, 20⟩, Int.sub (evenPsiCwLit60 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit25 : ℤ) (zBias 128 199),
      Int.sub (angSinLit25 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 27, 962, 20⟩, Int.sub (evenPsiCwLit61 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit27 : ℤ) (zBias 128 199),
      Int.sub (angSinLit27 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 29, 982, 19⟩, Int.sub (evenPsiCwLit62 : ℤ) (zBias 256 (20 * 19)),
      Int.sub (angCosLit29 : ℤ) (zBias 128 199),
      Int.sub (angSinLit29 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 31, 1001, 18⟩, Int.sub (evenPsiCwLit63 : ℤ) (zBias 256 (20 * 18)),
      Int.sub (angCosLit31 : ℤ) (zBias 128 199),
      Int.sub (angSinLit31 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 33, 1019, 17⟩, Int.sub (evenPsiCwLit64 : ℤ) (zBias 256 (20 * 17)),
      Int.sub (angCosLit33 : ℤ) (zBias 128 199),
      Int.sub (angSinLit33 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 35, 1036, 16⟩, Int.sub (evenPsiCwLit65 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit35 : ℤ) (zBias 128 199),
      Int.sub (angSinLit35 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 37, 1052, 16⟩, Int.sub (evenPsiCwLit66 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit37 : ℤ) (zBias 128 199),
      Int.sub (angSinLit37 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 39, 1068, 15⟩, Int.sub (evenPsiCwLit67 : ℤ) (zBias 256 (20 * 15)),
      Int.sub (angCosLit39 : ℤ) (zBias 128 199),
      Int.sub (angSinLit39 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 41, 1083, 14⟩, Int.sub (evenPsiCwLit68 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit41 : ℤ) (zBias 128 199),
      Int.sub (angSinLit41 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 43, 1097, 13⟩, Int.sub (evenPsiCwLit69 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit43 : ℤ) (zBias 128 199),
      Int.sub (angSinLit43 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 45, 1110, 13⟩, Int.sub (evenPsiCwLit70 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit45 : ℤ) (zBias 128 199),
      Int.sub (angSinLit45 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 47, 1123, 12⟩, Int.sub (evenPsiCwLit71 : ℤ) (zBias 256 (20 * 12)),
      Int.sub (angCosLit47 : ℤ) (zBias 128 199),
      Int.sub (angSinLit47 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 49, 1135, 11⟩, Int.sub (evenPsiCwLit72 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit49 : ℤ) (zBias 128 199),
      Int.sub (angSinLit49 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 51, 1146, 11⟩, Int.sub (evenPsiCwLit73 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit51 : ℤ) (zBias 128 199),
      Int.sub (angSinLit51 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 53, 1157, 10⟩, Int.sub (evenPsiCwLit74 : ℤ) (zBias 256 (20 * 10)),
      Int.sub (angCosLit53 : ℤ) (zBias 128 199),
      Int.sub (angSinLit53 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 55, 1167, 9⟩, Int.sub (evenPsiCwLit75 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit55 : ℤ) (zBias 128 199),
      Int.sub (angSinLit55 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 57, 1176, 9⟩, Int.sub (evenPsiCwLit76 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit57 : ℤ) (zBias 128 199),
      Int.sub (angSinLit57 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 59, 1185, 8⟩, Int.sub (evenPsiCwLit77 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit59 : ℤ) (zBias 128 199),
      Int.sub (angSinLit59 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 61, 1193, 8⟩, Int.sub (evenPsiCwLit78 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit61 : ℤ) (zBias 128 199),
      Int.sub (angSinLit61 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 63, 1201, 7⟩, Int.sub (evenPsiCwLit79 : ℤ) (zBias 256 (20 * 7)),
      Int.sub (angCosLit63 : ℤ) (zBias 128 199),
      Int.sub (angSinLit63 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 65, 1208, 6⟩, Int.sub (evenPsiCwLit80 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit65 : ℤ) (zBias 128 199),
      Int.sub (angSinLit65 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 67, 1214, 6⟩, Int.sub (evenPsiCwLit81 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit67 : ℤ) (zBias 128 199),
      Int.sub (angSinLit67 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 69, 1220, 5⟩, Int.sub (evenPsiCwLit82 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit69 : ℤ) (zBias 128 199),
      Int.sub (angSinLit69 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 71, 1225, 5⟩, Int.sub (evenPsiCwLit83 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit71 : ℤ) (zBias 128 199),
      Int.sub (angSinLit71 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 73, 1230, 4⟩, Int.sub (evenPsiCwLit84 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit73 : ℤ) (zBias 128 199),
      Int.sub (angSinLit73 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 75, 1234, 4⟩, Int.sub (evenPsiCwLit85 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit75 : ℤ) (zBias 128 199),
      Int.sub (angSinLit75 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 77, 1238, 3⟩, Int.sub (evenPsiCwLit86 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit77 : ℤ) (zBias 128 199),
      Int.sub (angSinLit77 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 79, 1241, 3⟩, Int.sub (evenPsiCwLit87 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit79 : ℤ) (zBias 128 199),
      Int.sub (angSinLit79 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 81, 1244, 3⟩, Int.sub (evenPsiCwLit88 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit81 : ℤ) (zBias 128 199),
      Int.sub (angSinLit81 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 83, 1247, 2⟩, Int.sub (evenPsiCwLit89 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit83 : ℤ) (zBias 128 199),
      Int.sub (angSinLit83 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 85, 1249, 2⟩, Int.sub (evenPsiCwLit90 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit85 : ℤ) (zBias 128 199),
      Int.sub (angSinLit85 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 87, 1251, 2⟩, Int.sub (evenPsiCwLit91 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit87 : ℤ) (zBias 128 199),
      Int.sub (angSinLit87 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 89, 1253, 1⟩, Int.sub (evenPsiCwLit92 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit89 : ℤ) (zBias 128 199),
      Int.sub (angSinLit89 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 91, 1254, 1⟩, Int.sub (evenPsiCwLit93 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit91 : ℤ) (zBias 128 199),
      Int.sub (angSinLit91 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 93, 1255, 1⟩, Int.sub (evenPsiCwLit94 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit93 : ℤ) (zBias 128 199),
      Int.sub (angSinLit93 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 95, 1256, 1⟩, Int.sub (evenPsiCwLit95 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit95 : ℤ) (zBias 128 199),
      Int.sub (angSinLit95 : ℤ) (zBias 128 199))]

/-- **The even sector data of the kernel for the November eigenvectors**: `18` fields at the
field stride `20`, the spread stride `64`, and the `96` groups with their rows. -/
def evenPsiData : GramData where
  nFields := 18
  F := 20
  S := 64
  groups := evenPsiGroupLits

/-- The literal list of the `96` even groups is `groupRows` of level 8's group list for the
coefficients `rowCw evenRadialMode evenPsiNum`: each entry has its coefficient row and both
angular rows with the storage biases removed. -/
theorem evenPsiGroupLits_eq :
    evenPsiGroupLits = groupRows evenGroupList (rowCw evenRadialMode evenPsiNum) 20 18 := by
  unfold evenPsiGroupLits groupRows evenGroupList
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit0_eq
    (angLit_eq 2 false) (angLit_eq 2 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit1_eq
    (angLit_eq 4 false) (angLit_eq 4 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit2_eq
    (angLit_eq 6 false) (angLit_eq 6 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit3_eq
    (angLit_eq 8 false) (angLit_eq 8 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit4_eq
    (angLit_eq 10 false) (angLit_eq 10 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit5_eq
    (angLit_eq 12 false) (angLit_eq 12 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit6_eq
    (angLit_eq 14 false) (angLit_eq 14 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit7_eq
    (angLit_eq 16 false) (angLit_eq 16 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit8_eq
    (angLit_eq 18 false) (angLit_eq 18 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit9_eq
    (angLit_eq 20 false) (angLit_eq 20 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit10_eq
    (angLit_eq 22 false) (angLit_eq 22 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit11_eq
    (angLit_eq 24 false) (angLit_eq 24 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit12_eq
    (angLit_eq 26 false) (angLit_eq 26 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit13_eq
    (angLit_eq 28 false) (angLit_eq 28 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit14_eq
    (angLit_eq 30 false) (angLit_eq 30 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit15_eq
    (angLit_eq 32 false) (angLit_eq 32 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit16_eq
    (angLit_eq 34 false) (angLit_eq 34 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit17_eq
    (angLit_eq 36 false) (angLit_eq 36 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit18_eq
    (angLit_eq 38 false) (angLit_eq 38 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit19_eq
    (angLit_eq 40 false) (angLit_eq 40 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit20_eq
    (angLit_eq 42 false) (angLit_eq 42 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit21_eq
    (angLit_eq 44 false) (angLit_eq 44 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit22_eq
    (angLit_eq 46 false) (angLit_eq 46 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit23_eq
    (angLit_eq 48 false) (angLit_eq 48 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit24_eq
    (angLit_eq 50 false) (angLit_eq 50 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit25_eq
    (angLit_eq 52 false) (angLit_eq 52 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit26_eq
    (angLit_eq 54 false) (angLit_eq 54 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit27_eq
    (angLit_eq 56 false) (angLit_eq 56 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit28_eq
    (angLit_eq 58 false) (angLit_eq 58 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit29_eq
    (angLit_eq 60 false) (angLit_eq 60 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit30_eq
    (angLit_eq 62 false) (angLit_eq 62 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit31_eq
    (angLit_eq 64 false) (angLit_eq 64 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit32_eq
    (angLit_eq 66 false) (angLit_eq 66 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit33_eq
    (angLit_eq 68 false) (angLit_eq 68 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit34_eq
    (angLit_eq 70 false) (angLit_eq 70 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit35_eq
    (angLit_eq 72 false) (angLit_eq 72 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit36_eq
    (angLit_eq 74 false) (angLit_eq 74 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit37_eq
    (angLit_eq 76 false) (angLit_eq 76 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit38_eq
    (angLit_eq 78 false) (angLit_eq 78 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit39_eq
    (angLit_eq 80 false) (angLit_eq 80 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit40_eq
    (angLit_eq 82 false) (angLit_eq 82 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit41_eq
    (angLit_eq 84 false) (angLit_eq 84 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit42_eq
    (angLit_eq 86 false) (angLit_eq 86 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit43_eq
    (angLit_eq 88 false) (angLit_eq 88 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit44_eq
    (angLit_eq 90 false) (angLit_eq 90 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit45_eq
    (angLit_eq 92 false) (angLit_eq 92 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit46_eq
    (angLit_eq 94 false) (angLit_eq 94 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit47_eq
    (angLit_eq 96 false) (angLit_eq 96 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit48_eq
    (angLit_eq 1 false) (angLit_eq 1 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit49_eq
    (angLit_eq 3 false) (angLit_eq 3 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit50_eq
    (angLit_eq 5 false) (angLit_eq 5 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit51_eq
    (angLit_eq 7 false) (angLit_eq 7 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit52_eq
    (angLit_eq 9 false) (angLit_eq 9 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit53_eq
    (angLit_eq 11 false) (angLit_eq 11 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit54_eq
    (angLit_eq 13 false) (angLit_eq 13 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit55_eq
    (angLit_eq 15 false) (angLit_eq 15 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit56_eq
    (angLit_eq 17 false) (angLit_eq 17 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit57_eq
    (angLit_eq 19 false) (angLit_eq 19 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit58_eq
    (angLit_eq 21 false) (angLit_eq 21 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit59_eq
    (angLit_eq 23 false) (angLit_eq 23 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit60_eq
    (angLit_eq 25 false) (angLit_eq 25 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit61_eq
    (angLit_eq 27 false) (angLit_eq 27 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit62_eq
    (angLit_eq 29 false) (angLit_eq 29 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit63_eq
    (angLit_eq 31 false) (angLit_eq 31 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit64_eq
    (angLit_eq 33 false) (angLit_eq 33 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit65_eq
    (angLit_eq 35 false) (angLit_eq 35 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit66_eq
    (angLit_eq 37 false) (angLit_eq 37 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit67_eq
    (angLit_eq 39 false) (angLit_eq 39 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit68_eq
    (angLit_eq 41 false) (angLit_eq 41 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit69_eq
    (angLit_eq 43 false) (angLit_eq 43 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit70_eq
    (angLit_eq 45 false) (angLit_eq 45 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit71_eq
    (angLit_eq 47 false) (angLit_eq 47 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit72_eq
    (angLit_eq 49 false) (angLit_eq 49 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit73_eq
    (angLit_eq 51 false) (angLit_eq 51 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit74_eq
    (angLit_eq 53 false) (angLit_eq 53 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit75_eq
    (angLit_eq 55 false) (angLit_eq 55 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit76_eq
    (angLit_eq 57 false) (angLit_eq 57 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit77_eq
    (angLit_eq 59 false) (angLit_eq 59 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit78_eq
    (angLit_eq 61 false) (angLit_eq 61 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit79_eq
    (angLit_eq 63 false) (angLit_eq 63 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit80_eq
    (angLit_eq 65 false) (angLit_eq 65 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit81_eq
    (angLit_eq 67 false) (angLit_eq 67 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit82_eq
    (angLit_eq 69 false) (angLit_eq 69 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit83_eq
    (angLit_eq 71 false) (angLit_eq 71 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit84_eq
    (angLit_eq 73 false) (angLit_eq 73 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit85_eq
    (angLit_eq 75 false) (angLit_eq 75 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit86_eq
    (angLit_eq 77 false) (angLit_eq 77 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit87_eq
    (angLit_eq 79 false) (angLit_eq 79 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit88_eq
    (angLit_eq 81 false) (angLit_eq 81 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit89_eq
    (angLit_eq 83 false) (angLit_eq 83 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit90_eq
    (angLit_eq 85 false) (angLit_eq 85 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit91_eq
    (angLit_eq 87 false) (angLit_eq 87 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit92_eq
    (angLit_eq 89 false) (angLit_eq 89 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit93_eq
    (angLit_eq 91 false) (angLit_eq 91 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit94_eq
    (angLit_eq 93 false) (angLit_eq 93 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 20 18 evenPsiCwLit95_eq
    (angLit_eq 95 false) (angLit_eq 95 true)) ?_
  rfl

/-- The odd mode groups with the group rows of the November eigenvectors and the angular rows of
their degree, as literals. -/
def oddPsiGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [(⟨.meridional, 1, 0, 32⟩, Int.sub (oddPsiCwLit0 : ℤ) (zBias 256 (25 * 32)),
      Int.sub (angCosLit1 : ℤ) (zBias 128 199),
      Int.sub (angSinLit1 : ℤ) (zBias 128 199)),
    (⟨.meridional, 3, 32, 31⟩, Int.sub (oddPsiCwLit1 : ℤ) (zBias 256 (25 * 31)),
      Int.sub (angCosLit3 : ℤ) (zBias 128 199),
      Int.sub (angSinLit3 : ℤ) (zBias 128 199)),
    (⟨.meridional, 5, 63, 30⟩, Int.sub (oddPsiCwLit2 : ℤ) (zBias 256 (25 * 30)),
      Int.sub (angCosLit5 : ℤ) (zBias 128 199),
      Int.sub (angSinLit5 : ℤ) (zBias 128 199)),
    (⟨.meridional, 7, 93, 29⟩, Int.sub (oddPsiCwLit3 : ℤ) (zBias 256 (25 * 29)),
      Int.sub (angCosLit7 : ℤ) (zBias 128 199),
      Int.sub (angSinLit7 : ℤ) (zBias 128 199)),
    (⟨.meridional, 9, 122, 28⟩, Int.sub (oddPsiCwLit4 : ℤ) (zBias 256 (25 * 28)),
      Int.sub (angCosLit9 : ℤ) (zBias 128 199),
      Int.sub (angSinLit9 : ℤ) (zBias 128 199)),
    (⟨.meridional, 11, 150, 27⟩, Int.sub (oddPsiCwLit5 : ℤ) (zBias 256 (25 * 27)),
      Int.sub (angCosLit11 : ℤ) (zBias 128 199),
      Int.sub (angSinLit11 : ℤ) (zBias 128 199)),
    (⟨.meridional, 13, 177, 26⟩, Int.sub (oddPsiCwLit6 : ℤ) (zBias 256 (25 * 26)),
      Int.sub (angCosLit13 : ℤ) (zBias 128 199),
      Int.sub (angSinLit13 : ℤ) (zBias 128 199)),
    (⟨.meridional, 15, 203, 25⟩, Int.sub (oddPsiCwLit7 : ℤ) (zBias 256 (25 * 25)),
      Int.sub (angCosLit15 : ℤ) (zBias 128 199),
      Int.sub (angSinLit15 : ℤ) (zBias 128 199)),
    (⟨.meridional, 17, 228, 24⟩, Int.sub (oddPsiCwLit8 : ℤ) (zBias 256 (25 * 24)),
      Int.sub (angCosLit17 : ℤ) (zBias 128 199),
      Int.sub (angSinLit17 : ℤ) (zBias 128 199)),
    (⟨.meridional, 19, 252, 23⟩, Int.sub (oddPsiCwLit9 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit19 : ℤ) (zBias 128 199),
      Int.sub (angSinLit19 : ℤ) (zBias 128 199)),
    (⟨.meridional, 21, 275, 23⟩, Int.sub (oddPsiCwLit10 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit21 : ℤ) (zBias 128 199),
      Int.sub (angSinLit21 : ℤ) (zBias 128 199)),
    (⟨.meridional, 23, 298, 22⟩, Int.sub (oddPsiCwLit11 : ℤ) (zBias 256 (25 * 22)),
      Int.sub (angCosLit23 : ℤ) (zBias 128 199),
      Int.sub (angSinLit23 : ℤ) (zBias 128 199)),
    (⟨.meridional, 25, 320, 21⟩, Int.sub (oddPsiCwLit12 : ℤ) (zBias 256 (25 * 21)),
      Int.sub (angCosLit25 : ℤ) (zBias 128 199),
      Int.sub (angSinLit25 : ℤ) (zBias 128 199)),
    (⟨.meridional, 27, 341, 20⟩, Int.sub (oddPsiCwLit13 : ℤ) (zBias 256 (25 * 20)),
      Int.sub (angCosLit27 : ℤ) (zBias 128 199),
      Int.sub (angSinLit27 : ℤ) (zBias 128 199)),
    (⟨.meridional, 29, 361, 19⟩, Int.sub (oddPsiCwLit14 : ℤ) (zBias 256 (25 * 19)),
      Int.sub (angCosLit29 : ℤ) (zBias 128 199),
      Int.sub (angSinLit29 : ℤ) (zBias 128 199)),
    (⟨.meridional, 31, 380, 18⟩, Int.sub (oddPsiCwLit15 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit31 : ℤ) (zBias 128 199),
      Int.sub (angSinLit31 : ℤ) (zBias 128 199)),
    (⟨.meridional, 33, 398, 18⟩, Int.sub (oddPsiCwLit16 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit33 : ℤ) (zBias 128 199),
      Int.sub (angSinLit33 : ℤ) (zBias 128 199)),
    (⟨.meridional, 35, 416, 17⟩, Int.sub (oddPsiCwLit17 : ℤ) (zBias 256 (25 * 17)),
      Int.sub (angCosLit35 : ℤ) (zBias 128 199),
      Int.sub (angSinLit35 : ℤ) (zBias 128 199)),
    (⟨.meridional, 37, 433, 16⟩, Int.sub (oddPsiCwLit18 : ℤ) (zBias 256 (25 * 16)),
      Int.sub (angCosLit37 : ℤ) (zBias 128 199),
      Int.sub (angSinLit37 : ℤ) (zBias 128 199)),
    (⟨.meridional, 39, 449, 15⟩, Int.sub (oddPsiCwLit19 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit39 : ℤ) (zBias 128 199),
      Int.sub (angSinLit39 : ℤ) (zBias 128 199)),
    (⟨.meridional, 41, 464, 15⟩, Int.sub (oddPsiCwLit20 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit41 : ℤ) (zBias 128 199),
      Int.sub (angSinLit41 : ℤ) (zBias 128 199)),
    (⟨.meridional, 43, 479, 14⟩, Int.sub (oddPsiCwLit21 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit43 : ℤ) (zBias 128 199),
      Int.sub (angSinLit43 : ℤ) (zBias 128 199)),
    (⟨.meridional, 45, 493, 13⟩, Int.sub (oddPsiCwLit22 : ℤ) (zBias 256 (25 * 13)),
      Int.sub (angCosLit45 : ℤ) (zBias 128 199),
      Int.sub (angSinLit45 : ℤ) (zBias 128 199)),
    (⟨.meridional, 47, 506, 12⟩, Int.sub (oddPsiCwLit23 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit47 : ℤ) (zBias 128 199),
      Int.sub (angSinLit47 : ℤ) (zBias 128 199)),
    (⟨.meridional, 49, 518, 12⟩, Int.sub (oddPsiCwLit24 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit49 : ℤ) (zBias 128 199),
      Int.sub (angSinLit49 : ℤ) (zBias 128 199)),
    (⟨.meridional, 51, 530, 11⟩, Int.sub (oddPsiCwLit25 : ℤ) (zBias 256 (25 * 11)),
      Int.sub (angCosLit51 : ℤ) (zBias 128 199),
      Int.sub (angSinLit51 : ℤ) (zBias 128 199)),
    (⟨.meridional, 53, 541, 10⟩, Int.sub (oddPsiCwLit26 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit53 : ℤ) (zBias 128 199),
      Int.sub (angSinLit53 : ℤ) (zBias 128 199)),
    (⟨.meridional, 55, 551, 10⟩, Int.sub (oddPsiCwLit27 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit55 : ℤ) (zBias 128 199),
      Int.sub (angSinLit55 : ℤ) (zBias 128 199)),
    (⟨.meridional, 57, 561, 9⟩, Int.sub (oddPsiCwLit28 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit57 : ℤ) (zBias 128 199),
      Int.sub (angSinLit57 : ℤ) (zBias 128 199)),
    (⟨.meridional, 59, 570, 9⟩, Int.sub (oddPsiCwLit29 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit59 : ℤ) (zBias 128 199),
      Int.sub (angSinLit59 : ℤ) (zBias 128 199)),
    (⟨.meridional, 61, 579, 8⟩, Int.sub (oddPsiCwLit30 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit61 : ℤ) (zBias 128 199),
      Int.sub (angSinLit61 : ℤ) (zBias 128 199)),
    (⟨.meridional, 63, 587, 7⟩, Int.sub (oddPsiCwLit31 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit63 : ℤ) (zBias 128 199),
      Int.sub (angSinLit63 : ℤ) (zBias 128 199)),
    (⟨.meridional, 65, 594, 7⟩, Int.sub (oddPsiCwLit32 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit65 : ℤ) (zBias 128 199),
      Int.sub (angSinLit65 : ℤ) (zBias 128 199)),
    (⟨.meridional, 67, 601, 6⟩, Int.sub (oddPsiCwLit33 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit67 : ℤ) (zBias 128 199),
      Int.sub (angSinLit67 : ℤ) (zBias 128 199)),
    (⟨.meridional, 69, 607, 6⟩, Int.sub (oddPsiCwLit34 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit69 : ℤ) (zBias 128 199),
      Int.sub (angSinLit69 : ℤ) (zBias 128 199)),
    (⟨.meridional, 71, 613, 5⟩, Int.sub (oddPsiCwLit35 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit71 : ℤ) (zBias 128 199),
      Int.sub (angSinLit71 : ℤ) (zBias 128 199)),
    (⟨.meridional, 73, 618, 5⟩, Int.sub (oddPsiCwLit36 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit73 : ℤ) (zBias 128 199),
      Int.sub (angSinLit73 : ℤ) (zBias 128 199)),
    (⟨.meridional, 75, 623, 4⟩, Int.sub (oddPsiCwLit37 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit75 : ℤ) (zBias 128 199),
      Int.sub (angSinLit75 : ℤ) (zBias 128 199)),
    (⟨.meridional, 77, 627, 4⟩, Int.sub (oddPsiCwLit38 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit77 : ℤ) (zBias 128 199),
      Int.sub (angSinLit77 : ℤ) (zBias 128 199)),
    (⟨.meridional, 79, 631, 3⟩, Int.sub (oddPsiCwLit39 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit79 : ℤ) (zBias 128 199),
      Int.sub (angSinLit79 : ℤ) (zBias 128 199)),
    (⟨.meridional, 81, 634, 3⟩, Int.sub (oddPsiCwLit40 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit81 : ℤ) (zBias 128 199),
      Int.sub (angSinLit81 : ℤ) (zBias 128 199)),
    (⟨.meridional, 83, 637, 2⟩, Int.sub (oddPsiCwLit41 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit83 : ℤ) (zBias 128 199),
      Int.sub (angSinLit83 : ℤ) (zBias 128 199)),
    (⟨.meridional, 85, 639, 2⟩, Int.sub (oddPsiCwLit42 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit85 : ℤ) (zBias 128 199),
      Int.sub (angSinLit85 : ℤ) (zBias 128 199)),
    (⟨.meridional, 87, 641, 2⟩, Int.sub (oddPsiCwLit43 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit87 : ℤ) (zBias 128 199),
      Int.sub (angSinLit87 : ℤ) (zBias 128 199)),
    (⟨.meridional, 89, 643, 1⟩, Int.sub (oddPsiCwLit44 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit89 : ℤ) (zBias 128 199),
      Int.sub (angSinLit89 : ℤ) (zBias 128 199)),
    (⟨.meridional, 91, 644, 1⟩, Int.sub (oddPsiCwLit45 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit91 : ℤ) (zBias 128 199),
      Int.sub (angSinLit91 : ℤ) (zBias 128 199)),
    (⟨.meridional, 93, 645, 1⟩, Int.sub (oddPsiCwLit46 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit93 : ℤ) (zBias 128 199),
      Int.sub (angSinLit93 : ℤ) (zBias 128 199)),
    (⟨.meridional, 95, 646, 1⟩, Int.sub (oddPsiCwLit47 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit95 : ℤ) (zBias 128 199),
      Int.sub (angSinLit95 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 2, 647, 31⟩, Int.sub (oddPsiCwLit48 : ℤ) (zBias 256 (25 * 31)),
      Int.sub (angCosLit2 : ℤ) (zBias 128 199),
      Int.sub (angSinLit2 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 4, 678, 30⟩, Int.sub (oddPsiCwLit49 : ℤ) (zBias 256 (25 * 30)),
      Int.sub (angCosLit4 : ℤ) (zBias 128 199),
      Int.sub (angSinLit4 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 6, 708, 29⟩, Int.sub (oddPsiCwLit50 : ℤ) (zBias 256 (25 * 29)),
      Int.sub (angCosLit6 : ℤ) (zBias 128 199),
      Int.sub (angSinLit6 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 8, 737, 28⟩, Int.sub (oddPsiCwLit51 : ℤ) (zBias 256 (25 * 28)),
      Int.sub (angCosLit8 : ℤ) (zBias 128 199),
      Int.sub (angSinLit8 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 10, 765, 27⟩, Int.sub (oddPsiCwLit52 : ℤ) (zBias 256 (25 * 27)),
      Int.sub (angCosLit10 : ℤ) (zBias 128 199),
      Int.sub (angSinLit10 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 12, 792, 26⟩, Int.sub (oddPsiCwLit53 : ℤ) (zBias 256 (25 * 26)),
      Int.sub (angCosLit12 : ℤ) (zBias 128 199),
      Int.sub (angSinLit12 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 14, 818, 25⟩, Int.sub (oddPsiCwLit54 : ℤ) (zBias 256 (25 * 25)),
      Int.sub (angCosLit14 : ℤ) (zBias 128 199),
      Int.sub (angSinLit14 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 16, 843, 24⟩, Int.sub (oddPsiCwLit55 : ℤ) (zBias 256 (25 * 24)),
      Int.sub (angCosLit16 : ℤ) (zBias 128 199),
      Int.sub (angSinLit16 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 18, 867, 23⟩, Int.sub (oddPsiCwLit56 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit18 : ℤ) (zBias 128 199),
      Int.sub (angSinLit18 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 20, 890, 23⟩, Int.sub (oddPsiCwLit57 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit20 : ℤ) (zBias 128 199),
      Int.sub (angSinLit20 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 22, 913, 22⟩, Int.sub (oddPsiCwLit58 : ℤ) (zBias 256 (25 * 22)),
      Int.sub (angCosLit22 : ℤ) (zBias 128 199),
      Int.sub (angSinLit22 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 24, 935, 21⟩, Int.sub (oddPsiCwLit59 : ℤ) (zBias 256 (25 * 21)),
      Int.sub (angCosLit24 : ℤ) (zBias 128 199),
      Int.sub (angSinLit24 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 26, 956, 20⟩, Int.sub (oddPsiCwLit60 : ℤ) (zBias 256 (25 * 20)),
      Int.sub (angCosLit26 : ℤ) (zBias 128 199),
      Int.sub (angSinLit26 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 28, 976, 19⟩, Int.sub (oddPsiCwLit61 : ℤ) (zBias 256 (25 * 19)),
      Int.sub (angCosLit28 : ℤ) (zBias 128 199),
      Int.sub (angSinLit28 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 30, 995, 18⟩, Int.sub (oddPsiCwLit62 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit30 : ℤ) (zBias 128 199),
      Int.sub (angSinLit30 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 32, 1013, 18⟩, Int.sub (oddPsiCwLit63 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit32 : ℤ) (zBias 128 199),
      Int.sub (angSinLit32 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 34, 1031, 17⟩, Int.sub (oddPsiCwLit64 : ℤ) (zBias 256 (25 * 17)),
      Int.sub (angCosLit34 : ℤ) (zBias 128 199),
      Int.sub (angSinLit34 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 36, 1048, 16⟩, Int.sub (oddPsiCwLit65 : ℤ) (zBias 256 (25 * 16)),
      Int.sub (angCosLit36 : ℤ) (zBias 128 199),
      Int.sub (angSinLit36 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 38, 1064, 15⟩, Int.sub (oddPsiCwLit66 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit38 : ℤ) (zBias 128 199),
      Int.sub (angSinLit38 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 40, 1079, 14⟩, Int.sub (oddPsiCwLit67 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit40 : ℤ) (zBias 128 199),
      Int.sub (angSinLit40 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 42, 1093, 14⟩, Int.sub (oddPsiCwLit68 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit42 : ℤ) (zBias 128 199),
      Int.sub (angSinLit42 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 44, 1107, 13⟩, Int.sub (oddPsiCwLit69 : ℤ) (zBias 256 (25 * 13)),
      Int.sub (angCosLit44 : ℤ) (zBias 128 199),
      Int.sub (angSinLit44 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 46, 1120, 12⟩, Int.sub (oddPsiCwLit70 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit46 : ℤ) (zBias 128 199),
      Int.sub (angSinLit46 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 48, 1132, 12⟩, Int.sub (oddPsiCwLit71 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit48 : ℤ) (zBias 128 199),
      Int.sub (angSinLit48 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 50, 1144, 11⟩, Int.sub (oddPsiCwLit72 : ℤ) (zBias 256 (25 * 11)),
      Int.sub (angCosLit50 : ℤ) (zBias 128 199),
      Int.sub (angSinLit50 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 52, 1155, 10⟩, Int.sub (oddPsiCwLit73 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit52 : ℤ) (zBias 128 199),
      Int.sub (angSinLit52 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 54, 1165, 10⟩, Int.sub (oddPsiCwLit74 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit54 : ℤ) (zBias 128 199),
      Int.sub (angSinLit54 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 56, 1175, 9⟩, Int.sub (oddPsiCwLit75 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit56 : ℤ) (zBias 128 199),
      Int.sub (angSinLit56 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 58, 1184, 8⟩, Int.sub (oddPsiCwLit76 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit58 : ℤ) (zBias 128 199),
      Int.sub (angSinLit58 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 60, 1192, 8⟩, Int.sub (oddPsiCwLit77 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit60 : ℤ) (zBias 128 199),
      Int.sub (angSinLit60 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 62, 1200, 7⟩, Int.sub (oddPsiCwLit78 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit62 : ℤ) (zBias 128 199),
      Int.sub (angSinLit62 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 64, 1207, 7⟩, Int.sub (oddPsiCwLit79 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit64 : ℤ) (zBias 128 199),
      Int.sub (angSinLit64 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 66, 1214, 6⟩, Int.sub (oddPsiCwLit80 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit66 : ℤ) (zBias 128 199),
      Int.sub (angSinLit66 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 68, 1220, 6⟩, Int.sub (oddPsiCwLit81 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit68 : ℤ) (zBias 128 199),
      Int.sub (angSinLit68 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 70, 1226, 5⟩, Int.sub (oddPsiCwLit82 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit70 : ℤ) (zBias 128 199),
      Int.sub (angSinLit70 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 72, 1231, 5⟩, Int.sub (oddPsiCwLit83 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit72 : ℤ) (zBias 128 199),
      Int.sub (angSinLit72 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 74, 1236, 4⟩, Int.sub (oddPsiCwLit84 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit74 : ℤ) (zBias 128 199),
      Int.sub (angSinLit74 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 76, 1240, 4⟩, Int.sub (oddPsiCwLit85 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit76 : ℤ) (zBias 128 199),
      Int.sub (angSinLit76 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 78, 1244, 3⟩, Int.sub (oddPsiCwLit86 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit78 : ℤ) (zBias 128 199),
      Int.sub (angSinLit78 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 80, 1247, 3⟩, Int.sub (oddPsiCwLit87 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit80 : ℤ) (zBias 128 199),
      Int.sub (angSinLit80 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 82, 1250, 2⟩, Int.sub (oddPsiCwLit88 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit82 : ℤ) (zBias 128 199),
      Int.sub (angSinLit82 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 84, 1252, 2⟩, Int.sub (oddPsiCwLit89 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit84 : ℤ) (zBias 128 199),
      Int.sub (angSinLit84 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 86, 1254, 2⟩, Int.sub (oddPsiCwLit90 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit86 : ℤ) (zBias 128 199),
      Int.sub (angSinLit86 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 88, 1256, 1⟩, Int.sub (oddPsiCwLit91 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit88 : ℤ) (zBias 128 199),
      Int.sub (angSinLit88 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 90, 1257, 1⟩, Int.sub (oddPsiCwLit92 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit90 : ℤ) (zBias 128 199),
      Int.sub (angSinLit90 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 92, 1258, 1⟩, Int.sub (oddPsiCwLit93 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit92 : ℤ) (zBias 128 199),
      Int.sub (angSinLit92 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 94, 1259, 1⟩, Int.sub (oddPsiCwLit94 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit94 : ℤ) (zBias 128 199),
      Int.sub (angSinLit94 : ℤ) (zBias 128 199))]

/-- **The odd sector data of the kernel for the November eigenvectors**: `25` fields at the field
stride `25`, the spread stride `80`, and the `95` groups with their rows. -/
def oddPsiData : GramData where
  nFields := 25
  F := 25
  S := 80
  groups := oddPsiGroupLits

/-- The literal list of the `95` odd groups is `groupRows` of level 8's group list for the
coefficients `rowCw oddRadialMode oddPsiNum`: each entry has its coefficient row and both angular
rows with the storage biases removed. -/
theorem oddPsiGroupLits_eq :
    oddPsiGroupLits = groupRows oddGroupList (rowCw oddRadialMode oddPsiNum) 25 25 := by
  unfold oddPsiGroupLits groupRows oddGroupList
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit0_eq
    (angLit_eq 1 false) (angLit_eq 1 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit1_eq
    (angLit_eq 3 false) (angLit_eq 3 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit2_eq
    (angLit_eq 5 false) (angLit_eq 5 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit3_eq
    (angLit_eq 7 false) (angLit_eq 7 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit4_eq
    (angLit_eq 9 false) (angLit_eq 9 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit5_eq
    (angLit_eq 11 false) (angLit_eq 11 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit6_eq
    (angLit_eq 13 false) (angLit_eq 13 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit7_eq
    (angLit_eq 15 false) (angLit_eq 15 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit8_eq
    (angLit_eq 17 false) (angLit_eq 17 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit9_eq
    (angLit_eq 19 false) (angLit_eq 19 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit10_eq
    (angLit_eq 21 false) (angLit_eq 21 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit11_eq
    (angLit_eq 23 false) (angLit_eq 23 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit12_eq
    (angLit_eq 25 false) (angLit_eq 25 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit13_eq
    (angLit_eq 27 false) (angLit_eq 27 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit14_eq
    (angLit_eq 29 false) (angLit_eq 29 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit15_eq
    (angLit_eq 31 false) (angLit_eq 31 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit16_eq
    (angLit_eq 33 false) (angLit_eq 33 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit17_eq
    (angLit_eq 35 false) (angLit_eq 35 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit18_eq
    (angLit_eq 37 false) (angLit_eq 37 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit19_eq
    (angLit_eq 39 false) (angLit_eq 39 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit20_eq
    (angLit_eq 41 false) (angLit_eq 41 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit21_eq
    (angLit_eq 43 false) (angLit_eq 43 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit22_eq
    (angLit_eq 45 false) (angLit_eq 45 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit23_eq
    (angLit_eq 47 false) (angLit_eq 47 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit24_eq
    (angLit_eq 49 false) (angLit_eq 49 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit25_eq
    (angLit_eq 51 false) (angLit_eq 51 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit26_eq
    (angLit_eq 53 false) (angLit_eq 53 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit27_eq
    (angLit_eq 55 false) (angLit_eq 55 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit28_eq
    (angLit_eq 57 false) (angLit_eq 57 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit29_eq
    (angLit_eq 59 false) (angLit_eq 59 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit30_eq
    (angLit_eq 61 false) (angLit_eq 61 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit31_eq
    (angLit_eq 63 false) (angLit_eq 63 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit32_eq
    (angLit_eq 65 false) (angLit_eq 65 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit33_eq
    (angLit_eq 67 false) (angLit_eq 67 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit34_eq
    (angLit_eq 69 false) (angLit_eq 69 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit35_eq
    (angLit_eq 71 false) (angLit_eq 71 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit36_eq
    (angLit_eq 73 false) (angLit_eq 73 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit37_eq
    (angLit_eq 75 false) (angLit_eq 75 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit38_eq
    (angLit_eq 77 false) (angLit_eq 77 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit39_eq
    (angLit_eq 79 false) (angLit_eq 79 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit40_eq
    (angLit_eq 81 false) (angLit_eq 81 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit41_eq
    (angLit_eq 83 false) (angLit_eq 83 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit42_eq
    (angLit_eq 85 false) (angLit_eq 85 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit43_eq
    (angLit_eq 87 false) (angLit_eq 87 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit44_eq
    (angLit_eq 89 false) (angLit_eq 89 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit45_eq
    (angLit_eq 91 false) (angLit_eq 91 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit46_eq
    (angLit_eq 93 false) (angLit_eq 93 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit47_eq
    (angLit_eq 95 false) (angLit_eq 95 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit48_eq
    (angLit_eq 2 false) (angLit_eq 2 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit49_eq
    (angLit_eq 4 false) (angLit_eq 4 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit50_eq
    (angLit_eq 6 false) (angLit_eq 6 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit51_eq
    (angLit_eq 8 false) (angLit_eq 8 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit52_eq
    (angLit_eq 10 false) (angLit_eq 10 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit53_eq
    (angLit_eq 12 false) (angLit_eq 12 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit54_eq
    (angLit_eq 14 false) (angLit_eq 14 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit55_eq
    (angLit_eq 16 false) (angLit_eq 16 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit56_eq
    (angLit_eq 18 false) (angLit_eq 18 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit57_eq
    (angLit_eq 20 false) (angLit_eq 20 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit58_eq
    (angLit_eq 22 false) (angLit_eq 22 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit59_eq
    (angLit_eq 24 false) (angLit_eq 24 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit60_eq
    (angLit_eq 26 false) (angLit_eq 26 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit61_eq
    (angLit_eq 28 false) (angLit_eq 28 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit62_eq
    (angLit_eq 30 false) (angLit_eq 30 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit63_eq
    (angLit_eq 32 false) (angLit_eq 32 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit64_eq
    (angLit_eq 34 false) (angLit_eq 34 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit65_eq
    (angLit_eq 36 false) (angLit_eq 36 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit66_eq
    (angLit_eq 38 false) (angLit_eq 38 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit67_eq
    (angLit_eq 40 false) (angLit_eq 40 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit68_eq
    (angLit_eq 42 false) (angLit_eq 42 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit69_eq
    (angLit_eq 44 false) (angLit_eq 44 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit70_eq
    (angLit_eq 46 false) (angLit_eq 46 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit71_eq
    (angLit_eq 48 false) (angLit_eq 48 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit72_eq
    (angLit_eq 50 false) (angLit_eq 50 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit73_eq
    (angLit_eq 52 false) (angLit_eq 52 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit74_eq
    (angLit_eq 54 false) (angLit_eq 54 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit75_eq
    (angLit_eq 56 false) (angLit_eq 56 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit76_eq
    (angLit_eq 58 false) (angLit_eq 58 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit77_eq
    (angLit_eq 60 false) (angLit_eq 60 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit78_eq
    (angLit_eq 62 false) (angLit_eq 62 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit79_eq
    (angLit_eq 64 false) (angLit_eq 64 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit80_eq
    (angLit_eq 66 false) (angLit_eq 66 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit81_eq
    (angLit_eq 68 false) (angLit_eq 68 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit82_eq
    (angLit_eq 70 false) (angLit_eq 70 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit83_eq
    (angLit_eq 72 false) (angLit_eq 72 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit84_eq
    (angLit_eq 74 false) (angLit_eq 74 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit85_eq
    (angLit_eq 76 false) (angLit_eq 76 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit86_eq
    (angLit_eq 78 false) (angLit_eq 78 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit87_eq
    (angLit_eq 80 false) (angLit_eq 80 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit88_eq
    (angLit_eq 82 false) (angLit_eq 82 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit89_eq
    (angLit_eq 84 false) (angLit_eq 84 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit90_eq
    (angLit_eq 86 false) (angLit_eq 86 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit91_eq
    (angLit_eq 88 false) (angLit_eq 88 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit92_eq
    (angLit_eq 90 false) (angLit_eq 90 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit93_eq
    (angLit_eq 92 false) (angLit_eq 92 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 25 25 oddPsiCwLit94_eq
    (angLit_eq 94 false) (angLit_eq 94 true)) ?_
  rfl

end NavierStokes.Nonuniqueness.Exact.November
