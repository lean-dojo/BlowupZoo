/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Cw0
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Cw1
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Cw2
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Cw3
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.Cw4
public import NavierStokes.Nonuniqueness.Ball.QGram.AngData

/-!
# The sector data of the rows of the fields for a block of the cross family

## Motivation

Level 8's kernel `gramPsiSums` computes the rows of the frame components of the fields of a sector
from a `GramData`: the mode groups with their coefficient rows and angular rows. Which data are
these for the list of `30` fields that the cross matrix `X` of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, pp. 40 and 46) needs: the `25` retained odd eigenfunctions and
`5` fields without modes?

## The idea

The list holds the rows as literals, so that the kernel reads them without computing: the group
rows of the modules `Cw*` of this folder and level 8's angular rows. It is the list `groupRows` of
level 8's odd groups for the coefficients of the `25` November eigenvectors and `5` columns of
zeros, entry by entry. One list serves the five blocks of the family: only the tables of the last
five fields change.

## Main results

All for one example, the odd eigenvectors of the November data.

* `crossPsiGroupLits`, `crossPsiData`, `crossPsiGroupLits_eq`: `30` fields at the stride `30`, the
  spread stride `96`, `95` groups.

## Relations

`groupRows`, `groupEntry_eq` are of `Exact/Forcing/RowPrograms.lean`; `angCosLit`, `angSinLit`,
`angLit_eq` are level 8's (`Ball/QGram/AngData.lean`); `oddGroupList` is of
`Ball/QMatrix/Groups.lean`. The data of the `25` eigenvectors alone are `oddPsiData`
(`ExactCert/Forcing/PsiData/Sectors.lean`). `November.crossPsiData_spec`
(`Exact/OddFields/BallCrossNode.lean`) shows that the data hold the odd sector at the strides
`96`, `30` (`RowSector.Data`), and `Exact/OddFields/BallCrossPrograms.lean` runs the kernel on
them.

## What stays open

Nothing beyond the checks. Written by `Computation/Exact/generate-odd-cross.py`; do not edit.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing

/-- The odd mode groups with the group rows of the `30` fields of a block of the cross family and
the angular rows of their degree, as literals. -/
def crossPsiGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [(⟨.meridional, 1, 0, 32⟩, Int.sub (crossPsiCwLit0 : ℤ) (zBias 256 (30 * 32)),
      Int.sub (angCosLit1 : ℤ) (zBias 128 199),
      Int.sub (angSinLit1 : ℤ) (zBias 128 199)),
    (⟨.meridional, 3, 32, 31⟩, Int.sub (crossPsiCwLit1 : ℤ) (zBias 256 (30 * 31)),
      Int.sub (angCosLit3 : ℤ) (zBias 128 199),
      Int.sub (angSinLit3 : ℤ) (zBias 128 199)),
    (⟨.meridional, 5, 63, 30⟩, Int.sub (crossPsiCwLit2 : ℤ) (zBias 256 (30 * 30)),
      Int.sub (angCosLit5 : ℤ) (zBias 128 199),
      Int.sub (angSinLit5 : ℤ) (zBias 128 199)),
    (⟨.meridional, 7, 93, 29⟩, Int.sub (crossPsiCwLit3 : ℤ) (zBias 256 (30 * 29)),
      Int.sub (angCosLit7 : ℤ) (zBias 128 199),
      Int.sub (angSinLit7 : ℤ) (zBias 128 199)),
    (⟨.meridional, 9, 122, 28⟩, Int.sub (crossPsiCwLit4 : ℤ) (zBias 256 (30 * 28)),
      Int.sub (angCosLit9 : ℤ) (zBias 128 199),
      Int.sub (angSinLit9 : ℤ) (zBias 128 199)),
    (⟨.meridional, 11, 150, 27⟩, Int.sub (crossPsiCwLit5 : ℤ) (zBias 256 (30 * 27)),
      Int.sub (angCosLit11 : ℤ) (zBias 128 199),
      Int.sub (angSinLit11 : ℤ) (zBias 128 199)),
    (⟨.meridional, 13, 177, 26⟩, Int.sub (crossPsiCwLit6 : ℤ) (zBias 256 (30 * 26)),
      Int.sub (angCosLit13 : ℤ) (zBias 128 199),
      Int.sub (angSinLit13 : ℤ) (zBias 128 199)),
    (⟨.meridional, 15, 203, 25⟩, Int.sub (crossPsiCwLit7 : ℤ) (zBias 256 (30 * 25)),
      Int.sub (angCosLit15 : ℤ) (zBias 128 199),
      Int.sub (angSinLit15 : ℤ) (zBias 128 199)),
    (⟨.meridional, 17, 228, 24⟩, Int.sub (crossPsiCwLit8 : ℤ) (zBias 256 (30 * 24)),
      Int.sub (angCosLit17 : ℤ) (zBias 128 199),
      Int.sub (angSinLit17 : ℤ) (zBias 128 199)),
    (⟨.meridional, 19, 252, 23⟩, Int.sub (crossPsiCwLit9 : ℤ) (zBias 256 (30 * 23)),
      Int.sub (angCosLit19 : ℤ) (zBias 128 199),
      Int.sub (angSinLit19 : ℤ) (zBias 128 199)),
    (⟨.meridional, 21, 275, 23⟩, Int.sub (crossPsiCwLit10 : ℤ) (zBias 256 (30 * 23)),
      Int.sub (angCosLit21 : ℤ) (zBias 128 199),
      Int.sub (angSinLit21 : ℤ) (zBias 128 199)),
    (⟨.meridional, 23, 298, 22⟩, Int.sub (crossPsiCwLit11 : ℤ) (zBias 256 (30 * 22)),
      Int.sub (angCosLit23 : ℤ) (zBias 128 199),
      Int.sub (angSinLit23 : ℤ) (zBias 128 199)),
    (⟨.meridional, 25, 320, 21⟩, Int.sub (crossPsiCwLit12 : ℤ) (zBias 256 (30 * 21)),
      Int.sub (angCosLit25 : ℤ) (zBias 128 199),
      Int.sub (angSinLit25 : ℤ) (zBias 128 199)),
    (⟨.meridional, 27, 341, 20⟩, Int.sub (crossPsiCwLit13 : ℤ) (zBias 256 (30 * 20)),
      Int.sub (angCosLit27 : ℤ) (zBias 128 199),
      Int.sub (angSinLit27 : ℤ) (zBias 128 199)),
    (⟨.meridional, 29, 361, 19⟩, Int.sub (crossPsiCwLit14 : ℤ) (zBias 256 (30 * 19)),
      Int.sub (angCosLit29 : ℤ) (zBias 128 199),
      Int.sub (angSinLit29 : ℤ) (zBias 128 199)),
    (⟨.meridional, 31, 380, 18⟩, Int.sub (crossPsiCwLit15 : ℤ) (zBias 256 (30 * 18)),
      Int.sub (angCosLit31 : ℤ) (zBias 128 199),
      Int.sub (angSinLit31 : ℤ) (zBias 128 199)),
    (⟨.meridional, 33, 398, 18⟩, Int.sub (crossPsiCwLit16 : ℤ) (zBias 256 (30 * 18)),
      Int.sub (angCosLit33 : ℤ) (zBias 128 199),
      Int.sub (angSinLit33 : ℤ) (zBias 128 199)),
    (⟨.meridional, 35, 416, 17⟩, Int.sub (crossPsiCwLit17 : ℤ) (zBias 256 (30 * 17)),
      Int.sub (angCosLit35 : ℤ) (zBias 128 199),
      Int.sub (angSinLit35 : ℤ) (zBias 128 199)),
    (⟨.meridional, 37, 433, 16⟩, Int.sub (crossPsiCwLit18 : ℤ) (zBias 256 (30 * 16)),
      Int.sub (angCosLit37 : ℤ) (zBias 128 199),
      Int.sub (angSinLit37 : ℤ) (zBias 128 199)),
    (⟨.meridional, 39, 449, 15⟩, Int.sub (crossPsiCwLit19 : ℤ) (zBias 256 (30 * 15)),
      Int.sub (angCosLit39 : ℤ) (zBias 128 199),
      Int.sub (angSinLit39 : ℤ) (zBias 128 199)),
    (⟨.meridional, 41, 464, 15⟩, Int.sub (crossPsiCwLit20 : ℤ) (zBias 256 (30 * 15)),
      Int.sub (angCosLit41 : ℤ) (zBias 128 199),
      Int.sub (angSinLit41 : ℤ) (zBias 128 199)),
    (⟨.meridional, 43, 479, 14⟩, Int.sub (crossPsiCwLit21 : ℤ) (zBias 256 (30 * 14)),
      Int.sub (angCosLit43 : ℤ) (zBias 128 199),
      Int.sub (angSinLit43 : ℤ) (zBias 128 199)),
    (⟨.meridional, 45, 493, 13⟩, Int.sub (crossPsiCwLit22 : ℤ) (zBias 256 (30 * 13)),
      Int.sub (angCosLit45 : ℤ) (zBias 128 199),
      Int.sub (angSinLit45 : ℤ) (zBias 128 199)),
    (⟨.meridional, 47, 506, 12⟩, Int.sub (crossPsiCwLit23 : ℤ) (zBias 256 (30 * 12)),
      Int.sub (angCosLit47 : ℤ) (zBias 128 199),
      Int.sub (angSinLit47 : ℤ) (zBias 128 199)),
    (⟨.meridional, 49, 518, 12⟩, Int.sub (crossPsiCwLit24 : ℤ) (zBias 256 (30 * 12)),
      Int.sub (angCosLit49 : ℤ) (zBias 128 199),
      Int.sub (angSinLit49 : ℤ) (zBias 128 199)),
    (⟨.meridional, 51, 530, 11⟩, Int.sub (crossPsiCwLit25 : ℤ) (zBias 256 (30 * 11)),
      Int.sub (angCosLit51 : ℤ) (zBias 128 199),
      Int.sub (angSinLit51 : ℤ) (zBias 128 199)),
    (⟨.meridional, 53, 541, 10⟩, Int.sub (crossPsiCwLit26 : ℤ) (zBias 256 (30 * 10)),
      Int.sub (angCosLit53 : ℤ) (zBias 128 199),
      Int.sub (angSinLit53 : ℤ) (zBias 128 199)),
    (⟨.meridional, 55, 551, 10⟩, Int.sub (crossPsiCwLit27 : ℤ) (zBias 256 (30 * 10)),
      Int.sub (angCosLit55 : ℤ) (zBias 128 199),
      Int.sub (angSinLit55 : ℤ) (zBias 128 199)),
    (⟨.meridional, 57, 561, 9⟩, Int.sub (crossPsiCwLit28 : ℤ) (zBias 256 (30 * 9)),
      Int.sub (angCosLit57 : ℤ) (zBias 128 199),
      Int.sub (angSinLit57 : ℤ) (zBias 128 199)),
    (⟨.meridional, 59, 570, 9⟩, Int.sub (crossPsiCwLit29 : ℤ) (zBias 256 (30 * 9)),
      Int.sub (angCosLit59 : ℤ) (zBias 128 199),
      Int.sub (angSinLit59 : ℤ) (zBias 128 199)),
    (⟨.meridional, 61, 579, 8⟩, Int.sub (crossPsiCwLit30 : ℤ) (zBias 256 (30 * 8)),
      Int.sub (angCosLit61 : ℤ) (zBias 128 199),
      Int.sub (angSinLit61 : ℤ) (zBias 128 199)),
    (⟨.meridional, 63, 587, 7⟩, Int.sub (crossPsiCwLit31 : ℤ) (zBias 256 (30 * 7)),
      Int.sub (angCosLit63 : ℤ) (zBias 128 199),
      Int.sub (angSinLit63 : ℤ) (zBias 128 199)),
    (⟨.meridional, 65, 594, 7⟩, Int.sub (crossPsiCwLit32 : ℤ) (zBias 256 (30 * 7)),
      Int.sub (angCosLit65 : ℤ) (zBias 128 199),
      Int.sub (angSinLit65 : ℤ) (zBias 128 199)),
    (⟨.meridional, 67, 601, 6⟩, Int.sub (crossPsiCwLit33 : ℤ) (zBias 256 (30 * 6)),
      Int.sub (angCosLit67 : ℤ) (zBias 128 199),
      Int.sub (angSinLit67 : ℤ) (zBias 128 199)),
    (⟨.meridional, 69, 607, 6⟩, Int.sub (crossPsiCwLit34 : ℤ) (zBias 256 (30 * 6)),
      Int.sub (angCosLit69 : ℤ) (zBias 128 199),
      Int.sub (angSinLit69 : ℤ) (zBias 128 199)),
    (⟨.meridional, 71, 613, 5⟩, Int.sub (crossPsiCwLit35 : ℤ) (zBias 256 (30 * 5)),
      Int.sub (angCosLit71 : ℤ) (zBias 128 199),
      Int.sub (angSinLit71 : ℤ) (zBias 128 199)),
    (⟨.meridional, 73, 618, 5⟩, Int.sub (crossPsiCwLit36 : ℤ) (zBias 256 (30 * 5)),
      Int.sub (angCosLit73 : ℤ) (zBias 128 199),
      Int.sub (angSinLit73 : ℤ) (zBias 128 199)),
    (⟨.meridional, 75, 623, 4⟩, Int.sub (crossPsiCwLit37 : ℤ) (zBias 256 (30 * 4)),
      Int.sub (angCosLit75 : ℤ) (zBias 128 199),
      Int.sub (angSinLit75 : ℤ) (zBias 128 199)),
    (⟨.meridional, 77, 627, 4⟩, Int.sub (crossPsiCwLit38 : ℤ) (zBias 256 (30 * 4)),
      Int.sub (angCosLit77 : ℤ) (zBias 128 199),
      Int.sub (angSinLit77 : ℤ) (zBias 128 199)),
    (⟨.meridional, 79, 631, 3⟩, Int.sub (crossPsiCwLit39 : ℤ) (zBias 256 (30 * 3)),
      Int.sub (angCosLit79 : ℤ) (zBias 128 199),
      Int.sub (angSinLit79 : ℤ) (zBias 128 199)),
    (⟨.meridional, 81, 634, 3⟩, Int.sub (crossPsiCwLit40 : ℤ) (zBias 256 (30 * 3)),
      Int.sub (angCosLit81 : ℤ) (zBias 128 199),
      Int.sub (angSinLit81 : ℤ) (zBias 128 199)),
    (⟨.meridional, 83, 637, 2⟩, Int.sub (crossPsiCwLit41 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit83 : ℤ) (zBias 128 199),
      Int.sub (angSinLit83 : ℤ) (zBias 128 199)),
    (⟨.meridional, 85, 639, 2⟩, Int.sub (crossPsiCwLit42 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit85 : ℤ) (zBias 128 199),
      Int.sub (angSinLit85 : ℤ) (zBias 128 199)),
    (⟨.meridional, 87, 641, 2⟩, Int.sub (crossPsiCwLit43 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit87 : ℤ) (zBias 128 199),
      Int.sub (angSinLit87 : ℤ) (zBias 128 199)),
    (⟨.meridional, 89, 643, 1⟩, Int.sub (crossPsiCwLit44 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit89 : ℤ) (zBias 128 199),
      Int.sub (angSinLit89 : ℤ) (zBias 128 199)),
    (⟨.meridional, 91, 644, 1⟩, Int.sub (crossPsiCwLit45 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit91 : ℤ) (zBias 128 199),
      Int.sub (angSinLit91 : ℤ) (zBias 128 199)),
    (⟨.meridional, 93, 645, 1⟩, Int.sub (crossPsiCwLit46 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit93 : ℤ) (zBias 128 199),
      Int.sub (angSinLit93 : ℤ) (zBias 128 199)),
    (⟨.meridional, 95, 646, 1⟩, Int.sub (crossPsiCwLit47 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit95 : ℤ) (zBias 128 199),
      Int.sub (angSinLit95 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 2, 647, 31⟩, Int.sub (crossPsiCwLit48 : ℤ) (zBias 256 (30 * 31)),
      Int.sub (angCosLit2 : ℤ) (zBias 128 199),
      Int.sub (angSinLit2 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 4, 678, 30⟩, Int.sub (crossPsiCwLit49 : ℤ) (zBias 256 (30 * 30)),
      Int.sub (angCosLit4 : ℤ) (zBias 128 199),
      Int.sub (angSinLit4 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 6, 708, 29⟩, Int.sub (crossPsiCwLit50 : ℤ) (zBias 256 (30 * 29)),
      Int.sub (angCosLit6 : ℤ) (zBias 128 199),
      Int.sub (angSinLit6 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 8, 737, 28⟩, Int.sub (crossPsiCwLit51 : ℤ) (zBias 256 (30 * 28)),
      Int.sub (angCosLit8 : ℤ) (zBias 128 199),
      Int.sub (angSinLit8 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 10, 765, 27⟩, Int.sub (crossPsiCwLit52 : ℤ) (zBias 256 (30 * 27)),
      Int.sub (angCosLit10 : ℤ) (zBias 128 199),
      Int.sub (angSinLit10 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 12, 792, 26⟩, Int.sub (crossPsiCwLit53 : ℤ) (zBias 256 (30 * 26)),
      Int.sub (angCosLit12 : ℤ) (zBias 128 199),
      Int.sub (angSinLit12 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 14, 818, 25⟩, Int.sub (crossPsiCwLit54 : ℤ) (zBias 256 (30 * 25)),
      Int.sub (angCosLit14 : ℤ) (zBias 128 199),
      Int.sub (angSinLit14 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 16, 843, 24⟩, Int.sub (crossPsiCwLit55 : ℤ) (zBias 256 (30 * 24)),
      Int.sub (angCosLit16 : ℤ) (zBias 128 199),
      Int.sub (angSinLit16 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 18, 867, 23⟩, Int.sub (crossPsiCwLit56 : ℤ) (zBias 256 (30 * 23)),
      Int.sub (angCosLit18 : ℤ) (zBias 128 199),
      Int.sub (angSinLit18 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 20, 890, 23⟩, Int.sub (crossPsiCwLit57 : ℤ) (zBias 256 (30 * 23)),
      Int.sub (angCosLit20 : ℤ) (zBias 128 199),
      Int.sub (angSinLit20 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 22, 913, 22⟩, Int.sub (crossPsiCwLit58 : ℤ) (zBias 256 (30 * 22)),
      Int.sub (angCosLit22 : ℤ) (zBias 128 199),
      Int.sub (angSinLit22 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 24, 935, 21⟩, Int.sub (crossPsiCwLit59 : ℤ) (zBias 256 (30 * 21)),
      Int.sub (angCosLit24 : ℤ) (zBias 128 199),
      Int.sub (angSinLit24 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 26, 956, 20⟩, Int.sub (crossPsiCwLit60 : ℤ) (zBias 256 (30 * 20)),
      Int.sub (angCosLit26 : ℤ) (zBias 128 199),
      Int.sub (angSinLit26 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 28, 976, 19⟩, Int.sub (crossPsiCwLit61 : ℤ) (zBias 256 (30 * 19)),
      Int.sub (angCosLit28 : ℤ) (zBias 128 199),
      Int.sub (angSinLit28 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 30, 995, 18⟩, Int.sub (crossPsiCwLit62 : ℤ) (zBias 256 (30 * 18)),
      Int.sub (angCosLit30 : ℤ) (zBias 128 199),
      Int.sub (angSinLit30 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 32, 1013, 18⟩, Int.sub (crossPsiCwLit63 : ℤ) (zBias 256 (30 * 18)),
      Int.sub (angCosLit32 : ℤ) (zBias 128 199),
      Int.sub (angSinLit32 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 34, 1031, 17⟩, Int.sub (crossPsiCwLit64 : ℤ) (zBias 256 (30 * 17)),
      Int.sub (angCosLit34 : ℤ) (zBias 128 199),
      Int.sub (angSinLit34 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 36, 1048, 16⟩, Int.sub (crossPsiCwLit65 : ℤ) (zBias 256 (30 * 16)),
      Int.sub (angCosLit36 : ℤ) (zBias 128 199),
      Int.sub (angSinLit36 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 38, 1064, 15⟩, Int.sub (crossPsiCwLit66 : ℤ) (zBias 256 (30 * 15)),
      Int.sub (angCosLit38 : ℤ) (zBias 128 199),
      Int.sub (angSinLit38 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 40, 1079, 14⟩, Int.sub (crossPsiCwLit67 : ℤ) (zBias 256 (30 * 14)),
      Int.sub (angCosLit40 : ℤ) (zBias 128 199),
      Int.sub (angSinLit40 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 42, 1093, 14⟩, Int.sub (crossPsiCwLit68 : ℤ) (zBias 256 (30 * 14)),
      Int.sub (angCosLit42 : ℤ) (zBias 128 199),
      Int.sub (angSinLit42 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 44, 1107, 13⟩, Int.sub (crossPsiCwLit69 : ℤ) (zBias 256 (30 * 13)),
      Int.sub (angCosLit44 : ℤ) (zBias 128 199),
      Int.sub (angSinLit44 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 46, 1120, 12⟩, Int.sub (crossPsiCwLit70 : ℤ) (zBias 256 (30 * 12)),
      Int.sub (angCosLit46 : ℤ) (zBias 128 199),
      Int.sub (angSinLit46 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 48, 1132, 12⟩, Int.sub (crossPsiCwLit71 : ℤ) (zBias 256 (30 * 12)),
      Int.sub (angCosLit48 : ℤ) (zBias 128 199),
      Int.sub (angSinLit48 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 50, 1144, 11⟩, Int.sub (crossPsiCwLit72 : ℤ) (zBias 256 (30 * 11)),
      Int.sub (angCosLit50 : ℤ) (zBias 128 199),
      Int.sub (angSinLit50 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 52, 1155, 10⟩, Int.sub (crossPsiCwLit73 : ℤ) (zBias 256 (30 * 10)),
      Int.sub (angCosLit52 : ℤ) (zBias 128 199),
      Int.sub (angSinLit52 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 54, 1165, 10⟩, Int.sub (crossPsiCwLit74 : ℤ) (zBias 256 (30 * 10)),
      Int.sub (angCosLit54 : ℤ) (zBias 128 199),
      Int.sub (angSinLit54 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 56, 1175, 9⟩, Int.sub (crossPsiCwLit75 : ℤ) (zBias 256 (30 * 9)),
      Int.sub (angCosLit56 : ℤ) (zBias 128 199),
      Int.sub (angSinLit56 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 58, 1184, 8⟩, Int.sub (crossPsiCwLit76 : ℤ) (zBias 256 (30 * 8)),
      Int.sub (angCosLit58 : ℤ) (zBias 128 199),
      Int.sub (angSinLit58 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 60, 1192, 8⟩, Int.sub (crossPsiCwLit77 : ℤ) (zBias 256 (30 * 8)),
      Int.sub (angCosLit60 : ℤ) (zBias 128 199),
      Int.sub (angSinLit60 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 62, 1200, 7⟩, Int.sub (crossPsiCwLit78 : ℤ) (zBias 256 (30 * 7)),
      Int.sub (angCosLit62 : ℤ) (zBias 128 199),
      Int.sub (angSinLit62 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 64, 1207, 7⟩, Int.sub (crossPsiCwLit79 : ℤ) (zBias 256 (30 * 7)),
      Int.sub (angCosLit64 : ℤ) (zBias 128 199),
      Int.sub (angSinLit64 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 66, 1214, 6⟩, Int.sub (crossPsiCwLit80 : ℤ) (zBias 256 (30 * 6)),
      Int.sub (angCosLit66 : ℤ) (zBias 128 199),
      Int.sub (angSinLit66 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 68, 1220, 6⟩, Int.sub (crossPsiCwLit81 : ℤ) (zBias 256 (30 * 6)),
      Int.sub (angCosLit68 : ℤ) (zBias 128 199),
      Int.sub (angSinLit68 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 70, 1226, 5⟩, Int.sub (crossPsiCwLit82 : ℤ) (zBias 256 (30 * 5)),
      Int.sub (angCosLit70 : ℤ) (zBias 128 199),
      Int.sub (angSinLit70 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 72, 1231, 5⟩, Int.sub (crossPsiCwLit83 : ℤ) (zBias 256 (30 * 5)),
      Int.sub (angCosLit72 : ℤ) (zBias 128 199),
      Int.sub (angSinLit72 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 74, 1236, 4⟩, Int.sub (crossPsiCwLit84 : ℤ) (zBias 256 (30 * 4)),
      Int.sub (angCosLit74 : ℤ) (zBias 128 199),
      Int.sub (angSinLit74 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 76, 1240, 4⟩, Int.sub (crossPsiCwLit85 : ℤ) (zBias 256 (30 * 4)),
      Int.sub (angCosLit76 : ℤ) (zBias 128 199),
      Int.sub (angSinLit76 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 78, 1244, 3⟩, Int.sub (crossPsiCwLit86 : ℤ) (zBias 256 (30 * 3)),
      Int.sub (angCosLit78 : ℤ) (zBias 128 199),
      Int.sub (angSinLit78 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 80, 1247, 3⟩, Int.sub (crossPsiCwLit87 : ℤ) (zBias 256 (30 * 3)),
      Int.sub (angCosLit80 : ℤ) (zBias 128 199),
      Int.sub (angSinLit80 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 82, 1250, 2⟩, Int.sub (crossPsiCwLit88 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit82 : ℤ) (zBias 128 199),
      Int.sub (angSinLit82 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 84, 1252, 2⟩, Int.sub (crossPsiCwLit89 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit84 : ℤ) (zBias 128 199),
      Int.sub (angSinLit84 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 86, 1254, 2⟩, Int.sub (crossPsiCwLit90 : ℤ) (zBias 256 (30 * 2)),
      Int.sub (angCosLit86 : ℤ) (zBias 128 199),
      Int.sub (angSinLit86 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 88, 1256, 1⟩, Int.sub (crossPsiCwLit91 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit88 : ℤ) (zBias 128 199),
      Int.sub (angSinLit88 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 90, 1257, 1⟩, Int.sub (crossPsiCwLit92 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit90 : ℤ) (zBias 128 199),
      Int.sub (angSinLit90 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 92, 1258, 1⟩, Int.sub (crossPsiCwLit93 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit92 : ℤ) (zBias 128 199),
      Int.sub (angSinLit92 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 94, 1259, 1⟩, Int.sub (crossPsiCwLit94 : ℤ) (zBias 256 (30 * 1)),
      Int.sub (angCosLit94 : ℤ) (zBias 128 199),
      Int.sub (angSinLit94 : ℤ) (zBias 128 199))]

/-- **The sector data of the kernel for a block of the cross family**: `30` fields at the field
stride `30`, the spread stride `96`, and the `95` odd groups with their rows. The fields `0` to
`24` are the retained odd eigenfunctions; the fields `25` to `29` have no modes. -/
def crossPsiData : GramData where
  nFields := 30
  F := 30
  S := 96
  groups := crossPsiGroupLits

/-- The literal list of the `95` odd groups is `groupRows` of level 8's group list for the
coefficients `rowCw oddRadialMode crossPsiNum`: each entry has its coefficient row and both
angular rows with the storage biases removed. -/
theorem crossPsiGroupLits_eq :
    crossPsiGroupLits = groupRows oddGroupList (rowCw oddRadialMode crossPsiNum) 30 30 := by
  unfold crossPsiGroupLits groupRows oddGroupList
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit0_eq
    (angLit_eq 1 false) (angLit_eq 1 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit1_eq
    (angLit_eq 3 false) (angLit_eq 3 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit2_eq
    (angLit_eq 5 false) (angLit_eq 5 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit3_eq
    (angLit_eq 7 false) (angLit_eq 7 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit4_eq
    (angLit_eq 9 false) (angLit_eq 9 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit5_eq
    (angLit_eq 11 false) (angLit_eq 11 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit6_eq
    (angLit_eq 13 false) (angLit_eq 13 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit7_eq
    (angLit_eq 15 false) (angLit_eq 15 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit8_eq
    (angLit_eq 17 false) (angLit_eq 17 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit9_eq
    (angLit_eq 19 false) (angLit_eq 19 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit10_eq
    (angLit_eq 21 false) (angLit_eq 21 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit11_eq
    (angLit_eq 23 false) (angLit_eq 23 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit12_eq
    (angLit_eq 25 false) (angLit_eq 25 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit13_eq
    (angLit_eq 27 false) (angLit_eq 27 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit14_eq
    (angLit_eq 29 false) (angLit_eq 29 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit15_eq
    (angLit_eq 31 false) (angLit_eq 31 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit16_eq
    (angLit_eq 33 false) (angLit_eq 33 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit17_eq
    (angLit_eq 35 false) (angLit_eq 35 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit18_eq
    (angLit_eq 37 false) (angLit_eq 37 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit19_eq
    (angLit_eq 39 false) (angLit_eq 39 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit20_eq
    (angLit_eq 41 false) (angLit_eq 41 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit21_eq
    (angLit_eq 43 false) (angLit_eq 43 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit22_eq
    (angLit_eq 45 false) (angLit_eq 45 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit23_eq
    (angLit_eq 47 false) (angLit_eq 47 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit24_eq
    (angLit_eq 49 false) (angLit_eq 49 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit25_eq
    (angLit_eq 51 false) (angLit_eq 51 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit26_eq
    (angLit_eq 53 false) (angLit_eq 53 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit27_eq
    (angLit_eq 55 false) (angLit_eq 55 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit28_eq
    (angLit_eq 57 false) (angLit_eq 57 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit29_eq
    (angLit_eq 59 false) (angLit_eq 59 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit30_eq
    (angLit_eq 61 false) (angLit_eq 61 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit31_eq
    (angLit_eq 63 false) (angLit_eq 63 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit32_eq
    (angLit_eq 65 false) (angLit_eq 65 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit33_eq
    (angLit_eq 67 false) (angLit_eq 67 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit34_eq
    (angLit_eq 69 false) (angLit_eq 69 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit35_eq
    (angLit_eq 71 false) (angLit_eq 71 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit36_eq
    (angLit_eq 73 false) (angLit_eq 73 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit37_eq
    (angLit_eq 75 false) (angLit_eq 75 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit38_eq
    (angLit_eq 77 false) (angLit_eq 77 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit39_eq
    (angLit_eq 79 false) (angLit_eq 79 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit40_eq
    (angLit_eq 81 false) (angLit_eq 81 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit41_eq
    (angLit_eq 83 false) (angLit_eq 83 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit42_eq
    (angLit_eq 85 false) (angLit_eq 85 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit43_eq
    (angLit_eq 87 false) (angLit_eq 87 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit44_eq
    (angLit_eq 89 false) (angLit_eq 89 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit45_eq
    (angLit_eq 91 false) (angLit_eq 91 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit46_eq
    (angLit_eq 93 false) (angLit_eq 93 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit47_eq
    (angLit_eq 95 false) (angLit_eq 95 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit48_eq
    (angLit_eq 2 false) (angLit_eq 2 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit49_eq
    (angLit_eq 4 false) (angLit_eq 4 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit50_eq
    (angLit_eq 6 false) (angLit_eq 6 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit51_eq
    (angLit_eq 8 false) (angLit_eq 8 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit52_eq
    (angLit_eq 10 false) (angLit_eq 10 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit53_eq
    (angLit_eq 12 false) (angLit_eq 12 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit54_eq
    (angLit_eq 14 false) (angLit_eq 14 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit55_eq
    (angLit_eq 16 false) (angLit_eq 16 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit56_eq
    (angLit_eq 18 false) (angLit_eq 18 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit57_eq
    (angLit_eq 20 false) (angLit_eq 20 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit58_eq
    (angLit_eq 22 false) (angLit_eq 22 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit59_eq
    (angLit_eq 24 false) (angLit_eq 24 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit60_eq
    (angLit_eq 26 false) (angLit_eq 26 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit61_eq
    (angLit_eq 28 false) (angLit_eq 28 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit62_eq
    (angLit_eq 30 false) (angLit_eq 30 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit63_eq
    (angLit_eq 32 false) (angLit_eq 32 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit64_eq
    (angLit_eq 34 false) (angLit_eq 34 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit65_eq
    (angLit_eq 36 false) (angLit_eq 36 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit66_eq
    (angLit_eq 38 false) (angLit_eq 38 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit67_eq
    (angLit_eq 40 false) (angLit_eq 40 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit68_eq
    (angLit_eq 42 false) (angLit_eq 42 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit69_eq
    (angLit_eq 44 false) (angLit_eq 44 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit70_eq
    (angLit_eq 46 false) (angLit_eq 46 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit71_eq
    (angLit_eq 48 false) (angLit_eq 48 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit72_eq
    (angLit_eq 50 false) (angLit_eq 50 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit73_eq
    (angLit_eq 52 false) (angLit_eq 52 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit74_eq
    (angLit_eq 54 false) (angLit_eq 54 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit75_eq
    (angLit_eq 56 false) (angLit_eq 56 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit76_eq
    (angLit_eq 58 false) (angLit_eq 58 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit77_eq
    (angLit_eq 60 false) (angLit_eq 60 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit78_eq
    (angLit_eq 62 false) (angLit_eq 62 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit79_eq
    (angLit_eq 64 false) (angLit_eq 64 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit80_eq
    (angLit_eq 66 false) (angLit_eq 66 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit81_eq
    (angLit_eq 68 false) (angLit_eq 68 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit82_eq
    (angLit_eq 70 false) (angLit_eq 70 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit83_eq
    (angLit_eq 72 false) (angLit_eq 72 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit84_eq
    (angLit_eq 74 false) (angLit_eq 74 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit85_eq
    (angLit_eq 76 false) (angLit_eq 76 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit86_eq
    (angLit_eq 78 false) (angLit_eq 78 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit87_eq
    (angLit_eq 80 false) (angLit_eq 80 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit88_eq
    (angLit_eq 82 false) (angLit_eq 82 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit89_eq
    (angLit_eq 84 false) (angLit_eq 84 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit90_eq
    (angLit_eq 86 false) (angLit_eq 86 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit91_eq
    (angLit_eq 88 false) (angLit_eq 88 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit92_eq
    (angLit_eq 90 false) (angLit_eq 90 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit93_eq
    (angLit_eq 92 false) (angLit_eq 92 true)) ?_
  refine congrArg₂ List.cons (groupEntry_eq _ 30 30 crossPsiCwLit94_eq
    (angLit_eq 94 false) (angLit_eq 94 true)) ?_
  rfl

end NavierStokes.Nonuniqueness.Exact.November
