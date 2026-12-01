/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.OddCw0
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.OddCw1
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.OddCw2
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.OddCw3
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.OddCw4
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.EvenCw0
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.EvenCw1
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.EvenCw2
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.EvenCw3
public import NavierStokes.Nonuniqueness.Ball.QGram.GroupData.EvenCw4
public import NavierStokes.Nonuniqueness.Ball.QGram.AngData
public import NavierStokes.Nonuniqueness.Ball.QGram.FieldRowsData

/-!
# The sector data of the Gram kernel as literals

`oddGramData` and `evenGramData` hold the mode groups with their rows as literals (the group rows
of `GroupData`, the angular rows of `AngData`), so that the kernel reads them without computing;
the lists are `oddGramGroupData` and `evenGramGroupData` (`oddGramGroupLits_eq`,
`evenGramGroupLits_eq`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The odd mode groups with their rows as literals. -/
def oddGramGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [(⟨.meridional, 1, 0, 32⟩, Int.sub (oddCwLit0 : ℤ) (zBias 256 (25 * 32)),
      Int.sub (angCosLit1 : ℤ) (zBias 128 199),
      Int.sub (angSinLit1 : ℤ) (zBias 128 199)),
    (⟨.meridional, 3, 32, 31⟩, Int.sub (oddCwLit1 : ℤ) (zBias 256 (25 * 31)),
      Int.sub (angCosLit3 : ℤ) (zBias 128 199),
      Int.sub (angSinLit3 : ℤ) (zBias 128 199)),
    (⟨.meridional, 5, 63, 30⟩, Int.sub (oddCwLit2 : ℤ) (zBias 256 (25 * 30)),
      Int.sub (angCosLit5 : ℤ) (zBias 128 199),
      Int.sub (angSinLit5 : ℤ) (zBias 128 199)),
    (⟨.meridional, 7, 93, 29⟩, Int.sub (oddCwLit3 : ℤ) (zBias 256 (25 * 29)),
      Int.sub (angCosLit7 : ℤ) (zBias 128 199),
      Int.sub (angSinLit7 : ℤ) (zBias 128 199)),
    (⟨.meridional, 9, 122, 28⟩, Int.sub (oddCwLit4 : ℤ) (zBias 256 (25 * 28)),
      Int.sub (angCosLit9 : ℤ) (zBias 128 199),
      Int.sub (angSinLit9 : ℤ) (zBias 128 199)),
    (⟨.meridional, 11, 150, 27⟩, Int.sub (oddCwLit5 : ℤ) (zBias 256 (25 * 27)),
      Int.sub (angCosLit11 : ℤ) (zBias 128 199),
      Int.sub (angSinLit11 : ℤ) (zBias 128 199)),
    (⟨.meridional, 13, 177, 26⟩, Int.sub (oddCwLit6 : ℤ) (zBias 256 (25 * 26)),
      Int.sub (angCosLit13 : ℤ) (zBias 128 199),
      Int.sub (angSinLit13 : ℤ) (zBias 128 199)),
    (⟨.meridional, 15, 203, 25⟩, Int.sub (oddCwLit7 : ℤ) (zBias 256 (25 * 25)),
      Int.sub (angCosLit15 : ℤ) (zBias 128 199),
      Int.sub (angSinLit15 : ℤ) (zBias 128 199)),
    (⟨.meridional, 17, 228, 24⟩, Int.sub (oddCwLit8 : ℤ) (zBias 256 (25 * 24)),
      Int.sub (angCosLit17 : ℤ) (zBias 128 199),
      Int.sub (angSinLit17 : ℤ) (zBias 128 199)),
    (⟨.meridional, 19, 252, 23⟩, Int.sub (oddCwLit9 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit19 : ℤ) (zBias 128 199),
      Int.sub (angSinLit19 : ℤ) (zBias 128 199)),
    (⟨.meridional, 21, 275, 23⟩, Int.sub (oddCwLit10 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit21 : ℤ) (zBias 128 199),
      Int.sub (angSinLit21 : ℤ) (zBias 128 199)),
    (⟨.meridional, 23, 298, 22⟩, Int.sub (oddCwLit11 : ℤ) (zBias 256 (25 * 22)),
      Int.sub (angCosLit23 : ℤ) (zBias 128 199),
      Int.sub (angSinLit23 : ℤ) (zBias 128 199)),
    (⟨.meridional, 25, 320, 21⟩, Int.sub (oddCwLit12 : ℤ) (zBias 256 (25 * 21)),
      Int.sub (angCosLit25 : ℤ) (zBias 128 199),
      Int.sub (angSinLit25 : ℤ) (zBias 128 199)),
    (⟨.meridional, 27, 341, 20⟩, Int.sub (oddCwLit13 : ℤ) (zBias 256 (25 * 20)),
      Int.sub (angCosLit27 : ℤ) (zBias 128 199),
      Int.sub (angSinLit27 : ℤ) (zBias 128 199)),
    (⟨.meridional, 29, 361, 19⟩, Int.sub (oddCwLit14 : ℤ) (zBias 256 (25 * 19)),
      Int.sub (angCosLit29 : ℤ) (zBias 128 199),
      Int.sub (angSinLit29 : ℤ) (zBias 128 199)),
    (⟨.meridional, 31, 380, 18⟩, Int.sub (oddCwLit15 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit31 : ℤ) (zBias 128 199),
      Int.sub (angSinLit31 : ℤ) (zBias 128 199)),
    (⟨.meridional, 33, 398, 18⟩, Int.sub (oddCwLit16 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit33 : ℤ) (zBias 128 199),
      Int.sub (angSinLit33 : ℤ) (zBias 128 199)),
    (⟨.meridional, 35, 416, 17⟩, Int.sub (oddCwLit17 : ℤ) (zBias 256 (25 * 17)),
      Int.sub (angCosLit35 : ℤ) (zBias 128 199),
      Int.sub (angSinLit35 : ℤ) (zBias 128 199)),
    (⟨.meridional, 37, 433, 16⟩, Int.sub (oddCwLit18 : ℤ) (zBias 256 (25 * 16)),
      Int.sub (angCosLit37 : ℤ) (zBias 128 199),
      Int.sub (angSinLit37 : ℤ) (zBias 128 199)),
    (⟨.meridional, 39, 449, 15⟩, Int.sub (oddCwLit19 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit39 : ℤ) (zBias 128 199),
      Int.sub (angSinLit39 : ℤ) (zBias 128 199)),
    (⟨.meridional, 41, 464, 15⟩, Int.sub (oddCwLit20 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit41 : ℤ) (zBias 128 199),
      Int.sub (angSinLit41 : ℤ) (zBias 128 199)),
    (⟨.meridional, 43, 479, 14⟩, Int.sub (oddCwLit21 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit43 : ℤ) (zBias 128 199),
      Int.sub (angSinLit43 : ℤ) (zBias 128 199)),
    (⟨.meridional, 45, 493, 13⟩, Int.sub (oddCwLit22 : ℤ) (zBias 256 (25 * 13)),
      Int.sub (angCosLit45 : ℤ) (zBias 128 199),
      Int.sub (angSinLit45 : ℤ) (zBias 128 199)),
    (⟨.meridional, 47, 506, 12⟩, Int.sub (oddCwLit23 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit47 : ℤ) (zBias 128 199),
      Int.sub (angSinLit47 : ℤ) (zBias 128 199)),
    (⟨.meridional, 49, 518, 12⟩, Int.sub (oddCwLit24 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit49 : ℤ) (zBias 128 199),
      Int.sub (angSinLit49 : ℤ) (zBias 128 199)),
    (⟨.meridional, 51, 530, 11⟩, Int.sub (oddCwLit25 : ℤ) (zBias 256 (25 * 11)),
      Int.sub (angCosLit51 : ℤ) (zBias 128 199),
      Int.sub (angSinLit51 : ℤ) (zBias 128 199)),
    (⟨.meridional, 53, 541, 10⟩, Int.sub (oddCwLit26 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit53 : ℤ) (zBias 128 199),
      Int.sub (angSinLit53 : ℤ) (zBias 128 199)),
    (⟨.meridional, 55, 551, 10⟩, Int.sub (oddCwLit27 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit55 : ℤ) (zBias 128 199),
      Int.sub (angSinLit55 : ℤ) (zBias 128 199)),
    (⟨.meridional, 57, 561, 9⟩, Int.sub (oddCwLit28 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit57 : ℤ) (zBias 128 199),
      Int.sub (angSinLit57 : ℤ) (zBias 128 199)),
    (⟨.meridional, 59, 570, 9⟩, Int.sub (oddCwLit29 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit59 : ℤ) (zBias 128 199),
      Int.sub (angSinLit59 : ℤ) (zBias 128 199)),
    (⟨.meridional, 61, 579, 8⟩, Int.sub (oddCwLit30 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit61 : ℤ) (zBias 128 199),
      Int.sub (angSinLit61 : ℤ) (zBias 128 199)),
    (⟨.meridional, 63, 587, 7⟩, Int.sub (oddCwLit31 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit63 : ℤ) (zBias 128 199),
      Int.sub (angSinLit63 : ℤ) (zBias 128 199)),
    (⟨.meridional, 65, 594, 7⟩, Int.sub (oddCwLit32 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit65 : ℤ) (zBias 128 199),
      Int.sub (angSinLit65 : ℤ) (zBias 128 199)),
    (⟨.meridional, 67, 601, 6⟩, Int.sub (oddCwLit33 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit67 : ℤ) (zBias 128 199),
      Int.sub (angSinLit67 : ℤ) (zBias 128 199)),
    (⟨.meridional, 69, 607, 6⟩, Int.sub (oddCwLit34 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit69 : ℤ) (zBias 128 199),
      Int.sub (angSinLit69 : ℤ) (zBias 128 199)),
    (⟨.meridional, 71, 613, 5⟩, Int.sub (oddCwLit35 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit71 : ℤ) (zBias 128 199),
      Int.sub (angSinLit71 : ℤ) (zBias 128 199)),
    (⟨.meridional, 73, 618, 5⟩, Int.sub (oddCwLit36 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit73 : ℤ) (zBias 128 199),
      Int.sub (angSinLit73 : ℤ) (zBias 128 199)),
    (⟨.meridional, 75, 623, 4⟩, Int.sub (oddCwLit37 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit75 : ℤ) (zBias 128 199),
      Int.sub (angSinLit75 : ℤ) (zBias 128 199)),
    (⟨.meridional, 77, 627, 4⟩, Int.sub (oddCwLit38 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit77 : ℤ) (zBias 128 199),
      Int.sub (angSinLit77 : ℤ) (zBias 128 199)),
    (⟨.meridional, 79, 631, 3⟩, Int.sub (oddCwLit39 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit79 : ℤ) (zBias 128 199),
      Int.sub (angSinLit79 : ℤ) (zBias 128 199)),
    (⟨.meridional, 81, 634, 3⟩, Int.sub (oddCwLit40 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit81 : ℤ) (zBias 128 199),
      Int.sub (angSinLit81 : ℤ) (zBias 128 199)),
    (⟨.meridional, 83, 637, 2⟩, Int.sub (oddCwLit41 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit83 : ℤ) (zBias 128 199),
      Int.sub (angSinLit83 : ℤ) (zBias 128 199)),
    (⟨.meridional, 85, 639, 2⟩, Int.sub (oddCwLit42 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit85 : ℤ) (zBias 128 199),
      Int.sub (angSinLit85 : ℤ) (zBias 128 199)),
    (⟨.meridional, 87, 641, 2⟩, Int.sub (oddCwLit43 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit87 : ℤ) (zBias 128 199),
      Int.sub (angSinLit87 : ℤ) (zBias 128 199)),
    (⟨.meridional, 89, 643, 1⟩, Int.sub (oddCwLit44 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit89 : ℤ) (zBias 128 199),
      Int.sub (angSinLit89 : ℤ) (zBias 128 199)),
    (⟨.meridional, 91, 644, 1⟩, Int.sub (oddCwLit45 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit91 : ℤ) (zBias 128 199),
      Int.sub (angSinLit91 : ℤ) (zBias 128 199)),
    (⟨.meridional, 93, 645, 1⟩, Int.sub (oddCwLit46 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit93 : ℤ) (zBias 128 199),
      Int.sub (angSinLit93 : ℤ) (zBias 128 199)),
    (⟨.meridional, 95, 646, 1⟩, Int.sub (oddCwLit47 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit95 : ℤ) (zBias 128 199),
      Int.sub (angSinLit95 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 2, 647, 31⟩, Int.sub (oddCwLit48 : ℤ) (zBias 256 (25 * 31)),
      Int.sub (angCosLit2 : ℤ) (zBias 128 199),
      Int.sub (angSinLit2 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 4, 678, 30⟩, Int.sub (oddCwLit49 : ℤ) (zBias 256 (25 * 30)),
      Int.sub (angCosLit4 : ℤ) (zBias 128 199),
      Int.sub (angSinLit4 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 6, 708, 29⟩, Int.sub (oddCwLit50 : ℤ) (zBias 256 (25 * 29)),
      Int.sub (angCosLit6 : ℤ) (zBias 128 199),
      Int.sub (angSinLit6 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 8, 737, 28⟩, Int.sub (oddCwLit51 : ℤ) (zBias 256 (25 * 28)),
      Int.sub (angCosLit8 : ℤ) (zBias 128 199),
      Int.sub (angSinLit8 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 10, 765, 27⟩, Int.sub (oddCwLit52 : ℤ) (zBias 256 (25 * 27)),
      Int.sub (angCosLit10 : ℤ) (zBias 128 199),
      Int.sub (angSinLit10 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 12, 792, 26⟩, Int.sub (oddCwLit53 : ℤ) (zBias 256 (25 * 26)),
      Int.sub (angCosLit12 : ℤ) (zBias 128 199),
      Int.sub (angSinLit12 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 14, 818, 25⟩, Int.sub (oddCwLit54 : ℤ) (zBias 256 (25 * 25)),
      Int.sub (angCosLit14 : ℤ) (zBias 128 199),
      Int.sub (angSinLit14 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 16, 843, 24⟩, Int.sub (oddCwLit55 : ℤ) (zBias 256 (25 * 24)),
      Int.sub (angCosLit16 : ℤ) (zBias 128 199),
      Int.sub (angSinLit16 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 18, 867, 23⟩, Int.sub (oddCwLit56 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit18 : ℤ) (zBias 128 199),
      Int.sub (angSinLit18 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 20, 890, 23⟩, Int.sub (oddCwLit57 : ℤ) (zBias 256 (25 * 23)),
      Int.sub (angCosLit20 : ℤ) (zBias 128 199),
      Int.sub (angSinLit20 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 22, 913, 22⟩, Int.sub (oddCwLit58 : ℤ) (zBias 256 (25 * 22)),
      Int.sub (angCosLit22 : ℤ) (zBias 128 199),
      Int.sub (angSinLit22 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 24, 935, 21⟩, Int.sub (oddCwLit59 : ℤ) (zBias 256 (25 * 21)),
      Int.sub (angCosLit24 : ℤ) (zBias 128 199),
      Int.sub (angSinLit24 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 26, 956, 20⟩, Int.sub (oddCwLit60 : ℤ) (zBias 256 (25 * 20)),
      Int.sub (angCosLit26 : ℤ) (zBias 128 199),
      Int.sub (angSinLit26 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 28, 976, 19⟩, Int.sub (oddCwLit61 : ℤ) (zBias 256 (25 * 19)),
      Int.sub (angCosLit28 : ℤ) (zBias 128 199),
      Int.sub (angSinLit28 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 30, 995, 18⟩, Int.sub (oddCwLit62 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit30 : ℤ) (zBias 128 199),
      Int.sub (angSinLit30 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 32, 1013, 18⟩, Int.sub (oddCwLit63 : ℤ) (zBias 256 (25 * 18)),
      Int.sub (angCosLit32 : ℤ) (zBias 128 199),
      Int.sub (angSinLit32 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 34, 1031, 17⟩, Int.sub (oddCwLit64 : ℤ) (zBias 256 (25 * 17)),
      Int.sub (angCosLit34 : ℤ) (zBias 128 199),
      Int.sub (angSinLit34 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 36, 1048, 16⟩, Int.sub (oddCwLit65 : ℤ) (zBias 256 (25 * 16)),
      Int.sub (angCosLit36 : ℤ) (zBias 128 199),
      Int.sub (angSinLit36 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 38, 1064, 15⟩, Int.sub (oddCwLit66 : ℤ) (zBias 256 (25 * 15)),
      Int.sub (angCosLit38 : ℤ) (zBias 128 199),
      Int.sub (angSinLit38 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 40, 1079, 14⟩, Int.sub (oddCwLit67 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit40 : ℤ) (zBias 128 199),
      Int.sub (angSinLit40 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 42, 1093, 14⟩, Int.sub (oddCwLit68 : ℤ) (zBias 256 (25 * 14)),
      Int.sub (angCosLit42 : ℤ) (zBias 128 199),
      Int.sub (angSinLit42 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 44, 1107, 13⟩, Int.sub (oddCwLit69 : ℤ) (zBias 256 (25 * 13)),
      Int.sub (angCosLit44 : ℤ) (zBias 128 199),
      Int.sub (angSinLit44 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 46, 1120, 12⟩, Int.sub (oddCwLit70 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit46 : ℤ) (zBias 128 199),
      Int.sub (angSinLit46 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 48, 1132, 12⟩, Int.sub (oddCwLit71 : ℤ) (zBias 256 (25 * 12)),
      Int.sub (angCosLit48 : ℤ) (zBias 128 199),
      Int.sub (angSinLit48 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 50, 1144, 11⟩, Int.sub (oddCwLit72 : ℤ) (zBias 256 (25 * 11)),
      Int.sub (angCosLit50 : ℤ) (zBias 128 199),
      Int.sub (angSinLit50 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 52, 1155, 10⟩, Int.sub (oddCwLit73 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit52 : ℤ) (zBias 128 199),
      Int.sub (angSinLit52 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 54, 1165, 10⟩, Int.sub (oddCwLit74 : ℤ) (zBias 256 (25 * 10)),
      Int.sub (angCosLit54 : ℤ) (zBias 128 199),
      Int.sub (angSinLit54 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 56, 1175, 9⟩, Int.sub (oddCwLit75 : ℤ) (zBias 256 (25 * 9)),
      Int.sub (angCosLit56 : ℤ) (zBias 128 199),
      Int.sub (angSinLit56 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 58, 1184, 8⟩, Int.sub (oddCwLit76 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit58 : ℤ) (zBias 128 199),
      Int.sub (angSinLit58 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 60, 1192, 8⟩, Int.sub (oddCwLit77 : ℤ) (zBias 256 (25 * 8)),
      Int.sub (angCosLit60 : ℤ) (zBias 128 199),
      Int.sub (angSinLit60 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 62, 1200, 7⟩, Int.sub (oddCwLit78 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit62 : ℤ) (zBias 128 199),
      Int.sub (angSinLit62 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 64, 1207, 7⟩, Int.sub (oddCwLit79 : ℤ) (zBias 256 (25 * 7)),
      Int.sub (angCosLit64 : ℤ) (zBias 128 199),
      Int.sub (angSinLit64 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 66, 1214, 6⟩, Int.sub (oddCwLit80 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit66 : ℤ) (zBias 128 199),
      Int.sub (angSinLit66 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 68, 1220, 6⟩, Int.sub (oddCwLit81 : ℤ) (zBias 256 (25 * 6)),
      Int.sub (angCosLit68 : ℤ) (zBias 128 199),
      Int.sub (angSinLit68 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 70, 1226, 5⟩, Int.sub (oddCwLit82 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit70 : ℤ) (zBias 128 199),
      Int.sub (angSinLit70 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 72, 1231, 5⟩, Int.sub (oddCwLit83 : ℤ) (zBias 256 (25 * 5)),
      Int.sub (angCosLit72 : ℤ) (zBias 128 199),
      Int.sub (angSinLit72 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 74, 1236, 4⟩, Int.sub (oddCwLit84 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit74 : ℤ) (zBias 128 199),
      Int.sub (angSinLit74 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 76, 1240, 4⟩, Int.sub (oddCwLit85 : ℤ) (zBias 256 (25 * 4)),
      Int.sub (angCosLit76 : ℤ) (zBias 128 199),
      Int.sub (angSinLit76 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 78, 1244, 3⟩, Int.sub (oddCwLit86 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit78 : ℤ) (zBias 128 199),
      Int.sub (angSinLit78 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 80, 1247, 3⟩, Int.sub (oddCwLit87 : ℤ) (zBias 256 (25 * 3)),
      Int.sub (angCosLit80 : ℤ) (zBias 128 199),
      Int.sub (angSinLit80 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 82, 1250, 2⟩, Int.sub (oddCwLit88 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit82 : ℤ) (zBias 128 199),
      Int.sub (angSinLit82 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 84, 1252, 2⟩, Int.sub (oddCwLit89 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit84 : ℤ) (zBias 128 199),
      Int.sub (angSinLit84 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 86, 1254, 2⟩, Int.sub (oddCwLit90 : ℤ) (zBias 256 (25 * 2)),
      Int.sub (angCosLit86 : ℤ) (zBias 128 199),
      Int.sub (angSinLit86 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 88, 1256, 1⟩, Int.sub (oddCwLit91 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit88 : ℤ) (zBias 128 199),
      Int.sub (angSinLit88 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 90, 1257, 1⟩, Int.sub (oddCwLit92 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit90 : ℤ) (zBias 128 199),
      Int.sub (angSinLit90 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 92, 1258, 1⟩, Int.sub (oddCwLit93 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit92 : ℤ) (zBias 128 199),
      Int.sub (angSinLit92 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 94, 1259, 1⟩, Int.sub (oddCwLit94 : ℤ) (zBias 256 (25 * 1)),
      Int.sub (angCosLit94 : ℤ) (zBias 128 199),
      Int.sub (angSinLit94 : ℤ) (zBias 128 199))]

/-- The odd sector of the Gram kernel. -/
def oddGramData : GramData where
  nFields := 25
  F := 25
  S := 80
  groups := oddGramGroupLits

/-- Removing the `256`-bit group bias and the two `128`-bit angular biases from the checked
literals recovers the odd coefficient row of stride `25` for `25` fields and the cosine
and sine angular rows of the same mode group `g`. -/
theorem oddEntry_eq {g : ModeGroup} {c a0 a1 : ℕ}
    (hc : (c : ℤ) =
      Int.add (groupCwRow oddCw 25 25 g.start g.size) (zBias 256 (25 * g.size)))
    (h0 : (a0 : ℤ) = Int.add (angRowZ false g.degree) (zBias 128 199))
    (h1 : (a1 : ℤ) = Int.add (angRowZ true g.degree) (zBias 128 199)) :
    (g, Int.sub (c : ℤ) (zBias 256 (25 * g.size)), Int.sub (a0 : ℤ) (zBias 128 199),
        Int.sub (a1 : ℤ) (zBias 128 199)) =
      (g, groupCwRow oddCw 25 25 g.start g.size, angRowZ false g.degree,
        angRowZ true g.degree) := by
  rw [hc, h0, h1]
  simp only [Int.add_def, Int.Internal.Linear.sub_fold, add_sub_cancel_right]

/-- The literal list of all `95`odd mode groups equals `oddGramGroupData`:
each entry has its coefficient row and both angular rows with the storage biases removed. -/
theorem oddGramGroupLits_eq : oddGramGroupLits = oddGramGroupData := by
  unfold oddGramGroupLits oddGramGroupData oddGroupList
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit0_eq
    (angLit_eq 1 false) (angLit_eq 1 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit1_eq
    (angLit_eq 3 false) (angLit_eq 3 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit2_eq
    (angLit_eq 5 false) (angLit_eq 5 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit3_eq
    (angLit_eq 7 false) (angLit_eq 7 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit4_eq
    (angLit_eq 9 false) (angLit_eq 9 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit5_eq
    (angLit_eq 11 false) (angLit_eq 11 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit6_eq
    (angLit_eq 13 false) (angLit_eq 13 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit7_eq
    (angLit_eq 15 false) (angLit_eq 15 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit8_eq
    (angLit_eq 17 false) (angLit_eq 17 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit9_eq
    (angLit_eq 19 false) (angLit_eq 19 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit10_eq
    (angLit_eq 21 false) (angLit_eq 21 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit11_eq
    (angLit_eq 23 false) (angLit_eq 23 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit12_eq
    (angLit_eq 25 false) (angLit_eq 25 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit13_eq
    (angLit_eq 27 false) (angLit_eq 27 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit14_eq
    (angLit_eq 29 false) (angLit_eq 29 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit15_eq
    (angLit_eq 31 false) (angLit_eq 31 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit16_eq
    (angLit_eq 33 false) (angLit_eq 33 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit17_eq
    (angLit_eq 35 false) (angLit_eq 35 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit18_eq
    (angLit_eq 37 false) (angLit_eq 37 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit19_eq
    (angLit_eq 39 false) (angLit_eq 39 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit20_eq
    (angLit_eq 41 false) (angLit_eq 41 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit21_eq
    (angLit_eq 43 false) (angLit_eq 43 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit22_eq
    (angLit_eq 45 false) (angLit_eq 45 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit23_eq
    (angLit_eq 47 false) (angLit_eq 47 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit24_eq
    (angLit_eq 49 false) (angLit_eq 49 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit25_eq
    (angLit_eq 51 false) (angLit_eq 51 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit26_eq
    (angLit_eq 53 false) (angLit_eq 53 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit27_eq
    (angLit_eq 55 false) (angLit_eq 55 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit28_eq
    (angLit_eq 57 false) (angLit_eq 57 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit29_eq
    (angLit_eq 59 false) (angLit_eq 59 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit30_eq
    (angLit_eq 61 false) (angLit_eq 61 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit31_eq
    (angLit_eq 63 false) (angLit_eq 63 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit32_eq
    (angLit_eq 65 false) (angLit_eq 65 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit33_eq
    (angLit_eq 67 false) (angLit_eq 67 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit34_eq
    (angLit_eq 69 false) (angLit_eq 69 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit35_eq
    (angLit_eq 71 false) (angLit_eq 71 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit36_eq
    (angLit_eq 73 false) (angLit_eq 73 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit37_eq
    (angLit_eq 75 false) (angLit_eq 75 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit38_eq
    (angLit_eq 77 false) (angLit_eq 77 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit39_eq
    (angLit_eq 79 false) (angLit_eq 79 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit40_eq
    (angLit_eq 81 false) (angLit_eq 81 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit41_eq
    (angLit_eq 83 false) (angLit_eq 83 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit42_eq
    (angLit_eq 85 false) (angLit_eq 85 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit43_eq
    (angLit_eq 87 false) (angLit_eq 87 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit44_eq
    (angLit_eq 89 false) (angLit_eq 89 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit45_eq
    (angLit_eq 91 false) (angLit_eq 91 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit46_eq
    (angLit_eq 93 false) (angLit_eq 93 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit47_eq
    (angLit_eq 95 false) (angLit_eq 95 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit48_eq
    (angLit_eq 2 false) (angLit_eq 2 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit49_eq
    (angLit_eq 4 false) (angLit_eq 4 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit50_eq
    (angLit_eq 6 false) (angLit_eq 6 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit51_eq
    (angLit_eq 8 false) (angLit_eq 8 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit52_eq
    (angLit_eq 10 false) (angLit_eq 10 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit53_eq
    (angLit_eq 12 false) (angLit_eq 12 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit54_eq
    (angLit_eq 14 false) (angLit_eq 14 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit55_eq
    (angLit_eq 16 false) (angLit_eq 16 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit56_eq
    (angLit_eq 18 false) (angLit_eq 18 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit57_eq
    (angLit_eq 20 false) (angLit_eq 20 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit58_eq
    (angLit_eq 22 false) (angLit_eq 22 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit59_eq
    (angLit_eq 24 false) (angLit_eq 24 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit60_eq
    (angLit_eq 26 false) (angLit_eq 26 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit61_eq
    (angLit_eq 28 false) (angLit_eq 28 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit62_eq
    (angLit_eq 30 false) (angLit_eq 30 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit63_eq
    (angLit_eq 32 false) (angLit_eq 32 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit64_eq
    (angLit_eq 34 false) (angLit_eq 34 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit65_eq
    (angLit_eq 36 false) (angLit_eq 36 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit66_eq
    (angLit_eq 38 false) (angLit_eq 38 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit67_eq
    (angLit_eq 40 false) (angLit_eq 40 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit68_eq
    (angLit_eq 42 false) (angLit_eq 42 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit69_eq
    (angLit_eq 44 false) (angLit_eq 44 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit70_eq
    (angLit_eq 46 false) (angLit_eq 46 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit71_eq
    (angLit_eq 48 false) (angLit_eq 48 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit72_eq
    (angLit_eq 50 false) (angLit_eq 50 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit73_eq
    (angLit_eq 52 false) (angLit_eq 52 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit74_eq
    (angLit_eq 54 false) (angLit_eq 54 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit75_eq
    (angLit_eq 56 false) (angLit_eq 56 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit76_eq
    (angLit_eq 58 false) (angLit_eq 58 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit77_eq
    (angLit_eq 60 false) (angLit_eq 60 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit78_eq
    (angLit_eq 62 false) (angLit_eq 62 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit79_eq
    (angLit_eq 64 false) (angLit_eq 64 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit80_eq
    (angLit_eq 66 false) (angLit_eq 66 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit81_eq
    (angLit_eq 68 false) (angLit_eq 68 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit82_eq
    (angLit_eq 70 false) (angLit_eq 70 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit83_eq
    (angLit_eq 72 false) (angLit_eq 72 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit84_eq
    (angLit_eq 74 false) (angLit_eq 74 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit85_eq
    (angLit_eq 76 false) (angLit_eq 76 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit86_eq
    (angLit_eq 78 false) (angLit_eq 78 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit87_eq
    (angLit_eq 80 false) (angLit_eq 80 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit88_eq
    (angLit_eq 82 false) (angLit_eq 82 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit89_eq
    (angLit_eq 84 false) (angLit_eq 84 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit90_eq
    (angLit_eq 86 false) (angLit_eq 86 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit91_eq
    (angLit_eq 88 false) (angLit_eq 88 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit92_eq
    (angLit_eq 90 false) (angLit_eq 90 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit93_eq
    (angLit_eq 92 false) (angLit_eq 92 true)) ?_
  refine congrArg₂ List.cons (oddEntry_eq oddCwLit94_eq
    (angLit_eq 94 false) (angLit_eq 94 true)) ?_
  rfl

/-- The even mode groups with their rows as literals. -/
def evenGramGroupLits : List (ModeGroup × ℤ × ℤ × ℤ) :=
  [(⟨.meridional, 2, 0, 31⟩, Int.sub (evenCwLit0 : ℤ) (zBias 256 (20 * 31)),
      Int.sub (angCosLit2 : ℤ) (zBias 128 199),
      Int.sub (angSinLit2 : ℤ) (zBias 128 199)),
    (⟨.meridional, 4, 31, 30⟩, Int.sub (evenCwLit1 : ℤ) (zBias 256 (20 * 30)),
      Int.sub (angCosLit4 : ℤ) (zBias 128 199),
      Int.sub (angSinLit4 : ℤ) (zBias 128 199)),
    (⟨.meridional, 6, 61, 29⟩, Int.sub (evenCwLit2 : ℤ) (zBias 256 (20 * 29)),
      Int.sub (angCosLit6 : ℤ) (zBias 128 199),
      Int.sub (angSinLit6 : ℤ) (zBias 128 199)),
    (⟨.meridional, 8, 90, 28⟩, Int.sub (evenCwLit3 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit8 : ℤ) (zBias 128 199),
      Int.sub (angSinLit8 : ℤ) (zBias 128 199)),
    (⟨.meridional, 10, 118, 28⟩, Int.sub (evenCwLit4 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit10 : ℤ) (zBias 128 199),
      Int.sub (angSinLit10 : ℤ) (zBias 128 199)),
    (⟨.meridional, 12, 146, 27⟩, Int.sub (evenCwLit5 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit12 : ℤ) (zBias 128 199),
      Int.sub (angSinLit12 : ℤ) (zBias 128 199)),
    (⟨.meridional, 14, 173, 26⟩, Int.sub (evenCwLit6 : ℤ) (zBias 256 (20 * 26)),
      Int.sub (angCosLit14 : ℤ) (zBias 128 199),
      Int.sub (angSinLit14 : ℤ) (zBias 128 199)),
    (⟨.meridional, 16, 199, 25⟩, Int.sub (evenCwLit7 : ℤ) (zBias 256 (20 * 25)),
      Int.sub (angCosLit16 : ℤ) (zBias 128 199),
      Int.sub (angSinLit16 : ℤ) (zBias 128 199)),
    (⟨.meridional, 18, 224, 24⟩, Int.sub (evenCwLit8 : ℤ) (zBias 256 (20 * 24)),
      Int.sub (angCosLit18 : ℤ) (zBias 128 199),
      Int.sub (angSinLit18 : ℤ) (zBias 128 199)),
    (⟨.meridional, 20, 248, 23⟩, Int.sub (evenCwLit9 : ℤ) (zBias 256 (20 * 23)),
      Int.sub (angCosLit20 : ℤ) (zBias 128 199),
      Int.sub (angSinLit20 : ℤ) (zBias 128 199)),
    (⟨.meridional, 22, 271, 22⟩, Int.sub (evenCwLit10 : ℤ) (zBias 256 (20 * 22)),
      Int.sub (angCosLit22 : ℤ) (zBias 128 199),
      Int.sub (angSinLit22 : ℤ) (zBias 128 199)),
    (⟨.meridional, 24, 293, 21⟩, Int.sub (evenCwLit11 : ℤ) (zBias 256 (20 * 21)),
      Int.sub (angCosLit24 : ℤ) (zBias 128 199),
      Int.sub (angSinLit24 : ℤ) (zBias 128 199)),
    (⟨.meridional, 26, 314, 20⟩, Int.sub (evenCwLit12 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit26 : ℤ) (zBias 128 199),
      Int.sub (angSinLit26 : ℤ) (zBias 128 199)),
    (⟨.meridional, 28, 334, 20⟩, Int.sub (evenCwLit13 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit28 : ℤ) (zBias 128 199),
      Int.sub (angSinLit28 : ℤ) (zBias 128 199)),
    (⟨.meridional, 30, 354, 19⟩, Int.sub (evenCwLit14 : ℤ) (zBias 256 (20 * 19)),
      Int.sub (angCosLit30 : ℤ) (zBias 128 199),
      Int.sub (angSinLit30 : ℤ) (zBias 128 199)),
    (⟨.meridional, 32, 373, 18⟩, Int.sub (evenCwLit15 : ℤ) (zBias 256 (20 * 18)),
      Int.sub (angCosLit32 : ℤ) (zBias 128 199),
      Int.sub (angSinLit32 : ℤ) (zBias 128 199)),
    (⟨.meridional, 34, 391, 17⟩, Int.sub (evenCwLit16 : ℤ) (zBias 256 (20 * 17)),
      Int.sub (angCosLit34 : ℤ) (zBias 128 199),
      Int.sub (angSinLit34 : ℤ) (zBias 128 199)),
    (⟨.meridional, 36, 408, 16⟩, Int.sub (evenCwLit17 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit36 : ℤ) (zBias 128 199),
      Int.sub (angSinLit36 : ℤ) (zBias 128 199)),
    (⟨.meridional, 38, 424, 16⟩, Int.sub (evenCwLit18 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit38 : ℤ) (zBias 128 199),
      Int.sub (angSinLit38 : ℤ) (zBias 128 199)),
    (⟨.meridional, 40, 440, 15⟩, Int.sub (evenCwLit19 : ℤ) (zBias 256 (20 * 15)),
      Int.sub (angCosLit40 : ℤ) (zBias 128 199),
      Int.sub (angSinLit40 : ℤ) (zBias 128 199)),
    (⟨.meridional, 42, 455, 14⟩, Int.sub (evenCwLit20 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit42 : ℤ) (zBias 128 199),
      Int.sub (angSinLit42 : ℤ) (zBias 128 199)),
    (⟨.meridional, 44, 469, 14⟩, Int.sub (evenCwLit21 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit44 : ℤ) (zBias 128 199),
      Int.sub (angSinLit44 : ℤ) (zBias 128 199)),
    (⟨.meridional, 46, 483, 13⟩, Int.sub (evenCwLit22 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit46 : ℤ) (zBias 128 199),
      Int.sub (angSinLit46 : ℤ) (zBias 128 199)),
    (⟨.meridional, 48, 496, 12⟩, Int.sub (evenCwLit23 : ℤ) (zBias 256 (20 * 12)),
      Int.sub (angCosLit48 : ℤ) (zBias 128 199),
      Int.sub (angSinLit48 : ℤ) (zBias 128 199)),
    (⟨.meridional, 50, 508, 11⟩, Int.sub (evenCwLit24 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit50 : ℤ) (zBias 128 199),
      Int.sub (angSinLit50 : ℤ) (zBias 128 199)),
    (⟨.meridional, 52, 519, 11⟩, Int.sub (evenCwLit25 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit52 : ℤ) (zBias 128 199),
      Int.sub (angSinLit52 : ℤ) (zBias 128 199)),
    (⟨.meridional, 54, 530, 10⟩, Int.sub (evenCwLit26 : ℤ) (zBias 256 (20 * 10)),
      Int.sub (angCosLit54 : ℤ) (zBias 128 199),
      Int.sub (angSinLit54 : ℤ) (zBias 128 199)),
    (⟨.meridional, 56, 540, 9⟩, Int.sub (evenCwLit27 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit56 : ℤ) (zBias 128 199),
      Int.sub (angSinLit56 : ℤ) (zBias 128 199)),
    (⟨.meridional, 58, 549, 9⟩, Int.sub (evenCwLit28 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit58 : ℤ) (zBias 128 199),
      Int.sub (angSinLit58 : ℤ) (zBias 128 199)),
    (⟨.meridional, 60, 558, 8⟩, Int.sub (evenCwLit29 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit60 : ℤ) (zBias 128 199),
      Int.sub (angSinLit60 : ℤ) (zBias 128 199)),
    (⟨.meridional, 62, 566, 8⟩, Int.sub (evenCwLit30 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit62 : ℤ) (zBias 128 199),
      Int.sub (angSinLit62 : ℤ) (zBias 128 199)),
    (⟨.meridional, 64, 574, 7⟩, Int.sub (evenCwLit31 : ℤ) (zBias 256 (20 * 7)),
      Int.sub (angCosLit64 : ℤ) (zBias 128 199),
      Int.sub (angSinLit64 : ℤ) (zBias 128 199)),
    (⟨.meridional, 66, 581, 6⟩, Int.sub (evenCwLit32 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit66 : ℤ) (zBias 128 199),
      Int.sub (angSinLit66 : ℤ) (zBias 128 199)),
    (⟨.meridional, 68, 587, 6⟩, Int.sub (evenCwLit33 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit68 : ℤ) (zBias 128 199),
      Int.sub (angSinLit68 : ℤ) (zBias 128 199)),
    (⟨.meridional, 70, 593, 5⟩, Int.sub (evenCwLit34 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit70 : ℤ) (zBias 128 199),
      Int.sub (angSinLit70 : ℤ) (zBias 128 199)),
    (⟨.meridional, 72, 598, 5⟩, Int.sub (evenCwLit35 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit72 : ℤ) (zBias 128 199),
      Int.sub (angSinLit72 : ℤ) (zBias 128 199)),
    (⟨.meridional, 74, 603, 4⟩, Int.sub (evenCwLit36 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit74 : ℤ) (zBias 128 199),
      Int.sub (angSinLit74 : ℤ) (zBias 128 199)),
    (⟨.meridional, 76, 607, 4⟩, Int.sub (evenCwLit37 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit76 : ℤ) (zBias 128 199),
      Int.sub (angSinLit76 : ℤ) (zBias 128 199)),
    (⟨.meridional, 78, 611, 3⟩, Int.sub (evenCwLit38 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit78 : ℤ) (zBias 128 199),
      Int.sub (angSinLit78 : ℤ) (zBias 128 199)),
    (⟨.meridional, 80, 614, 3⟩, Int.sub (evenCwLit39 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit80 : ℤ) (zBias 128 199),
      Int.sub (angSinLit80 : ℤ) (zBias 128 199)),
    (⟨.meridional, 82, 617, 3⟩, Int.sub (evenCwLit40 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit82 : ℤ) (zBias 128 199),
      Int.sub (angSinLit82 : ℤ) (zBias 128 199)),
    (⟨.meridional, 84, 620, 2⟩, Int.sub (evenCwLit41 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit84 : ℤ) (zBias 128 199),
      Int.sub (angSinLit84 : ℤ) (zBias 128 199)),
    (⟨.meridional, 86, 622, 2⟩, Int.sub (evenCwLit42 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit86 : ℤ) (zBias 128 199),
      Int.sub (angSinLit86 : ℤ) (zBias 128 199)),
    (⟨.meridional, 88, 624, 1⟩, Int.sub (evenCwLit43 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit88 : ℤ) (zBias 128 199),
      Int.sub (angSinLit88 : ℤ) (zBias 128 199)),
    (⟨.meridional, 90, 625, 1⟩, Int.sub (evenCwLit44 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit90 : ℤ) (zBias 128 199),
      Int.sub (angSinLit90 : ℤ) (zBias 128 199)),
    (⟨.meridional, 92, 626, 1⟩, Int.sub (evenCwLit45 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit92 : ℤ) (zBias 128 199),
      Int.sub (angSinLit92 : ℤ) (zBias 128 199)),
    (⟨.meridional, 94, 627, 1⟩, Int.sub (evenCwLit46 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit94 : ℤ) (zBias 128 199),
      Int.sub (angSinLit94 : ℤ) (zBias 128 199)),
    (⟨.meridional, 96, 628, 1⟩, Int.sub (evenCwLit47 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit96 : ℤ) (zBias 128 199),
      Int.sub (angSinLit96 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 1, 629, 31⟩, Int.sub (evenCwLit48 : ℤ) (zBias 256 (20 * 31)),
      Int.sub (angCosLit1 : ℤ) (zBias 128 199),
      Int.sub (angSinLit1 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 3, 660, 30⟩, Int.sub (evenCwLit49 : ℤ) (zBias 256 (20 * 30)),
      Int.sub (angCosLit3 : ℤ) (zBias 128 199),
      Int.sub (angSinLit3 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 5, 690, 29⟩, Int.sub (evenCwLit50 : ℤ) (zBias 256 (20 * 29)),
      Int.sub (angCosLit5 : ℤ) (zBias 128 199),
      Int.sub (angSinLit5 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 7, 719, 28⟩, Int.sub (evenCwLit51 : ℤ) (zBias 256 (20 * 28)),
      Int.sub (angCosLit7 : ℤ) (zBias 128 199),
      Int.sub (angSinLit7 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 9, 747, 27⟩, Int.sub (evenCwLit52 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit9 : ℤ) (zBias 128 199),
      Int.sub (angSinLit9 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 11, 774, 27⟩, Int.sub (evenCwLit53 : ℤ) (zBias 256 (20 * 27)),
      Int.sub (angCosLit11 : ℤ) (zBias 128 199),
      Int.sub (angSinLit11 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 13, 801, 26⟩, Int.sub (evenCwLit54 : ℤ) (zBias 256 (20 * 26)),
      Int.sub (angCosLit13 : ℤ) (zBias 128 199),
      Int.sub (angSinLit13 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 15, 827, 25⟩, Int.sub (evenCwLit55 : ℤ) (zBias 256 (20 * 25)),
      Int.sub (angCosLit15 : ℤ) (zBias 128 199),
      Int.sub (angSinLit15 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 17, 852, 24⟩, Int.sub (evenCwLit56 : ℤ) (zBias 256 (20 * 24)),
      Int.sub (angCosLit17 : ℤ) (zBias 128 199),
      Int.sub (angSinLit17 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 19, 876, 23⟩, Int.sub (evenCwLit57 : ℤ) (zBias 256 (20 * 23)),
      Int.sub (angCosLit19 : ℤ) (zBias 128 199),
      Int.sub (angSinLit19 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 21, 899, 22⟩, Int.sub (evenCwLit58 : ℤ) (zBias 256 (20 * 22)),
      Int.sub (angCosLit21 : ℤ) (zBias 128 199),
      Int.sub (angSinLit21 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 23, 921, 21⟩, Int.sub (evenCwLit59 : ℤ) (zBias 256 (20 * 21)),
      Int.sub (angCosLit23 : ℤ) (zBias 128 199),
      Int.sub (angSinLit23 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 25, 942, 20⟩, Int.sub (evenCwLit60 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit25 : ℤ) (zBias 128 199),
      Int.sub (angSinLit25 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 27, 962, 20⟩, Int.sub (evenCwLit61 : ℤ) (zBias 256 (20 * 20)),
      Int.sub (angCosLit27 : ℤ) (zBias 128 199),
      Int.sub (angSinLit27 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 29, 982, 19⟩, Int.sub (evenCwLit62 : ℤ) (zBias 256 (20 * 19)),
      Int.sub (angCosLit29 : ℤ) (zBias 128 199),
      Int.sub (angSinLit29 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 31, 1001, 18⟩, Int.sub (evenCwLit63 : ℤ) (zBias 256 (20 * 18)),
      Int.sub (angCosLit31 : ℤ) (zBias 128 199),
      Int.sub (angSinLit31 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 33, 1019, 17⟩, Int.sub (evenCwLit64 : ℤ) (zBias 256 (20 * 17)),
      Int.sub (angCosLit33 : ℤ) (zBias 128 199),
      Int.sub (angSinLit33 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 35, 1036, 16⟩, Int.sub (evenCwLit65 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit35 : ℤ) (zBias 128 199),
      Int.sub (angSinLit35 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 37, 1052, 16⟩, Int.sub (evenCwLit66 : ℤ) (zBias 256 (20 * 16)),
      Int.sub (angCosLit37 : ℤ) (zBias 128 199),
      Int.sub (angSinLit37 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 39, 1068, 15⟩, Int.sub (evenCwLit67 : ℤ) (zBias 256 (20 * 15)),
      Int.sub (angCosLit39 : ℤ) (zBias 128 199),
      Int.sub (angSinLit39 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 41, 1083, 14⟩, Int.sub (evenCwLit68 : ℤ) (zBias 256 (20 * 14)),
      Int.sub (angCosLit41 : ℤ) (zBias 128 199),
      Int.sub (angSinLit41 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 43, 1097, 13⟩, Int.sub (evenCwLit69 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit43 : ℤ) (zBias 128 199),
      Int.sub (angSinLit43 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 45, 1110, 13⟩, Int.sub (evenCwLit70 : ℤ) (zBias 256 (20 * 13)),
      Int.sub (angCosLit45 : ℤ) (zBias 128 199),
      Int.sub (angSinLit45 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 47, 1123, 12⟩, Int.sub (evenCwLit71 : ℤ) (zBias 256 (20 * 12)),
      Int.sub (angCosLit47 : ℤ) (zBias 128 199),
      Int.sub (angSinLit47 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 49, 1135, 11⟩, Int.sub (evenCwLit72 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit49 : ℤ) (zBias 128 199),
      Int.sub (angSinLit49 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 51, 1146, 11⟩, Int.sub (evenCwLit73 : ℤ) (zBias 256 (20 * 11)),
      Int.sub (angCosLit51 : ℤ) (zBias 128 199),
      Int.sub (angSinLit51 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 53, 1157, 10⟩, Int.sub (evenCwLit74 : ℤ) (zBias 256 (20 * 10)),
      Int.sub (angCosLit53 : ℤ) (zBias 128 199),
      Int.sub (angSinLit53 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 55, 1167, 9⟩, Int.sub (evenCwLit75 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit55 : ℤ) (zBias 128 199),
      Int.sub (angSinLit55 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 57, 1176, 9⟩, Int.sub (evenCwLit76 : ℤ) (zBias 256 (20 * 9)),
      Int.sub (angCosLit57 : ℤ) (zBias 128 199),
      Int.sub (angSinLit57 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 59, 1185, 8⟩, Int.sub (evenCwLit77 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit59 : ℤ) (zBias 128 199),
      Int.sub (angSinLit59 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 61, 1193, 8⟩, Int.sub (evenCwLit78 : ℤ) (zBias 256 (20 * 8)),
      Int.sub (angCosLit61 : ℤ) (zBias 128 199),
      Int.sub (angSinLit61 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 63, 1201, 7⟩, Int.sub (evenCwLit79 : ℤ) (zBias 256 (20 * 7)),
      Int.sub (angCosLit63 : ℤ) (zBias 128 199),
      Int.sub (angSinLit63 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 65, 1208, 6⟩, Int.sub (evenCwLit80 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit65 : ℤ) (zBias 128 199),
      Int.sub (angSinLit65 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 67, 1214, 6⟩, Int.sub (evenCwLit81 : ℤ) (zBias 256 (20 * 6)),
      Int.sub (angCosLit67 : ℤ) (zBias 128 199),
      Int.sub (angSinLit67 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 69, 1220, 5⟩, Int.sub (evenCwLit82 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit69 : ℤ) (zBias 128 199),
      Int.sub (angSinLit69 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 71, 1225, 5⟩, Int.sub (evenCwLit83 : ℤ) (zBias 256 (20 * 5)),
      Int.sub (angCosLit71 : ℤ) (zBias 128 199),
      Int.sub (angSinLit71 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 73, 1230, 4⟩, Int.sub (evenCwLit84 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit73 : ℤ) (zBias 128 199),
      Int.sub (angSinLit73 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 75, 1234, 4⟩, Int.sub (evenCwLit85 : ℤ) (zBias 256 (20 * 4)),
      Int.sub (angCosLit75 : ℤ) (zBias 128 199),
      Int.sub (angSinLit75 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 77, 1238, 3⟩, Int.sub (evenCwLit86 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit77 : ℤ) (zBias 128 199),
      Int.sub (angSinLit77 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 79, 1241, 3⟩, Int.sub (evenCwLit87 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit79 : ℤ) (zBias 128 199),
      Int.sub (angSinLit79 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 81, 1244, 3⟩, Int.sub (evenCwLit88 : ℤ) (zBias 256 (20 * 3)),
      Int.sub (angCosLit81 : ℤ) (zBias 128 199),
      Int.sub (angSinLit81 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 83, 1247, 2⟩, Int.sub (evenCwLit89 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit83 : ℤ) (zBias 128 199),
      Int.sub (angSinLit83 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 85, 1249, 2⟩, Int.sub (evenCwLit90 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit85 : ℤ) (zBias 128 199),
      Int.sub (angSinLit85 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 87, 1251, 2⟩, Int.sub (evenCwLit91 : ℤ) (zBias 256 (20 * 2)),
      Int.sub (angCosLit87 : ℤ) (zBias 128 199),
      Int.sub (angSinLit87 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 89, 1253, 1⟩, Int.sub (evenCwLit92 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit89 : ℤ) (zBias 128 199),
      Int.sub (angSinLit89 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 91, 1254, 1⟩, Int.sub (evenCwLit93 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit91 : ℤ) (zBias 128 199),
      Int.sub (angSinLit91 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 93, 1255, 1⟩, Int.sub (evenCwLit94 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit93 : ℤ) (zBias 128 199),
      Int.sub (angSinLit93 : ℤ) (zBias 128 199)),
    (⟨.azimuthal, 95, 1256, 1⟩, Int.sub (evenCwLit95 : ℤ) (zBias 256 (20 * 1)),
      Int.sub (angCosLit95 : ℤ) (zBias 128 199),
      Int.sub (angSinLit95 : ℤ) (zBias 128 199))]

/-- The even sector of the Gram kernel. -/
def evenGramData : GramData where
  nFields := 19
  F := 20
  S := 64
  groups := evenGramGroupLits

/-- Removing the `256`-bit group bias and the two `128`-bit angular biases from the checked
literals recovers the even coefficient row of stride `20` for `19` fields and the cosine
and sine angular rows of the same mode group `g`. -/
theorem evenEntry_eq {g : ModeGroup} {c a0 a1 : ℕ}
    (hc : (c : ℤ) =
      Int.add (groupCwRow evenCw 20 19 g.start g.size) (zBias 256 (20 * g.size)))
    (h0 : (a0 : ℤ) = Int.add (angRowZ false g.degree) (zBias 128 199))
    (h1 : (a1 : ℤ) = Int.add (angRowZ true g.degree) (zBias 128 199)) :
    (g, Int.sub (c : ℤ) (zBias 256 (20 * g.size)), Int.sub (a0 : ℤ) (zBias 128 199),
        Int.sub (a1 : ℤ) (zBias 128 199)) =
      (g, groupCwRow evenCw 20 19 g.start g.size, angRowZ false g.degree,
        angRowZ true g.degree) := by
  rw [hc, h0, h1]
  simp only [Int.add_def, Int.Internal.Linear.sub_fold, add_sub_cancel_right]

/-- The literal list of all `96`even mode groups equals `evenGramGroupData`:
each entry has its coefficient row and both angular rows with the storage biases removed. -/
theorem evenGramGroupLits_eq : evenGramGroupLits = evenGramGroupData := by
  unfold evenGramGroupLits evenGramGroupData evenGroupList
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit0_eq
    (angLit_eq 2 false) (angLit_eq 2 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit1_eq
    (angLit_eq 4 false) (angLit_eq 4 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit2_eq
    (angLit_eq 6 false) (angLit_eq 6 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit3_eq
    (angLit_eq 8 false) (angLit_eq 8 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit4_eq
    (angLit_eq 10 false) (angLit_eq 10 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit5_eq
    (angLit_eq 12 false) (angLit_eq 12 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit6_eq
    (angLit_eq 14 false) (angLit_eq 14 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit7_eq
    (angLit_eq 16 false) (angLit_eq 16 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit8_eq
    (angLit_eq 18 false) (angLit_eq 18 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit9_eq
    (angLit_eq 20 false) (angLit_eq 20 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit10_eq
    (angLit_eq 22 false) (angLit_eq 22 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit11_eq
    (angLit_eq 24 false) (angLit_eq 24 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit12_eq
    (angLit_eq 26 false) (angLit_eq 26 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit13_eq
    (angLit_eq 28 false) (angLit_eq 28 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit14_eq
    (angLit_eq 30 false) (angLit_eq 30 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit15_eq
    (angLit_eq 32 false) (angLit_eq 32 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit16_eq
    (angLit_eq 34 false) (angLit_eq 34 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit17_eq
    (angLit_eq 36 false) (angLit_eq 36 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit18_eq
    (angLit_eq 38 false) (angLit_eq 38 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit19_eq
    (angLit_eq 40 false) (angLit_eq 40 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit20_eq
    (angLit_eq 42 false) (angLit_eq 42 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit21_eq
    (angLit_eq 44 false) (angLit_eq 44 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit22_eq
    (angLit_eq 46 false) (angLit_eq 46 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit23_eq
    (angLit_eq 48 false) (angLit_eq 48 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit24_eq
    (angLit_eq 50 false) (angLit_eq 50 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit25_eq
    (angLit_eq 52 false) (angLit_eq 52 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit26_eq
    (angLit_eq 54 false) (angLit_eq 54 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit27_eq
    (angLit_eq 56 false) (angLit_eq 56 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit28_eq
    (angLit_eq 58 false) (angLit_eq 58 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit29_eq
    (angLit_eq 60 false) (angLit_eq 60 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit30_eq
    (angLit_eq 62 false) (angLit_eq 62 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit31_eq
    (angLit_eq 64 false) (angLit_eq 64 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit32_eq
    (angLit_eq 66 false) (angLit_eq 66 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit33_eq
    (angLit_eq 68 false) (angLit_eq 68 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit34_eq
    (angLit_eq 70 false) (angLit_eq 70 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit35_eq
    (angLit_eq 72 false) (angLit_eq 72 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit36_eq
    (angLit_eq 74 false) (angLit_eq 74 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit37_eq
    (angLit_eq 76 false) (angLit_eq 76 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit38_eq
    (angLit_eq 78 false) (angLit_eq 78 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit39_eq
    (angLit_eq 80 false) (angLit_eq 80 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit40_eq
    (angLit_eq 82 false) (angLit_eq 82 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit41_eq
    (angLit_eq 84 false) (angLit_eq 84 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit42_eq
    (angLit_eq 86 false) (angLit_eq 86 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit43_eq
    (angLit_eq 88 false) (angLit_eq 88 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit44_eq
    (angLit_eq 90 false) (angLit_eq 90 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit45_eq
    (angLit_eq 92 false) (angLit_eq 92 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit46_eq
    (angLit_eq 94 false) (angLit_eq 94 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit47_eq
    (angLit_eq 96 false) (angLit_eq 96 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit48_eq
    (angLit_eq 1 false) (angLit_eq 1 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit49_eq
    (angLit_eq 3 false) (angLit_eq 3 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit50_eq
    (angLit_eq 5 false) (angLit_eq 5 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit51_eq
    (angLit_eq 7 false) (angLit_eq 7 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit52_eq
    (angLit_eq 9 false) (angLit_eq 9 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit53_eq
    (angLit_eq 11 false) (angLit_eq 11 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit54_eq
    (angLit_eq 13 false) (angLit_eq 13 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit55_eq
    (angLit_eq 15 false) (angLit_eq 15 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit56_eq
    (angLit_eq 17 false) (angLit_eq 17 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit57_eq
    (angLit_eq 19 false) (angLit_eq 19 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit58_eq
    (angLit_eq 21 false) (angLit_eq 21 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit59_eq
    (angLit_eq 23 false) (angLit_eq 23 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit60_eq
    (angLit_eq 25 false) (angLit_eq 25 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit61_eq
    (angLit_eq 27 false) (angLit_eq 27 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit62_eq
    (angLit_eq 29 false) (angLit_eq 29 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit63_eq
    (angLit_eq 31 false) (angLit_eq 31 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit64_eq
    (angLit_eq 33 false) (angLit_eq 33 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit65_eq
    (angLit_eq 35 false) (angLit_eq 35 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit66_eq
    (angLit_eq 37 false) (angLit_eq 37 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit67_eq
    (angLit_eq 39 false) (angLit_eq 39 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit68_eq
    (angLit_eq 41 false) (angLit_eq 41 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit69_eq
    (angLit_eq 43 false) (angLit_eq 43 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit70_eq
    (angLit_eq 45 false) (angLit_eq 45 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit71_eq
    (angLit_eq 47 false) (angLit_eq 47 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit72_eq
    (angLit_eq 49 false) (angLit_eq 49 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit73_eq
    (angLit_eq 51 false) (angLit_eq 51 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit74_eq
    (angLit_eq 53 false) (angLit_eq 53 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit75_eq
    (angLit_eq 55 false) (angLit_eq 55 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit76_eq
    (angLit_eq 57 false) (angLit_eq 57 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit77_eq
    (angLit_eq 59 false) (angLit_eq 59 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit78_eq
    (angLit_eq 61 false) (angLit_eq 61 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit79_eq
    (angLit_eq 63 false) (angLit_eq 63 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit80_eq
    (angLit_eq 65 false) (angLit_eq 65 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit81_eq
    (angLit_eq 67 false) (angLit_eq 67 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit82_eq
    (angLit_eq 69 false) (angLit_eq 69 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit83_eq
    (angLit_eq 71 false) (angLit_eq 71 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit84_eq
    (angLit_eq 73 false) (angLit_eq 73 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit85_eq
    (angLit_eq 75 false) (angLit_eq 75 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit86_eq
    (angLit_eq 77 false) (angLit_eq 77 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit87_eq
    (angLit_eq 79 false) (angLit_eq 79 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit88_eq
    (angLit_eq 81 false) (angLit_eq 81 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit89_eq
    (angLit_eq 83 false) (angLit_eq 83 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit90_eq
    (angLit_eq 85 false) (angLit_eq 85 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit91_eq
    (angLit_eq 87 false) (angLit_eq 87 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit92_eq
    (angLit_eq 89 false) (angLit_eq 89 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit93_eq
    (angLit_eq 91 false) (angLit_eq 91 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit94_eq
    (angLit_eq 93 false) (angLit_eq 93 true)) ?_
  refine congrArg₂ List.cons (evenEntry_eq evenCwLit95_eq
    (angLit_eq 95 false) (angLit_eq 95 true)) ?_
  rfl

end NavierStokes.Nonuniqueness.Ball
