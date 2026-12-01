/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field09Rows6

/-!
# The operator norm of the gradient of the stored even field 9

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 9 off the origin by `opRho.getD 9 0`
(`norm_fderiv_storedEvenField09_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 9. -/
def field09Rows : List (ℕ × ℕ × ℕ) :=
  field09Rows1 ++ field09Rows2 ++ field09Rows3 ++ field09Rows4 ++ field09Rows5 ++ field09Rows6

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 9. -/
def field09Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 2), (24, 48, 3, 6), (48, 72, 4, 6), (72, 96, 4, 9), (96, 120, 4, 9), (120, 144, 4, 9),
  (144, 168, 4, 9), (168, 192, 4, 12), (192, 216, 4, 9), (216, 240, 4, 9), (240, 264, 4, 9),
  (264, 288, 4, 9), (288, 312, 4, 9), (312, 336, 4, 12), (336, 360, 4, 12), (360, 384, 4, 12),
  (384, 408, 4, 12), (408, 432, 4, 12), (432, 456, 4, 12), (456, 480, 4, 12), (480, 504, 4, 12),
  (504, 528, 4, 12), (528, 552, 4, 12), (552, 576, 4, 12), (576, 600, 4, 12), (600, 606, 3, 12)]

/-- The node bounds of the bands of the stored even field 9, keyed by their first row. -/
def field09Sigmas : List (ℕ × ℕ) := [
  (0, 25445565246791051264), (24, 19128696920163014656), (48, 15590326158747078656),
  (72, 7058328743434524672), (96, 5412436852179182592), (120, 3537713770979324416),
  (144, 2790675438672600064), (168, 1792303877522656768), (192, 2304760330332616960),
  (216, 2763009114685701632), (240, 2548713809524044800), (264, 7848593026988108800),
  (288, 8018882460448116736), (312, 1932950792816505344), (336, 240640102145856608),
  (360, 42177368024296104), (384, 8839443477635936), (408, 2188305872156969),
  (432, 585295321177810), (456, 159047283924594), (480, 41528643709539), (504, 9815215173639),
  (528, 1951819805339), (552, 387766873699), (576, 118238698686), (600, 100447309622)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `9` satisfy the four gradient moment budgets
`opQs 9` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field09MomentX : evenOpMomentX 9 (opQs 9) = true := by decide +kernel

/-- Every stored test row of field `9` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field09Rows_all : field09Rows.all (evenOpRowCheck 9) = true := by
  simp only [field09Rows, List.all_append,
    field09Rows1_all, field09Rows2_all, field09Rows3_all, field09Rows4_all, field09Rows5_all,
    field09Rows6_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `9` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 9 0`. -/
theorem field09Cover : bandsCover 606 612 field09Bands = true ∧
    bandRowsCheck field09Bands field09Sigmas field09Rows = true ∧
    momentSumsCheck (opQs 9)
      (49850393 / 200000) (9708961 / 500000) (216577497 / 250000) (62162999 / 500000) = true ∧
    0 ≤ opRho.getD 9 0 ∧
    field09Bands.all (fun b ↦ cellCheck 606 612
      (49850393 / 200000) (9708961 / 500000) (216577497 / 250000) (62162999 / 500000)
      (opRho.getD 9 0) (vertexQ ((field09Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 9. -/
theorem norm_fderiv_storedEvenField09_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 9).cartesianVelocity x‖ ≤ ((opRho.getD 9 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 9 field09MomentX field09MomentS field09Rows_all
    field09Cover.1 field09Cover.2.1 field09Cover.2.2.1 field09Cover.2.2.2.1
    field09Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
