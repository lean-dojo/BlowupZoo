/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field08Rows7

/-!
# The operator norm of the gradient of the stored even field 8

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 8 off the origin by `opRho.getD 8 0`
(`norm_fderiv_storedEvenField08_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 8. -/
def field08Rows : List (ℕ × ℕ × ℕ) :=
  field08Rows1 ++ field08Rows2 ++ field08Rows3 ++ field08Rows4 ++ field08Rows5 ++ field08Rows6 ++
  field08Rows7

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 8. -/
def field08Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 2), (24, 48, 3, 4), (48, 72, 3, 6), (72, 96, 4, 4), (96, 120, 4, 4), (120, 144, 4, 4),
  (144, 168, 4, 6), (168, 192, 4, 6), (192, 216, 4, 6), (216, 240, 4, 6), (240, 264, 4, 4),
  (264, 288, 3, 6), (288, 312, 3, 6), (312, 336, 4, 6), (336, 360, 4, 6), (360, 384, 4, 6),
  (384, 408, 4, 6), (408, 432, 4, 6), (432, 456, 4, 6), (456, 480, 4, 6), (480, 504, 4, 6),
  (504, 528, 4, 6), (528, 552, 4, 6), (552, 576, 4, 6), (576, 600, 4, 6), (600, 606, 3, 9)]

/-- The node bounds of the bands of the stored even field 8, keyed by their first row. -/
def field08Sigmas : List (ℕ × ℕ) := [
  (0, 23473280471094282240), (24, 18229419019209758720), (48, 15321049880889921536),
  (72, 8214179461945478144), (96, 5774384175024985088), (120, 5037287698219770880),
  (144, 2307954612294729728), (168, 2267548996279549440), (192, 2351143939734599168),
  (216, 3424709107783629824), (240, 6860359551380627456), (264, 14197853546630139904),
  (288, 14197853546630139904), (312, 2264674631800882176), (336, 210045730823093600),
  (360, 30484713540996924), (384, 5910761389108064), (408, 1310402357458816),
  (432, 299206521252696), (456, 64746178014632), (480, 22723873617579), (504, 6343384832591),
  (528, 1351832796754), (552, 249303371077), (576, 119411518670), (600, 100536274617)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `8` satisfy the four gradient moment budgets
`opQs 8` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field08MomentX : evenOpMomentX 8 (opQs 8) = true := by decide +kernel

/-- Every stored test row of field `8` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field08Rows_all : field08Rows.all (evenOpRowCheck 8) = true := by
  simp only [field08Rows, List.all_append,
    field08Rows1_all, field08Rows2_all, field08Rows3_all, field08Rows4_all, field08Rows5_all,
    field08Rows6_all, field08Rows7_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `8` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 8 0`. -/
theorem field08Cover : bandsCover 606 612 field08Bands = true ∧
    bandRowsCheck field08Bands field08Sigmas field08Rows = true ∧
    momentSumsCheck (opQs 8)
      (34406939 / 100000) (39963033 / 1000000) (549006841 / 500000) (37448527 / 200000) = true ∧
    0 ≤ opRho.getD 8 0 ∧
    field08Bands.all (fun b ↦ cellCheck 606 612
      (34406939 / 100000) (39963033 / 1000000) (549006841 / 500000) (37448527 / 200000)
      (opRho.getD 8 0) (vertexQ ((field08Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 8. -/
theorem norm_fderiv_storedEvenField08_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 8).cartesianVelocity x‖ ≤ ((opRho.getD 8 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 8 field08MomentX field08MomentS field08Rows_all
    field08Cover.1 field08Cover.2.1 field08Cover.2.2.1 field08Cover.2.2.2.1
    field08Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
