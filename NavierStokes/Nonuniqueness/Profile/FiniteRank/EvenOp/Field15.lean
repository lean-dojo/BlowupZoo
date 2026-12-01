/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field15Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field15Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field15Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field15Rows4

/-!
# The operator norm of the gradient of the stored even field 15

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 15 off the origin by `opRho.getD 15 0`
(`norm_fderiv_storedEvenField15_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 15. -/
def field15Rows : List (ℕ × ℕ × ℕ) :=
  field15Rows1 ++ field15Rows2 ++ field15Rows3 ++ field15Rows4

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 15. -/
def field15Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 4), (24, 48, 4, 12), (48, 72, 6, 4), (72, 96, 6, 6), (96, 120, 6, 6),
  (120, 144, 6, 9), (144, 168, 6, 9), (168, 192, 6, 9), (192, 216, 6, 9), (216, 240, 6, 9),
  (240, 264, 6, 6), (264, 288, 6, 6), (288, 312, 6, 9), (312, 336, 6, 9), (336, 360, 6, 9),
  (360, 384, 6, 9), (384, 408, 6, 9), (408, 432, 6, 9), (432, 456, 6, 9), (456, 480, 6, 9),
  (480, 504, 6, 9), (504, 528, 6, 9), (528, 552, 6, 9), (552, 576, 6, 9), (576, 600, 6, 9),
  (600, 606, 6, 9)]

/-- The node bounds of the bands of the stored even field 15, keyed by their first row. -/
def field15Sigmas : List (ℕ × ℕ) := [
  (0, 28028886987500234752), (24, 15459028428738048000), (48, 8319863303380456448),
  (72, 6248586066824506368), (96, 4100782431757833216), (120, 2672386049951723520),
  (144, 2033191248743694848), (168, 1787567882263876352), (192, 1878686100040952576),
  (216, 2530586031815808000), (240, 3473869989154560000), (264, 2795806276708884992),
  (288, 2104489736695617024), (312, 1031274672841575808), (336, 157958023797421536),
  (360, 26469462697885752), (384, 4941793658226155), (408, 1184386732982242),
  (432, 328027030593733), (456, 97059086853582), (480, 28618248605555), (504, 8484559302369),
  (528, 2443570321246), (552, 491326319695), (576, 123064247345), (600, 100303173296)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `15` satisfy the four gradient moment budgets
`opQs 15` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field15MomentX : evenOpMomentX 15 (opQs 15) = true := by decide +kernel

/-- Every stored test row of field `15` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field15Rows_all : field15Rows.all (evenOpRowCheck 15) = true := by
  simp only [field15Rows, List.all_append,
    field15Rows1_all, field15Rows2_all, field15Rows3_all, field15Rows4_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `15` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 15 0`. -/
theorem field15Cover : bandsCover 606 612 field15Bands = true ∧
    bandRowsCheck field15Bands field15Sigmas field15Rows = true ∧
    momentSumsCheck (opQs 15)
      (209851933 / 1000000) (3608141 / 500000) (45950323 / 62500) (76854483 / 1000000) = true ∧
    0 ≤ opRho.getD 15 0 ∧
    field15Bands.all (fun b ↦ cellCheck 606 612
      (209851933 / 1000000) (3608141 / 500000) (45950323 / 62500) (76854483 / 1000000)
      (opRho.getD 15 0) (vertexQ ((field15Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 15. -/
theorem norm_fderiv_storedEvenField15_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 15).cartesianVelocity x‖ ≤ ((opRho.getD 15 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 15 field15MomentX field15MomentS field15Rows_all
    field15Cover.1 field15Cover.2.1 field15Cover.2.2.1 field15Cover.2.2.2.1
    field15Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
