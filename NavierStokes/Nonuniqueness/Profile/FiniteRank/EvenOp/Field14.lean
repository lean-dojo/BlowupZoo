/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field14Rows5

/-!
# The operator norm of the gradient of the stored even field 14

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 14 off the origin by `opRho.getD 14 0`
(`norm_fderiv_storedEvenField14_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 14. -/
def field14Rows : List (ℕ × ℕ × ℕ) :=
  field14Rows1 ++ field14Rows2 ++ field14Rows3 ++ field14Rows4 ++ field14Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 14. -/
def field14Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 6), (24, 48, 4, 12), (48, 72, 4, 12), (72, 96, 6, 2), (96, 120, 6, 4),
  (120, 144, 6, 4), (144, 168, 6, 4), (168, 192, 6, 4), (192, 216, 6, 4), (216, 240, 6, 4),
  (240, 264, 6, 4), (264, 288, 6, 3), (288, 312, 6, 3), (312, 336, 6, 4), (336, 360, 6, 4),
  (360, 384, 6, 4), (384, 408, 6, 4), (408, 432, 6, 4), (432, 456, 6, 4), (456, 480, 6, 4),
  (480, 504, 6, 4), (504, 528, 6, 4), (528, 552, 6, 4), (552, 576, 6, 4), (576, 600, 6, 4),
  (600, 606, 6, 4)]

/-- The node bounds of the bands of the stored even field 14, keyed by their first row. -/
def field14Sigmas : List (ℕ × ℕ) := [
  (0, 27154094150241232896), (24, 16320217953799426048), (48, 9617491169720158208),
  (72, 5681395831153393664), (96, 3775821093884999680), (120, 2562555885279252992),
  (144, 1823694382321998080), (168, 1769813774421872640), (192, 1620973595097794560),
  (216, 2622290604162974208), (240, 3145875512181317632), (264, 4805961738956284928),
  (288, 5375284823689976832), (312, 1544279652354460672), (336, 163488266440994752),
  (360, 23204629808678540), (384, 4154363437999448), (408, 977440022667072),
  (432, 274101142010763), (456, 84214456831639), (480, 29147250713529), (504, 10109224635541),
  (528, 2766854832031), (552, 530292917461), (576, 123089722349), (600, 100724473697)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `14` satisfy the four gradient moment budgets
`opQs 14` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field14MomentX : evenOpMomentX 14 (opQs 14) = true := by decide +kernel

/-- Every stored test row of field `14` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field14Rows_all : field14Rows.all (evenOpRowCheck 14) = true := by
  simp only [field14Rows, List.all_append,
    field14Rows1_all, field14Rows2_all, field14Rows3_all, field14Rows4_all, field14Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `14` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 14 0`. -/
theorem field14Cover : bandsCover 606 612 field14Bands = true ∧
    bandRowsCheck field14Bands field14Sigmas field14Rows = true ∧
    momentSumsCheck (opQs 14)
      (111411033 / 500000) (2686053 / 250000) (400486113 / 500000) (1520222 / 15625) = true ∧
    0 ≤ opRho.getD 14 0 ∧
    field14Bands.all (fun b ↦ cellCheck 606 612
      (111411033 / 500000) (2686053 / 250000) (400486113 / 500000) (1520222 / 15625)
      (opRho.getD 14 0) (vertexQ ((field14Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 14. -/
theorem norm_fderiv_storedEvenField14_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 14).cartesianVelocity x‖ ≤ ((opRho.getD 14 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 14 field14MomentX field14MomentS field14Rows_all
    field14Cover.1 field14Cover.2.1 field14Cover.2.2.1 field14Cover.2.2.2.1
    field14Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
