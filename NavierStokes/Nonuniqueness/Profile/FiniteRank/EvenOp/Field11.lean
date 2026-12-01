/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field11Rows5

/-!
# The operator norm of the gradient of the stored even field 11

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 11 off the origin by `opRho.getD 11 0`
(`norm_fderiv_storedEvenField11_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 11. -/
def field11Rows : List (ℕ × ℕ × ℕ) :=
  field11Rows1 ++ field11Rows2 ++ field11Rows3 ++ field11Rows4 ++ field11Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 11. -/
def field11Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 6), (24, 48, 4, 9), (48, 72, 4, 12), (72, 96, 6, 4), (96, 120, 6, 4),
  (120, 144, 6, 4), (144, 168, 6, 4), (168, 192, 6, 4), (192, 216, 6, 4), (216, 240, 6, 4),
  (240, 264, 6, 4), (264, 288, 6, 4), (288, 312, 6, 4), (312, 336, 6, 6), (336, 360, 6, 6),
  (360, 384, 6, 6), (384, 408, 6, 6), (408, 432, 6, 6), (432, 456, 6, 6), (456, 480, 6, 6),
  (480, 504, 6, 6), (504, 528, 6, 6), (528, 552, 6, 6), (552, 576, 6, 6), (576, 600, 6, 6),
  (600, 606, 6, 6)]

/-- The node bounds of the bands of the stored even field 11, keyed by their first row. -/
def field11Sigmas : List (ℕ × ℕ) := [
  (0, 27977500756298831872), (24, 18721303795732916224), (48, 13053973521898311680),
  (72, 6050325788339611648), (96, 4592870950494620160), (120, 3250296463061472768),
  (144, 2332374426667599360), (168, 1923849058969765120), (192, 1966120873415123456),
  (216, 2254186027988653824), (240, 3421765950260806144), (264, 4924461448476014592),
  (288, 4924461448476014592), (312, 511128763343715968), (336, 87648594484082320),
  (360, 21146438491173332), (384, 4587182740611918), (408, 1158354014127979),
  (432, 307221229470049), (456, 80182803863013), (480, 19488267990231), (504, 4166134369011),
  (528, 764414898894), (552, 172352916707), (576, 107013192741), (600, 100476105150)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `11` satisfy the four gradient moment budgets
`opQs 11` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field11MomentX : evenOpMomentX 11 (opQs 11) = true := by decide +kernel

/-- Every stored test row of field `11` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field11Rows_all : field11Rows.all (evenOpRowCheck 11) = true := by
  simp only [field11Rows, List.all_append,
    field11Rows1_all, field11Rows2_all, field11Rows3_all, field11Rows4_all, field11Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `11` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 11 0`. -/
theorem field11Cover : bandsCover 606 612 field11Bands = true ∧
    bandRowsCheck field11Bands field11Sigmas field11Rows = true ∧
    momentSumsCheck (opQs 11)
      (61490909 / 250000) (6936809 / 500000) (817969087 / 1000000) (111919591 / 1000000) = true ∧
    0 ≤ opRho.getD 11 0 ∧
    field11Bands.all (fun b ↦ cellCheck 606 612
      (61490909 / 250000) (6936809 / 500000) (817969087 / 1000000) (111919591 / 1000000)
      (opRho.getD 11 0) (vertexQ ((field11Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 11. -/
theorem norm_fderiv_storedEvenField11_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 11).cartesianVelocity x‖ ≤ ((opRho.getD 11 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 11 field11MomentX field11MomentS field11Rows_all
    field11Cover.1 field11Cover.2.1 field11Cover.2.2.1 field11Cover.2.2.2.1
    field11Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
