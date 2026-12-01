/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field01Rows7

/-!
# The operator norm of the gradient of the stored even field 1

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 1 off the origin by `opRho.getD 1 0`
(`norm_fderiv_storedEvenField01_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 1. -/
def field01Rows : List (ℕ × ℕ × ℕ) :=
  field01Rows1 ++ field01Rows2 ++ field01Rows3 ++ field01Rows4 ++ field01Rows5 ++ field01Rows6 ++
  field01Rows7

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 1. -/
def field01Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 4, 4), (24, 48, 4, 4), (48, 72, 4, 4), (72, 96, 4, 4), (96, 120, 4, 4), (120, 144, 4, 4),
  (144, 168, 4, 4), (168, 192, 4, 4), (192, 216, 4, 4), (216, 240, 4, 3), (240, 264, 3, 4),
  (264, 288, 2, 2), (288, 312, 2, 3), (312, 336, 4, 4), (336, 360, 4, 4), (360, 384, 4, 4),
  (384, 408, 4, 4), (408, 432, 4, 4), (432, 456, 4, 4), (456, 480, 4, 4), (480, 504, 4, 4),
  (504, 528, 4, 4), (528, 552, 4, 4), (552, 576, 4, 4), (576, 600, 4, 4), (600, 606, 3, 6)]

/-- The node bounds of the bands of the stored even field 1, keyed by their first row. -/
def field01Sigmas : List (ℕ × ℕ) := [
  (0, 3179604844233901056), (24, 3993879526279153152), (48, 5008148002276872192),
  (72, 5810330180815044608), (96, 6272661695514734592), (120, 6358802914991517696),
  (144, 6340938834044503040), (168, 6186220789124096000), (192, 6863023214360722432),
  (216, 9107947695389243392), (240, 13852173370816948224), (264, 22060982575860815872),
  (288, 21152780649030428672), (312, 3664738869860746752), (336, 517924720127228160),
  (360, 111031248852471152), (384, 28674897762326472), (408, 8532243473503272),
  (432, 2700915301187226), (456, 859020161376523), (480, 260082012377150), (504, 70081435460482),
  (528, 18910377376074), (552, 3433668042161), (576, 286516265388), (600, 100975824847)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `1` satisfy the four gradient moment budgets
`opQs 1` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field01MomentX : evenOpMomentX 1 (opQs 1) = true := by decide +kernel

/-- Every stored test row of field `1` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field01Rows_all : field01Rows.all (evenOpRowCheck 1) = true := by
  simp only [field01Rows, List.all_append,
    field01Rows1_all, field01Rows2_all, field01Rows3_all, field01Rows4_all, field01Rows5_all,
    field01Rows6_all, field01Rows7_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `1` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 1 0`. -/
theorem field01Cover : bandsCover 606 612 field01Bands = true ∧
    bandRowsCheck field01Bands field01Sigmas field01Rows = true ∧
    momentSumsCheck (opQs 1)
      (4500933 / 15625) (70836701 / 1000000) (614126983 / 500000) (53272641 / 200000) = true ∧
    0 ≤ opRho.getD 1 0 ∧
    field01Bands.all (fun b ↦ cellCheck 606 612
      (4500933 / 15625) (70836701 / 1000000) (614126983 / 500000) (53272641 / 200000)
      (opRho.getD 1 0) (vertexQ ((field01Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 1. -/
theorem norm_fderiv_storedEvenField01_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 1).cartesianVelocity x‖ ≤ ((opRho.getD 1 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 1 field01MomentX field01MomentS field01Rows_all
    field01Cover.1 field01Cover.2.1 field01Cover.2.2.1 field01Cover.2.2.2.1
    field01Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
