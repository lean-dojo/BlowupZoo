/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field04Rows7

/-!
# The operator norm of the gradient of the stored even field 4

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 4 off the origin by `opRho.getD 4 0`
(`norm_fderiv_storedEvenField04_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 4. -/
def field04Rows : List (ℕ × ℕ × ℕ) :=
  field04Rows1 ++ field04Rows2 ++ field04Rows3 ++ field04Rows4 ++ field04Rows5 ++ field04Rows6 ++
  field04Rows7

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 4. -/
def field04Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 3, 4), (24, 48, 3, 4), (48, 72, 3, 4), (72, 96, 3, 6), (96, 120, 4, 4), (120, 144, 4, 4),
  (144, 168, 4, 4), (168, 192, 4, 4), (192, 216, 4, 4), (216, 240, 4, 4), (240, 264, 4, 4),
  (264, 288, 3, 3), (288, 312, 3, 3), (312, 336, 4, 4), (336, 360, 4, 6), (360, 384, 4, 6),
  (384, 408, 4, 6), (408, 432, 4, 6), (432, 456, 4, 6), (456, 480, 4, 6), (480, 504, 4, 6),
  (504, 528, 4, 6), (528, 552, 4, 6), (552, 576, 4, 6), (576, 600, 4, 6), (600, 606, 3, 6)]

/-- The node bounds of the bands of the stored even field 4, keyed by their first row. -/
def field04Sigmas : List (ℕ × ℕ) := [
  (0, 16030728789994354688), (24, 15677368574095300608), (48, 15762728635880077312),
  (72, 14743833346949085184), (96, 10705987798436466688), (120, 5843439801654161408),
  (144, 4958243001628252160), (168, 4989189612365211648), (192, 4449393480993655808),
  (216, 3613777872987418624), (240, 9145108312488058880), (264, 18750030933345142784),
  (288, 18431070703134074880), (312, 2999262990020533760), (336, 363051567126243840),
  (360, 67380148843466024), (384, 15076391831180630), (408, 3794983301460272),
  (432, 989269280761718), (456, 250714825417191), (480, 58790710708798), (504, 13113688457425),
  (528, 1891701198471), (552, 247441895314), (576, 108728003465), (600, 100541762929)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `4` satisfy the four gradient moment budgets
`opQs 4` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field04MomentX : evenOpMomentX 4 (opQs 4) = true := by decide +kernel

/-- Every stored test row of field `4` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field04Rows_all : field04Rows.all (evenOpRowCheck 4) = true := by
  simp only [field04Rows, List.all_append,
    field04Rows1_all, field04Rows2_all, field04Rows3_all, field04Rows4_all, field04Rows5_all,
    field04Rows6_all, field04Rows7_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `4` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 4 0`. -/
theorem field04Cover : bandsCover 606 612 field04Bands = true ∧
    bandRowsCheck field04Bands field04Sigmas field04Rows = true ∧
    momentSumsCheck (opQs 4)
      (148269429 / 500000) (56521031 / 1000000) (1097968057 / 1000000)
      (220441973 / 1000000) = true ∧
    0 ≤ opRho.getD 4 0 ∧
    field04Bands.all (fun b ↦ cellCheck 606 612
      (148269429 / 500000) (56521031 / 1000000) (1097968057 / 1000000) (220441973 / 1000000)
      (opRho.getD 4 0) (vertexQ ((field04Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 4. -/
theorem norm_fderiv_storedEvenField04_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 4).cartesianVelocity x‖ ≤ ((opRho.getD 4 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 4 field04MomentX field04MomentS field04Rows_all
    field04Cover.1 field04Cover.2.1 field04Cover.2.2.1 field04Cover.2.2.2.1
    field04Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
