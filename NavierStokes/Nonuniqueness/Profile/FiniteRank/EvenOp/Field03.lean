/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field03Rows7

/-!
# The operator norm of the gradient of the stored even field 3

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 3 off the origin by `opRho.getD 3 0`
(`norm_fderiv_storedEvenField03_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 3. -/
def field03Rows : List (ℕ × ℕ × ℕ) :=
  field03Rows1 ++ field03Rows2 ++ field03Rows3 ++ field03Rows4 ++ field03Rows5 ++ field03Rows6 ++
  field03Rows7

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 3. -/
def field03Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 3, 4), (24, 48, 3, 4), (48, 72, 3, 4), (72, 96, 3, 4), (96, 120, 3, 4), (120, 144, 4, 4),
  (144, 168, 4, 4), (168, 192, 4, 6), (192, 216, 4, 6), (216, 240, 4, 4), (240, 264, 4, 4),
  (264, 288, 3, 3), (288, 312, 3, 3), (312, 336, 4, 6), (336, 360, 4, 6), (360, 384, 4, 6),
  (384, 408, 4, 6), (408, 432, 4, 6), (432, 456, 4, 6), (456, 480, 4, 6), (480, 504, 4, 6),
  (504, 528, 4, 6), (528, 552, 4, 6), (552, 576, 4, 6), (576, 600, 4, 6), (600, 606, 3, 6)]

/-- The node bounds of the bands of the stored even field 3, keyed by their first row. -/
def field03Sigmas : List (ℕ × ℕ) := [
  (0, 12436508816849340416), (24, 13053161253504563200), (48, 13535397988312072192),
  (72, 13366104565924993024), (96, 11190240468736919552), (120, 7347220474897688576),
  (144, 3689559220937831936), (168, 2433735499530686464), (192, 3387340458149258240),
  (216, 3774030041231622144), (240, 6281705279098118144), (264, 14171172469721921536),
  (288, 14171172469721921536), (312, 1575467034750189312), (336, 135137755010280992),
  (360, 18537365316280516), (384, 4261660236265205), (408, 1782045242948154),
  (432, 887145812083298), (456, 398248914059258), (480, 156243160491281), (504, 51137313393470),
  (528, 12719252184204), (552, 2017052638521), (576, 200666897502), (600, 100568541883)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `3` satisfy the four gradient moment budgets
`opQs 3` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field03MomentX : evenOpMomentX 3 (opQs 3) = true := by decide +kernel

/-- Every stored test row of field `3` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field03Rows_all : field03Rows.all (evenOpRowCheck 3) = true := by
  simp only [field03Rows, List.all_append,
    field03Rows1_all, field03Rows2_all, field03Rows3_all, field03Rows4_all, field03Rows5_all,
    field03Rows6_all, field03Rows7_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `3` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 3 0`. -/
theorem field03Cover : bandsCover 606 612 field03Bands = true ∧
    bandRowsCheck field03Bands field03Sigmas field03Rows = true ∧
    momentSumsCheck (opQs 3)
      (145083983 / 1000000) (16028587 / 500000) (758267503 / 1000000) (46196279 / 250000) = true ∧
    0 ≤ opRho.getD 3 0 ∧
    field03Bands.all (fun b ↦ cellCheck 606 612
      (145083983 / 1000000) (16028587 / 500000) (758267503 / 1000000) (46196279 / 250000)
      (opRho.getD 3 0) (vertexQ ((field03Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 3. -/
theorem norm_fderiv_storedEvenField03_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 3).cartesianVelocity x‖ ≤ ((opRho.getD 3 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 3 field03MomentX field03MomentS field03Rows_all
    field03Cover.1 field03Cover.2.1 field03Cover.2.2.1 field03Cover.2.2.2.1
    field03Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
