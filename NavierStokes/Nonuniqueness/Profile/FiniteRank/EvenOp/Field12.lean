/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field12Rows6

/-!
# The operator norm of the gradient of the stored even field 12

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 12 off the origin by `opRho.getD 12 0`
(`norm_fderiv_storedEvenField12_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 12. -/
def field12Rows : List (ℕ × ℕ × ℕ) :=
  field12Rows1 ++ field12Rows2 ++ field12Rows3 ++ field12Rows4 ++ field12Rows5 ++ field12Rows6

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 12. -/
def field12Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 3), (24, 48, 4, 4), (48, 72, 4, 6), (72, 96, 4, 9), (96, 120, 4, 9), (120, 144, 4, 9),
  (144, 168, 4, 9), (168, 192, 4, 9), (192, 216, 4, 9), (216, 240, 4, 9), (240, 264, 4, 9),
  (264, 288, 4, 6), (288, 312, 4, 6), (312, 336, 4, 9), (336, 360, 4, 9), (360, 384, 4, 9),
  (384, 408, 4, 9), (408, 432, 4, 9), (432, 456, 4, 9), (456, 480, 4, 9), (480, 504, 4, 9),
  (504, 528, 4, 9), (528, 552, 4, 9), (552, 576, 4, 9), (576, 600, 4, 9), (600, 606, 3, 12)]

/-- The node bounds of the bands of the stored even field 12, keyed by their first row. -/
def field12Sigmas : List (ℕ × ℕ) := [
  (0, 23024867591986403328), (24, 14526373387051902976), (48, 9348917968436254720),
  (72, 5281422104083311616), (96, 3033000767983046144), (120, 2015168607344082432),
  (144, 1861662465603032832), (168, 1530115193161337856), (192, 1945626062751268608),
  (216, 2363147922881479168), (240, 2417359853961473024), (264, 8975381044754187264),
  (288, 8975381044754187264), (312, 1436493411150404352), (336, 79192237504453392),
  (360, 3616366701976219), (384, 1323016933011046), (408, 672127317258690), (432, 314281292492454),
  (456, 132821406693494), (480, 49528377343966), (504, 15507170646247), (528, 3838063994097),
  (552, 646599718991), (576, 130304101182), (600, 100509378444)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `12` satisfy the four gradient moment budgets
`opQs 12` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field12MomentX : evenOpMomentX 12 (opQs 12) = true := by decide +kernel

/-- Every stored test row of field `12` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field12Rows_all : field12Rows.all (evenOpRowCheck 12) = true := by
  simp only [field12Rows, List.all_append,
    field12Rows1_all, field12Rows2_all, field12Rows3_all, field12Rows4_all, field12Rows5_all,
    field12Rows6_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `12` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 12 0`. -/
theorem field12Cover : bandsCover 606 612 field12Bands = true ∧
    bandRowsCheck field12Bands field12Sigmas field12Rows = true ∧
    momentSumsCheck (opQs 12)
      (231538439 / 1000000) (9410669 / 500000) (27724173 / 31250) (34920577 / 250000) = true ∧
    0 ≤ opRho.getD 12 0 ∧
    field12Bands.all (fun b ↦ cellCheck 606 612
      (231538439 / 1000000) (9410669 / 500000) (27724173 / 31250) (34920577 / 250000)
      (opRho.getD 12 0) (vertexQ ((field12Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 12. -/
theorem norm_fderiv_storedEvenField12_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 12).cartesianVelocity x‖ ≤ ((opRho.getD 12 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 12 field12MomentX field12MomentS field12Rows_all
    field12Cover.1 field12Cover.2.1 field12Cover.2.2.1 field12Cover.2.2.2.1
    field12Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
