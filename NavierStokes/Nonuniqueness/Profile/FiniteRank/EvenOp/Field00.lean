/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows7
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows8
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field00Rows9

/-!
# The operator norm of the gradient of the stored even field 0

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 0 off the origin by `opRho.getD 0 0`
(`norm_fderiv_storedEvenField00_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 0. -/
def field00Rows : List (ℕ × ℕ × ℕ) :=
  field00Rows1 ++ field00Rows2 ++ field00Rows3 ++ field00Rows4 ++ field00Rows5 ++ field00Rows6 ++
  field00Rows7 ++ field00Rows8 ++ field00Rows9

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 0. -/
def field00Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 4, 4), (24, 48, 4, 4), (48, 72, 4, 4), (72, 96, 4, 4), (96, 120, 4, 4), (120, 144, 4, 4),
  (144, 168, 4, 4), (168, 192, 4, 4), (192, 216, 4, 4), (216, 240, 4, 4), (240, 264, 4, 2),
  (264, 288, 1, 1), (288, 312, 1, 1), (312, 336, 4, 4), (336, 360, 4, 4), (360, 384, 4, 4),
  (384, 408, 4, 4), (408, 432, 4, 4), (432, 456, 4, 4), (456, 480, 4, 4), (480, 504, 4, 4),
  (504, 528, 4, 4), (528, 552, 4, 4), (552, 576, 4, 4), (576, 600, 4, 4), (600, 606, 3, 6)]

/-- The node bounds of the bands of the stored even field 0, keyed by their first row. -/
def field00Sigmas : List (ℕ × ℕ) := [
  (0, 555965200487791936), (24, 842973885669281152), (48, 1196471214505212160),
  (72, 1553703895452487424), (96, 1886397859288745472), (120, 2161062997997582336),
  (144, 2345213630688146944), (168, 2659128827655480320), (192, 3564633314640037888),
  (216, 10832770516038932480), (240, 59350569828149151744), (264, 138800272050056472576),
  (288, 138861061581974005760), (312, 21906113158073247744), (336, 3076074143621793792),
  (360, 721688733511465472), (384, 213018261131081376), (408, 70872199253886824),
  (432, 24701755472538068), (456, 8540533303197493), (480, 2777143438077510),
  (504, 951147005505148), (528, 265572562656050), (552, 44408893555096), (576, 2518472210454),
  (600, 101104651622)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `0` satisfy the four gradient moment budgets
`opQs 0` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field00MomentX : evenOpMomentX 0 (opQs 0) = true := by decide +kernel

/-- Every stored test row of field `0` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field00Rows_all : field00Rows.all (evenOpRowCheck 0) = true := by
  simp only [field00Rows, List.all_append,
    field00Rows1_all, field00Rows2_all, field00Rows3_all, field00Rows4_all, field00Rows5_all,
    field00Rows6_all, field00Rows7_all, field00Rows8_all, field00Rows9_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `0` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 0 0`. -/
theorem field00Cover : bandsCover 606 612 field00Bands = true ∧
    bandRowsCheck field00Bands field00Sigmas field00Rows = true ∧
    momentSumsCheck (opQs 0)
      (9345614053 / 1000000) (1933558169 / 1000000) (1845657939 / 250000)
      (1444066067 / 1000000) = true ∧
    0 ≤ opRho.getD 0 0 ∧
    field00Bands.all (fun b ↦ cellCheck 606 612
      (9345614053 / 1000000) (1933558169 / 1000000) (1845657939 / 250000) (1444066067 / 1000000)
      (opRho.getD 0 0) (vertexQ ((field00Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 0. -/
theorem norm_fderiv_storedEvenField00_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 0).cartesianVelocity x‖ ≤ ((opRho.getD 0 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 0 field00MomentX field00MomentS field00Rows_all
    field00Cover.1 field00Cover.2.1 field00Cover.2.2.1 field00Cover.2.2.2.1
    field00Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
