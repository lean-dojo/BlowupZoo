/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field17Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field17Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field17Rows3

/-!
# The operator norm of the gradient of the stored even field 17

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 17 off the origin by `opRho.getD 17 0`
(`norm_fderiv_storedEvenField17_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 17. -/
def field17Rows : List (ℕ × ℕ × ℕ) :=
  field17Rows1 ++ field17Rows2 ++ field17Rows3

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 17. -/
def field17Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 8, 6), (24, 48, 8, 6), (48, 72, 8, 6), (72, 96, 8, 9), (96, 120, 8, 9), (120, 144, 8, 9),
  (144, 168, 8, 9), (168, 192, 8, 9), (192, 216, 8, 9), (216, 240, 8, 9), (240, 264, 8, 9),
  (264, 288, 8, 9), (288, 312, 8, 9), (312, 336, 8, 9), (336, 360, 8, 9), (360, 384, 8, 9),
  (384, 408, 8, 9), (408, 432, 8, 9), (432, 456, 8, 9), (456, 480, 8, 9), (480, 504, 8, 9),
  (504, 528, 8, 9), (528, 552, 8, 9), (552, 576, 8, 9), (576, 600, 8, 9), (600, 606, 6, 12)]

/-- The node bounds of the bands of the stored even field 17, keyed by their first row. -/
def field17Sigmas : List (ℕ × ℕ) := [
  (0, 4374051040663666176), (24, 4942273824975773696), (48, 5273271725615659008),
  (72, 3698086924174786560), (96, 2855531052520997376), (120, 3103133852250689024),
  (144, 2928454169925874176), (168, 1388249547957013504), (192, 1380691863218166528),
  (216, 1517930085051167232), (240, 1346714119031747072), (264, 1547705062853639168),
  (288, 1708919562493002496), (312, 596151389344056192), (336, 54450769478406112),
  (360, 6166420805624563), (384, 852884790689124), (408, 151255951854553), (432, 38056824692093),
  (456, 14769581341887), (480, 5043273034026), (504, 1512392382182), (528, 417561135060),
  (552, 167506653346), (576, 109570405173), (600, 100500634224)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `17` satisfy the four gradient moment budgets
`opQs 17` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field17MomentX : evenOpMomentX 17 (opQs 17) = true := by decide +kernel

/-- Every stored test row of field `17` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field17Rows_all : field17Rows.all (evenOpRowCheck 17) = true := by
  simp only [field17Rows, List.all_append,
    field17Rows1_all, field17Rows2_all, field17Rows3_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `17` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 17 0`. -/
theorem field17Cover : bandsCover 606 612 field17Bands = true ∧
    bandRowsCheck field17Bands field17Sigmas field17Rows = true ∧
    momentSumsCheck (opQs 17)
      (3404593 / 200000) (3080497 / 1000000) (4630269 / 20000) (55610381 / 1000000) = true ∧
    0 ≤ opRho.getD 17 0 ∧
    field17Bands.all (fun b ↦ cellCheck 606 612
      (3404593 / 200000) (3080497 / 1000000) (4630269 / 20000) (55610381 / 1000000)
      (opRho.getD 17 0) (vertexQ ((field17Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 17. -/
theorem norm_fderiv_storedEvenField17_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 17).cartesianVelocity x‖ ≤ ((opRho.getD 17 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 17 field17MomentX field17MomentS field17Rows_all
    field17Cover.1 field17Cover.2.1 field17Cover.2.2.1 field17Cover.2.2.2.1
    field17Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
