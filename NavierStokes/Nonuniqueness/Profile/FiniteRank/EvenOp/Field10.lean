/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field10Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field10Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field10Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field10Rows4

/-!
# The operator norm of the gradient of the stored even field 10

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 10 off the origin by `opRho.getD 10 0`
(`norm_fderiv_storedEvenField10_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 10. -/
def field10Rows : List (ℕ × ℕ × ℕ) :=
  field10Rows1 ++ field10Rows2 ++ field10Rows3 ++ field10Rows4

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 10. -/
def field10Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 4), (24, 48, 4, 9), (48, 72, 4, 12), (72, 96, 6, 6), (96, 120, 6, 6),
  (120, 144, 6, 9), (144, 168, 6, 9), (168, 192, 6, 9), (192, 216, 6, 9), (216, 240, 6, 9),
  (240, 264, 6, 9), (264, 288, 6, 9), (288, 312, 6, 9), (312, 336, 6, 9), (336, 360, 6, 9),
  (360, 384, 6, 9), (384, 408, 6, 9), (408, 432, 6, 9), (432, 456, 6, 9), (456, 480, 6, 9),
  (480, 504, 6, 9), (504, 528, 6, 9), (528, 552, 6, 9), (552, 576, 6, 9), (576, 600, 6, 9),
  (600, 606, 6, 9)]

/-- The node bounds of the bands of the stored even field 10, keyed by their first row. -/
def field10Sigmas : List (ℕ × ℕ) := [
  (0, 29319857774261155840), (24, 20794629533405976576), (48, 15511301157917581312),
  (72, 6779513048676298752), (96, 6647503185677770752), (120, 3428119760240151040),
  (144, 2475159649462549504), (168, 1994313353318160640), (192, 2155452510953818112),
  (216, 3529079871189591552), (240, 3529079871189591552), (264, 3333820014139043328),
  (288, 1777079517721138176), (312, 874267354827163904), (336, 157802787015504608),
  (360, 31245599135758216), (384, 6640629309201437), (408, 1677574536830732),
  (432, 458030049120597), (456, 126875501337658), (480, 33754131935714), (504, 8132367981059),
  (528, 1651522195931), (552, 351450006474), (576, 116108244849), (600, 100377837968)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `10` satisfy the four gradient moment budgets
`opQs 10` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field10MomentX : evenOpMomentX 10 (opQs 10) = true := by decide +kernel

/-- Every stored test row of field `10` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field10Rows_all : field10Rows.all (evenOpRowCheck 10) = true := by
  simp only [field10Rows, List.all_append,
    field10Rows1_all, field10Rows2_all, field10Rows3_all, field10Rows4_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `10` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 10 0`. -/
theorem field10Cover : bandsCover 606 612 field10Bands = true ∧
    bandRowsCheck field10Bands field10Sigmas field10Rows = true ∧
    momentSumsCheck (opQs 10)
      (54747959 / 250000) (5522223 / 500000) (141731407 / 200000) (89792591 / 1000000) = true ∧
    0 ≤ opRho.getD 10 0 ∧
    field10Bands.all (fun b ↦ cellCheck 606 612
      (54747959 / 250000) (5522223 / 500000) (141731407 / 200000) (89792591 / 1000000)
      (opRho.getD 10 0) (vertexQ ((field10Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 10. -/
theorem norm_fderiv_storedEvenField10_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 10).cartesianVelocity x‖ ≤ ((opRho.getD 10 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 10 field10MomentX field10MomentS field10Rows_all
    field10Cover.1 field10Cover.2.1 field10Cover.2.2.1 field10Cover.2.2.2.1
    field10Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
