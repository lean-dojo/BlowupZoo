/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field07Rows6

/-!
# The operator norm of the gradient of the stored even field 7

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 7 off the origin by `opRho.getD 7 0`
(`norm_fderiv_storedEvenField07_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 7. -/
def field07Rows : List (ℕ × ℕ × ℕ) :=
  field07Rows1 ++ field07Rows2 ++ field07Rows3 ++ field07Rows4 ++ field07Rows5 ++ field07Rows6

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 7. -/
def field07Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 2), (24, 48, 3, 4), (48, 72, 3, 6), (72, 96, 4, 6), (96, 120, 4, 6), (120, 144, 4, 6),
  (144, 168, 4, 6), (168, 192, 4, 6), (192, 216, 4, 6), (216, 240, 4, 6), (240, 264, 4, 6),
  (264, 288, 4, 6), (288, 312, 4, 6), (312, 336, 4, 6), (336, 360, 4, 6), (360, 384, 4, 6),
  (384, 408, 4, 6), (408, 432, 4, 6), (432, 456, 4, 6), (456, 480, 4, 6), (480, 504, 4, 6),
  (504, 528, 4, 6), (528, 552, 4, 6), (552, 576, 4, 6), (576, 600, 4, 6), (600, 606, 3, 9)]

/-- The node bounds of the bands of the stored even field 7, keyed by their first row. -/
def field07Sigmas : List (ℕ × ℕ) := [
  (0, 25614543398735513600), (24, 20826185655451805696), (48, 18951318038674700288),
  (72, 12248708231590840320), (96, 5698958797683572736), (120, 5698958797683572736),
  (144, 3602679224897587712), (168, 2850758581455847424), (192, 2367165296156544000),
  (216, 3385097678601182720), (240, 6990835707932497920), (264, 11966340638892130304),
  (288, 11839819172573624320), (312, 1365031218270428672), (336, 83788351024187888),
  (360, 5583472918720117), (384, 1436661768148642), (408, 533018923726860), (432, 229578680118288),
  (456, 104082704364529), (480, 44739531673641), (504, 15901831081899), (528, 4282867957395),
  (552, 769397885548), (576, 137992639059), (600, 100742425706)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `7` satisfy the four gradient moment budgets
`opQs 7` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field07MomentX : evenOpMomentX 7 (opQs 7) = true := by decide +kernel

/-- Every stored test row of field `7` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field07Rows_all : field07Rows.all (evenOpRowCheck 7) = true := by
  simp only [field07Rows, List.all_append,
    field07Rows1_all, field07Rows2_all, field07Rows3_all, field07Rows4_all, field07Rows5_all,
    field07Rows6_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `7` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 7 0`. -/
theorem field07Cover : bandsCover 606 612 field07Bands = true ∧
    bandRowsCheck field07Bands field07Sigmas field07Rows = true ∧
    momentSumsCheck (opQs 7)
      (315597159 / 1000000) (35863113 / 1000000) (981179631 / 1000000) (5281011 / 31250) = true ∧
    0 ≤ opRho.getD 7 0 ∧
    field07Bands.all (fun b ↦ cellCheck 606 612
      (315597159 / 1000000) (35863113 / 1000000) (981179631 / 1000000) (5281011 / 31250)
      (opRho.getD 7 0) (vertexQ ((field07Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 7. -/
theorem norm_fderiv_storedEvenField07_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 7).cartesianVelocity x‖ ≤ ((opRho.getD 7 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 7 field07MomentX field07MomentS field07Rows_all
    field07Cover.1 field07Cover.2.1 field07Cover.2.2.1 field07Cover.2.2.2.1
    field07Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
