/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl5
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field16Rows5

/-!
# The operator norm of the gradient of the stored even field 16

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 16 off the origin by `opRho.getD 16 0`
(`norm_fderiv_storedEvenField16_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 16. -/
def field16Rows : List (ℕ × ℕ × ℕ) :=
  field16Rows1 ++ field16Rows2 ++ field16Rows3 ++ field16Rows4 ++ field16Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 16. -/
def field16Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 2, 6), (24, 48, 4, 12), (48, 72, 4, 18), (72, 96, 6, 4), (96, 120, 6, 4),
  (120, 144, 6, 6), (144, 168, 6, 6), (168, 192, 6, 6), (192, 216, 6, 6), (216, 240, 6, 6),
  (240, 264, 6, 4), (264, 288, 6, 4), (288, 312, 6, 6), (312, 336, 6, 6), (336, 360, 6, 6),
  (360, 384, 6, 6), (384, 408, 6, 6), (408, 432, 6, 6), (432, 456, 6, 6), (456, 480, 6, 6),
  (480, 504, 6, 6), (504, 528, 6, 6), (528, 552, 6, 6), (552, 576, 6, 6), (576, 600, 6, 6),
  (600, 606, 6, 6)]

/-- The node bounds of the bands of the stored even field 16, keyed by their first row. -/
def field16Sigmas : List (ℕ × ℕ) := [
  (0, 27743299919162906624), (24, 15334533377257664512), (48, 7249857215395783680),
  (72, 4610858446492110336), (96, 3256522273567073280), (120, 2741863462496761344),
  (144, 2111352366484797184), (168, 1672510086435629568), (192, 1765952347908032768),
  (216, 2108908394684451328), (240, 3193773790296148480), (264, 3193773790296148480),
  (288, 1726729920539603200), (312, 415235594334880704), (336, 112987060949470944),
  (360, 21810846857732420), (384, 4172946382362190), (408, 1014921044156214),
  (432, 281765091756895), (456, 82926001851210), (480, 24220519938565), (504, 6681176009204),
  (528, 1967990378314), (552, 445067172577), (576, 118229805341), (600, 100414874982)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `16` satisfy the four gradient moment budgets
`opQs 16` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field16MomentX : evenOpMomentX 16 (opQs 16) = true := by decide +kernel

/-- Every stored test row of field `16` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field16Rows_all : field16Rows.all (evenOpRowCheck 16) = true := by
  simp only [field16Rows, List.all_append,
    field16Rows1_all, field16Rows2_all, field16Rows3_all, field16Rows4_all, field16Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `16` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 16 0`. -/
theorem field16Cover : bandsCover 606 612 field16Bands = true ∧
    bandRowsCheck field16Bands field16Sigmas field16Rows = true ∧
    momentSumsCheck (opQs 16)
      (229239501 / 1000000) (1359143 / 200000) (413837887 / 500000) (18608981 / 250000) = true ∧
    0 ≤ opRho.getD 16 0 ∧
    field16Bands.all (fun b ↦ cellCheck 606 612
      (229239501 / 1000000) (1359143 / 200000) (413837887 / 500000) (18608981 / 250000)
      (opRho.getD 16 0) (vertexQ ((field16Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 16. -/
theorem norm_fderiv_storedEvenField16_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 16).cartesianVelocity x‖ ≤ ((opRho.getD 16 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 16 field16MomentX field16MomentS field16Rows_all
    field16Cover.1 field16Cover.2.1 field16Cover.2.2.1 field16Cover.2.2.2.1
    field16Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
