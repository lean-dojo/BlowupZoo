/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field13Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field13Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field13Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field13Rows4

/-!
# The operator norm of the gradient of the stored even field 13

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 13 off the origin by `opRho.getD 13 0`
(`norm_fderiv_storedEvenField13_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 13. -/
def field13Rows : List (ℕ × ℕ × ℕ) :=
  field13Rows1 ++ field13Rows2 ++ field13Rows3 ++ field13Rows4

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 13. -/
def field13Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 6, 6), (24, 48, 6, 6), (48, 72, 6, 9), (72, 96, 6, 9), (96, 120, 6, 9), (120, 144, 6, 9),
  (144, 168, 6, 9), (168, 192, 6, 9), (192, 216, 6, 9), (216, 240, 6, 9), (240, 264, 6, 9),
  (264, 288, 6, 6), (288, 312, 6, 6), (312, 336, 6, 9), (336, 360, 6, 9), (360, 384, 6, 9),
  (384, 408, 6, 9), (408, 432, 6, 9), (432, 456, 6, 9), (456, 480, 6, 9), (480, 504, 6, 9),
  (504, 528, 6, 9), (528, 552, 6, 9), (552, 576, 6, 9), (576, 600, 6, 9), (600, 606, 6, 9)]

/-- The node bounds of the bands of the stored even field 13, keyed by their first row. -/
def field13Sigmas : List (ℕ × ℕ) := [
  (0, 6956589393422724096), (24, 4197051515653623808), (48, 2461989727833181184),
  (72, 2402379420332563968), (96, 1414001819457559040), (120, 1970588078342113024),
  (144, 2484992944004685312), (168, 2623665428742390272), (192, 2923065248050539520),
  (216, 2973290076310927872), (240, 2716411333932626432), (264, 4522988296543289856),
  (288, 4030508820512648192), (312, 263789694559556832), (336, 25352916540786272),
  (360, 3645569242098582), (384, 1192068602572342), (408, 626399148050887), (432, 308710674363392),
  (456, 139018218590771), (480, 55632984995061), (504, 18721555127558), (528, 4855162229847),
  (552, 842379465243), (576, 139724760949), (600, 100379886430)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `13` satisfy the four gradient moment budgets
`opQs 13` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field13MomentX : evenOpMomentX 13 (opQs 13) = true := by decide +kernel

/-- Every stored test row of field `13` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field13Rows_all : field13Rows.all (evenOpRowCheck 13) = true := by
  simp only [field13Rows, List.all_append,
    field13Rows1_all, field13Rows2_all, field13Rows3_all, field13Rows4_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `13` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 13 0`. -/
theorem field13Cover : bandsCover 606 612 field13Bands = true ∧
    bandRowsCheck field13Bands field13Sigmas field13Rows = true ∧
    momentSumsCheck (opQs 13)
      (32014437 / 1000000) (696799 / 125000) (169442963 / 500000) (87745517 / 1000000) = true ∧
    0 ≤ opRho.getD 13 0 ∧
    field13Bands.all (fun b ↦ cellCheck 606 612
      (32014437 / 1000000) (696799 / 125000) (169442963 / 500000) (87745517 / 1000000)
      (opRho.getD 13 0) (vertexQ ((field13Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 13. -/
theorem norm_fderiv_storedEvenField13_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 13).cartesianVelocity x‖ ≤ ((opRho.getD 13 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 13 field13MomentX field13MomentS field13Rows_all
    field13Cover.1 field13Cover.2.1 field13Cover.2.2.1 field13Cover.2.2.2.1
    field13Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
