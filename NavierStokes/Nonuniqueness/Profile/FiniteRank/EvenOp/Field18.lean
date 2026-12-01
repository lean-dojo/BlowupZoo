/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl6
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field18Rows5

/-!
# The operator norm of the gradient of the stored even field 18

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 18 off the origin by `opRho.getD 18 0`
(`norm_fderiv_storedEvenField18_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 18. -/
def field18Rows : List (ℕ × ℕ × ℕ) :=
  field18Rows1 ++ field18Rows2 ++ field18Rows3 ++ field18Rows4 ++ field18Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 18. -/
def field18Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 3, 4), (24, 48, 4, 12), (48, 72, 4, 18), (72, 96, 6, 3), (96, 120, 6, 3),
  (120, 144, 6, 4), (144, 168, 6, 4), (168, 192, 6, 4), (192, 216, 6, 4), (216, 240, 6, 4),
  (240, 264, 6, 4), (264, 288, 6, 3), (288, 312, 6, 4), (312, 336, 6, 4), (336, 360, 6, 4),
  (360, 384, 6, 4), (384, 408, 6, 4), (408, 432, 6, 4), (432, 456, 6, 4), (456, 480, 6, 4),
  (480, 504, 6, 4), (504, 528, 6, 4), (528, 552, 6, 4), (552, 576, 6, 4), (576, 600, 6, 4),
  (600, 606, 6, 4)]

/-- The node bounds of the bands of the stored even field 18, keyed by their first row. -/
def field18Sigmas : List (ℕ × ℕ) := [
  (0, 25294577927344617472), (24, 14510696199505078272), (48, 7106522459791312896),
  (72, 3699956682490609664), (96, 2934376393249167360), (120, 2446298686727444480),
  (144, 1686524465319876864), (168, 1543904559746185984), (192, 1649107098791670272),
  (216, 2094637609474477824), (240, 2492546401368535552), (264, 3335617510998514176),
  (288, 2482372062694734336), (312, 402017896460950976), (336, 50348515890510016),
  (360, 12636279515140056), (384, 2578550711330154), (408, 656355751246496),
  (432, 187738317509812), (456, 56451186077600), (480, 16767595795777), (504, 4960031505355),
  (528, 1463536414459), (552, 336400678086), (576, 114842147712), (600, 100366923346)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `18` satisfy the four gradient moment budgets
`opQs 18` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field18MomentX : evenOpMomentX 18 (opQs 18) = true := by decide +kernel

/-- Every stored test row of field `18` satisfies its β-index guard and spectral tests of the
rounded gradient matrices at the selected θ nodes. -/
theorem field18Rows_all : field18Rows.all (evenOpRowCheck 18) = true := by
  simp only [field18Rows, List.all_append,
    field18Rows1_all, field18Rows2_all, field18Rows3_all, field18Rows4_all, field18Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `18` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 18 0`. -/
theorem field18Cover : bandsCover 606 612 field18Bands = true ∧
    bandRowsCheck field18Bands field18Sigmas field18Rows = true ∧
    momentSumsCheck (opQs 18)
      (220628229 / 1000000) (3288237 / 500000) (172959009 / 200000) (36311057 / 500000) = true ∧
    0 ≤ opRho.getD 18 0 ∧
    field18Bands.all (fun b ↦ cellCheck 606 612
      (220628229 / 1000000) (3288237 / 500000) (172959009 / 200000) (36311057 / 500000)
      (opRho.getD 18 0) (vertexQ ((field18Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 18. -/
theorem norm_fderiv_storedEvenField18_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 18).cartesianVelocity x‖ ≤ ((opRho.getD 18 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 18 field18MomentX field18MomentS field18Rows_all
    field18Cover.1 field18Cover.2.1 field18Cover.2.2.1 field18Cover.2.2.2.1
    field18Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
