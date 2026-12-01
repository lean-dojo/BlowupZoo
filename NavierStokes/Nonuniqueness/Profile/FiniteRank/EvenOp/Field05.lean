/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field05Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field05Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field05Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field05Rows4

/-!
# The operator norm of the gradient of the stored even field 5

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 5 off the origin by `opRho.getD 5 0`
(`norm_fderiv_storedEvenField05_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 5. -/
def field05Rows : List (ℕ × ℕ × ℕ) :=
  field05Rows1 ++ field05Rows2 ++ field05Rows3 ++ field05Rows4

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 5. -/
def field05Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 4, 4), (24, 48, 4, 6), (48, 72, 4, 6), (72, 96, 4, 9), (96, 120, 6, 3), (120, 144, 6, 6),
  (144, 168, 6, 6), (168, 192, 6, 6), (192, 216, 6, 6), (216, 240, 6, 6), (240, 264, 6, 4),
  (264, 288, 6, 4), (288, 312, 6, 4), (312, 336, 6, 6), (336, 360, 6, 6), (360, 384, 6, 6),
  (384, 408, 6, 6), (408, 432, 6, 6), (432, 456, 6, 6), (456, 480, 6, 6), (480, 504, 6, 6),
  (504, 528, 6, 6), (528, 552, 6, 6), (552, 576, 6, 6), (576, 600, 6, 6), (600, 606, 6, 6)]

/-- The node bounds of the bands of the stored even field 5, keyed by their first row. -/
def field05Sigmas : List (ℕ × ℕ) := [
  (0, 19778939714107201536), (24, 18087892390235310080), (48, 18087892390235310080),
  (72, 15521331997932812288), (96, 9555839807930216448), (120, 4392829864613162496),
  (144, 4392829864613162496), (168, 3594412763880274944), (192, 3660751617141886464),
  (216, 4000324577672650752), (240, 5394820518429903872), (264, 7894427284020838400),
  (288, 7894427284020838400), (312, 1579705704675815680), (336, 247604119886459488),
  (360, 52077158881536744), (384, 12495241467575818), (408, 3523568535948830),
  (432, 1067376695508676), (456, 326770885172271), (480, 95661421845969), (504, 25060379049527),
  (528, 5997844405857), (552, 1177027520447), (576, 161972384076), (600, 100756958025)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `5` satisfy the four gradient moment budgets
`opQs 5` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field05MomentX : evenOpMomentX 5 (opQs 5) = true := by decide +kernel

/-- Every stored test row of field `5` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field05Rows_all : field05Rows.all (evenOpRowCheck 5) = true := by
  simp only [field05Rows, List.all_append,
    field05Rows1_all, field05Rows2_all, field05Rows3_all, field05Rows4_all, Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `5` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 5 0`. -/
theorem field05Cover : bandsCover 606 612 field05Bands = true ∧
    bandRowsCheck field05Bands field05Sigmas field05Rows = true ∧
    momentSumsCheck (opQs 5)
      (82280381 / 500000) (23146107 / 1000000) (668904849 / 1000000) (138871937 / 1000000) = true ∧
    0 ≤ opRho.getD 5 0 ∧
    field05Bands.all (fun b ↦ cellCheck 606 612
      (82280381 / 500000) (23146107 / 1000000) (668904849 / 1000000) (138871937 / 1000000)
      (opRho.getD 5 0) (vertexQ ((field05Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 5. -/
theorem norm_fderiv_storedEvenField05_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 5).cartesianVelocity x‖ ≤ ((opRho.getD 5 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 5 field05MomentX field05MomentS field05Rows_all
    field05Cover.1 field05Cover.2.1 field05Cover.2.2.1 field05Cover.2.2.2.1
    field05Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
