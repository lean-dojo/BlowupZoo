/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field06Rows5

/-!
# The operator norm of the gradient of the stored even field 6

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 6 off the origin by `opRho.getD 6 0`
(`norm_fderiv_storedEvenField06_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 6. -/
def field06Rows : List (ℕ × ℕ × ℕ) :=
  field06Rows1 ++ field06Rows2 ++ field06Rows3 ++ field06Rows4 ++ field06Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 6. -/
def field06Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 3, 4), (24, 48, 4, 4), (48, 72, 4, 4), (72, 96, 4, 9), (96, 120, 4, 12),
  (120, 144, 6, 2), (144, 168, 6, 3), (168, 192, 6, 4), (192, 216, 6, 4), (216, 240, 6, 3),
  (240, 264, 6, 3), (264, 288, 4, 9), (288, 312, 4, 9), (312, 336, 6, 4), (336, 360, 6, 4),
  (360, 384, 6, 4), (384, 408, 6, 4), (408, 432, 6, 4), (432, 456, 6, 4), (456, 480, 6, 4),
  (480, 504, 6, 4), (504, 528, 6, 4), (528, 552, 6, 4), (552, 576, 6, 4), (576, 600, 6, 4),
  (600, 606, 6, 4)]

/-- The node bounds of the bands of the stored even field 6, keyed by their first row. -/
def field06Sigmas : List (ℕ × ℕ) := [
  (0, 23327728133398960128), (24, 19752021664199247872), (48, 19171789411954178048),
  (72, 14398086523106336768), (96, 6914259386537809920), (120, 5685793819097209856),
  (144, 5231341737602354176), (168, 2847918779147068416), (192, 2406454548993296896),
  (216, 4141575592004270592), (240, 5116964776975803392), (264, 8143140539784830976),
  (288, 8143140539784830976), (312, 651921350467380224), (336, 77235067645332368),
  (360, 21454844726732796), (384, 5666481366227043), (408, 1823805099251928),
  (432, 625977376147222), (456, 214332212074851), (480, 69278590734674), (504, 22833271918922),
  (528, 6549272221705), (552, 1189585972959), (576, 159556816783), (600, 100615304219)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `6` satisfy the four gradient moment budgets
`opQs 6` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field06MomentX : evenOpMomentX 6 (opQs 6) = true := by decide +kernel

/-- Every stored test row of field `6` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field06Rows_all : field06Rows.all (evenOpRowCheck 6) = true := by
  simp only [field06Rows, List.all_append,
    field06Rows1_all, field06Rows2_all, field06Rows3_all, field06Rows4_all, field06Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `6` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 6 0`. -/
theorem field06Cover : bandsCover 606 612 field06Bands = true ∧
    bandRowsCheck field06Bands field06Sigmas field06Rows = true ∧
    momentSumsCheck (opQs 6)
      (99073959 / 500000) (23352201 / 1000000) (179560213 / 250000) (2105151 / 15625) = true ∧
    0 ≤ opRho.getD 6 0 ∧
    field06Bands.all (fun b ↦ cellCheck 606 612
      (99073959 / 500000) (23352201 / 1000000) (179560213 / 250000) (2105151 / 15625)
      (opRho.getD 6 0) (vertexQ ((field06Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 6. -/
theorem norm_fderiv_storedEvenField06_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 6).cartesianVelocity x‖ ≤ ((opRho.getD 6 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 6 field06MomentX field06MomentS field06Rows_all
    field06Cover.1 field06Cover.2.1 field06Cover.2.2.1 field06Cover.2.2.2.1
    field06Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
