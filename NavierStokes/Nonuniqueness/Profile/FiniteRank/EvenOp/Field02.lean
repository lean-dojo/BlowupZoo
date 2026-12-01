/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Data
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Swirl0
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02Rows1
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02Rows2
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02Rows3
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02Rows4
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenOp.Field02Rows5

/-!
# The operator norm of the gradient of the stored even field 2

The moment checks, the node tests of the tested `β` rows, the cover of the quarter plane by
bands and the cell inequalities bound the operator norm of the derivative of the velocity of the
stored even field 2 off the origin by `opRho.getD 2 0`
(`norm_fderiv_storedEvenField02_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.FiniteRank.EvenOp

open PDE.Analysis.TrigPoly2 NavierStokes.Nonuniqueness.FiniteRank

/-- The tested `β` rows of the stored even field 2. -/
def field02Rows : List (ℕ × ℕ × ℕ) :=
  field02Rows1 ++ field02Rows2 ++ field02Rows3 ++ field02Rows4 ++ field02Rows5

/-- The bands `(a₀, a₁, s_β, s_θ)` of the stored even field 2. -/
def field02Bands : List (ℕ × ℕ × ℕ × ℕ) := [
  (0, 24, 4, 6), (24, 48, 4, 4), (48, 72, 4, 3), (72, 96, 4, 2), (96, 120, 4, 3), (120, 144, 4, 6),
  (144, 168, 6, 4), (168, 192, 6, 6), (192, 216, 6, 6), (216, 240, 6, 6), (240, 264, 6, 4),
  (264, 288, 6, 4), (288, 312, 6, 6), (312, 336, 6, 6), (336, 360, 6, 6), (360, 384, 6, 6),
  (384, 408, 6, 6), (408, 432, 6, 6), (432, 456, 6, 6), (456, 480, 6, 6), (480, 504, 6, 6),
  (504, 528, 6, 6), (528, 552, 6, 6), (552, 576, 6, 6), (576, 600, 6, 6), (600, 606, 6, 6)]

/-- The node bounds of the bands of the stored even field 2, keyed by their first row. -/
def field02Sigmas : List (ℕ × ℕ) := [
  (0, 11788537385645340672), (24, 13275875883493015552), (48, 14920899716887764992),
  (72, 15077222267974088704), (96, 14696362723836420096), (120, 12462633168103161856),
  (144, 8810703237172582400), (168, 4825725202402014208), (192, 3108621457955896832),
  (216, 4536456670430222848), (240, 8000737725555449856), (264, 8218926451836179456),
  (288, 5604793610693919744), (312, 721041764187053696), (336, 119214318432210752),
  (360, 26324730004835756), (384, 6778876302619048), (408, 2164754711300582),
  (432, 760336010627185), (456, 279972072330693), (480, 115771431026346), (504, 40229430757828),
  (528, 10700734023699), (552, 1795036089632), (576, 193254449099), (600, 100615952523)]

set_option maxRecDepth 100000 in
/-- The radial and polar arrays of stored even field `2` satisfy the four gradient moment budgets
`opQs 2` at bound scale `2^30`, using 127-bit rows with coefficient scale `2^36`. -/
theorem field02MomentX : evenOpMomentX 2 (opQs 2) = true := by decide +kernel

/-- Every stored test row of field `2` satisfies its β-index guard and spectral tests of the rounded
gradient matrices at the selected θ nodes. -/
theorem field02Rows_all : field02Rows.all (evenOpRowCheck 2) = true := by
  simp only [field02Rows, List.all_append,
    field02Rows1_all, field02Rows2_all, field02Rows3_all, field02Rows4_all, field02Rows5_all,
    Bool.and_self]

set_option maxRecDepth 100000 in
/-- The bands of field `2` cover the quadrant grid; the row assignments, four moment sums and
nonnegative radius are certified, and every interpolation cell fits `opRho.getD 2 0`. -/
theorem field02Cover : bandsCover 606 612 field02Bands = true ∧
    bandRowsCheck field02Bands field02Sigmas field02Rows = true ∧
    momentSumsCheck (opQs 2)
      (3000843 / 50000) (18336759 / 1000000) (392076571 / 1000000) (127740481 / 1000000) = true ∧
    0 ≤ opRho.getD 2 0 ∧
    field02Bands.all (fun b ↦ cellCheck 606 612
      (3000843 / 50000) (18336759 / 1000000) (392076571 / 1000000) (127740481 / 1000000)
      (opRho.getD 2 0) (vertexQ ((field02Sigmas.lookup b.1).getD 0)) b) = true := by
  decide +kernel

/-- The operator norm of the derivative of the velocity of the stored even field 2. -/
theorem norm_fderiv_storedEvenField02_le {x : ℝ^3} (hx : x ≠ 0) :
    ‖fderiv ℝ (storedEvenField 2).cartesianVelocity x‖ ≤ ((opRho.getD 2 0 : ℚ) : ℝ) :=
  norm_fderiv_storedEvenField_le 2 field02MomentX field02MomentS field02Rows_all
    field02Cover.1 field02Cover.2.1 field02Cover.2.2.1 field02Cover.2.2.2.1
    field02Cover.2.2.2.2 hx

end NavierStokes.Nonuniqueness.FiniteRank.EvenOp
