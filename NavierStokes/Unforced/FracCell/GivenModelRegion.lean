/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.GivenModelDefs
public import NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis
public import PDE.Analysis.Scalar.Powers

/-!
# The region of a mesh is a solid cylinder: symmetry, boundedness and its exterior

## Motivation

The cell certificate splits space into the region covered by the mesh and its exterior, and
asks for simple properties of both: the region is measurable, bounded and invariant under
the symmetries, and the exterior is described by a radius function along rays. This module
proves these properties for the region of a valid mesh. It serves the analogue with
fractional dissipation (question `unforced`), in the step from the cell system to the cell
certificate, for the clauses on the cell region and on the exterior.

## The idea

The boxes of a valid mesh (`IsCellMesh`) lie in the square `[0, L]²` of the half plane
`(r, |z|)`, `L = M.outerSize`, and cover it. So the region is the solid cylinder
`{r ≤ L, |z| ≤ L}`. It is closed and bounded. The rotation by `2π/m` about the axis
(`turnStep m`) and the mirror `z ↦ -z` keep `r` and `|z|`, so they map the region to itself.
For the exterior put `b(y) = max(r, |z|)`; then `b(y) ≤ ‖y‖ ≤ √2 b(y)` and `b` is homogeneous
of degree one. The function `boxRadius L y = L ‖y‖ / b(y)` is the distance from the origin
at which the ray through `y` leaves the cylinder. It lies between `L` and `√2 L`, it is
constant on rays, and `y` is outside the region exactly when `boxRadius L y < ‖y‖`, up to a
null set. The ball of radius `L` is inside the region because `b(y) ≤ ‖y‖`.

## Main results

* **all** `Breakdown.CellCert.GivenModel.GivenModelRegionInternal.region_eq`: for a valid mesh
  `M`, `M.region = {y | cylRadius y ≤ M.outerSize ∧ |cylHeight y| ≤ M.outerSize}`.
* **all** `Breakdown.CellCert.GivenModel.cellRegion_clauses`: if `M` is a valid mesh and
  `c.cellRegion = M.region`, then the cell region is measurable, bounded, and mapped to
  itself by `turnStep c.order` and by `mirror`.
* **all** `Breakdown.CellCert.GivenModel.exterior_clauses`: if moreover the exterior data `e`
  have `e.radius = boxRadius M.outerSize`, `e.radiusMin = M.outerSize` and
  `e.radiusMax = √2 M.outerSize`, then `e.radius` is measurable, `0 < e.radiusMin`,
  `e.radiusMin ≤ e.radius y ≤ e.radiusMax`, `e.radius (t • y) = e.radius y` for `t > 0`, and
  the complement of the cell region equals `{y | e.radius y < ‖y‖}` almost everywhere.
* **all** `Breakdown.CellCert.GivenModel.ball_subset_region`: for a valid mesh, every `y` with
  `‖y‖ ≤ M.outerSize` is in `M.region`.
* **general lemma** `Breakdown.CellCert.GivenModel.GivenModelRegionInternal.boxMax_le_norm`,
  `Breakdown.CellCert.GivenModel.GivenModelRegionInternal.norm_le_boxMax`: with
  `boxMax y = max (cylRadius y) |cylHeight y|`, `boxMax y ≤ ‖y‖ ≤ √2 boxMax y`.

There are 15 further declarations on the coordinates and on `boxMax`.

## Relations

The module uses only the definitions of `NavierStokes.Unforced.FracCell.GivenModelDefs`.
`NavierStokes.Unforced.FracCell.FinalChain` uses the three end theorems to close
`Breakdown.CellCert.FinalCellSystem.CellRegionClausesStatement`,
`Breakdown.CellCert.FinalCellSystem.ExteriorClausesStatement` and
`Breakdown.CellCert.FinalCellSystem.BallSubsetRegionStatement`, which are stated in
`NavierStokes.Unforced.FracCell.CellSystemFinalDefs`.
`NavierStokes.Unforced.FracCell.SystemBridgeSumWeights` uses the invariance lemmas.

The module uses the shared lemmas `Breakdown.CellCert.CellAnalysis.turn_radius`,
`Breakdown.CellCert.CellAnalysis.turn_height`, `Breakdown.CellCert.CellAnalysis.cylRadius_mirror`
and `Breakdown.CellCert.CellAnalysis.cylHeight_mirror` of
`NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`.

## What stays open

The equalities `c.cellRegion = M.region`, `e.radius = boxRadius M.outerSize` and the two
values of the radius bounds are hypotheses. The cell system condition supplies them, with the
validity of the mesh.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace GivenModel

open SteadyCert CellAnalysis

namespace GivenModelRegionInternal

theorem cylRadius_nonneg (y : Space) : 0 ≤ cylRadius y := Real.sqrt_nonneg _

theorem cylRadius_sq (y : Space) : cylRadius y ^ 2 = y 0 ^ 2 + y 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem norm_sq_eq (y : Space) : ‖y‖ ^ 2 = cylRadius y ^ 2 + cylHeight y ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), cylRadius_sq, cylHeight, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem cylRadius_le_norm (y : Space) : cylRadius y ≤ ‖y‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq]; nlinarith [sq_nonneg (cylHeight y)]) (norm_nonneg y)

theorem abs_cylHeight_le_norm (y : Space) : |cylHeight y| ≤ ‖y‖ :=
  le_of_sq_le_sq (by rw [norm_sq_eq, sq_abs]; nlinarith [sq_nonneg (cylRadius y)]) (norm_nonneg y)

theorem region_eq (M : CellMesh) (hM : IsCellMesh M) :
    M.region = {y | cylRadius y ≤ M.outerSize ∧ |cylHeight y| ≤ M.outerSize} := by
  ext y
  simp only [CellMesh.region, Set.mem_iUnion, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨K, hK⟩
    simp only [CellBox.solid, Set.mem_ofPred_eq] at hK
    exact ⟨hK.2.1.trans (hM.boxes_inside K).1, hK.2.2.2.trans (hM.boxes_inside K).2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨K, hK⟩ := hM.boxes_cover (cylRadius y, |cylHeight y|) (cylRadius_nonneg y) h1 (abs_nonneg _) h2
    refine ⟨K, ?_⟩
    simp only [CellBox.rect, Set.mem_prod, Set.mem_Icc] at hK
    simp only [CellBox.solid, Set.mem_ofPred_eq]
    exact ⟨hK.1.1, hK.1.2, hK.2.1, hK.2.2⟩

def boxMax (y : Space) : ℝ := max (cylRadius y) |cylHeight y|

theorem continuous_boxMax : Continuous boxMax :=
  CellAnalysis.radius_cont.max (continuous_abs.comp CellAnalysis.cylHeight_cont)

theorem boxMax_nonneg (y : Space) : 0 ≤ boxMax y := (cylRadius_nonneg y).trans (le_max_left _ _)

theorem boxMax_le_norm (y : Space) : boxMax y ≤ ‖y‖ :=
  max_le (cylRadius_le_norm y) (abs_cylHeight_le_norm y)

theorem norm_le_boxMax (y : Space) : ‖y‖ ≤ Real.sqrt 2 * boxMax y := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ : cylRadius y ≤ boxMax y := le_max_left _ _
  have hh : |cylHeight y| ≤ boxMax y := le_max_right _ _
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (boxMax_nonneg y))
  rw [norm_sq_eq, mul_pow, h2, ← sq_abs (cylHeight y)]
  have := cylRadius_nonneg y
  have := abs_nonneg (cylHeight y)
  nlinarith

theorem boxMax_smul (t : ℝ) (ht : 0 < t) (y : Space) : boxMax (t • y) = t * boxMax y := by
  have hρ : cylRadius (t • y) = t * cylRadius y := by
    unfold cylRadius
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [show (t * y 0) ^ 2 + (t * y 1) ^ 2 = t ^ 2 * (y 0 ^ 2 + y 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have hh : |cylHeight (t • y)| = t * |cylHeight y| := by
    simp only [cylHeight, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  rw [boxMax, boxMax, hρ, hh, mul_max_of_nonneg _ _ ht.le]

theorem boxRadius_eq (L : ℝ) (y : Space) :
    boxRadius L y = if boxMax y = 0 then L else L * ‖y‖ / boxMax y := rfl

end GivenModelRegionInternal

open GivenModelRegionInternal

theorem cellRegion_clauses {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (hM : IsCellMesh M)
    (hR : c.cellRegion = M.region) :
    MeasurableSet c.cellRegion ∧ Bornology.IsBounded c.cellRegion ∧
      ∀ y ∈ c.cellRegion, turnStep c.order y ∈ c.cellRegion ∧ mirror y ∈ c.cellRegion := by
  rw [hR]
  refine ⟨MeasurableSet.iUnion fun K => CellAnalysis.solid_meas _, ?_, ?_⟩
  · rw [region_eq M hM]
    refine (Metric.isBounded_closedBall (x := (0 : Space)) (r := 2 * M.outerSize)).subset ?_
    rintro y ⟨h1, h2⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_le_boxMax y
    have h3 : boxMax y ≤ M.outerSize := max_le h1 h2
    have h4 : Real.sqrt 2 ≤ 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith [boxMax_nonneg y, Real.sqrt_nonneg 2]
  · rw [region_eq M hM]
    rintro y ⟨h1, h2⟩
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rwa [CellAnalysis.turn_radius]
    · rwa [CellAnalysis.turn_height]
    · rwa [CellAnalysis.cylRadius_mirror]
    · rwa [CellAnalysis.cylHeight_mirror, abs_neg]

theorem exterior_clauses {k N : ℕ} (c : FracCellData k N) (M : CellMesh) (hM : IsCellMesh M)
    (hR : c.cellRegion = M.region) (e : Exterior.ExteriorData) (he : e.radius = boxRadius M.outerSize)
    (hmin : e.radiusMin = M.outerSize) (hmax : e.radiusMax = Real.sqrt 2 * M.outerSize) :
    Measurable e.radius ∧ 0 < e.radiusMin ∧ (∀ y, e.radiusMin ≤ e.radius y ∧ e.radius y ≤ e.radiusMax) ∧
      (∀ (t : ℝ) (y : Space), 0 < t → e.radius (t • y) = e.radius y) ∧
      c.cellRegionᶜ =ᵐ[volume] {y : Space | e.radius y < ‖y‖} := by
  have hL := hM.outerSize_pos
  rw [he, hmin, hmax]
  refine ⟨?_, hL, ?_, ?_, ?_⟩
  · have hDm := continuous_boxMax.measurable
    have : boxRadius M.outerSize = fun y => if boxMax y = 0 then M.outerSize else M.outerSize * ‖y‖ / boxMax y :=
      funext (boxRadius_eq _)
    rw [this]
    exact Measurable.ite (measurableSet_eq_fun hDm measurable_const) measurable_const
      ((measurable_const.mul measurable_norm).div hDm)
  · intro y
    rw [boxRadius_eq]
    split_ifs with hD
    · exact ⟨le_rfl, le_mul_of_one_le_left hL.le one_le_sqrt_two⟩
    · have hDp : 0 < boxMax y := lt_of_le_of_ne (boxMax_nonneg y) (Ne.symm hD)
      constructor
      · rw [le_div_iff₀ hDp]
        exact mul_le_mul_of_nonneg_left (boxMax_le_norm y) hL.le
      · rw [div_le_iff₀ hDp]
        have := mul_le_mul_of_nonneg_left (norm_le_boxMax y) hL.le
        nlinarith
  · intro t y ht
    rw [boxRadius_eq, boxRadius_eq, boxMax_smul t ht y, norm_smul, Real.norm_of_nonneg ht.le]
    by_cases hD : boxMax y = 0
    · simp [hD]
    · have ht0 : t ≠ 0 := ht.ne'
      rw [ite_eq_right (mul_ne_zero ht0 hD), ite_eq_right hD]
      field_simp
  · have hset : (M.region)ᶜ = {y : Space | boxRadius M.outerSize y < ‖y‖} := by
      ext y
      rw [region_eq M hM]
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
      rw [boxRadius_eq]
      have hiff : ¬(cylRadius y ≤ M.outerSize ∧ |cylHeight y| ≤ M.outerSize) ↔ M.outerSize < boxMax y := by
        rw [boxMax, lt_max_iff, not_and_or, not_le, not_le]
      rw [hiff]
      split_ifs with hD
      · have h0 : ‖y‖ ≤ 0 := by have := norm_le_boxMax y; rw [hD, mul_zero] at this; exact this
        rw [hD]
        constructor
        · intro h; linarith
        · intro h; linarith [norm_nonneg y]
      · have hDp : 0 < boxMax y := lt_of_le_of_ne (boxMax_nonneg y) (Ne.symm hD)
        have hn : 0 < ‖y‖ := hDp.trans_le (boxMax_le_norm y)
        rw [div_lt_iff₀ hDp]
        constructor
        · intro h; nlinarith
        · intro h; nlinarith
    refine Filter.Eventually.of_forall fun y => ?_
    show (y ∈ c.cellRegionᶜ) ↔ (y ∈ {y : Space | boxRadius M.outerSize y < ‖y‖})
    rw [hR, hset]

end GivenModel

namespace GivenModel

open SteadyCert CellAnalysis CellFormula

theorem ball_subset_region (M : CellMesh) (hM : IsCellMesh M) :
    ∀ y : Space, ‖y‖ ≤ M.outerSize → y ∈ M.region := by
  intro y hy
  rw [GivenModelRegionInternal.region_eq M hM]
  exact ⟨(GivenModelRegionInternal.cylRadius_le_norm y).trans hy, (GivenModelRegionInternal.abs_cylHeight_le_norm y).trans hy⟩

end GivenModel

end CellCert

end Breakdown
