/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Odd.ResidualRule
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.Odd.NodeFormulas
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2RowCover

/-!
# The size of a stored odd field at every point from its tables

## Motivation

(4.68) of arXiv:2509.25116v3 (p. 42) bounds the eigenfunction at every point of `ℝ³`. A
certificate works in the compactified radius `β` and the polar angle `θ`, where the field is
three trigonometric tables. Which bound of the tables on the open rectangle
`0 < β < π/2`, `0 < θ < π`, and which bound at the nodes of a grid, bounds the field at every
point, the symmetry axis and the origin included?

## The idea

At the point `x = s tan β · ω(θ, φ)` off the symmetry axis the components of the field in the
spherical frame are `cos² β / sin β` times the values of the weighted tables
(`inner_frame_cartesianVelocity_weighted`), and the frame is orthonormal, so

`|v(x)|² = (cos² β / sin β)² ∑_k T_k(β, θ)²`.

Every point off the axis is such a point, with `β = arctan (|x| / s)`. The axis is a null set,
so its complement is dense, and the field is continuous on `ℝ³`: a bound off the axis holds
everywhere. The weighted tables are `sin β / cos β` times the velocity tables `U_k`, the table
of the first column plus the table of the later columns, so the same square is
`cos² β ∑_k U_k(β, θ)²`, with no weight that is singular at `β = 0`. The sum of the squares of
three tables with the values `cos β · U_k` is at most its largest value at the nodes of a grid
of the quadrant `[0, π/2]²` plus a cell error from bounds of its second derivatives (PDEAtlas's
cover of the quadrant by rows of cells), and the squares do not change under `θ ↦ π - θ`. The
bounds of the second derivatives are sums of coefficient moments of the tables, so the tables
are a choice: any three tables with these values serve.

## Main results

All for every stored odd field (scope: all); the two identities at a point and the three bounds
need a positive scale.

* `norm_sq_cartesianVelocity_eq_weightedTables`: the identity above at a point off the axis.
* `norm_cartesianVelocity_le_of_weightedTables`: for `S ≥ 0`, if
  `(cos² β / sin β)² ∑_k T_k(β, θ)² ≤ S²` on the open rectangle, then `|v(x)| ≤ S` at every
  point `x`.
* `eval_weightedVelocityTrig`: `T_k = (sin β / cos β) U_k` where `cos β ≠ 0`.
* `norm_sq_cartesianVelocity_eq_tables`, `norm_cartesianVelocity_le_of_tables`: the same two
  statements with `cos² β ∑_k U_k(β, θ)²`.
* `sq_eval_velocityTables_pi_sub`: `U_k(β, π - θ)² = U_k(β, θ)²`.
* `norm_cartesianVelocity_le_of_grid`: `|v(x)| ≤ √m` at every point `x`, for `m ≥ 0`, from three
  tables `S_k` of any degree with the values `cos β · U_k`, two numbers `A`, `C` that are at
  least PDEAtlas's moment bounds `sqSumβBound`, `sqSumθBound` of the second derivatives of
  `∑_k S_k²`, and from `cos² β ∑_k U_k² ≤ m - (A h_β² + C h_θ²)/8` at the nodes of a grid of
  `[0, π/2]²` with the steps `h_β`, `h_θ`. The tables `cos β · U_k` themselves are one choice
  (the `example` after the theorem).

## Relations

`weightedVelocityTrig` and `inner_frame_cartesianVelocity_weighted` are those of
`Exact/Odd/ResidualRule.lean`; the velocity tables are `OddCoefficients.velocityTrig` of the
first column, with level 8's `OddCoefficients.eval_weightedVelocityTrig`, and
`laterVelocityTrig` of `Exact/Odd/SineTables.lean`, with their parities about `θ = π/2`
(`OddCoefficients.velocityTrig_parityAtθ_pi_div_two`, `laterVelocityTrig_parityAtθ_pi_div_two`).
The grid bound is `PDE.Analysis.TrigPoly2.sum_sq_le_of_rowCover` with every row and every node,
as in level 8's bound of its even fields (`Profile/FiniteRank/EvenSup/Bound.lean`). The paper
bounds the maximum from the nodes by its (7.2), p. 67, the cell estimate (7.1) with Bernstein's
inequality for the second derivatives, which needs the degrees of the tables and no moments;
the cover used here takes the second derivatives from coefficient moments. The frame is
PDEAtlas's (`frameVector_inner_frame`, `norm_sq_frameVector`,
`point_norm_polarAngle_azimuthalAngle`, `polarAngle_mem_Ioo`, `volume_symmetryAxis`), and the
continuity is level 8's `Eigenpair.CandidateCoefficients.continuous_cartesianVelocity`.
`ExactCert/EigenResidual/SupNorms.lean` asks for the bound of the November eigenfunction at
every point, and `ExactCert/EigenResidual/SupBound.lean` proves it with the tables `supTable`
of `ExactCert/EigenResidual/SupTables.lean`: `cos β` times single modes of the first column
plus the later tables.

## What stays open

The two moment bounds (`sqSumβBound ≤ A`, `sqSumθBound ≤ C`) and the bound at the nodes are
hypotheses here: they are what a certificate of (4.68) has to prove. For the November
eigenfunction they are theorems (`EigenResidual.sqSumβBound_supTable_le`,
`sqSumθBound_supTable_le`, `cos_sq_mul_sum_sq_le_of_supRowCheckAt`). For the gradient, (4.69),
`Exact/Odd/GradientSup.lean` has the statement from a bound of nine tables on the open
rectangle and `Exact/Odd/GradientGrid.lean` the statement from the nodes of a grid, by (7.2).
-/

@[expose] public noncomputable section

namespace NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 PDE.CoordinateSystems
  PDE.CoordinateSystems.Spherical Set Finset
open NavierStokes.Nonuniqueness.FiniteRank (velocityParityθπ)
open scoped RealInnerProductSpace

variable {M L : ℕ} (B : CandidateCoefficients M L)

/-- **The size of a stored odd field off the axis.** For a field of positive scale `s` and a
point `x` off the symmetry axis, with `β = arctan (|x| / s)` and the polar angle `θ` of `x`,
`|v(x)|² = (cos² β / sin β)² ∑_k T_k(β, θ)²` for the three weighted tables `T_k`. -/
theorem norm_sq_cartesianVelocity_eq_weightedTables (hs : 0 < B.scale) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    ‖B.cartesianVelocity x‖ ^ 2 =
      (Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 / Real.sin (Real.arctan (‖x‖ / B.scale))) ^ 2 *
        ∑ k : Fin 3, (B.weightedVelocityTrig k).eval (Real.arctan (‖x‖ / B.scale))
          (polarAngle x) ^ 2 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (by
    rw [h, mem_symmetryAxis_iff]
    exact ⟨rfl, rfl⟩)
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hθ := polarAngle_mem_Ioo hx
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (div_pos hr hs), Real.arctan_lt_pi_div_two _⟩
  have hsin : Real.sin (Real.arctan (‖x‖ / B.scale)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hcos : Real.cos (Real.arctan (‖x‖ / B.scale)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have hpt : point (B.scale * Real.tan (Real.arctan (‖x‖ / B.scale))) (polarAngle x)
      (azimuthalAngle x) = x := by
    rw [Real.tan_arctan, mul_div_cancel₀ _ hs.ne']
    exact point_norm_polarAngle_azimuthalAngle hx0
  have hk : ∀ k : Fin 3, ⟪frame (polarAngle x) (azimuthalAngle x) k, B.cartesianVelocity x⟫ =
      Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 / Real.sin (Real.arctan (‖x‖ / B.scale)) *
        (B.weightedVelocityTrig k).eval (Real.arctan (‖x‖ / B.scale)) (polarAngle x) :=
    fun k ↦ by
      have h1 := B.inner_frame_cartesianVelocity_weighted hs hβ hθ (azimuthalAngle x) k
      rw [hpt] at h1
      rw [← h1]
      field_simp
  have e := norm_sq_frameVector (polarAngle x) (azimuthalAngle x)
    (fun k ↦ ⟪frame (polarAngle x) (azimuthalAngle x) k, B.cartesianVelocity x⟫)
  rw [frameVector_inner_frame] at e
  rw [e, mul_sum]
  exact sum_congr rfl fun k _ ↦ by rw [hk k, mul_pow]

/-- **A bound of a stored odd field at every point from its weighted tables.** For a field of
positive scale and a number `S ≥ 0`: if `(cos² β / sin β)² ∑_k T_k(β, θ)² ≤ S²` for the three
weighted tables at every `0 < β < π/2` and `0 < θ < π`, then `|v(x)| ≤ S` at every point `x` of
`ℝ³`. The symmetry axis and the origin are reached by continuity. -/
theorem norm_cartesianVelocity_le_of_weightedTables (hs : 0 < B.scale) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi,
      (Real.cos β ^ 2 / Real.sin β) ^ 2 *
        ∑ k : Fin 3, (B.weightedVelocityTrig k).eval β θ ^ 2 ≤ S ^ 2) (x : ℝ^3) :
    ‖B.cartesianVelocity x‖ ≤ S := by
  have hclosed : IsClosed {y : ℝ^3 | ‖B.cartesianVelocity y‖ ≤ S} :=
    isClosed_le B.continuous_cartesianVelocity.norm continuous_const
  have hdense : Dense (symmetryAxisᶜ : Set (ℝ^3)) :=
    interior_eq_empty_iff_dense_compl.1 (Measure.interior_eq_empty_of_null volume_symmetryAxis)
  refine hclosed.closure_subset_iff.2 (fun y hy ↦ ?_) (hdense x)
  have hy0 : y ≠ 0 := fun h0 ↦ hy (by
    rw [h0, mem_symmetryAxis_iff]
    exact ⟨rfl, rfl⟩)
  have hβ : Real.arctan (‖y‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (div_pos (norm_pos_iff.2 hy0) hs), Real.arctan_lt_pi_div_two _⟩
  refine (sq_le_sq₀ (norm_nonneg _) hS).1 ?_
  rw [B.norm_sq_cartesianVelocity_eq_weightedTables hs hy]
  exact h _ hβ _ (polarAngle_mem_Ioo hy)

/-- **The weighted tables are `tan β` times the velocity tables.** Where `cos β ≠ 0`, the
weighted velocity table `k` of a stored odd field has the value `sin β / cos β` times the value
of the velocity table: that of its first column, of level 8, plus that of the later columns. -/
theorem eval_weightedVelocityTrig {β : ℝ} (hc : Real.cos β ≠ 0) (θ : ℝ) (k : Fin 3) :
    (B.weightedVelocityTrig k).eval β θ = Real.sin β / Real.cos β *
      (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ := by
  have hq := eval_divCosβ_mul_cos _ (B.laterVelocityTrig_coeff_of_even k) β θ
  rw [weightedVelocityTrig, eval_add, eval_add, B.firstColumn.eval_weightedVelocityTrig hc θ k,
    eval_resize (by omega) (by omega), eval_mul, eval_sinβ, ← hq]
  field_simp

/-- **The size of a stored odd field off the axis, from its velocity tables.** For a field of
positive scale `s` and a point `x` off the symmetry axis, with `β = arctan (|x| / s)` and the
polar angle `θ` of `x`: `|v(x)|² = cos² β ∑_k U_k(β, θ)²` for the three velocity tables `U_k`,
the sum of the table of the first column and of the table of the later columns. -/
theorem norm_sq_cartesianVelocity_eq_tables (hs : 0 < B.scale) {x : ℝ^3}
    (hx : x ∉ symmetryAxis) :
    ‖B.cartesianVelocity x‖ ^ 2 = Real.cos (Real.arctan (‖x‖ / B.scale)) ^ 2 *
      ∑ k : Fin 3, (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval
        (Real.arctan (‖x‖ / B.scale)) (polarAngle x) ^ 2 := by
  have hx0 : x ≠ 0 := fun h ↦ hx (by
    rw [h, mem_symmetryAxis_iff]
    exact ⟨rfl, rfl⟩)
  have hβ : Real.arctan (‖x‖ / B.scale) ∈ Ioo 0 (Real.pi / 2) :=
    ⟨Real.arctan_pos.2 (div_pos (norm_pos_iff.2 hx0) hs), Real.arctan_lt_pi_div_two _⟩
  have hsin : Real.sin (Real.arctan (‖x‖ / B.scale)) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hcos : Real.cos (Real.arctan (‖x‖ / B.scale)) ≠ 0 := (Real.cos_arctan_pos _).ne'
  rw [B.norm_sq_cartesianVelocity_eq_weightedTables hs hx, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [B.eval_weightedVelocityTrig hcos]
  field_simp

/-- **A bound of a stored odd field at every point from its velocity tables.** For a field of
positive scale and a number `S ≥ 0`: if `cos² β ∑_k U_k(β, θ)² ≤ S²` for the three velocity
tables at every `0 < β < π/2` and `0 < θ < π`, then `|v(x)| ≤ S` at every point `x` of `ℝ³`. -/
theorem norm_cartesianVelocity_le_of_tables (hs : 0 < B.scale) {S : ℝ} (hS : 0 ≤ S)
    (h : ∀ β ∈ Ioo 0 (Real.pi / 2), ∀ θ ∈ Ioo 0 Real.pi,
      Real.cos β ^ 2 * ∑ k : Fin 3,
        (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 ≤ S ^ 2)
    (x : ℝ^3) : ‖B.cartesianVelocity x‖ ≤ S := by
  refine B.norm_cartesianVelocity_le_of_weightedTables hs hS (fun β hβ θ hθ ↦ ?_) x
  have hsin : Real.sin β ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hβ.1 (by linarith [hβ.2, Real.pi_pos])).ne'
  have hcos : Real.cos β ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [hβ.1, Real.pi_pos], hβ.2⟩).ne'
  have e : (Real.cos β ^ 2 / Real.sin β) ^ 2 *
      ∑ k : Fin 3, (B.weightedVelocityTrig k).eval β θ ^ 2 = Real.cos β ^ 2 *
        ∑ k : Fin 3, (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [B.eval_weightedVelocityTrig hcos]
    field_simp
  rw [e]
  exact h β hβ θ hθ

/-- Reflecting `θ` about `π/2` keeps the square of each velocity table of a stored odd field. -/
theorem sq_eval_velocityTables_pi_sub (k : Fin 3) (β θ : ℝ) :
    (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β (Real.pi - θ) ^ 2 =
      (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 := by
  have h : ParityAtθ (Real.pi / 2) (velocityParityθπ k)
      (B.firstColumn.velocityTrig k + B.laterVelocityTrig k) :=
    (B.firstColumn.velocityTrig_parityAtθ_pi_div_two k).add
      (B.laterVelocityTrig_parityAtθ_pi_div_two k)
  rw [show Real.pi - θ = 2 * (Real.pi / 2) - θ by ring, h β θ, mul_pow]
  cases velocityParityθπ k <;> simp

/-- **A bound of a stored odd field at every point from the nodes of a grid.** Let `S_k` be
three tables of any degree with the values `cos β · U_k`, where `U_k` is the velocity table of a
stored odd field of positive scale, and let `A`, `C` be at least `sqSumβBound`, `sqSumθBound` of
the tables `S_k`, PDEAtlas's moment bounds of the second derivatives in `β` and in `θ` of
`∑_k S_k²`. For `m ≥ 0` and `Nβ, Nθ ≥ 1`: if `cos² β ∑_k U_k² ≤ m - (A h_β² + C h_θ²)/8` at the
nodes `(j h_β, n h_θ)` of the grid with `h_β = π/(2 Nβ)`, `h_θ = π/(2 Nθ)`, `j ≤ Nβ`, `n ≤ Nθ`,
then `|v(x)| ≤ √m` at every point `x`. The tables `S_k` are a choice of the certificate: tables
with the same values and smaller moments give a smaller cell error. -/
theorem norm_cartesianVelocity_le_of_grid (hs : 0 < B.scale) {m A C : ℝ} (hm : 0 ≤ m)
    {Mβ Mθ : ℕ} (S : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (hS' : ∀ (k : Fin 3) (β θ : ℝ), (S k).eval β θ =
      Real.cos β * (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ)
    (hA : sqSumβBound S ≤ A) (hC : sqSumθBound S ≤ C)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hv : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ →
      Real.cos (j * (Real.pi / (2 * Nβ))) ^ 2 * ∑ k : Fin 3,
          (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval
            (j * (Real.pi / (2 * Nβ))) (n * (Real.pi / (2 * Nθ))) ^ 2 ≤
        m - (A * (Real.pi / (2 * Nβ)) ^ 2 / 8 + C * (Real.pi / (2 * Nθ)) ^ 2 / 8))
    (x : ℝ^3) : ‖B.cartesianVelocity x‖ ≤ √m := by
  have hS : ∀ (k : Fin 3) (β θ : ℝ), (S k).eval β θ ^ 2 = Real.cos β ^ 2 *
      (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 := fun k β θ ↦ by
    rw [hS', mul_pow]
  have hquad : ∀ β ∈ Icc 0 (Real.pi / 2), ∀ θ ∈ Icc 0 (Real.pi / 2),
      Real.cos β ^ 2 * ∑ k : Fin 3,
        (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval β θ ^ 2 ≤ m := by
    intro β hβ θ hθ
    have h := sum_sq_le_of_rowCover S hA hC
      (fun r ↦ r) (fun _ ↦ 1) hNβ hNθ rfl rfl (fun r _ ↦ Nat.lt_succ_self r)
      (fun r _ ↦ ⟨one_pos, Nat.mod_one _⟩)
      (fun r hr y hy b hb _ ↦ by
        have hy' : y ≤ Nβ := by
          rcases hy with rfl | hy
          · exact hr.le
          · rw [Set.mem_singleton_iff.mp hy]
            exact hr
        have hcell : rowCellError A C (fun r ↦ r) (fun _ ↦ 1) Nβ Nθ r =
            A * (Real.pi / (2 * Nβ)) ^ 2 / 8 + C * (Real.pi / (2 * Nθ)) ^ 2 / 8 := by
          simp only [rowCellError]
          push_cast
          ring
        rw [hcell]
        simp only [hS, ← mul_sum]
        exact hv y hy' b hb) hβ hθ
    simpa only [hS, ← mul_sum] using h
  refine B.norm_cartesianVelocity_le_of_tables hs (Real.sqrt_nonneg m) (fun β hβ θ hθ ↦ ?_) x
  rw [Real.sq_sqrt hm]
  rcases le_total θ (Real.pi / 2) with hle | hle
  · exact hquad β ⟨hβ.1.le, hβ.2.le⟩ θ ⟨hθ.1.le, hle⟩
  · have h := hquad β ⟨hβ.1.le, hβ.2.le⟩ (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩
    simpa only [B.sq_eval_velocityTables_pi_sub] using h

/-- The tables `cos β · U_k` themselves are one choice of the tables of
`norm_cartesianVelocity_le_of_grid`: the bound from the nodes of a grid with their moments. -/
example (hs : 0 < B.scale) {m A C : ℝ} (hm : 0 ≤ m)
    (hA : sqSumβBound (fun k : Fin 3 ↦
      cosβ.mul (B.firstColumn.velocityTrig k + B.laterVelocityTrig k)) ≤ A)
    (hC : sqSumθBound (fun k : Fin 3 ↦
      cosβ.mul (B.firstColumn.velocityTrig k + B.laterVelocityTrig k)) ≤ C)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ)
    (hv : ∀ j : ℕ, j ≤ Nβ → ∀ n : ℕ, n ≤ Nθ →
      Real.cos (j * (Real.pi / (2 * Nβ))) ^ 2 * ∑ k : Fin 3,
          (B.firstColumn.velocityTrig k + B.laterVelocityTrig k).eval
            (j * (Real.pi / (2 * Nβ))) (n * (Real.pi / (2 * Nθ))) ^ 2 ≤
        m - (A * (Real.pi / (2 * Nβ)) ^ 2 / 8 + C * (Real.pi / (2 * Nθ)) ^ 2 / 8))
    (x : ℝ^3) : ‖B.cartesianVelocity x‖ ≤ √m :=
  B.norm_cartesianVelocity_le_of_grid hs hm _
    (fun k β θ ↦ by rw [eval_mul, eval_cosβ]) hA hC hNβ hNθ hv x

end NavierStokes.SpectralProfile.Eigenpair.CandidateCoefficients
