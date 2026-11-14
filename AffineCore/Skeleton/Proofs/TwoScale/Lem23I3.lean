/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import AffineCore.Design.Statement.TwoScale

/-!
# Lemma 2.3, part I3: the Laplacian in natural coordinates

The Laplacian of a lifted function `y ↦ Ψ (t, N ⟪M⁻ᵀ p, y⟫, M⁻¹ y)` is the lift of
`DeltaNMAt N M⁻¹ p Ψ`, that is `N² |M⁻ᵀ p|² ∂_S² Ψ + N D1At + DeltaMAt`, where the metric
`metricC M⁻¹ = M⁻¹ M⁻ᵀ` weights the envelope derivatives (`LaplacianLiftStatement.proof`). The
helpers compute the second derivative of a lift by composing with the affine map into natural
coordinates.
-/

public section

namespace AffineCore.TwoScale

open AffineCore.CascadeClasses (dd dirA natural dperp Js brA)

open BoussinesqBlowup InnerProductSpace Laplacian

namespace LaplacianLiftStatement

/-- The map into natural coordinates at time `t` is the constant `(t, 0, 0)` plus the linear map
`y ↦ (0, N ⟪ζ, y⟫, M⁻¹ y)`. -/
private theorem lift_eq_add (N : ℝ) (ζ : R2) (Minv : Mat2) (t : ℝ) (y : R2) :
    ((t, N * inner ℝ ζ y, Minv y) : ℝ × ℝ × R2)
      = ((t, (0 : ℝ), (0 : R2)) : ℝ × ℝ × R2)
          + ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) y := by norm_num

/-- A lift at a fixed time is `Ψ` translated by `(t, 0, 0)` and composed with the linear map into
natural coordinates. -/
private theorem natural_eq_comp (N : ℝ) (ζ : R2) (Minv : Mat2) (Ψ : ℝ × ℝ × R2 → ℝ) (t : ℝ) :
    (fun y ↦ natural N (fun _ ↦ ζ) (fun _ ↦ Minv) Ψ (t, y))
      = (fun w ↦ Ψ (((t, (0 : ℝ), (0 : R2)) : ℝ × ℝ × R2) + w))
          ∘ ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) := by
  funext y
  simp only [Function.comp_apply, natural, ← lift_eq_add]

/-- For `Ψ` of class `C^2` near the natural point, the second derivative of a lift in directions
`u, v` is the second derivative of `Ψ` at the natural point applied to the images of `u` and `v`
under `y ↦ (0, N ⟪ζ, y⟫, M⁻¹ y)`. -/
private theorem iteratedFDeriv_two_natural (N : ℝ) (ζ : R2) (Minv : Mat2) (U : Set (ℝ × ℝ × R2))
    (Ψ : ℝ × ℝ × R2 → ℝ) (t : ℝ) (x : R2)
    (hU : IsOpen U) (hz : (t, N * inner ℝ ζ x, Minv x) ∈ U) (hΨ : ContDiffOn ℝ 2 Ψ U)
    (u v : R2) :
    iteratedFDeriv ℝ 2 (fun y ↦ natural N (fun _ ↦ ζ) (fun _ ↦ Minv) Ψ (t, y)) x ![u, v]
      = iteratedFDeriv ℝ 2 Ψ (t, N * inner ℝ ζ x, Minv x)
          ![((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) u,
            ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) v] := by
  set A : R2 →L[ℝ] ℝ × ℝ × R2 := (0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)
  set b : ℝ × ℝ × R2 := (t, (0 : ℝ), (0 : R2))
  set U' : Set (ℝ × ℝ × R2) := (fun w ↦ b + w) ⁻¹' U
  have hU' : IsOpen U' := hU.preimage (continuous_const.add continuous_id)
  have hAx : x ∈ A ⁻¹' U' := by
    change b + A x ∈ U
    rw [← lift_eq_add]
    exact hz
  have hAU' : IsOpen (A ⁻¹' U') := hU'.preimage A.continuous
  have hΨ' : ContDiffOn ℝ 2 (fun w ↦ Ψ (b + w)) U' :=
    hΨ.comp (contDiff_const.add contDiff_id).contDiffOn (fun w hw ↦ hw)
  rw [natural_eq_comp, ← iteratedFDerivWithin_of_isOpen 2 hAU' hAx,
    A.iteratedFDerivWithin_comp_right hΨ' hU'.uniqueDiffOn hAU'.uniqueDiffOn hAx le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen 2 hU' hAx, iteratedFDeriv_comp_add_left 2 b (A x),
    ← lift_eq_add]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Where `fderiv Ψ` is differentiable, the iterated directional derivative `dd u (dd v Ψ)` is the
second Fréchet derivative applied to `u` and `v`. -/
private theorem dd_dd (Ψ : ℝ × ℝ × R2 → ℝ) (z u v : ℝ × ℝ × R2)
    (hd : DifferentiableAt ℝ (fderiv ℝ Ψ) z) :
    dd u (dd v Ψ) z = fderiv ℝ (fderiv ℝ Ψ) z u v := by
  unfold dd
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

/-- The image of the basis vector `e i` in natural coordinates is `N ζ_i` times the phase direction
plus the envelope directions weighted by the coordinates of `M⁻¹ e_i`. -/
private theorem lift_e_decomp (N : ℝ) (ζ : R2) (Minv : Mat2) (i : Fin 2) :
    ((0 : R2 →L[ℝ] ℝ).prod ((N • innerSL ℝ ζ).prod Minv)) (e i)
      = (N * ζ i) • CascadeClasses.Ltr.s.vec +
        (Minv (e i) 0 • dirA (e 0) + Minv (e i) 1 • dirA (e 1)) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp [CascadeClasses.Ltr.vec, dirA]
  · simp [CascadeClasses.Ltr.vec, dirA, smul_eq_mul, _root_.BoussinesqBlowup.inner_e_right]
  · ext j
    fin_cases j <;> simp [CascadeClasses.Ltr.vec, dirA, Mat2.e_apply]

/-- Coordinate formula for the metric applied to the covector:
`(M⁻¹ M⁻ᵀ p)ₖ = (M⁻¹ e₀)ₖ (M⁻ᵀ p)₀ + (M⁻¹ e₁)ₖ (M⁻ᵀ p)₁`. -/
theorem metricC_apply_covec (Minv : Mat2) (p : R2) (k : Fin 2) :
    (metricC Minv p) k = Minv (e 0) k * covec Minv p 0 + Minv (e 1) k * covec Minv p 1 := by
  exact Mat2.apply_coord Minv _ k

/-- Entries of the metric `M⁻¹ M⁻ᵀ` in terms of the columns of `M⁻¹`. -/
private theorem metricC_apply_e (Minv : Mat2) (l k : Fin 2) :
    (metricC Minv (e l)) k = Minv (e 0) k * Minv (e 0) l + Minv (e 1) k * Minv (e 1) l := by
  have h0 : Mat2.transpose Minv (e l) 0 = Minv (e 0) l := Mat2.entry_transpose Minv 0 l
  have h1 : Mat2.transpose Minv (e l) 1 = Minv (e 1) l := Mat2.entry_transpose Minv 1 l
  rw [← h0, ← h1]
  exact Mat2.apply_coord Minv _ k

end LaplacianLiftStatement

/-- Lemma 2.3 (I3). Under `TransferData` and for `Ψ` of class `C^2` near the natural point, the
Laplacian of the lift at `x` equals `DeltaNMAt N M⁻¹ p Ψ` there: the pure phase term `N² κ ∂_S² Ψ`
with `κ = |M⁻ᵀ p|²`, the mixed term `N D1At` and the envelope Laplacian `DeltaMAt` for the metric
`M⁻¹ M⁻ᵀ`. -/
theorem LaplacianLiftStatement.proof : LaplacianLiftStatement := by
  intro M Minv p N U Ψ t x hT hΨ
  obtain ⟨_, _, hU, hz⟩ := hT
  have hcd : ContDiffAt ℝ 2 Ψ (t, N * inner ℝ (covec Minv p) x, Minv x) :=
    hΨ.contDiffAt (hU.mem_nhds hz)
  have hd : DifferentiableAt ℝ (fderiv ℝ Ψ) (t, N * inner ℝ (covec Minv p) x, Minv x) :=
    (hcd.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hsym : IsSymmSndFDerivAt ℝ Ψ (t, N * inner ℝ (covec Minv p) x, Minv x) :=
    hcd.isSymmSndFDerivAt (by simp)
  have he : ∀ i : Fin 2, (EuclideanSpace.single i (1 : ℝ) : R2) = e i := fun i ↦ rfl
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [Fin.sum_univ_two, EuclideanSpace.basisFun_apply, he,
    TwoScale.LaplacianLiftStatement.iteratedFDeriv_two_natural N (covec Minv p) Minv U
      Ψ t x hU hz hΨ,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    TwoScale.LaplacianLiftStatement.lift_e_decomp]
  simp only [DeltaNMAt, D1At, DeltaMAt, kappaOf, dS, dA, Fin.sum_univ_two,
    TwoScale.LaplacianLiftStatement.dd_dd _ _ _ _ hd,
      TwoScale.LaplacianLiftStatement.metricC_apply_e, normSq_coord]
  simp only [TwoScale.LaplacianLiftStatement.metricC_apply_covec]
  simp only [map_add, map_smul, add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  simp only [hsym.eq CascadeClasses.Ltr.s.vec (dirA (e 0)),
      hsym.eq CascadeClasses.Ltr.s.vec (dirA (e 1)),
    hsym.eq (dirA (e 1)) (dirA (e 0))]
  ring

end AffineCore.TwoScale
