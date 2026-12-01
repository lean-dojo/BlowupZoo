/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.TwoScale
import AffineCore.Skeleton.Proofs.TwoScale.MaterialDerivLift

/-!
# Lemma 2.3, part I5: advection of a fixed gradient in natural coordinates

For a fixed vector `G`, the pairing `⟪∇^⊥ ψ, G⟫` of the rotated gradient of a lift with `G` is
`N ⟪(M⁻ᵀ p)^⊥, G⟫ ∂_S Ψ` plus an envelope term built from `Mᵀ G` (`VelocityLiftStatement.proof`).
This is the term in which a layer's velocity meets the gradient of the background temperature.
-/

public section

namespace AffineCore.TwoScale

open BoussinesqBlowup

namespace VelocityLiftStatement

/-- Coordinate `j` of `Mᵀ G` is `G₀ M(e_j)₀ + G₁ M(e_j)₁`. -/
private theorem transpose_apply (M : Mat2) (G : R2) (j : Fin 2) :
    Mat2.transpose M G j = G 0 * M (e j) 0 + G 1 * M (e j) 1 :=
  Mat2.adjoint_coord M G j

/-- For a two-sided inverse of a matrix of determinant one, the entries of `M⁻¹` are those of the
adjugate of `M`: `(M⁻¹)₀₀ = M₁₁`, `(M⁻¹)₀₁ = -M₀₁`, `(M⁻¹)₁₀ = -M₁₀` and `(M⁻¹)₁₁ = M₀₀`, written
through the columns `M (e j)`. -/
private theorem inv_entries (M Minv : Mat2) (h : IsTwoSidedInv M Minv) (hdet : Mat2.det M = 1) :
    Minv (e 0) 0 = M (e 1) 1 ∧ Minv (e 1) 0 = -(M (e 1) 0) ∧
      Minv (e 0) 1 = -(M (e 0) 1) ∧ Minv (e 1) 1 = M (e 0) 0 := by
  have hik : ∀ i k : Fin 2,
      M (e 0) i * Minv (e k) 0 + M (e 1) i * Minv (e k) 1 = (e k : R2) i := by
    intro i k
    have h2 := congrArg (fun T : Mat2 ↦ T (e k) i) h.2
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, one_apply_eq_self] at h2
    rw [Mat2.apply_coord] at h2
    exact h2
  have h00 := hik 0 0
  have h10 := hik 1 0
  have h01 := hik 0 1
  have h11 := hik 1 1
  norm_num [Mat2.e_apply] at h00 h10 h01 h11
  have hd : M (e 0) 0 * M (e 1) 1 - M (e 1) 0 * M (e 0) 1 = 1 := hdet
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination M (e 1) 1 * h00 - M (e 1) 0 * h10 - Minv (e 0) 0 * hd
  · linear_combination M (e 1) 1 * h01 - M (e 1) 0 * h11 - Minv (e 1) 0 * hd
  · linear_combination M (e 0) 0 * h10 - M (e 0) 1 * h00 - Minv (e 0) 1 * hd
  · linear_combination M (e 0) 0 * h11 - M (e 0) 1 * h01 - Minv (e 1) 1 * hd

end VelocityLiftStatement

/-- Lemma 2.3 (I5). Under `TransferData` and for `Ψ` of class `C^1`, `⟪∇^⊥ ψ, G⟫` of the lift equals
`N ⟪(M⁻ᵀ p)^⊥, G⟫ ∂_S Ψ - ∂_{A 1} Ψ (Mᵀ G)₀ + ∂_{A 0} Ψ (Mᵀ G)₁` at the natural point. -/
theorem VelocityLiftStatement.proof : VelocityLiftStatement := by
  intro M Minv p N U G Ψ t x hT hΨ
  obtain ⟨hinv, hdet, hU, hz⟩ := hT
  obtain ⟨h00, h01, h10, h11⟩ := TwoScale.VelocityLiftStatement.inv_entries M Minv hinv hdet
  simp only [perpGrad, pd,
    TwoScale.MaterialDerivLiftStatement.fderiv_natural_apply N (covec Minv p) Minv U Ψ
      t x _ hU hz hΨ,
    _root_.BoussinesqBlowup.inner_e_right, Fin.sum_univ_two]
  rw [inner_coord, (BoussinesqBlowup.e_comb_apply _ _).1,
    (BoussinesqBlowup.e_comb_apply _ _).2, inner_coord (Mat2.perp _) G,
    (Mat2.perp_coord _).1, (Mat2.perp_coord _).2]
  simp only [gTilde, TwoScale.VelocityLiftStatement.transpose_apply]
  rw [h00, h01, h10, h11]
  ring

end AffineCore.TwoScale
