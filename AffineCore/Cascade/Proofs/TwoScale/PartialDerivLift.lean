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
# Lemma 2.3, part Xi: spatial derivatives in natural coordinates

The partial derivative `∂_i` of a lift `y ↦ Φ (t, N ⟪M⁻ᵀ p, y⟫, M⁻¹ y)` is the lift of `XiAt`, the
phase term `N (M⁻ᵀ p)_i ∂_S Φ` plus the envelope term `∑ₖ (M⁻¹ e_i)ₖ ∂_{A k} Φ`. The proof is the
chain rule `fderiv_natural_apply` of part I1.
-/

public section

namespace AffineCore.TwoScale

open BoussinesqBlowup

/-- Lemma 2.3 (Xi). Under `TransferData` and for `Φ` of class `C^1` near the natural point, `∂_i` of
the lift at `x` equals `XiAt N M⁻¹ p i Φ` at the natural point. -/
theorem PartialDerivLiftStatement.proof : PartialDerivLiftStatement := by
  intro M Minv p N U Φ t x i hT hΦ
  obtain ⟨_, _, hU, hz⟩ := hT
  unfold pd XiAt eTilde
  rw [TwoScale.MaterialDerivLiftStatement.fderiv_natural_apply N (covec Minv p) Minv U
      Φ t x (e i) hU hz hΦ]
  have hi : inner ℝ (covec Minv p) (e i) = covec Minv p i := by
    unfold e
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [hi]

end AffineCore.TwoScale
