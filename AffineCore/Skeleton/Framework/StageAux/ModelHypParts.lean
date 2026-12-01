/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Skeleton.Statement.StageAnalysis.SteerModel

/-!
# Assembling the steer model hypothesis

Monotonicity of the coefficient boxes and steer data of a steer model in their tolerance, and
`modelHyp_of_parts`, which builds `ModelHyp` from the reduced equations, the coefficient boxes, the
steer data, the kick bound `mu ≤ cLam` and the steer envelope.
-/

public section

noncomputable section

open Set

namespace AffineCore
namespace Skeleton
namespace StageAux
namespace ModelHypParts

open AffineCore.StageAnalysis

/-- Coefficient boxes with tolerance `δ₁` hold with every larger tolerance. -/
theorem coeffBoxes_mono {M : SteerSystem} {δ₁ δ₂ : ℝ} (h : M.CoeffBoxes δ₁) (hδ : δ₁ ≤ δ₂) :
    M.CoeffBoxes δ₂ := by
  obtain ⟨h4, hall⟩ := h
  refine ⟨h4.trans hδ, fun τ hτ ↦ ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hall τ hτ
  exact ⟨a1.trans hδ, a2.trans hδ, a3.trans hδ, a4.trans hδ, a5.trans hδ, a6.trans hδ, a7.trans hδ⟩

/-- Steer data with tolerance `δ₁` hold with every larger tolerance. -/
theorem steerData_mono {M : SteerSystem} {δ₁ δ₂ : ℝ} (h : M.SteerData δ₁) (hδ : δ₁ ≤ δ₂) :
    M.SteerData δ₂ := by
  obtain ⟨h0, h1, h2, h3, hL, hLδ, hμ, ht0, ht1⟩ := h
  exact ⟨h0, h1.trans hδ, h2.trans hδ, h3.trans hδ, hL, hLδ.trans hδ, hμ, ht0, ht1⟩

/-- The model hypothesis with tolerance `δ` follows from the reduced equations, coefficient boxes
and steer data within `δ`, the bound `mu ≤ cLam` and the steer envelope. -/
theorem modelHyp_of_parts {M : SteerSystem} {pr : SteerProfiles} {cLam δc δd δ : ℝ}
    (hEq : M.ReducedEqs pr) (hC : M.CoeffBoxes δc) (hD : M.SteerData δd) (hμ : M.mu ≤ cLam)
    (hEnv : M.SteerEnvelope cLam) (hc : δc ≤ δ) (hd : δd ≤ δ) : M.ModelHyp pr cLam δ :=
  ⟨hEq, coeffBoxes_mono hC hc, steerData_mono hD hd, hμ, hEnv⟩

end ModelHypParts
end StageAux
end Skeleton
end AffineCore
