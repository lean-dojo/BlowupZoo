/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import AffineCore.Design.Statement.StageAnalysis
import AffineCore.Design.Proofs.DesignParams.CompatibleInhabited

/-!
# A compatible design for every datum

We prove `DesignForInhabited` from the witness of `CompatibleInhabited` by rescaling. Given `A₀ ≥ 1`
and a radial cutoff `χ₀`, take the compatible pair of the witness, a radius `R` whose ball holds the
support of `χ₀`, `R₀ = max(P.R0, R)` and `c = (R₀ + 1)/(P.R0 + 1)`. The new design has amplitude
`A₀`, cutoff `χ₀`, radius `R₀`, profile `c^2 H(x/c)` and support radius `c R_H + 1`. No clause of
`Compatible` mentions these fields, so the windows stay as they are.
-/

public section

open BoussinesqBlowup Set

namespace AffineCore.DesignParams

/-- For every `A₀ ≥ 1` and radial cutoff `χ₀` there is an admissible design with that datum and
valid windows compatible with it, rescaled from the witness of `CompatibleInhabited`. -/
theorem DesignForInhabited.proof : DesignForInhabited := by
  intro A₀ hA χ₀ hχ
  obtain ⟨P, W, hP, hW, hC⟩ := CompatibleInhabited.proof
  obtain ⟨R, hR⟩ := (hχ.2.1 : IsCompact (tsupport χ₀)).isBounded.subset_ball 0
  set R₀ : ℝ := max P.R0 R
  set c : ℝ := (R₀ + 1) / (P.R0 + 1) with hc
  have hR0P : 0 < P.R0 + 1 := by linarith [hP.two_lt_R0]
  have hR0n : 0 < R₀ + 1 := by
    have : P.R0 ≤ R₀ := le_max_left _ _
    linarith [hP.two_lt_R0]
  have hcpos : 0 < c := div_pos hR0n hR0P
  let P' : DesignParams :=
    { P with
      A0 := A₀, chi0 := χ₀, R0 := R₀, RH := c * P.RH + 1
      H := fun x ↦ c ^ 2 * P.H (c⁻¹ • x) }
  refine ⟨P', W, ?_, rfl, rfl, hW, ?_⟩
  · exact
      { hP with
        one_le_A0 := hA
        chi0_cutoff := hχ
        two_lt_R0 := lt_of_lt_of_le hP.two_lt_R0 (le_max_left _ _)
        chi0_support := hR.trans (Metric.ball_subset_ball (le_max_right _ _))
        H_smooth := contDiff_const.mul (hP.H_smooth.comp (contDiff_const_smul c⁻¹))
        H_radial := fun x y hxy ↦
          congrArg (fun r ↦ c ^ 2 * r) (hP.H_radial _ _ (by rw [norm_smul, norm_smul, hxy]))
        H_core := fun x hx ↦ by
          have hn : ‖c⁻¹ • x‖ = c⁻¹ * ‖x‖ := by
            rw [norm_smul, norm_inv, Real.norm_of_nonneg hcpos.le]
          have hlt : ‖c⁻¹ • x‖ < P.R0 + 1 := by
            rw [hn, inv_mul_lt_iff₀ hcpos, hc, div_mul_cancel₀ _ hR0P.ne']
            exact hx
          change c ^ 2 * P.H (c⁻¹ • x) = ‖x‖ ^ 2 / 2
          rw [hP.H_core _ hlt, hn]
          field_simp
        H_support := by
          change tsupport (fun x ↦ c ^ 2 * P.H (c⁻¹ • x)) ⊆ Metric.ball (0 : R2) (c * P.RH + 1)
          refine (closure_minimal (t := Metric.closedBall (0 : R2) (c * P.RH)) ?_
            Metric.isClosed_closedBall).trans (Metric.closedBall_subset_ball (by linarith))
          intro x hx
          have hx' : P.H (c⁻¹ • x) ≠ 0 := fun h ↦ hx (by simp [h])
          have hmem : c⁻¹ • x ∈ Metric.ball (0 : R2) P.RH :=
            hP.H_support (subset_tsupport _ hx')
          rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_inv,
            Real.norm_of_nonneg hcpos.le, inv_mul_lt_iff₀ hcpos] at hmem
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hmem.le }
  · exact ⟨hC.vbar_lt_cLam, hC.Lambda1_ge, hC.sStar_le, hC.zPlus_le, hC.Cphi_gt, hC.CWall_gt,
      hC.cv_gt, hC.COmHat_gt, hC.Cst_gt, hC.Ch_gt⟩

end AffineCore.DesignParams
