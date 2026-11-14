/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Regularity.RawCongr
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Evolution.MemberRuns.SolvesStage

/-!
# Two members of the family

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `members_close_overTilt_aux_lipD`: On a compact box of parameters, both partial derivatives of the
  flat over-tilt control are Lipschitz in the hump length `D` with one constant `KP`.
* `members_close_overTilt_aux_lipT`: A function on `[a, b]` whose derivative on `(a, b)` is bounded
  by `C` is `C`-Lipschitz on `[a, b]`.
-/

public section

noncomputable section
open Real Set Filter Topology Metric
open scoped ContDiff
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer

/-- On a compact box of parameters, both partial derivatives of the flat over-tilt control are
Lipschitz in the hump length `D` with one constant `KP`. -/
theorem members_close_overTilt_aux_lipD (ψlo ψhi σlo σhi Dlo Dhi ulo uhi Clo Chi : ℝ)
    (hψlo : 0 < ψlo) (hψhi : ψhi ≤ 1)
    (hDlo : 0 < Dlo) (hClo : 0 < Clo) :
    ∃ KP : ℝ, 0 ≤ KP ∧ ∀ ψ₀ ∈ Icc ψlo ψhi, ∀ σv ∈ Icc σlo σhi, ∀ D ∈ Icc Dlo Dhi,
      ∀ D' ∈ Icc Dlo Dhi,
      ∀ u ∈ Icc ulo uhi, ∀ C ∈ Icc Clo Chi,
      |deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D x C) u -
          deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D' x C) u| ≤
        KP * |D - D'| ∧
      |deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D u x) C -
          deriv (fun x ↦ ReducedSystem.flatOverTiltControl ψ₀ σv D' u x) C| ≤
        KP * |D - D'| := by
  have hΩ := flatOverTiltControl_box_bounds_aux_open
  have hG := flatOverTiltControl_contDiffOn5
  have hK :
      IsCompact (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)))
  have hKc :
      Convex ℝ (Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi)))) :=
    (convex_Icc _ _).prod ((convex_Icc _ _).prod
      ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))))
  have hcos : ∀ x ∈ Icc ψlo ψhi, Real.cos x ≠ 0 := fun x hx ↦
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hx.1],
      by linarith [Real.pi_gt_three, hx.2]⟩).ne'
  have hKΩ : Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) ⊆
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
        fun w hw ↦
    ⟨(hψlo.trans_le hw.1.1).ne', hcos w.1 hw.1, (hDlo.trans_le hw.2.2.1.1).ne',
      (hClo.trans_le hw.2.2.2.2.1).ne'⟩
  have hGu : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 1, 0) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  have hGC : ContDiffOn ℝ ∞ (fun w ↦ fderiv ℝ (fun w : ℝ × ℝ × ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w ((0, 0, 0, 0, 1) :
        ℝ × ℝ × ℝ × ℝ × ℝ))
      {w : ℝ × ℝ × ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ Real.cos w.1 ≠ 0 ∧ w.2.2.1 ≠ 0 ∧ w.2.2.2.2 ≠ 0} :=
    (hG.fderiv_of_isOpen hΩ (by simp)).clm_apply contDiffOn_const
  obtain ⟨B₁, L₁, _, hL₁0, -, hL₁⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGu.of_le (by simp)) hK hKc hKΩ
  obtain ⟨B₂, L₂, _, hL₂0, -, hL₂⟩ :=
    flatOverTiltControl_box_bounds_aux hΩ (hGC.of_le (by simp)) hK hKc hKΩ
  refine ⟨max L₁ L₂, by positivity, ?_⟩
  intro ψ₀ hψ σv hσ D hD D' hD' u hu C hC
  have hw : ((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD, hu, hC⟩
  have hw' : ((ψ₀, σv, D', u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) ∈
      Icc ψlo ψhi ×ˢ (Icc σlo σhi ×ˢ (Icc Dlo Dhi ×ˢ (Icc ulo uhi ×ˢ Icc Clo Chi))) :=
        ⟨hψ, hσ, hD', hu, hC⟩
  have hψne : ψ₀ ≠ 0 := (hψlo.trans_le hψ.1).ne'
  have hCne : C ≠ 0 := (hClo.trans_le hC.1).ne'
  obtain ⟨su, sC⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) (hDlo.trans_le hD.1).ne' hCne
  obtain ⟨su', sC'⟩ := flatOverTiltControl_deriv_slices5 (σv := σv)
      (u := u) hψne (hcos ψ₀ hψ) (hDlo.trans_le hD'.1).ne' hCne
  have hn : ‖((ψ₀, σv, D, u, C) : ℝ × ℝ × ℝ × ℝ × ℝ) - (ψ₀, σv, D', u, C)‖ ≤ |D - D'| := by norm_num
  have h0 : 0 ≤ |D - D'| := abs_nonneg _
  constructor
  · rw [su, su']
    exact (hL₁ _ hw _ hw').trans
        ((mul_le_mul_of_nonneg_left hn hL₁0).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) h0))
  · rw [sC, sC']
    exact (hL₂ _ hw _ hw').trans
        ((mul_le_mul_of_nonneg_left hn hL₂0).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) h0))

/-- A function on `[a, b]` whose derivative on `(a, b)` is bounded by `C` is `C`-Lipschitz on
`[a, b]`. -/
theorem members_close_overTilt_aux_lipT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : ℝ → E}
    {a b C : ℝ} (hcont : ContinuousOn f (Icc a b)) (hder : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Ioo a b, ‖f' x‖ ≤ C) : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ‖f x - f y‖ ≤
      C * |x - y| := by
  have key : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, ‖f x - f y‖ ≤ C * |x - y| := by
    intro x hx y hy
    have h := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hder z hz).hasDerivWithinAt) hbd hy hx
    rwa [Real.norm_eq_abs] at h
  rcases lt_or_ge a b with hab | hab
  swap
  · intro x hx y hy
    have hxy : x = y := le_antisymm (hx.2.trans (hab.trans hy.1)) (hy.2.trans (hab.trans hx.1))
    rw [hxy, sub_self, norm_zero, sub_self, abs_zero, mul_zero]
  have hcl : closure (Ioo a b) = Icc a b := closure_Ioo hab.ne
  have step : ∀ y ∈ Ioo a b, ∀ x ∈ Icc a b, ‖f x - f y‖ ≤ C * |x - y| := by
    intro y hy x hx
    have hxc : x ∈ closure (Ioo a b) := by rw [hcl]; exact hx
    refine ContinuousWithinAt.closure_le hxc ?_ ?_ (fun x' hx' ↦ key x' hx' y hy)
    · exact (((hcont x hx).mono Ioo_subset_Icc_self).sub continuousWithinAt_const).norm
    · exact (continuous_const.mul
          (continuous_abs.comp (continuous_id.sub continuous_const))).continuousWithinAt
  intro x hx y hy
  have hyc : y ∈ closure (Ioo a b) := by rw [hcl]; exact hy
  refine ContinuousWithinAt.closure_le hyc ?_ ?_ (fun y' hy' ↦ step y' hy' x hx)
  · exact (continuousWithinAt_const.sub ((hcont y hy).mono Ioo_subset_Icc_self)).norm
  · exact (continuous_const.mul
        (continuous_abs.comp (continuous_const.sub continuous_id))).continuousWithinAt

end Tower
end Evolution
end BoussinesqBlowup
