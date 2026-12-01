/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Elementary
import BoussinesqBlowup.Layer.Regularity.RecipeTimeSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Evolution.StageLaws.StageLaw.Phases

/-!
# Smoothness and regularity of the stage law

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `lawU_smooth_aux_Psi_eq`: For a nonzero coefficient the tilt profile has the single formula
  `ψ₀ (H(s) - 1) + ψ₀ P(s - sv, C)`, valid on both sides of the crossing.
* `lawU_smooth_aux_Psi_smooth`: The single formula for the tilt profile is smooth where the
  coefficient is nonzero.
* `lawU_smooth_aux_slices`: The partial derivatives `dPsiS` and `dPsiC` are slices of the derivative
  of the single formula for the tilt profile.
* `lawU_smooth_aux_frameE2`: The frame vector `e₂(ψ)` is smooth in `ψ`.
* `lawU_reg_aux_partials`: For a positive coefficient the partial derivatives of the tilt profile
  are `ψ₀ H'(s) + ψ₀ dPu` in slow time and `ψ₀ dPC` in the coefficient.
* `dPu_dPC_zero_of_pos`: Both partials of the flat overtilt control vanish at `u = 0` for a positive
  child coefficient.
* `sv_ge_one_of_excursion`: A crossing slow time of a flat excursion is at least one, given its
  excursion witnesses.
* `local_step_aux_cut`: Cutting at the first zero.
* `local_step_repack_aux_fakeExc`: For `0 < ψ₀ ≤ 1` and `X ≤ 1` there is an excursion of the flat
  scheme starting from coefficient `X ψ₀` and phase `0`.
* `local_step_repack_aux_flatStep_deriv`: The flat step has zero derivative at nonpositive slow
  times.
* `local_step_repack_man_crossed_aux_agree`: Two runs that agree up to `t₀` after the manoeuvre has
  started have the same tilt size, slow clock, `Agrad`, `frakAman`, child coefficient and wave
  vectors there.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem

/-- For a nonzero coefficient the tilt profile has the single formula
`ψ₀ (H(s) - 1) + ψ₀ P(s - sv, C)`, valid on both sides of the crossing. -/
theorem lawU_smooth_aux_Psi_eq (pd : PhaseData) (hψ : 0 < pd.psi0)
    (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    {s C : ℝ} (hC : C ≠ 0) :
    PsiProf pd s C = pd.psi0 * (flatStep s - 1) + pd.psi0 * ReducedSystem.flatOverTiltControl
      pd.psi0 pd.sigv
      pd.D (s - svOf pd) C := by
  unfold PsiProf
  split_ifs with h
  · rw [lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC (sub_nonpos.2 h)]; ring
  · rw [not_le] at h
    rw [flatStep_of_one_le s (hsv.trans h.le)]; ring

/-- The single formula for the tilt profile is smooth where the coefficient is nonzero. -/
theorem lawU_smooth_aux_Psi_smooth (pd : PhaseData) (hD : pd.D ≠ 0) :
    ContDiffOn ℝ ∞ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2)
      {w : ℝ × ℝ | w.2 ≠ 0} := by
  have h1 : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1)) :=
    contDiff_const.mul ((flatStep_contDiff.comp contDiff_fst).sub contDiff_const)
  have hg : ContDiff ℝ ∞ (fun w : ℝ × ℝ ↦ ((pd.D, w.1 - svOf pd, w.2) : ℝ × ℝ × ℝ)) :=
    contDiff_const.prodMk ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  have h2 := (flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).comp hg.contDiffOn
    (fun w (hw : w ∈ {w : ℝ × ℝ | w.2 ≠ 0}) ↦ show ((pd.D, w.1 - svOf pd, w.2) : ℝ × ℝ × ℝ) ∈
      {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} from ⟨hD, hw⟩)
  exact h1.contDiffOn.add (contDiffOn_const.mul h2)

/-- The partial derivatives `dPsiS` and `dPsiC` are slices of the derivative of the single formula
for the tilt profile. -/
theorem lawU_smooth_aux_slices (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hC : 0 < C) :
    dPsiS pd s C = fderiv ℝ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2) (s,
        C) (1, 0) ∧
    dPsiC pd s C = fderiv ℝ (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2) (s,
        C) (0, 1) := by
  have hΩ : IsOpen {w : ℝ × ℝ | w.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have hw : ((s, C) : ℝ × ℝ) ∈ {w : ℝ × ℝ | w.2 ≠ 0} := hC.ne'
  have hfd :=
    (((lawU_smooth_aux_Psi_smooth pd hD).differentiableOn (by simp)) _ hw).differentiableAt
    (hΩ.mem_nhds hw) |>.hasFDerivAt
  constructor
  · have ha : HasDerivAt (fun s' : ℝ ↦ ((s', C) : ℝ × ℝ)) ((1, 0) : ℝ × ℝ) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s C)
    have h := (hfd.comp_hasDerivAt s ha).deriv
    unfold dPsiS
    rw [show (fun s' ↦ PsiProf pd s' C) = (fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd)
          w.2) ∘ fun s' : ℝ ↦
          ((s', C) : ℝ × ℝ) from
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC.ne']
    exact h
  · have ha : HasDerivAt (fun C' : ℝ ↦ ((s, C') : ℝ × ℝ)) ((0, 1) : ℝ × ℝ) C :=
      (hasDerivAt_const C s).prodMk (hasDerivAt_id C)
    have h := (hfd.comp_hasDerivAt C ha).deriv
    unfold dPsiC
    have hev : (fun C' ↦ PsiProf pd s C') =ᶠ[𝓝 C] ((fun w : ℝ × ℝ ↦ pd.psi0 * (flatStep w.1 - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd)
          w.2) ∘ fun C' : ℝ ↦
          ((s, C') : ℝ × ℝ)) :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC'
    rw [hev.deriv_eq]
    exact h

/-- The frame vector `e₂(ψ)` is smooth in `ψ`. -/
theorem lawU_smooth_aux_frameE2 : ContDiff ℝ ∞ (fun ψ : ℝ ↦ frameE2 ψ) := by
  unfold frameE2
  exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)

/-- For a positive coefficient the partial derivatives of the tilt profile are `ψ₀ H'(s) + ψ₀ dPu`
in slow time and `ψ₀ dPC` in the coefficient. -/
theorem lawU_reg_aux_partials (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hC : 0 < C) :
    dPsiS pd s C = pd.psi0 * deriv flatStep s + pd.psi0 * dPu pd (s - svOf pd) C ∧
    dPsiC pd s C = pd.psi0 * dPC pd (s - svOf pd) C := by
  have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
    (isOpen_ne_fun continuous_fst continuous_const).inter
      (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
  have hG := (flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).differentiableOn (by simp)
  have hdiff : ∀ u C', C' ≠ 0 → DifferentiableAt ℝ (fun w : ℝ × ℝ × ℝ ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv w.1 w.2.1 w.2.2) (pd.D, u,
        C') := fun u C' hC' ↦
    (hG _ ⟨hD, hC'⟩).differentiableAt (hΩ.mem_nhds ⟨hD, hC'⟩)
  have hPu : ∀ u, DifferentiableAt ℝ (fun u' ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) u := by
    intro u
    have ha : HasDerivAt (fun u' : ℝ ↦ ((pd.D, u', C) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) u :=
      (hasDerivAt_const u pd.D).prodMk ((hasDerivAt_id u).prodMk (hasDerivAt_const u C))
    exact ((hdiff u C hC.ne').hasFDerivAt.comp_hasDerivAt u ha).differentiableAt
  have hPC : DifferentiableAt ℝ (fun C' ↦
      ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C') C := by
    have ha : HasDerivAt (fun C' : ℝ ↦ ((pd.D, s - svOf pd, C') : ℝ × ℝ × ℝ))
        ((0, 0, 1) : ℝ × ℝ × ℝ) C :=
      (hasDerivAt_const C pd.D).prodMk ((hasDerivAt_const C _).prodMk (hasDerivAt_id C))
    exact ((hdiff _ C hC.ne').hasFDerivAt.comp_hasDerivAt C ha).differentiableAt
  constructor
  · unfold dPsiS dPu
    rw [show (fun s' ↦ PsiProf pd s' C) = fun s' ↦ pd.psi0 * (flatStep s' - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C from
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC.ne']
    have hH : HasDerivAt (fun s' ↦ pd.psi0 * (flatStep s' - 1)) (pd.psi0 * deriv flatStep s) s :=
      (((flatStep_contDiff.differentiable (by simp) s).hasDerivAt.sub_const 1).const_mul _)
    have hP : HasDerivAt (fun s' ↦
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C)
        (pd.psi0 * deriv (fun u' ↦
          ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) (s - svOf pd)) s :=
      ((hPu (s - svOf pd)).hasDerivAt.comp_sub_const s (svOf pd)).const_mul _
    exact (hH.add hP).deriv
  · unfold dPsiC dPC
    have hev : (fun C' ↦ PsiProf pd s C') =ᶠ[𝓝 C] fun C' ↦ pd.psi0 * (flatStep s - 1) +
        pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D (s - svOf pd) C' :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC'
    rw [hev.deriv_eq, deriv_const_add, deriv_const_mul _ hPC]

/-- Both partials of the flat overtilt control vanish at `u = 0` for a positive child coefficient.
-/
theorem dPu_dPC_zero_of_pos (pd : PhaseData) (hψ : 0 < pd.psi0) (hψ' : pd.psi0 < Real.pi / 2)
    (hD : pd.D ≠ 0) {C : ℝ} (hC : 0 < C) : dPu pd 0 C = 0 ∧ dPC pd 0 C = 0 := by
  constructor
  · unfold dPu
    have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
      (isOpen_ne_fun continuous_fst continuous_const).inter
        (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
    have hdiff : DifferentiableAt ℝ (fun u' ↦
        ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) 0 := by
      have hG := ((flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).differentiableOn (by simp))
        ((pd.D, (0 : ℝ), C) : ℝ × ℝ × ℝ) ⟨hD, hC.ne'⟩
      have ha : HasDerivAt (fun u' : ℝ ↦ ((pd.D, u', C) : ℝ × ℝ × ℝ)) ((0, 1, 0) : ℝ × ℝ × ℝ) 0 :=
        (hasDerivAt_const 0 pd.D).prodMk ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _))
      exact ((hG.differentiableAt (hΩ.mem_nhds ⟨hD, hC.ne'⟩)).hasFDerivAt.comp_hasDerivAt 0
          ha).differentiableAt
    have hleft : HasDerivWithinAt (fun u' ↦
        ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u' C) 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic 0) (1 : ℝ)).congr
        (fun u' hu' ↦ lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC.ne' hu')
        (lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC.ne' le_rfl)
    exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hdiff.hasDerivAt.hasDerivWithinAt hleft
  · unfold dPC
    have hev :
        (fun C' ↦ ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D 0 C') =ᶠ[𝓝 C] fun _ ↦
        (1 : ℝ) :=
      Filter.eventuallyEq_of_mem ((isOpen_ne_fun continuous_id continuous_const).mem_nhds hC.ne')
        fun C' hC' ↦ lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC' le_rfl
    rw [hev.deriv_eq, deriv_const]

/-- A crossing slow time of a flat excursion is at least one, given its excursion witnesses. -/
theorem sv_ge_one_of_excursion {κ : ℝ} {Pr : Profiles} (T' : Tower.TowerData κ Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme) (t₀ t₁ sv : ℝ) (hψ : 0 < T'.psi0 (k + 1))
    (hψ' : T'.psi0 (k + 1) < Real.pi / 2) (hϖ : 0 < T'.varpiS k) (hcr : Crossed T' k sv)
    (hsv' : T'.ofSlow k sv < t₁) (hlt : t₀ < T'.manStart (k + 1)) (htk : 0 ≤ t₀)
    (hψc : ContinuousOn T'.ψ (Icc 0 t₁)) (hCc : ContinuousOn (T'.childC k) (Icc t₀ t₁))
    (hexcl : T'.manStart (k + 1) ≤ t₁ → ∃ ψref pe C : ℝ → ℝ, ∃ SD : ℝ,
      ContinuousOn ψref (Icc (T'.manStart (k + 1)) t₁) ∧
      Tower.flatScheme.IsExcursion (T'.psi0 (k + 1)) c.D pe C SD ∧
      ∀ t' ∈ Icc (T'.manStart (k + 1)) t₁, C (T'.slow k t') = T'.childC k t' ∧
        T'.ψ t' = ψref t' + pe (T'.slow k t')) :
    1 ≤ sv := by
  by_contra hlt1
  push Not at hlt1
  have hD : 0 < c.D := c.pos
  set ψ₀ := T'.psi0 (k + 1)
  set ms := T'.manStart (k + 1) with hms_def
  set tx := T'.ofSlow k sv with htx
  obtain ⟨hsv0, hsvb, hsv1⟩ := hcr
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hofSlow_smono : ∀ s s', s < s' → T'.ofSlow k s < T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right h hϖ; linarith
  have hmstx : ms < tx := by grind
  have hms : ms ≤ t₁ := by linarith
  obtain ⟨ψref, pe, C, SD, hrefc, hexc, hC⟩ := hexcl hms
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧ (∀ s ∈ Ico 0 sv', overTilt ψ₀ (flatControl s) (C s) < 1) ∧
      overTilt ψ₀ (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = ψ₀ * flatRealizedControl ψ₀ σv c.D sv' C s) ∧ SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', -, hpe, -⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₁ → C s = T'.childC k (T'.ofSlow k s) := by grind
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hsvb sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsv'.le)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hsv0.le, h⟩
      rw [hCC sv hsv0.le hsv'.le] at a
      linarith [hsv1]
  subst hsv_eq
  set Cx := T'.childC k tx
  have hCx0 : Cx ≠ 0 := by
    intro h0'
    have := hsv1
    rw [h0'] at this
    simp [overTilt] at this
  let g : ℝ → ℝ := fun t ↦ T'.ψ t - ψref t
  have hgc : ContinuousWithinAt g (Icc ms t₁) tx :=
    ((hψc.mono (Icc_subset_Icc_left (by linarith))).sub hrefc) tx ⟨hmstx.le, hsv'.le⟩
  let hfun : ℝ → ℝ := fun t ↦ ψ₀ * flatOverTiltControl ψ₀ σv c.D (T'.slow k t - sv') (T'.childC k t)
  set T2 := min t₁ (T'.ofSlow k (sv' + c.D))
  have htxT2 : tx < T2 := lt_min hsv' (hofSlow_smono _ _ (by linarith))
  have heq : ∀ t ∈ Ioo tx T2, g t = hfun t := by
    intro t ht
    have ht1 : t ≤ t₁ := ht.2.le.trans (min_le_left _ _)
    have hmst : ms ≤ t := hmstx.le.trans ht.1.le
    have hslow_smono : ∀ a b, a < b → T'.slow k a < T'.slow k b := by
      intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
    have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
      intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
    have hs1 : sv' < T'.slow k t := by grind
    have hs2 : T'.slow k t ≤ sv' + c.D := by grind
    have hs0 : 0 ≤ T'.slow k t := by linarith
    have e1 := (hC t ⟨hmst, ht1⟩).2
    have e2 := hpe (T'.slow k t) hs0
    have e3 : C (T'.slow k t) = T'.childC k t := (hC t ⟨hmst, ht1⟩).1
    change T'.ψ t - ψref t = ψ₀ * flatOverTiltControl ψ₀ σv c.D (T'.slow k t - sv') (T'.childC k t)
    rw [e1, e2]
    unfold flatRealizedControl
    rw [ite_eq_right (not_le.mpr hs1), ite_eq_left hs2, e3]; ring
  have hgval : g tx = ψ₀ * flatStep sv' := by
    have e1 := (hC tx ⟨hmstx.le, hsv'.le⟩).2
    have e2 := hpe sv' hsv'0.le
    change T'.ψ tx - ψref tx = ψ₀ * flatStep sv'
    rw [e1, htx, hso, e2]
    unfold flatRealizedControl flatControl
    rw [ite_eq_left le_rfl]; ring
  have hsub : Ioo tx T2 ⊆ Icc ms t₁ :=
    fun t ht ↦ ⟨hmstx.le.trans ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hg_lim : Tendsto g (𝓝[Ioo tx T2] tx) (𝓝 (ψ₀ * flatStep sv')) := by
    rw [← hgval]; exact (hgc.mono hsub).tendsto
  have hCcont : ContinuousWithinAt (T'.childC k) (Icc t₀ t₁) tx := hCc tx ⟨by linarith, hsv'.le⟩
  have hslowc : Continuous (T'.slow k) := by
    have : T'.slow k = fun u ↦ T'.varpiS k * (u - ms) := funext hslow_eq
    rw [this]; fun_prop
  have hbeta : Continuous (fun p : ℝ × ℝ ↦ flatBeta ψ₀ σv c.D p.1 p.2) := by
    unfold flatBeta flatHump bProfile
    have hH := flatStep_contDiff.continuous
    fun_prop
  have harc : ContinuousAt (fun p : ℝ × ℝ ↦
      ψ₀ * flatOverTiltControl ψ₀ σv c.D p.1 p.2) (0, Cx) := by
    unfold flatOverTiltControl
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ p.2) (0, Cx) := continuousAt_snd
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2) (0, Cx) :=
      (continuous_const.mul hbeta).continuousAt
    have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2 / p.2) (0, Cx) :=
      h1.div h2 hCx0
    have h4 : ContinuousAt (fun p : ℝ × ℝ ↦
        Real.arctan (ψ₀ * flatBeta ψ₀ σv c.D p.1 p.2 / p.2)) (0, Cx) :=
      Real.continuous_arctan.continuousAt.comp h3
    exact continuousAt_const.mul (h4.div_const _)
  have hinner : Tendsto (fun t ↦ (T'.slow k t - sv', T'.childC k t)) (𝓝[Ioo tx T2] tx)
      (𝓝 (0, Cx)) := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · have : T'.slow k tx - sv' = 0 := by rw [htx, hso]; ring
      rw [← this]
      exact ((hslowc.sub continuous_const).tendsto tx).mono_left nhdsWithin_le_nhds
    · exact (hCcont.mono (fun t ht ↦ ⟨by linarith [hsub ht |>.1], (hsub ht).2⟩)).tendsto
  have hPD := lawU_smooth_aux_PD_nonpos ψ₀ σv c.D 0 Cx hψ hψ' hCx0 le_rfl
  have hh_lim : Tendsto hfun (𝓝[Ioo tx T2] tx) (𝓝 (ψ₀ * 1)) := by
    have := harc.tendsto.comp hinner
    rw [hPD] at this
    exact this
  have : (𝓝[Ioo tx T2] tx).NeBot := left_nhdsWithin_Ioo_neBot htxT2
  have hcongr : g =ᶠ[𝓝[Ioo tx T2] tx] hfun :=
    eventually_nhdsWithin_of_forall fun t ht ↦ heq t ht
  have hlim := tendsto_nhds_unique (hg_lim.congr' hcongr) hh_lim
  have hstep : flatStep sv' = 1 := by grind
  have hlt : flatStep sv' < 1 := by
    have hsym := flatStep_symm sv'
    have hpos : 0 < flatStep (1 - sv') := flatOverTiltField_lipschitz_step_pos_aux (by linarith)
    linarith
  linarith

/-- Cutting at the first zero. A continuous `g` with `g(t₀) < 0` on `[t₀, t₀ + η]` stays negative on
`[t₀, t₀ + δ')` for some `δ' ∈ (0, η]`, with either `δ' = η` or `g(t₀ + δ') = 0`. -/
theorem local_step_aux_cut (t₀ η : ℝ) (hη : 0 < η) (g : ℝ → ℝ)
    (hg : ContinuousOn g (Icc t₀ (t₀ + η)))
    (hg0 : g t₀ < 0) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ η ∧ (∀ t ∈ Ico t₀ (t₀ + δ'), g t < 0) ∧
    (δ' = η ∧ g (t₀ + η) < 0 ∨ g (t₀ + δ') = 0) := by
  by_cases hZ : ∀ t ∈ Icc t₀ (t₀ + η), g t < 0
  · exact ⟨η, hη, le_rfl, fun t ht ↦ hZ t ⟨ht.1, ht.2.le⟩, Or.inl ⟨rfl, hZ _ ⟨by linarith, le_rfl⟩⟩⟩
  · push Not at hZ
    obtain ⟨t₁, ht₁, hgt₁⟩ := hZ
    obtain ⟨Z, hZdef⟩ : ∃ Z : Set ℝ, Z = {t | t ∈ Icc t₀ (t₀ + η) ∧ 0 ≤ g t} := ⟨_, rfl⟩
    have hZne : Z.Nonempty := ⟨t₁, by rw [hZdef]; exact ⟨ht₁, hgt₁⟩⟩
    have hZbdd : BddBelow Z := ⟨t₀, fun t ht ↦ by rw [hZdef] at ht; exact ht.1.1⟩
    have hZcl : IsClosed Z := by
      have : Z = Icc t₀ (t₀ + η) ∩ g ⁻¹' (Ici 0) := by grind
      rw [this]
      exact hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨ts, hts⟩ : ∃ ts : ℝ, ts = sInf Z := ⟨_, rfl⟩
    have hts_mem : ts ∈ Z := hts ▸ hZcl.csInf_mem hZne hZbdd
    have hts_le : ∀ t ∈ Z, ts ≤ t := fun t ht ↦ hts ▸ csInf_le hZbdd ht
    have hts_mem' : ts ∈ Icc t₀ (t₀ + η) ∧ 0 ≤ g ts := by rw [hZdef] at hts_mem; exact hts_mem
    have hts_gt : t₀ < ts := by grind
    have hneg : ∀ t ∈ Ico t₀ ts, g t < 0 := by
      intro t ht
      by_contra hcon
      push Not at hcon
      have hmem : t ∈ Z := by rw [hZdef]; exact ⟨⟨ht.1, ht.2.le.trans hts_mem'.1.2⟩, hcon⟩
      exact absurd (hts_le t hmem) (not_le.mpr ht.2)
    have hle0 : g ts ≤ 0 := by
      have hsub : Ico t₀ ts ⊆ Icc t₀ (t₀ + η) := fun t ht ↦ ⟨ht.1, ht.2.le.trans hts_mem'.1.2⟩
      have hcts : ContinuousWithinAt g (Ico t₀ ts) ts := (hg ts hts_mem'.1).mono hsub
      have hmemcl : ts ∈ closure (Ico t₀ ts) := by
        rw [closure_Ico hts_gt.ne]; exact ⟨hts_gt.le, le_rfl⟩
      have : (𝓝[Ico t₀ ts] ts).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmemcl
      exact le_of_tendsto hcts.tendsto (eventually_nhdsWithin_of_forall fun y hy ↦ (hneg y hy).le)
    refine ⟨ts - t₀, by linarith, by linarith [hts_mem'.1.2], ?_, Or.inr ?_⟩
    · intro t ht
      exact hneg t ⟨ht.1, by linarith [ht.2]⟩
    · have : t₀ + (ts - t₀) = ts := by ring
      rw [this]
      exact le_antisymm hle0 hts_mem'.2

/-- For `0 < ψ₀ ≤ 1` and `X ≤ 1` there is an excursion of the flat scheme starting from coefficient
`X ψ₀` and phase `0`. -/
theorem local_step_repack_aux_fakeExc (ψ₀ X D : ℝ) (hψ : 0 < ψ₀) (hψ1 : ψ₀ ≤ 1) (hX1 : X ≤ 1) :
    ∃ pe C : ℝ → ℝ, ∃ SD : ℝ, Tower.flatScheme.IsExcursion ψ₀ D pe C SD ∧
    C 0 = X * ψ₀ ∧ pe 0 = 0 := by
  have htan : 0 < Real.tan ψ₀ :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ (by linarith [Real.pi_gt_three])
  set C : ℝ → ℝ := fun s ↦ X * ψ₀ * (1 - flatStep s) + max (s - 1) 0 * (ψ₀ / Real.tan ψ₀) with hC
  set pe : ℝ → ℝ := fun s ↦ ψ₀ * flatRealizedControl ψ₀ 1 D 2 C s with hpe
  have hcoast : ∀ s, 1 ≤ s → overTilt ψ₀ (flatControl s) (C s) = s - 1 := by
    intro s hs
    simp only [overTilt, flatControl, hC, flatStep_of_one_le s hs, max_eq_left (sub_nonneg.2 hs),
        sub_self, mul_zero,
      zero_add, mul_one]
    field_simp
  have hramp : ∀ s, s < 1 → overTilt ψ₀ (flatControl s) (C s) < 1 := by
    intro s hs
    have hH : flatStep s ∈ Icc (0 : ℝ) 1 := by
      have hm := flatStep_monotone.1
      refine ⟨?_, ?_⟩
      · have h := hm (min_le_left s 0); rwa [flatStep_of_nonpos _ (min_le_right s 0)] at h
      · have h := hm (le_max_left s 1); rwa [flatStep_of_one_le _ (le_max_right s 1)] at h
    simp only [overTilt, flatControl, hC, max_eq_right (sub_nonpos.2 hs.le), zero_mul, add_zero]
    have hy0 : 0 ≤ ψ₀ * flatStep s := mul_nonneg hψ.le hH.1
    have hy1 : ψ₀ * flatStep s ≤ 1 := by nlinarith [hH.2]
    have ht := tan_le_two_mul hy0 hy1
    have htn : 0 ≤ Real.tan (ψ₀ * flatStep s) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hy0 (by linarith [Real.pi_gt_three])
    rw [show X * ψ₀ * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s) / ψ₀ =
        X * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s) by
      field_simp]
    have h1X : X * (1 - flatStep s) ≤ 1 * (1 - flatStep s) := by gcongr; linarith [hH.2]
    calc X * (1 - flatStep s) * Real.tan (ψ₀ * flatStep s)
        ≤ 1 * (1 - flatStep s) * (2 * (ψ₀ * flatStep s)) :=
          mul_le_mul h1X ht htn (mul_nonneg zero_le_one (by linarith [hH.2]))
      _ = 2 * ψ₀ * (flatStep s * (1 - flatStep s)) := by ring
      _ ≤ 2 * 1 * (1 / 4) := by
          gcongr
          · nlinarith [hH.1, hH.2]
          · nlinarith [hH.1, hH.2, sq_nonneg (flatStep s - 1 / 2)]
      _ < 1 := by norm_num
  refine ⟨pe, C, 2 + D, ⟨2, 1, by norm_num, fun s hs ↦ ?_, by rw [hcoast 2 (by norm_num)]; norm_num,
      ?_, fun s _ ↦ rfl, rfl⟩,
    ?_, ?_⟩
  · by_cases h1 : s < 1
    · exact hramp s h1
    · rw [hcoast s (not_lt.1 h1)]; linarith [hs.2]
  · have hev : (fun s ↦ overTilt ψ₀ (flatControl s) (C s)) =ᶠ[𝓝 2] fun s ↦ s - 1 :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)) fun s hs ↦
        hcoast s (le_of_lt hs)
    exact (((hasDerivAt_id (2 : ℝ)).sub_const 1).congr_of_eventuallyEq hev).hasDerivWithinAt
  · simp [hC, flatStep_of_nonpos 0 le_rfl]
  · simp [hpe, flatRealizedControl, flatControl, flatStep_of_nonpos 0 le_rfl]

/-- The flat step has zero derivative at nonpositive slow times. -/
theorem local_step_repack_aux_flatStep_deriv (s : ℝ) (hs : s ≤ 0) : deriv flatStep s = 0 := by
  rcases eq_or_lt_of_le hs with rfl | hlt
  · have := (flatStep_iteratedDeriv_endpoints 1 le_rfl).1
    rwa [iteratedDeriv_one] at this
  · rw [Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy ↦
      (flatStep_of_nonpos y (le_of_lt hy)).trans (flatStep_of_nonpos s hs).symm)]
    exact deriv_const s _

/-- Two runs that agree up to `t₀` after the manoeuvre has started have the same tilt size, slow
clock, `Agrad`, `frakAman`, child coefficient and wave vectors there. -/
theorem local_step_repack_man_crossed_aux_agree {κ : ℝ} {Pr : Profiles}
    (T'' T' : Tower.TowerData κ Pr)
    (k : ℕ) (t₀ : ℝ)
    (hag : Tower.RunsAgreeUpTo T'' T' k t₀) (hPk1 : T''.P (k + 1) = T'.P (k + 1))
    (hP : ∀ m, m ≤ k → T''.P m = T'.P m)
    (hbase : T''.base = T'.base) (ht : ∀ m, m ≤ k → T''.t m = T'.t m)
    (hms : T''.manStart (k + 1) = T'.manStart (k + 1))
    (hera : T'.t (k - 1) ≤ T'.t k) (hwin : T'.t k ≤ T'.manStart (k + 1))
    (hB : T'.manStart (k + 1) ≤ t₀) :
    T''.psi0 (k + 1) = T'.psi0 (k + 1) ∧
    (∀ u ∈ Icc (T'.t (k - 1)) t₀, T''.Agrad k u = T'.Agrad k u) ∧
      T''.varpiS k = T'.varpiS k ∧ T''.slow k = T'.slow k ∧ T''.ofSlow k = T'.ofSlow k ∧
      T''.frakAman k = T'.frakAman k ∧ (∀ u ∈ Icc (T'.t k) t₀, T''.childC k u = T'.childC k u) ∧
      (∀ u ∈ Icc (T'.t k) t₀, T''.xiN (k + 1) u = T'.xiN (k + 1) u ∧ T''.xiN k u = T'.xiN k u) := by
  obtain ⟨hψ, -, hkin, -⟩ := hag
  have hpsi : T''.psi0 (k + 1) = T'.psi0 (k + 1) := by unfold Tower.TowerData.psi0; rw [hPk1]
  have hN : ∀ m, m ≤ k → T''.N m = T'.N m := by
    intro m hm; unfold Tower.TowerData.N; split_ifs with h0
    · rw [hbase]
    · rw [hP m hm]
  have htIn : ∀ m, m ≤ k + 1 → T''.tIn m = T'.tIn m := fun m hm ↦ by
    unfold Tower.TowerData.tIn; exact ht (m - 1) (by omega)
  have hX : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, T''.X m u = T'.X m u :=
    fun m hm1 hm u hu ↦ funext ((hkin m hm1 hm u (by rwa [htIn m hm])).1)
  have hRhat : ∀ m, 1 ≤ m → m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, ∀ s ∈ Icc (T'.tIn m) t₀,
      T''.Rhat m u s = T'.Rhat m u s := fun m hm1 hm u hu s hs ↦
    ((hkin m hm1 hm u (by rwa [htIn m hm])).2 s (by rwa [htIn m hm])).2
  have hxiN : ∀ m, m ≤ k + 1 → ∀ u ∈ Icc (T'.tIn m) t₀, T''.xiN m u = T'.xiN m u := by
    intro m hm u hu
    unfold Tower.TowerData.xiN
    split_ifs with h0
    · rw [hψ u hu.2]
    · rw [hX m (by omega) hm u hu]
  have hTheta : ∀ u ∈ Icc (T'.tIn k) t₀, T''.Theta k u = T'.Theta k u := by
    intro u hu
    unfold Tower.TowerData.Theta
    split_ifs with h0
    · rw [hbase]
    · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.2 h0
      have hgrowth : T''.growth k u = T'.growth k u := by
        unfold Tower.TowerData.growth
        rw [htIn k (by omega), hRhat k hk (by omega) u hu (T'.tIn k) ⟨le_rfl, hu.1.trans hu.2⟩]
      unfold Tower.TowerData.ramp
      rw [hgrowth, hN (k - 1) (by omega), htIn k (by omega), hP k le_rfl]
  have hAgrad : ∀ u ∈ Icc (T'.t (k - 1)) t₀, T''.Agrad k u = T'.Agrad k u := by
    intro u hu
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta u hu, hN k le_rfl, hxiN k (by omega) u hu]
  have hmsI : T'.manStart (k + 1) ∈ Icc (T'.t (k - 1)) t₀ := ⟨hera.trans hwin, hB⟩
  have hfrak : T''.frakAman k = T'.frakAman k := by
    unfold Tower.TowerData.frakAman; rw [hms, hAgrad _ hmsI]
  have hvarpi : T''.varpiS k = T'.varpiS k := by
    unfold Tower.TowerData.varpiS; rw [hpsi, hms, hAgrad _ hmsI]
  have hslow : T''.slow k = T'.slow k := by
    funext u; unfold Tower.TowerData.slow; rw [hpsi, hms, hAgrad _ hmsI]
  have hofSlow : T''.ofSlow k = T'.ofSlow k := by
    funext s; unfold Tower.TowerData.ofSlow; rw [hms, hvarpi]
  refine ⟨hpsi, hAgrad, hvarpi, hslow, hofSlow, hfrak, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · unfold Tower.TowerData.childC
    rw [hpsi, hxiN k (by omega) u ⟨hera.trans hu.1, hu.2⟩,
        hxiN (k + 1) le_rfl u ⟨by exact hu.1, hu.2⟩]
  · exact ⟨hxiN (k + 1) le_rfl u ⟨by exact hu.1, hu.2⟩, hxiN k (by omega) u ⟨hera.trans hu.1, hu.2⟩⟩

end Tower
end Evolution
end BoussinesqBlowup
