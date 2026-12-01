/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Basic
import BoussinesqBlowup.Original.Kit.Bootstrap
import BoussinesqBlowup.Original.Layer.Propagator
import BoussinesqBlowup.Original.OverTiltProfile
import BoussinesqBlowup.Original.ReducedSystem.Dressed.PreCrossingDressed.Existence
import BoussinesqBlowup.Original.StageStep.Landing.PreCrossing
import BoussinesqBlowup.Original.StageStep.Landing.Selection.SlopeFloor
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.NextStage.NextState
import CAS.CEGA
import BoussinesqBlowup.Original.Evolution.StageLaws.LocalStepCore.Repack
import BoussinesqBlowup.Original.StageStep.NextStage.DressedDrive.Bounds

/-!
# Selecting the hump length and landing in the window

Every run of the family is dressed (`runDressed_of_bootstrap`) and the landing function is positive
for every hump length in `[0.2, 1.47)` (`landing_positive_below`). Its first zero selects the hump
length `cstar.D ∈ [1.47, 1.60]` (`theoremH_select`), and the selected run lands in the windows,
with the child vertical and `psi0 ‖ξ‖ ≤ 4.2` (`theoremH_landing_in_W`). The selected run carries
the state of the tower to the next stage (`theoremH_state_next`), and on the free window the ratio
`W / Θ` of a perturbed gap solution is eventually at least `0.619` (`theoremH_aux_win_aux_floor`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Every run of the family is dressed, given the dressed reduced equations that the bootstrap
gives, small tilts, positive `C` on the hump and `Φ ≥ 1` at landing. -/
theorem runDressed_of_bootstrap {κ : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (hS : T.State Cg k) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext)
    (hwfk : ∀ c, ((run c).bg k ((run c).t (k + 1))).WellFormed)
    (hψ₀ : ∀ c, 0 < (run c).psi0 (k + 1))
    (hψ800 : ∀ c, (run c).psi0 (k + 1) ≤ 1 / 800)
    (hexit : ∀ c, 1 ≤ (run c).growth (k + 1) ((run c).manStart (k + 1)) ∧
      0 ≤ (run c).levelScale k * (run c).whatD (k + 1) ((run c).manStart (k + 1)) /
          (run c).growth (k + 1) ((run c).manStart (k + 1)) ∧
      (run c).levelScale k * (run c).whatD (k + 1) ((run c).manStart (k + 1)) /
          (run c).growth (k + 1) ((run c).manStart (k + 1)) ≤ 3 / 2)
    (hsvc : ∀ c, ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run c).psi0 (k + 1)) (flatControl s)
        ((run c).childC k ((run c).ofSlow k s)) < 1) →
      overTilt ((run c).psi0 (k + 1)) (flatControl sv)
        ((run c).childC k ((run c).ofSlow k sv)) = 1 →
      (run c).ofSlow k sv ≤ (run c).t (k + 1) → 1 ≤ sv)
    (hdp : ∀ c, ∃ d : ReducedSystem.Dressing, d.IsC1 ∧ (k = 1 → d.InRealizedBigBox) ∧
      (2 ≤ k → d.InRealizedSmallBox) ∧
      ReducedSystem.SolvesDressedRs ((run c).psi0 (k + 1)) d
        (fun s ↦ (run c).tauTilt k ((run c).ofSlow k s) / (run c).psi0 (k + 1)) ((run c).zOf k) 0
        ((run c).slow k ((run c).t (k + 1))))
    (hfloor : ∀ c, ∀ u ∈ Icc ((run c).manStart (k + 1)) ((run c).t (k + 1)),
      (∃ s' ∈ Icc 0 ((run c).slow k u),
        overTilt ((run c).psi0 (k + 1)) (flatControl s')
          ((run c).childC k ((run c).ofSlow k s')) = 1) →
      0 < (run c).childC k u)
    (hΦ : ∀ c, 1 ≤ ((run c).zOf k ((run c).slow k ((run c).t (k + 1)))).Φ) :
    RunDressed T k run := by
  intro c
  have hX01 : TowerData.entryXOf (k + 1) ∈ Icc (0 : ℝ) 1 := by
    unfold TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨hΘ₁, hw0, hw1⟩ := hexit c
  have hΘ₀ : 0 < (run c).growth (k + 1) ((run c).manStart (k + 1)) := by linarith
  have hψ100 : (run c).psi0 (k + 1) ≤ 1 / 100 := (hψ800 c).trans (by norm_num)
  have hψhalf : (run c).psi0 (k + 1) ≤ 1 / 2 := (hψ800 c).trans (by norm_num)
  obtain ⟨d, hd1, hbig, hsmall, hsol⟩ := hdp c
  obtain ⟨ψref, _, _, hexc⟩ := (hrun c).manoeuvre
  obtain ⟨sv, σv, hsv, hbefore, hcross, _, _, hSD⟩ := hexc
  -- `ϖ > 0`: the slow time `ϖ (t - t_man)` reaches `sv + D > 0` at the end of the stage.
  have hϖc : 0 < (run c).varpiS k := by
    have hpos : 0 < (run c).slow k ((run c).t (k + 1)) := by rw [hSD]; linarith [c.pos]
    have hslowE : (run c).slow k ((run c).t (k + 1)) =
        (run c).varpiS k * ((run c).t (k + 1) - (run c).manStart (k + 1)) := by
      unfold TowerData.slow TowerData.varpiS; ring
    rw [hslowE] at hpos
    exact pos_of_mul_pos_left hpos (by linarith [(hrun c).tD_gt.2])
  have hof : (run c).ofSlow k (sv + c.D) = (run c).t (k + 1) := by
    rw [← hSD]
    unfold TowerData.ofSlow TowerData.slow
    have : (run c).psi0 (k + 1) * Real.sqrt (κ * (run c).Agrad k ((run c).manStart (k + 1))) =
        (run c).varpiS k := rfl
    rw [this]; field_simp; ring
  have hland : (run c).ofSlow k (sv + c.D) ≤ (run c).t (k + 1) := hof.le
  have ht0 : 0 ≤ T.t k := by
    have h0 := hS.1.t_zero
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · omega
    · have := hS.1.t_mono (show (0 : ℕ) ∈ {i | i ≤ k} from Nat.zero_le k) (show k ∈
          {i | i ≤ k} from le_refl k) hkpos
      rw [h0] at this; exact this.le
  have htk : T.t k ≤ (run c).t (k + 1) := by
    have h1 := (hrun c).tD_gt; linarith [h1.1, h1.2]
  have hrun' : IsPartialRun T (run c) k c βnext ((run c).t (k + 1)) :=
    isPartialRun_of_isStageRun T (run c) k c βnext (hrun c) ht0 _ ⟨htk, le_rfl⟩
  have hzC : ∀ s, ((run c).zOf k s).C = (run c).childC k ((run c).ofSlow k s) := fun s ↦ by rfl
  have hslow_of : ∀ s, (run c).slow k ((run c).ofSlow k s) = s := by
    intro s
    unfold TowerData.slow TowerData.ofSlow
    have : (run c).psi0 (k + 1) * Real.sqrt (κ * (run c).Agrad k ((run c).manStart (k + 1))) =
        (run c).varpiS k := rfl
    rw [this, show (run c).manStart (k + 1) + s / (run c).varpiS k - (run c).manStart (k + 1) =
        s / (run c).varpiS k by ring,
      mul_div_cancel₀ _ hϖc.ne']
  have hofmono : ∀ a b, a ≤ b → (run c).ofSlow k a ≤ (run c).ofSlow k b := by
    intro a b hab; unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖc.le; linarith
  have hC : ∀ s ∈ Icc sv (sv + c.D), 0 < ((run c).zOf k s).C := by
    intro s hs
    rw [hzC]
    refine hfloor c _ ⟨?_, by rw [← hof]; exact hofmono _ _ hs.2⟩ ⟨sv,
        ⟨hsv.le, by rw [hslow_of]; exact hs.1⟩, hcross⟩
    unfold TowerData.ofSlow
    have : 0 ≤ s / (run c).varpiS k := div_nonneg (by linarith [hs.1]) hϖc.le
    linarith
  have hΦ' : 1 ≤ ((run c).zOf k (sv + c.D)).Φ := by rw [← hSD]; exact hΦ c
  obtain ⟨M, hMD, -, htraj⟩ :=
    dressed_run_is_flatManoeuvre T (run c) k hk c βnext ((run c).t (k + 1)) hrun' Cg hS
    (hwfk c) hϖc (hψ₀ c) hΘ₀ (hsvc c) hψhalf d hd1 hbig hsmall hsol sv hsv hbefore
      hcross hland hC hΦ'
  exact ⟨hψ800 c, _, _, _, ⟨⟨hψ₀ c, hψ100, hX01, ⟨hw0, hw1⟩⟩, hΘ₀⟩, d, hd1, hbig,
      hsmall, M, hMD, htraj⟩

/-- Under the windows the landing function is positive for every hump length in `[0.2, 1.47)`. -/
theorem landing_positive_below {κ : ℝ} {Pr : Profiles} (hW : LandingWindowsW) (T : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (Cg Cε : ℝ → ℝ) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdress : RunDressed T k run)
    (hrec : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)), StageRecords Cg Cε T (run c) k s) :
    ∀ D ∈ Ico flatScheme.u0 (1.47 : ℝ), 0 < TowerData.landingFn flatScheme k run D := by
  intro D hD
  have hDhi : flatScheme.Dhi = 1.60 := flatScheme.Dhi_eq
  have hu0 : flatScheme.u0 = 0.2 := flatScheme.u0_eq
  have hD1 : flatScheme.u0 ≤ D := hD.1
  have hD2 : D ≤ flatScheme.Dhi := by rw [hDhi]; linarith [hD.2]
  have hDpos : 0 < D := by rw [hu0] at hD1; linarith
  unfold TowerData.landingFn
  rw [dite_eq_left ⟨hD1, hD2⟩]
  generalize hc : (⟨D, hD1, hD2⟩ : ControlMember flatScheme) = c
  have hcD : c.D = D := by rw [← hc]
  obtain ⟨hψle, c₀, Θ₀, w, hbox, d, hd, hbig, hsmall, M, hMD, htraj⟩ := hdress c
  have hr := hrun c
  obtain ⟨hϖ, _, _, hy, hV, -, -, -⟩ :=
    landing_positive_below_aux_dict T (run c) k c βnext hr M hMD htraj
  have hψ := hbox.1.ψ₀_pos
  have hMD' : M.D = D := by rw [hMD, hcD]
  have hcert : (0 < (M.y (M.R.sv + M.D)).Θ) ∧
      (0 < (M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ) := by
    rcases Nat.lt_or_ge k 2 with hk1 | hk2
    · have hk1' : k = 1 := by omega
      have hzlo : (1.47 : ℝ) ≤ rbZlo ((run c).psi0 (k + 1) * c₀) := by
        unfold rbZlo; split_ifs <;> norm_num
      have hD2' : D ≤ rbD2 := by unfold rbD2; norm_num; linarith [hD.2]
      obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd
          (hbig hk1') M.R
        (D := M.D) ⟨by rw [hMD']; exact hDpos, by rw [hMD']; exact hD2'⟩ M.overTilt
      exact ⟨hΘ _ ⟨by linarith [M.D_pos], le_rfl⟩, hpos (by rw [hMD']; linarith [hD.2])⟩
    · have hzlo : (1.47 : ℝ) ≤ rsZlo ((run c).psi0 (k + 1) * c₀) := by
        unfold rsZlo; split_ifs <;> norm_num
      have hD2' : D ≤ rsD2 := by unfold rsD2; norm_num; linarith [hD.2]
      obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd
          (hsmall hk2) M.R
        (D := M.D) ⟨by rw [hMD']; exact hDpos, by rw [hMD']; exact hD2'⟩ M.overTilt
      exact ⟨hΘ _ ⟨by linarith [M.D_pos], le_rfl⟩, hpos (by rw [hMD']; linarith [hD.2])⟩
  obtain ⟨hΘ, hrpos⟩ := hcert
  have hVpos : 0 < (M.y (M.R.sv + M.D)).V := by
    have : (M.y (M.R.sv + M.D)).V = (M.y (M.R.sv + M.D)).V / (M.y (M.R.sv + M.D)).Θ *
        (M.y (M.R.sv + M.D)).Θ := by
      grind
    rw [this]; exact mul_pos hrpos hΘ
  rw [hy, hV] at hVpos
  have hdrive := (hrec c ((run c).manStart (k + 1)) ⟨hr.tD_gt.1.le, hr.tD_gt.2.le⟩).2.1
  have hkhat := hdrive.2.2.2.1
  have hlamne : (run c).levelScale k ≠ 0 := by grind
  have hlam := hii_of_W_aux_lambda (run c) k hϖ hkhat hlamne
  by_contra hle
  push Not at hle
  have : (run c).psi0 (k + 1) * (run c).levelScale k * (run c).whatD (k + 1)
      ((run c).t (k + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hψ hlam).le hle
  linarith

/-- Selection of the first zero: a continuous landing function, positive below `1.47` and changing
sign in `[1.47, 1.60]`, has a least zero `cstar.D ∈ [1.47, 1.60]` and is positive below it. -/
theorem theoremH_select {κ : ℝ} {Pr : Profiles} (k : ℕ)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hcont : ContinuousOn (TowerData.landingFn flatScheme k run) (Icc flatScheme.u0 flatScheme.Dhi))
    (hsign : ∃ D₁ ∈ Icc (1.47 : ℝ) 1.60, ∃ D₂ ∈ Icc (1.47 : ℝ) 1.60,
      TowerData.landingFn flatScheme k run D₁ ≤ 0 ∧ 0 ≤ TowerData.landingFn flatScheme k run D₂)
    (hpos : ∀ D ∈ Ico flatScheme.u0 (1.47 : ℝ), 0 < TowerData.landingFn flatScheme k run D) :
    ∃ cstar : ControlMember flatScheme, cstar.D ∈ Icc (1.47 : ℝ) 1.60 ∧
      TowerData.landingFn flatScheme k run cstar.D = 0 ∧
      ∀ D, flatScheme.u0 ≤ D → D < cstar.D → 0 < TowerData.landingFn flatScheme k run D := by
  obtain ⟨D₁, hD₁, D₂, -, hf₁, -⟩ := hsign
  have hu0 : flatScheme.u0 = 0.2 := flatScheme.u0_eq
  have hDhi : flatScheme.Dhi = 1.60 := flatScheme.Dhi_eq
  obtain ⟨Ds, hDs, hzero, hbefore⟩ := Kit.first_root_of_sign_change
    (TowerData.landingFn flatScheme k run) 1 1.60 (a := flatScheme.u0) (by rw [hu0]; norm_num)
    (hcont.mono (Icc_subset_Icc (by rw [hu0]; norm_num) hDhi.ge))
    (fun D hD hD1 ↦ hpos D ⟨hD.le, by linarith⟩) ⟨D₁, ⟨by linarith [hD₁.1], hD₁.2⟩, hf₁⟩
  have h147 : (1.47 : ℝ) ≤ Ds :=
    not_lt.1 fun hlt ↦ (hpos Ds ⟨by rw [hu0]; linarith [hDs.1], hlt⟩).ne' hzero
  refine ⟨⟨Ds, by rw [hu0]; linarith [hDs.1], by rw [hDhi]; exact hDs.2⟩, ⟨h147, hDs.2⟩, hzero,
    fun D hD hlt ↦ ?_⟩
  rcases hD.lt_or_eq with hD | rfl
  · exact hbefore D hD hlt
  · exact hpos _ ⟨le_rfl, by rw [hu0]; norm_num⟩

/-- The angle from the child to the parent is `arctan (psi0 / C)`. -/
theorem theoremH_landing_in_W_aux_delta {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (k : ℕ) (t : ℝ)
    (hψ : 0 < S.psi0 (k + 1)) (hk : 0 < S.khat k t) (hC : 0 < S.childC k t) :
    S.delta k t = Real.arctan (S.psi0 (k + 1) / S.childC k t) := by
  have ha : S.xiN k t ≠ 0 := by
    intro h0
    unfold TowerData.khat at hk
    rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk
    exact lt_irrefl 0 hk
  have hna : 0 < ‖S.xiN k t‖ := norm_pos_iff.2 ha
  have hre : (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).re =
      inner ℝ (S.xiN (k + 1) t) (S.xiN k t) := by
    simp only [TowerData.zc, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        BoussinesqBlowup.inner_coord]
    ring
  have him : (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).im =
      inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    simp only [TowerData.zc, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2]
    ring
  have hIm : 0 < inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    unfold TowerData.khat at hk
    rw [real_inner_smul_right] at hk
    exact pos_of_mul_pos_right hk (inv_pos.2 hna).le
  have hCeq : S.childC k t = S.psi0 (k + 1) * inner ℝ (S.xiN (k + 1) t) (S.xiN k t) /
      inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) := by
    unfold TowerData.childC
    rw [real_inner_smul_right, real_inner_smul_right]
    field_simp
  have hRe : 0 < inner ℝ (S.xiN (k + 1) t) (S.xiN k t) := by
    rw [hCeq] at hC
    have := div_pos_iff.1 hC
    rcases this with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact pos_of_mul_pos_right h1 hψ.le
    · exact absurd h2 (not_lt.2 hIm.le)
  have hre' : 0 < (S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)).re := by rw [hre]; exact hRe
  unfold TowerData.delta
  have harg := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre')
  rw [abs_lt] at harg
  rw [← Real.arctan_tan harg.1 harg.2, Complex.tan_arg, hre, him]
  congr 1
  rw [hCeq]
  have hne1 : inner ℝ (perp (S.xiN (k + 1) t)) (S.xiN k t) ≠ 0 := hIm.ne'
  have hne2 : inner ℝ (S.xiN (k + 1) t) (S.xiN k t) ≠ 0 := hRe.ne'
  field_simp

/-- `psi0 ‖ξ_{k+1}‖ = khat sqrt (C^2 + psi0^2)`. -/
theorem theoremH_landing_in_W_aux_stretch {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr)
    (k : ℕ) (t : ℝ)
    (hψ : 0 < S.psi0 (k + 1)) (hk : 0 < S.khat k t) :
    S.psi0 (k + 1) * ‖S.xiN (k + 1) t‖ =
      S.khat k t * Real.sqrt (S.childC k t ^ 2 + S.psi0 (k + 1) ^ 2) := by
  have ha : S.xiN k t ≠ 0 := by
    intro h0
    unfold TowerData.khat at hk
    rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at hk
    exact lt_irrefl 0 hk
  have hna : 0 < ‖S.xiN k t‖ := norm_pos_iff.2 ha
  have hu : ‖(‖S.xiN k t‖)⁻¹ • S.xiN k t‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hna), inv_mul_cancel₀ hna.ne']
  have hexp := Tower.frame2D_facts_aux_expand ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t) hu
  have hns := Tower.frame2D_facts_aux_normsq_expand ((‖S.xiN k t‖)⁻¹ • S.xiN k t) hu
    (inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t))
    (inner ℝ (perp ((‖S.xiN k t‖)⁻¹ • S.xiN k t)) (S.xiN (k + 1) t))
  rw [← hexp] at hns
  have hperp : inner ℝ (perp ((‖S.xiN k t‖)⁻¹ • S.xiN k t)) (S.xiN (k + 1) t) = -S.khat k t := by
    unfold TowerData.khat
    rw [BoussinesqBlowup.inner_coord, BoussinesqBlowup.inner_coord,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2,
      (Tower.frame2D_facts_aux_perp_coord _).1, (Tower.frame2D_facts_aux_perp_coord _).2]
    ring
  have hC : S.childC k t = S.psi0 (k + 1) * inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t)
      (S.xiN (k + 1) t) / S.khat k t := by
    unfold TowerData.childC TowerData.khat; rw [real_inner_comm]
  have hcoord : inner ℝ ((‖S.xiN k t‖)⁻¹ • S.xiN k t) (S.xiN (k + 1) t) =
      S.childC k t * S.khat k t / S.psi0 (k + 1) := by
    grind
  rw [hperp, hcoord] at hns
  have hsq : (S.psi0 (k + 1) * ‖S.xiN (k + 1) t‖) ^ 2 =
      (S.khat k t * Real.sqrt (S.childC k t ^ 2 + S.psi0 (k + 1) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hns]
    field_simp
  exact (sq_eq_sq₀ (by positivity) (by positivity)).1 hsq

/-- When the parent's tilt equals `delta k`, the child's wave vector is vertical and upward. -/
theorem theoremH_landing_in_W_aux_vert {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr) (k : ℕ) (t : ℝ)
    (ha : S.xiN k t ≠ 0) (hb : S.xiN (k + 1) t ≠ 0) (heq : S.tauTilt k t = S.delta k t) :
    S.xiN (k + 1) t = (S.xiN (k + 1) t 1) • e 1 ∧ 0 < S.xiN (k + 1) t 1 := by
  have hz : S.zc k t ≠ 0 := by
    intro h0; apply ha; ext i
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp only [TowerData.zc, Complex.zero_re, Complex.zero_im] at h1 h2
    fin_cases i <;> simp [h1, h2]
  have hw : S.zc (k + 1) t ≠ 0 := by
    intro h0; apply hb; ext i
    have h1 := congrArg Complex.re h0; have h2 := congrArg Complex.im h0
    simp only [TowerData.zc, Complex.zero_re, Complex.zero_im] at h1 h2
    fin_cases i <;> simp [h1, h2]
  have hI : (starRingEnd ℂ) Complex.I ≠ 0 := by simp
  have hx : S.zc k t * (starRingEnd ℂ) Complex.I ≠ 0 := mul_ne_zero hz hI
  have hy : S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t) ≠ 0 :=
    mul_ne_zero hz ((map_ne_zero _).2 hw)
  unfold TowerData.tauTilt TowerData.delta at heq
  rw [Complex.arg_eq_arg_iff hx hy] at heq
  have hr : 0 < ‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
      (starRingEnd ℂ) Complex.I‖ :=
    div_pos (norm_pos_iff.2 hy) (norm_pos_iff.2 hx)
  have hconj : (starRingEnd ℂ) (S.zc (k + 1) t) =
      ((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
        (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) *
        (starRingEnd ℂ) Complex.I := by
    have h1 : S.zc k t * (((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ /
        ‖S.zc k t * (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) * (starRingEnd ℂ) Complex.I) =
        S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t) := by
      push_cast
      linear_combination heq
    exact (mul_left_cancel₀ hz h1).symm
  have hwI : S.zc (k + 1) t =
      ((‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
        (starRingEnd ℂ) Complex.I‖ : ℝ) : ℂ) * Complex.I := by
    have := congrArg (starRingEnd ℂ) hconj
    simpa using this
  have h0 : S.xiN (k + 1) t 0 = 0 := by
    have := congrArg Complex.re hwI
    simpa [TowerData.zc] using this
  have h1 : S.xiN (k + 1) t 1 = ‖S.zc k t * (starRingEnd ℂ) (S.zc (k + 1) t)‖ / ‖S.zc k t *
      (starRingEnd ℂ) Complex.I‖ := by
    have := congrArg Complex.im hwI
    simpa [TowerData.zc] using this
  refine ⟨?_, by rw [h1]; exact hr⟩
  ext i
  fin_cases i
  · simp [e, h0]
  · simp [e]

/-- The certificate windows at a box point: positive slope up to `zlo`, negative at `zhi`, and for
landings in `[zlo, zhi]` the landed state has `Φ ∈ [2.13, 2.41]`, `C ∈ [3.90, 4.10]`, the angle in
`[0.175, 0.311] ψ0` and slow time at most `3.5`. -/
theorem theoremH_landing_in_W_aux_cert (hW : LandingWindowsW) (k : ℕ) (hk : 1 ≤ k) {ψ₀ c₀ Θ₀ w : ℝ}
    (hbox : IsBoxPoint ψ₀ c₀ Θ₀ w) (hψc : ψ₀ * c₀ ≤ 1 / 800)
    {d : ReducedSystem.Dressing} (hd : d.IsC1)
    (hbig : k = 1 → d.InRealizedBigBox) (hsmall : 2 ≤ k → d.InRealizedSmallBox)
    (R : ReducedSystem.DressedPreCrossingRun ψ₀ c₀ Θ₀ w flatControl d) {D : ℝ} {y : ℝ → St}
    (hy : ReducedSystem.IsFlatOverTiltTrajectory ψ₀
      (ReducedSystem.dressedCoastSigma ψ₀ d R.sv (R.x R.sv))
      D R.sv d (R.x R.sv) y)
    (zlo zhi : ℝ) (hz : zlo = (if k = 1 then rbZlo 0 else rsZlo 0) ∧
      zhi = (if k = 1 then rbZhi 0 else rsZhi 0)) :
    (1.47 : ℝ) ≤ zlo ∧ zlo < zhi ∧ zhi ≤ 1.556 ∧
    (0 < D → D ≤ zlo → 0 < (y (R.sv + D)).V / (y (R.sv + D)).Θ ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D = zhi → (y (R.sv + D)).V / (y (R.sv + D)).Θ < 0 ∧ 0 < (y (R.sv + D)).Θ) ∧
    (D ∈ Icc zlo zhi → 0 < (y (R.sv + D)).Θ ∧ (y (R.sv + D)).Φ ∈ Icc (2.13 : ℝ) 2.41 ∧
      (y (R.sv + D)).C ∈ Icc (3.90 : ℝ) 4.10 ∧ Real.arctan (ψ₀ / (y (R.sv + D)).C) / ψ₀ ∈
        Icc (0.175 : ℝ) 0.311 ∧
      R.sv + D ≤ 3.5) := by
  obtain ⟨hzlo, hzhi⟩ := hz
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk1' : k = 1 := by omega
    rw [ite_eq_left hk1'] at hzlo hzhi
    have hr := hbig hk1'
    have hC5 : ψ₀ * c₀ ≤ 5 / 800 := by linarith
    have ezlo : rbZlo (ψ₀ * c₀) = zlo := by
      rw [hzlo]; unfold rbZlo; rw [ite_eq_left hC5, ite_eq_left (by norm_num)]
    have ezhi : rbZhi (ψ₀ * c₀) = zhi := by
      rw [hzhi]; unfold rbZhi; rw [ite_eq_left hC5, ite_eq_left (by norm_num)]
    have n1 : (1.47 : ℝ) ≤ zlo := by
      rw [hzlo]; unfold rbZlo; rw [ite_eq_left (by norm_num)]; norm_num
    have n2 : zlo < zhi := by
      rw [hzlo, hzhi]
      unfold rbZlo rbZhi
      rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
      norm_num
    have n3 : zhi ≤ 1.556 := by rw [hzhi]; unfold rbZhi; rw [ite_eq_left (by norm_num)]; norm_num
    have n4 : zhi ≤ rbD2 := by
      rw [hzhi]; unfold rbZhi rbD2; rw [ite_eq_left (by norm_num)]; norm_num
    refine ⟨n1, n2, n3, fun hD0 hDz ↦ ?_, fun hDe ↦ ?_, fun hDI ↦ ?_⟩
    · obtain ⟨hΘ, hpos, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R
        (D := D) ⟨hD0, by linarith⟩ hy
      exact ⟨hpos (by rw [ezlo]; exact hDz), hΘ _ ⟨by linarith, le_rfl⟩⟩
    · obtain ⟨hΘ, -, hneg⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R
        (D := D) ⟨by linarith, by linarith⟩ hy
      exact ⟨hneg (by rw [ezhi, hDe]), hΘ _ ⟨by linarith [show (0 : ℝ) < D by linarith], le_rfl⟩⟩
    · have hDI' : D ∈ Icc (rbZlo (ψ₀ * c₀)) (rbZhi (ψ₀ * c₀)) := by rw [ezlo, ezhi]; exact hDI
      have hD0 : D ∈ Ioc 0 rbD2 := ⟨by linarith [hDI.1], by linarith [hDI.2]⟩
      obtain ⟨hΘ, -, -⟩ := realized_firstRoot_exists_transfer_aux hW.dressedBig hbox hd hr R hD0 hy
      obtain ⟨-, -, hC, hA, -, -, -⟩ :=
        realized_overTilt_windows hW.dressedBig ψ₀ c₀ Θ₀ w hbox d hd hr R D hDI' y hy
      have heps : ∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015 :=
        fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
      obtain ⟨Cfun, R', _, hsv, hm1, hm2, _, hy'⟩ :=
        realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
        le_rfl le_rfl (by norm_num) (by norm_num : (0.00032 : ℝ) * 6 + 1e-10 ≤ 0.002) R hD0 hy
      have hΦ := hW.dressedBig.W1_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI' y hy'
      have h4 := hW.dressedBig.W4_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI'
      rw [hsv] at hΦ h4
      exact ⟨hΘ _ ⟨by linarith [hD0.1], le_rfl⟩, hΦ,
          ⟨by linarith [hC.1], by linarith [hC.2]⟩, hA, h4⟩
  · have hk1' : ¬ k = 1 := by omega
    rw [ite_eq_right hk1'] at hzlo hzhi
    have hr := hsmall hk2
    have hC1 : ψ₀ * c₀ ≤ 1 / 800 := hψc
    have hC4 : ψ₀ * c₀ ≤ 4 / 800 := by linarith
    have ezlo : rsZlo (ψ₀ * c₀) = zlo := by
      rw [hzlo]; unfold rsZlo; rw [ite_eq_left hC4, ite_eq_left (by norm_num)]
    have ezhi : rsZhi (ψ₀ * c₀) = zhi := by
      rw [hzhi]; unfold rsZhi; rw [ite_eq_left hC1, ite_eq_left (by norm_num)]
    have n1 : (1.47 : ℝ) ≤ zlo := by
      rw [hzlo]; unfold rsZlo; rw [ite_eq_left (by norm_num)]; norm_num
    have n2 : zlo < zhi := by
      rw [hzlo, hzhi]
      unfold rsZlo rsZhi
      rw [ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
      norm_num
    have n3 : zhi ≤ 1.556 := by rw [hzhi]; unfold rsZhi; rw [ite_eq_left (by norm_num)]; norm_num
    have n4 : zhi ≤ rsD2 := by
      rw [hzhi]; unfold rsZhi rsD2; rw [ite_eq_left (by norm_num)]; norm_num
    have n5 : rsD2 ≤ rbD2 := by unfold rsD2 rbD2; norm_num
    refine ⟨n1, n2, n3, fun hD0 hDz ↦ ?_, fun hDe ↦ ?_, fun hDI ↦ ?_⟩
    · obtain ⟨hΘ, hpos, -, -⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R
        (D := D) ⟨hD0, by linarith⟩ hy
      exact ⟨hpos (by rw [ezlo]; exact hDz), hΘ _ ⟨by linarith, le_rfl⟩⟩
    · obtain ⟨hΘ, -, hneg, -⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R
        (D := D) ⟨by linarith, by linarith⟩ hy
      exact ⟨hneg (by rw [ezhi, hDe]), hΘ _ ⟨by linarith [show (0 : ℝ) < D by linarith], le_rfl⟩⟩
    · have hDI' : D ∈ Icc (rsZlo (ψ₀ * c₀)) (rsZhi (ψ₀ * c₀)) := by rw [ezlo, ezhi]; exact hDI
      have hD0 : D ∈ Ioc 0 rsD2 := ⟨by linarith [hDI.1], by linarith [hDI.2]⟩
      have hD0' : D ∈ Ioc 0 rbD2 := ⟨hD0.1, hD0.2.trans n5⟩
      obtain ⟨hΘ, -, -, hwin⟩ :=
        realized_firstRoot_exists_small_transfer_aux hW.dressedSmall hbox hd hr R hD0 hy
      obtain ⟨-, -, hA, -, -⟩ := hwin hDI'
      have heps : ∀ s, |d.ε₁ s| ≤ 0.0008 ∧ |d.ε₂ s| ≤ 0.0008 ∧ |d.ε₃ s| ≤ 0.0008 :=
        fun s ↦ ⟨hr.eps1 s, hr.eps2 s, hr.eps3 s⟩
      obtain ⟨Cfun, R', _, hsv, hm1, hm2, _, hy'⟩ :=
        realized_firstRoot_exists_fold_aux hbox hd heps hr.lam hr.eta
        (by norm_num) (by norm_num) (by norm_num)
          (by norm_num : (4e-12 : ℝ) * 6 + 1e-10 ≤ 0.0002) R hD0' hy
      have hΦ := hW.dressedSmall.W1_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI' y hy'
      have hC := hW.dressedSmall.W3_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI' y hy'
      have h4 := hW.dressedSmall.W4_hull ψ₀ c₀ Θ₀ w hbox (d.fold Cfun) hm1 hm2 R' D hDI'
      rw [hsv] at hΦ hC h4
      exact ⟨hΘ _ ⟨by linarith [hD0.1], le_rfl⟩, ⟨by linarith [hΦ.1], by linarith [hΦ.2]⟩,
        ⟨by linarith [hC.1], by linarith [hC.2]⟩, hA, h4⟩

/-- The selected run lands in the windows: clock and angle in their windows, the child vertical, the
stretch `psi0 ‖ξ‖ ≤ 4.2`, the hump length at most `1.556`, and at most `rsD2` from stage `2` on. -/
theorem theoremH_landing_in_W {κ : ℝ} {Pr : Profiles} (hW : LandingWindowsW)
    (T : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (Cg Cε : ℝ → ℝ)
    (hS : T.State Cg k) (βnext : ℝ) (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdress : RunDressed T k run)
    (cstar : ControlMember flatScheme) (hzero : TowerData.landingFn flatScheme k run cstar.D = 0)
    (hfirst : ∀ D, flatScheme.u0 ≤ D → D < cstar.D → 0 < TowerData.landingFn flatScheme k run D)
    (hwin : ∀ c, ∀ s ∈ Icc (T.t k) ((run c).t (k + 1)), StageRecords Cg Cε T (run c) k s)
    (hman : |(run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
      ((run cstar).manStart (k + 1)) - 1| ≤ 0.0014 ∧
      (run cstar).khat k ((run cstar).t (k + 1)) ∈ Icc (0.991 : ℝ) 1.002 ∧
      (run cstar).Omega k ((run cstar).manStart (k + 1)) = 0)
    (htauland : (run cstar).tauTilt k ((run cstar).t (k + 1)) =
      Real.arctan ((run cstar).psi0 (k + 1) / (run cstar).childC k ((run cstar).t (k + 1)))) :
    (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 ∧
    (run cstar).clock k ((run cstar).t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
    (run cstar).delta k ((run cstar).t (k + 1)) ∈
      Icc (0.175 * (run cstar).psi0 (k + 1)) (0.311 * (run cstar).psi0 (k + 1)) ∧
    (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ∈
      Icc (3.2 : ℝ) 5.7 ∧
    (run cstar).slow k ((run cstar).t (k + 1)) ≤ 3.8 ∧
    (run cstar).t (k + 1) - T.t k ≤ T.varsigma k ∧
    ((run cstar).xiN (k + 1) ((run cstar).t (k + 1)) =
      ((run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 1) • e 1 ∧
      0 < (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 1) ∧
    cstar.D ≤ 1.556 ∧
    (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ≤ 4.2 ∧
    (2 ≤ k → cstar.D ≤ rsD2) := by
  obtain ⟨hψle, c₀, Θ₀, w, hbox, d, hd, hbig, hsmall, M, hMD, htraj⟩ := hdress cstar
  have hr := hrun cstar
  obtain ⟨hϖ, hSD, _, hy, hV, hCc, _, hΦc⟩ :=
    landing_positive_below_aux_dict T (run cstar) k cstar βnext hr M hMD htraj
  have hψ : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hC0 : (run cstar).psi0 (k + 1) * c₀ ≤ 1 / 800 := by
    have := mul_le_mul_of_nonneg_left hbox.1.c₀_mem.2 hψ.le
    linarith
  obtain ⟨zlo, zhi, hz⟩ : ∃ zlo zhi : ℝ, zlo = (if k = 1 then rbZlo 0 else rsZlo 0) ∧
      zhi = (if k = 1 then rbZhi 0 else rsZhi 0) := ⟨_, _, rfl, rfl⟩
  obtain ⟨n147, nlt, n156, hposD, hnegD, hwinD⟩ :=
    theoremH_landing_in_W_aux_cert hW k hk hbox hC0 hd hbig hsmall
    M.R (D := M.D) (y := M.y) M.overTilt zlo zhi hz
  have hW0 : (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 := by
    have h := hzero
    unfold TowerData.landingFn at h
    rw [dite_eq_left ⟨cstar.lo, cstar.le⟩] at h
    exact h
  have hV0 : (M.y (M.R.sv + M.D)).V = 0 := by rw [hy, hV, hW0, mul_zero]
  have hlo : zlo < cstar.D := by
    by_contra h
    push Not at h
    have := (hposD M.D_pos (by rw [hMD]; exact h)).1
    rw [hV0, zero_div] at this
    exact lt_irrefl 0 this
  have hhi : cstar.D < zhi := by
    by_contra h
    push Not at h
    rcases h.eq_or_lt with heq | hlt'
    · have := (hnegD (by rw [hMD, heq])).1
      rw [hV0, zero_div] at this
      exact lt_irrefl 0 this
    · have hz1 : flatScheme.u0 ≤ zhi := by rw [flatScheme.u0_eq]; linarith
      have hz2 : zhi ≤ flatScheme.Dhi := by rw [flatScheme.Dhi_eq]; linarith
      have hpos := hfirst zhi hz1 hlt'
      unfold TowerData.landingFn at hpos
      rw [dite_eq_left ⟨hz1, hz2⟩] at hpos
      generalize hc' : (⟨zhi, hz1, hz2⟩ : ControlMember flatScheme) = c' at hpos
      have hc'D : c'.D = zhi := by rw [← hc']
      obtain ⟨hψle', c₀', Θ₀', w', hbox', d', hd', hbig', hsmall', M', hMD', htraj'⟩ := hdress c'
      obtain ⟨hϖ', -, -, hy', hV', -, -, -⟩ :=
        landing_positive_below_aux_dict T (run c') k c' βnext (hrun c') M' hMD' htraj'
      have hC0' : (run c').psi0 (k + 1) * c₀' ≤ 1 / 800 := by
        have := mul_le_mul_of_nonneg_left hbox'.1.c₀_mem.2 hbox'.1.ψ₀_pos.le
        linarith
      obtain ⟨-, -, -, -, hneg', -⟩ :=
        theoremH_landing_in_W_aux_cert hW k hk hbox' hC0' hd' hbig' hsmall'
        M'.R (D := M'.D) (y := M'.y) M'.overTilt zlo zhi hz
      obtain ⟨hr', hΘ'⟩ := hneg' (by rw [hMD', hc'D])
      have hVneg : (M'.y (M'.R.sv + M'.D)).V < 0 := by
        have e : (M'.y (M'.R.sv + M'.D)).V =
            (M'.y (M'.R.sv + M'.D)).V / (M'.y (M'.R.sv + M'.D)).Θ * (M'.y (M'.R.sv + M'.D)).Θ := by
              field_simp
        rw [e]; exact mul_neg_of_neg_of_pos hr' hΘ'
      rw [hy', hV'] at hVneg
      have hkhat' := (((hwin c' ((run c').manStart (k + 1))
        ⟨(hrun c').tD_gt.1.le, (hrun c').tD_gt.2.le⟩).2.1).2.2.2.1)
      have hlamne' : (run c').levelScale k ≠ 0 := by
        intro h0; rw [h0, mul_zero, zero_mul] at hVneg; exact lt_irrefl 0 hVneg
      have hlam' := hii_of_W_aux_lambda (run c') k hϖ' hkhat' hlamne'
      have : 0 < (run c').psi0 (k + 1) * (run c').levelScale k * (run c').whatD (k + 1)
          ((run c').t (k + 1)) :=
        mul_pos (mul_pos hbox'.1.ψ₀_pos hlam') hpos
      linarith
  have hDz : M.D ∈ Icc zlo zhi := ⟨by rw [hMD]; exact hlo.le, by rw [hMD]; exact hhi.le⟩
  obtain ⟨_, hΦw, hCw, hAw, hSDw⟩ := hwinD hDz
  rw [hy, hCc] at hCw hAw
  rw [hy, hΦc] at hΦw
  obtain ⟨hAratio, hkhat, hΩ0⟩ := hman
  have hkpos : 0 < (run cstar).khat k ((run cstar).t (k + 1)) := by linarith [hkhat.1]
  have hCpos : 0 < (run cstar).childC k ((run cstar).t (k + 1)) := by linarith [hCw.1]
  have hdelta := theoremH_landing_in_W_aux_delta (run cstar) k _ hψ hkpos hCpos
  have hσms : 0 < Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) := by
    have h := hϖ
    unfold TowerData.varpiS at h
    rcases (Real.sqrt_nonneg (κ * (run cstar).Agrad k
        ((run cstar).manStart (k + 1)))).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at h; exact absurd h (lt_irrefl 0)
    · exact h0
  have ha : 0 < κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)) := Real.sqrt_pos.1 hσms
  have hq2 : Real.sqrt ((run cstar).childC k ((run cstar).t (k + 1)) ^ 2 +
      (run cstar).psi0 (k + 1) ^ 2) ≤
      (run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1) :=
    calc _ ≤
          Real.sqrt (((run cstar).childC k ((run cstar).t (k + 1)) +
            (run cstar).psi0 (k + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have h2 :
                0 ≤ 2 * ((run cstar).childC k ((run cstar).t (k + 1)) *
                  (run cstar).psi0 (k + 1)) := by positivity
            linarith [show ((run cstar).childC k ((run cstar).t (k + 1)) +
                (run cstar).psi0 (k + 1)) ^ 2 =
              (run cstar).childC k ((run cstar).t (k + 1)) ^ 2 + (run cstar).psi0 (k + 1) ^ 2 +
              2 * ((run cstar).childC k ((run cstar).t (k + 1)) *
                (run cstar).psi0 (k + 1)) by ring])
      _ = _ := Real.sqrt_sq (by linarith)
  have hstretch_le : (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ≤
      4.2 := by
    rw [theoremH_landing_in_W_aux_stretch (run cstar) k _ hψ hkpos]
    calc _ ≤ 1.002 * ((run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1)) :=
          mul_le_mul hkhat.2 hq2 (Real.sqrt_nonneg _) (by norm_num)
      _ ≤ 4.2 := by
          have : (run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1) ≤
              4.10 + 1 / 800 := by
            linarith [hCw.2]
          linarith
  have hDsmall : 2 ≤ k → cstar.D ≤ rsD2 := fun hk2 ↦ by
    have hzhi : zhi = rsZhi 0 := by rw [hz.2, ite_eq_right (by omega)]
    have n4 : zhi ≤ rsD2 := by
      rw [hzhi]; unfold rsZhi rsD2; rw [ite_eq_left (by norm_num)]; norm_num
    linarith [hhi, n4]
  refine ⟨hW0, ?_, ?_, ?_, ?_, ?_, ?_, by linarith [hhi, n156], hstretch_le, hDsmall⟩
  · have hA0 : (run cstar).Agrad k ((run cstar).manStart (k + 1)) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha; exact lt_irrefl 0 ha
    rw [hΩ0, sub_zero] at hΦw
    obtain ⟨hr0, hr1⟩ := abs_le.1 hAratio
    have hq : 0 < Real.sqrt ((run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
        ((run cstar).manStart (k + 1))) :=
      Real.sqrt_pos.2 (by linarith)
    have hs1 :
        Real.sqrt ((run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
          ((run cstar).manStart (k + 1))) ≤ 1.001 :=
      calc _ ≤ Real.sqrt (1.001 ^ 2) := Real.sqrt_le_sqrt (by norm_num; linarith)
        _ = 1.001 := Real.sqrt_sq (by norm_num)
    have hs0 : 0.999 ≤ Real.sqrt ((run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
        ((run cstar).manStart (k + 1))) :=
      calc (0.999 : ℝ) = Real.sqrt (0.999 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by norm_num; linarith)
    have hA1 : κ * (run cstar).Agrad k ((run cstar).t (k + 1)) =
        (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) *
        ((run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
          ((run cstar).manStart (k + 1))) := by
      field_simp
    have e : (run cstar).clock k ((run cstar).t (k + 1)) =
        (run cstar).Omega k ((run cstar).t (k + 1)) /
          Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) /
          Real.sqrt ((run cstar).Agrad k ((run cstar).t (k + 1)) / (run cstar).Agrad k
            ((run cstar).manStart (k + 1))) := by
      unfold TowerData.clock TowerData.sigmaS2
      rw [hA1, Real.sqrt_mul ha.le]
      field_simp
    rw [e]
    constructor
    · rw [le_div_iff₀ hq]
      have := mul_le_mul_of_nonneg_left hs1 (by norm_num : (0 : ℝ) ≤ 2.12)
      linarith [hΦw.1]
    · rw [div_le_iff₀ hq]
      have := mul_le_mul_of_nonneg_left hs0 (by norm_num : (0 : ℝ) ≤ 2.42)
      linarith [hΦw.2]
  · rw [hdelta]
    constructor
    · have := hAw.1; rw [le_div_iff₀ hψ] at this; linarith
    · have := hAw.2; rw [div_le_iff₀ hψ] at this; linarith
  · rw [theoremH_landing_in_W_aux_stretch (run cstar) k _ hψ hkpos]
    have hq1 : (run cstar).childC k ((run cstar).t (k + 1)) ≤
        Real.sqrt ((run cstar).childC k ((run cstar).t (k + 1)) ^ 2 +
          (run cstar).psi0 (k + 1) ^ 2) :=
      calc (run cstar).childC k ((run cstar).t (k + 1)) =
            Real.sqrt ((run cstar).childC k ((run cstar).t (k + 1)) ^ 2) :=
            (Real.sqrt_sq hCpos.le).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg ((run cstar).psi0 (k + 1))])
    have hq2 : Real.sqrt ((run cstar).childC k ((run cstar).t (k + 1)) ^ 2 +
        (run cstar).psi0 (k + 1) ^ 2) ≤
        (run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1) :=
      calc _ ≤
            Real.sqrt (((run cstar).childC k ((run cstar).t (k + 1)) +
              (run cstar).psi0 (k + 1)) ^ 2) :=
            Real.sqrt_le_sqrt (by
              have h2 :
                  0 ≤ 2 * ((run cstar).childC k ((run cstar).t (k + 1)) *
                    (run cstar).psi0 (k + 1)) := by positivity
              linarith [show ((run cstar).childC k ((run cstar).t (k + 1)) +
                  (run cstar).psi0 (k + 1)) ^ 2 =
                (run cstar).childC k ((run cstar).t (k + 1)) ^ 2 + (run cstar).psi0 (k + 1) ^ 2 +
                2 * ((run cstar).childC k ((run cstar).t (k + 1)) *
                  (run cstar).psi0 (k + 1)) by ring])
        _ = _ := Real.sqrt_sq (by linarith)
    constructor
    · calc (3.2 : ℝ) ≤ 0.991 * 3.90 := by norm_num
        _ ≤ _ := mul_le_mul hkhat.1 (by linarith [hCw.1]) (by norm_num) (by linarith [hkhat.1])
    · calc _ ≤ 1.002 * ((run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1)) :=
            mul_le_mul hkhat.2 hq2 (Real.sqrt_nonneg _) (by norm_num)
        _ ≤ 5.7 := by
            have : (run cstar).childC k ((run cstar).t (k + 1)) + (run cstar).psi0 (k + 1) ≤
                4.10 + 1 / 800 := by
              linarith [hCw.2]
            linarith
  · rw [← hSD]
    change M.R.sv + M.D ≤ 3.8
    linarith
  · have hms_le : (run cstar).manStart (k + 1) ≤ T.t k + 1.09 / T.sigmaFlat (k - 1) := by
      by_contra h
      push Not at h
      have hnn : 0 ≤ 1.09 / T.sigmaFlat (k - 1) := div_nonneg (by norm_num) (Real.sqrt_nonneg _)
      obtain ⟨s, hs⟩ : ∃ s, s =
          (T.t k + 1.09 / T.sigmaFlat (k - 1) + (run cstar).manStart (k + 1)) / 2 := ⟨_, rfl⟩
      have hs1 : T.t k ≤ s := by rw [hs]; linarith
      have hs2 : s < (run cstar).manStart (k + 1) := by rw [hs]; linarith
      have hs3 : s ≤ (run cstar).t (k + 1) := by linarith [hr.tD_gt.2]
      have hd := ((hwin cstar s ⟨hs1, hs3⟩).2.1).1 hk hs2
      rw [hs] at hd
      linarith
    have hκ : 0 < κ := by
      obtain ⟨⟨R0, -, -, K0, -, hg, -⟩, -⟩ := (hwin cstar ((run cstar).t (k + 1))
        ⟨(hr.tD_gt.1.trans hr.tD_gt.2).le, le_rfl⟩).2.2.1 k hk le_rfl
      exact hg.kappa.1
    have hF1 : 0 < T.frakA (k - 1) := by
      unfold TowerData.frakA; exact mul_pos hκ (hS.1.Aflat_pos (k - 1) (by omega))
    have hF : 0 < T.frakA k := by unfold TowerData.frakA; exact mul_pos hκ (hS.1.Aflat_pos k le_rfl)
    have e1 : 1.09 / T.sigmaFlat (k - 1) = 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
      unfold TowerData.sigmaFlat
      rw [show κ * T.Aflat (k - 1) = T.frakA (k - 1) from rfl, Real.sqrt_eq_rpow,
          Real.rpow_neg hF1.le, div_eq_mul_inv]
    have hlen : (run cstar).t (k + 1) - (run cstar).manStart (k + 1) =
        M.SD / (run cstar).varpiS k := by
      rw [eq_div_iff hϖ.ne', hSD]
      unfold TowerData.slow TowerData.varpiS
      ring
    have hθ : 0 < T.steerSched (k + 1) := by
      have h := hψ
      unfold TowerData.psi0 LayerParams.psi0 at h
      rw [hr.sched.1] at h
      rw [hr.sched.2] at h
      unfold TowerData.frakAman at h
      exact (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos ha _)).1 h
    have hϖeq : (run cstar).varpiS k =
        T.steerSched (k + 1) * (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ^
        (1 / 6 : ℝ) := by
      unfold TowerData.varpiS TowerData.psi0 LayerParams.psi0
      rw [hr.sched.1, hr.sched.2]
      unfold TowerData.frakAman
      rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add ha]
      norm_num
    have hAfk : (run cstar).Aflat k = T.Aflat k :=
      ((BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars T (run cstar) k
        hr.agrees hS.1.t_mono).1 k
        le_rfl).2.2.2.2.1
    have hwinA :=
      (((hwin cstar ((run cstar).manStart (k + 1)) ⟨hr.tD_gt.1.le, hr.tD_gt.2.le⟩).1).2.2.2.2.1
      ((run cstar).manStart (k + 1)) ⟨hr.tD_gt.1.le, le_rfl⟩).1
    rw [hAfk, le_div_iff₀ (hS.1.Aflat_pos k le_rfl)] at hwinA
    have haF : Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤
        κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)) := by
      unfold TowerData.frakA
      calc Real.exp (-(1e-6 : ℝ)) * (κ * T.Aflat k) =
            κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) := by ring
        _ ≤ κ * (run cstar).Agrad k ((run cstar).manStart (k + 1)) :=
          mul_le_mul_of_nonneg_left hwinA hκ.le
    have h6 := Real.rpow_le_rpow (by positivity) haF (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [Real.mul_rpow (Real.exp_pos _).le hF.le] at h6
    have hexp6 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) := by
      rw [← Real.exp_mul]
      have := Real.add_one_le_exp (-(1e-6 : ℝ) * (1 / 6))
      linarith
    have hF6 : 0 < T.frakA k ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos hF _
    have ha6 : 0 < (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ^ (1 / 6 : ℝ) :=
      Real.rpow_pos_of_pos ha _
    have hSD35 : M.SD ≤ 3.5 := hSDw
    have key : M.SD / (run cstar).varpiS k ≤ 3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^
        (-(1 / 6 : ℝ)) := by
      rw [hϖeq, Real.rpow_neg hF.le, div_le_iff₀ (mul_pos hθ ha6)]
      have : 3.8 * (T.steerSched (k + 1))⁻¹ * (T.frakA k ^ (1 / 6 : ℝ))⁻¹ *
          (T.steerSched (k + 1) * (κ * (run cstar).Agrad k
            ((run cstar).manStart (k + 1))) ^ (1 / 6 : ℝ)) =
          3.8 * ((κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ^ (1 / 6 : ℝ) /
            T.frakA k ^ (1 / 6 : ℝ)) := by
        field_simp
      rw [this]
      have hge : 0.999 ≤ (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) ^ (1 / 6 : ℝ) /
          T.frakA k ^ (1 / 6 : ℝ) := by
        rw [le_div_iff₀ hF6]
        calc 0.999 * T.frakA k ^ (1 / 6 : ℝ) ≤
              Real.exp (-(1e-6 : ℝ)) ^ (1 / 6 : ℝ) * T.frakA k ^ (1 / 6 : ℝ) :=
              mul_le_mul_of_nonneg_right hexp6 hF6.le
          _ ≤ _ := h6
      have := mul_le_mul_of_nonneg_left hge (by norm_num : (0 : ℝ) ≤ 3.8)
      linarith
    calc (run cstar).t (k + 1) - T.t k
        = ((run cstar).manStart (k + 1) - T.t k) +
          ((run cstar).t (k + 1) - (run cstar).manStart (k + 1)) := by ring
      _ ≤ 1.09 / T.sigmaFlat (k - 1) + M.SD / (run cstar).varpiS k :=
        add_le_add (by linarith) hlen.le
      _ ≤ T.varsigma k := by
          rw [e1]; unfold TowerData.varsigma; linarith
  · have ha' : (run cstar).xiN k ((run cstar).t (k + 1)) ≠ 0 := by
      intro h0; have h := hkpos; unfold TowerData.khat at h
      rw [h0, norm_zero, inv_zero, zero_smul, inner_zero_right] at h; exact lt_irrefl 0 h
    have hb' : (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) ≠ 0 := by
      intro h0; have h := hkpos; unfold TowerData.khat at h
      rw [h0] at h
      have : perp (0 : R2) = 0 := by
        rw [← zero_smul ℝ (0 : R2), Tower.frame2D_facts_aux_perp_smul, zero_smul, zero_smul]
      rw [this, inner_zero_left] at h; exact lt_irrefl 0 h
    exact theoremH_landing_in_W_aux_vert (run cstar) k _ ha' hb' (htauland.trans hdelta.symm)

/-- The amplitude hypotheses of chapter 07 keep the child's growth in `[0, 2 θpark / θseed]`. -/
theorem child_amp_of_hab {κ : ℝ} {Pr : Profiles} (T' : TowerData κ Pr) (k : ℕ) (ψ0 ρ' tv : ℝ)
    (hhab : ∀ R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))),
      T'.IsKinOn (k + 1) (T'.t (k + 1)) R →
      Layer.Hab R ψ0 ρ' tv (T'.t (k + 1)) (T'.t (k + 1)) ∧ Layer.HabSel R tv (T'.t (k + 1)))
    (hkin : ∃ R : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) (T'.t (k + 1))),
      T'.IsKinOn (k + 1) (T'.t (k + 1)) R)
    (hlam : (T'.P (k + 1)).Λ = Real.log (T'.growth (k + 1) (T'.t (k + 1)))) :
    ∀ u ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)),
      0 ≤ T'.growth (k + 1) u ∧ T'.growth (k + 1) u * (T'.P (k + 1)).thetaSeed ≤
        2 * (T'.P (k + 1)).thetaPark := by
  obtain ⟨R, hK⟩ := hkin
  obtain ⟨hab, hsel⟩ := hhab R hK
  have htimes := hab.times
  have hgr : ∀ s ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)), R.growth s = T'.growth (k + 1) s :=
    fun s hs ↦ by
    change R.Rhat s (T'.tIn (k + 1)) (e 0) 0 = T'.Rhat (k + 1) s (T'.tIn (k + 1)) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn (k + 1)) ⟨le_rfl, hs.1.trans hs.2⟩ s hs]
  obtain ⟨-, hmono1, -⟩ := Layer.propagator_growth_le_before_tv R ψ0 ρ' tv (T'.t (k + 1))
      (T'.t (k + 1)) hab
  have hmono2 := hsel.mono
  have htv : T'.tIn (k + 1) < tv ∧ tv < (T'.t (k + 1)) := ⟨htimes.1, htimes.2.1⟩
  have hle : ∀ u ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)), R.growth u ≤ R.growth (T'.t (k + 1)) := by
    intro u hu
    rcases le_total u tv with h | h
    · exact (hmono1 ⟨hu.1, h⟩ ⟨htv.1.le, le_rfl⟩ h).trans
          (hmono2 ⟨le_rfl, htv.2.le⟩ ⟨htv.2.le, le_rfl⟩ htv.2.le)
    · exact hmono2 ⟨h, hu.2⟩ ⟨htv.2.le, le_rfl⟩ hu.2
  have hGpos : 0 < T'.growth (k + 1) (T'.t (k + 1)) := by
    rw [← hgr (T'.t (k + 1)) ⟨htv.1.le.trans htv.2.le, le_rfl⟩]
    exact hab.growth_pos (T'.t (k + 1)) ⟨htv.1.le.trans htv.2.le, le_rfl⟩
  have hexp : Real.exp (T'.P (k + 1)).Λ = T'.growth (k + 1) (T'.t (k + 1)) := by
    rw [hlam, Real.exp_log hGpos]
  have hid : Real.exp (T'.P (k + 1)).Λ * (T'.P (k + 1)).thetaSeed = (T'.P (k + 1)).thetaPark := by
    rw [Layer.thetaSeed_eq (T'.P (k + 1))]
    have hN : (T'.P (k + 1)).N =
        Real.exp ((T'.P (k + 1)).Λ / ((T'.P (k + 1)).m0 + (T'.P (k + 1)).β)) := rfl
    have hmb : ((T'.P (k + 1)).m0 : ℝ) + (T'.P (k + 1)).β ≠ 0 := by
      have := (T'.P (k + 1)).β_pos; positivity
    have hpow : (T'.P (k + 1)).N ^ (-(((T'.P (k + 1)).m0 : ℝ) + (T'.P (k + 1)).β)) =
        (Real.exp (T'.P (k + 1)).Λ)⁻¹ := by
      rw [hN, ← Real.exp_mul, show (T'.P (k + 1)).Λ / (((T'.P (k + 1)).m0 : ℝ) + (T'.P (k + 1)).β) *
        -(((T'.P (k + 1)).m0 : ℝ) + (T'.P (k + 1)).β) =
          -(T'.P (k + 1)).Λ by field_simp, Real.exp_neg]
    rw [hpow, mul_comm (T'.P (k + 1)).thetaPark, ← mul_assoc,
        mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
  have hpark0 : 0 ≤ (T'.P (k + 1)).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_nonneg (Real.exp_pos _).le _
  intro u hu
  have hu' : u ∈ Icc (T'.tIn (k + 1)) (T'.t (k + 1)) := hu
  rw [← hgr u hu']
  refine ⟨(hab.growth_pos u hu').le, ?_⟩
  have hseed : 0 ≤ (T'.P (k + 1)).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_nonneg (Real.exp_pos _).le _
  calc R.growth u * (T'.P (k + 1)).thetaSeed ≤
        R.growth (T'.t (k + 1)) * (T'.P (k + 1)).thetaSeed := mul_le_mul_of_nonneg_right
        (hle u hu') hseed
    _ = (T'.P (k + 1)).thetaPark := by
      rw [hgr (T'.t (k + 1)) ⟨htv.1.le.trans htv.2.le, le_rfl⟩, ← hexp, hid]
    _ ≤ 2 * (T'.P (k + 1)).thetaPark := by linarith

/-- The selected run carries the state to the next stage: the state at `k + 1`, the escalation
condition, a self run, and site jet bounds for every layer. -/
theorem theoremH_state_next {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hB : ∀ c, (run c).BaseOK)
    (hdress : RunDressed T k run)
    (cstar : ControlMember flatScheme) (hD' : cstar.D ∈ Icc (1.47 : ℝ) 1.60)
    (hlam : ((run cstar).P (k + 1)).Λ =
      Real.log ((run cstar).growth (k + 1) ((run cstar).t (k + 1))))
    (ε : ℝ) (hε : 0 < ε)
    (hover : IsPartialRun T (run cstar) k cstar βnext ((run cstar).t (k + 1) + ε))
    (hboot : (∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1) + ε), StageRecords Cg Cε T (run cstar) k s) ∧
      (StagePDE Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageSizes Cg (run cstar) k ((run cstar).t (k + 1)) ∧
        StageJets Cε (run cstar) k ((run cstar).t (k + 1)) ∧
        Abs10UpTo (k + 1) ((run cstar).epsJ Cε) (fun j ↦ (run cstar).psi0 j) ∧
        TowerEstimates.TowerData.ClassFacts (run cstar) k ((run cstar).t (k + 1)) ∧
        ∀ m, 1 ≤ m → m ≤ k → (run cstar).IntervalL m ((run cstar).tIn m) ((run cstar).t (k + 1))))
    (hchild : (run cstar).ChildBuiltAt Cg (k + 1)) (hN : NStar βnext ≤ (run cstar).N (k + 1))
    (hamp : ∀ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1)
      ((run cstar).t (k + 1))),
      (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R →
      Layer.AmpBound ((run cstar).P (k + 1)) R)
    (hjetk1 : SiteJetBounds (run cstar) ((run cstar).epsJ Cε) (k + 1) ((run cstar).t (k + 1)))
    (hkin1 : (∃ R : RecipeKin κ ((run cstar).P (k + 1)).M ((run cstar).bg (k + 1)
      ((run cstar).t (k + 1))),
      (run cstar).IsKinOn (k + 1) ((run cstar).t (k + 1)) R ∧
      (∀ t' ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).t (k + 1)),
        0 ≤ R.growth t' ∧ R.growth t' * ((run cstar).P (k + 1)).thetaSeed ≤
          2 * ((run cstar).P (k + 1)).thetaPark) ∧
      ∃ K : S4Const, S4Hyp R ((run cstar).P (k + 1)) K ∧
        GaugeHyp κ ((run cstar).P (k + 1)) ((run cstar).bg (k + 1) ((run cstar).t (k + 1))) K
          ((run cstar).N k) (Cg ((run cstar).P (k + 1)).β) ∧
        Layer.S4GlobalHyp ((run cstar).bg (k + 1) ((run cstar).t (k + 1)))
          ((run cstar).P (k + 1)) K))
    (hH1own1 : ∃ C : ℝ, 0 < C ∧
      2 * C ≤ ((run cstar).P (k + 1)).gauge (Cg ((run cstar).P (k + 1)).β) ∧
      (run cstar).H1m (k + 1) C ((run cstar).t (k + 1)))
    (hW : (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 ∧
      (run cstar).clock k ((run cstar).t (k + 1)) ∈ Icc (2.12 : ℝ) 2.42 ∧
      (run cstar).delta k ((run cstar).t (k + 1)) ∈
        Icc (0.175 * (run cstar).psi0 (k + 1)) (0.311 * (run cstar).psi0 (k + 1)) ∧
      (run cstar).psi0 (k + 1) * ‖(run cstar).xiN (k + 1) ((run cstar).t (k + 1))‖ ∈
        Icc (3.2 : ℝ) 5.7 ∧
      (run cstar).slow k ((run cstar).t (k + 1)) ≤ 3.8 ∧
      (run cstar).t (k + 1) - T.t k ≤ T.varsigma k ∧
      ((run cstar).xiN (k + 1) ((run cstar).t (k + 1)) =
        ((run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 1) • e 1 ∧
      0 < (run cstar).xiN (k + 1) ((run cstar).t (k + 1)) 1))
    (hstrain : (run cstar).strain (k + 1) (T.t k) ((run cstar).t (k + 1)) ≤
      2.2 + 5.7 / (run cstar).psi0 (k + 1))
    (hbirth : ∃ tv : ℝ, (run cstar).tIn (k + 1) < tv ∧ tv < (run cstar).t (k + 1) ∧
      (∀ t' ∈ Icc ((run cstar).tIn (k + 1)) ((run cstar).tIn (k + 1) +
        ((run cstar).N ((k + 1) - 1))⁻¹),
        ‖(run cstar).Rhat (k + 1) t' ((run cstar).tIn (k + 1))‖ ≤ Real.exp 3) ∧
      MonotoneOn ((run cstar).growth (k + 1)) (Icc tv ((run cstar).t (k + 1))) ∧
      (∀ t' ∈ Ico tv ((run cstar).t (k + 1)), 0 < (run cstar).whatD (k + 1) t') ∧
      (run cstar).whatD (k + 1) ((run cstar).t (k + 1)) = 0 ∧ Real.exp ((run cstar).P (k + 1)).Λ =
        (run cstar).growth (k + 1) ((run cstar).t (k + 1)))
    (hgain : 0 < (run cstar).growth (k + 1) ((run cstar).t (k + 1)) ∧
      0.634 * T.rho k ^ (1 / 2 : ℝ) ≤ ((run cstar).P (k + 1)).Λ)
    (hsmooth : ContDiffOn ℝ ∞ (run cstar).ψ (Icc (T.t k) ((run cstar).t (k + 1) + ε))) :
    (run cstar).State Cg (k + 1) ∧
    SolutionConstruction.Escalation.Esc NStar κ (run cstar).frakA (run cstar).rho (k + 1) βnext ∧
    (run cstar).IsStageRun flatScheme (run cstar) k cstar βnext ∧ (run cstar).SelfRun (k + 1) ∧
    (∀ i, i ≤ k + 1 → ∀ s ∈ Icc ((run cstar).t i) ((run cstar).t (k + 1)),
      SiteJetBounds (run cstar) ((run cstar).epsJ Cε) i s) := by
  have H : StateNextInputs NStar Cg Cε Nrow Kexp T (run cstar) k βnext cstar ε :=
    ⟨hD, hrun cstar, hB cstar, (hdress cstar).1, hD', hlam, hε, hover, hboot.1, hboot.2.1,
      hboot.2.2.1, hboot.2.2.2.1,
      hboot.2.2.2.2.1, hboot.2.2.2.2.2.1, hboot.2.2.2.2.2.2, hchild, hN, hamp, hjetk1, hkin1,
        hH1own1, hW, hstrain, hbirth, hgain, hsmooth⟩
  obtain ⟨hself1, hself2⟩ := H.selfRun
  exact ⟨⟨H.stateRed, H.statePDE⟩, H.red_S7.2.2.2.2, hself1, hself2, H.jetsHist⟩

/-- The initial slope of the hump of the selected run lies in `[1, 1.4112]`. -/
private theorem theoremH_aux_sigmav {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hdress : RunDressed T k run)
    (cstar : ControlMember flatScheme) :
    ∀ sv σv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) < 1) →
      overTilt ((run cstar).psi0 (k + 1)) (flatControl sv)
        ((run cstar).childC k ((run cstar).ofSlow k sv)) = 1 →
      HasDerivWithinAt (fun s ↦
        overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s))) σv
        (Iic sv) sv → 1 ≤ σv ∧ σv ≤ 1.4112 := by
  intro sv σv hsv hbef hcr hder
  obtain ⟨-, c₀, Θ₀, w, hbox, d, hd1, hbig, hsmall, M, _, htraj⟩ := hdress cstar
  have hk : 1 ≤ k := hD.hk
  obtain ⟨heps, hΛ, hη⟩ := chain_drive_man_dressed_aux_boxNum k hk d hbig hsmall
  have hψ : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hψ' : (run cstar).psi0 (k + 1) ≤ 1 / 100 := hbox.1.ψ₀_le
  have hpi : (run cstar).psi0 (k + 1) < π / 2 := by linarith [Real.pi_gt_three]
  have htanpos : 0 < Real.tan ((run cstar).psi0 (k + 1)) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ hpi
  obtain ⟨hsv1, -, -, -, -, hσpos, -, -⟩ := stretch_bound_run_aux hbox d hd1 heps hΛ hη M.R
  have hRle : M.R.sv ≤ M.SD := by
    change M.R.sv ≤ M.R.sv + M.D; linarith [M.D_pos]
  have hxz : ∀ s ∈ Icc 0 M.R.sv, M.R.x s = (run cstar).zOf k s := by
    intro s hs
    have h := htraj s ⟨hs.1, hs.2.trans hRle⟩
    unfold ReducedSystem.FlatManoeuvre.traj at h
    rwa [ite_eq_left hs.2] at h
  have hCz : ∀ s, ((run cstar).zOf k s).C = (run cstar).childC k ((run cstar).ofSlow k s) :=
    fun s ↦ rfl
  have hsvR : sv = M.R.sv := by
    rcases lt_trichotomy sv M.R.sv with h | h | h
    · exfalso
      have h1 := M.R.before sv ⟨hsv.le, h⟩
      rw [hxz sv ⟨hsv.le, h.le⟩, hCz] at h1
      linarith [hcr]
    · exact h
    · exfalso
      have h1 := hbef M.R.sv ⟨M.R.sv_pos.le, h⟩
      have h2 := M.R.crossing
      rw [hxz M.R.sv ⟨M.R.sv_pos.le, le_rfl⟩, hCz] at h2
      linarith
  subst hsvR
  obtain ⟨hxc, hxd⟩ := M.R.solves
  set f : ℝ → ℝ := fun t ↦ (M.R.x t).C with hf
  set g : ℝ → ℝ := fun t ↦ (M.R.x t).Φ + (d.Λ t * (M.R.x t).C + d.ηadd t) with hg
  have hfd : ∀ t ∈ Ioo 0 M.R.sv, HasDerivAt f (g t) t := fun t ht ↦
    ((hasDerivAt_pi.1 (hxd t ht)) 0).congr_deriv
      (ReducedSystem.flat_preCrossingRun_exists_field_aux _ d t (M.R.x t)).1
  have hd1' := hd1
  obtain ⟨-, -, -, hΛc, hηc⟩ := hd1'
  have hgc : ContinuousWithinAt g (Icc 0 M.R.sv) M.R.sv := by
    have hx := hxc M.R.sv ⟨M.R.sv_pos.le, le_rfl⟩
    have hC : ContinuousWithinAt f (Icc 0 M.R.sv) M.R.sv :=
      ((continuous_apply 0).continuousAt).comp_continuousWithinAt hx
    have hΦ : ContinuousWithinAt (fun t ↦ (M.R.x t).Φ) (Icc 0 M.R.sv) M.R.sv :=
      ((continuous_apply 1).continuousAt).comp_continuousWithinAt hx
    exact hΦ.add (((hΛc.continuous.continuousAt).continuousWithinAt.mul hC).add
      (hηc.continuous.continuousAt).continuousWithinAt)
  have hL : HasDerivWithinAt f (g M.R.sv) (Iic M.R.sv) M.R.sv := by
    have hdiff : DifferentiableOn ℝ f (Ioo 0 M.R.sv) := fun t ht ↦
      (hfd t ht).differentiableAt.differentiableWithinAt
    have hcont : ContinuousWithinAt f (Ioo 0 M.R.sv) M.R.sv :=
      (((continuous_apply 0).continuousAt).comp_continuousWithinAt
        (hxc M.R.sv ⟨M.R.sv_pos.le, le_rfl⟩)).mono
        Ioo_subset_Icc_self
    have hmem : Ioo 0 M.R.sv ∈ nhdsWithin M.R.sv (Iio M.R.sv) := Ioo_mem_nhdsLT M.R.sv_pos
    refine hasDerivWithinAt_Iic_of_tendsto_deriv hdiff hcont hmem ?_
    have h1 : Filter.Tendsto g (nhdsWithin M.R.sv (Iio M.R.sv)) (nhds (g M.R.sv)) := by
      have h2 := (hgc.mono Ioo_subset_Icc_self).tendsto
      rwa [nhdsWithin_Ioo_eq_nhdsLT M.R.sv_pos] at h2
    refine h1.congr' ?_
    filter_upwards [hmem] with t ht using ((hfd t ht).deriv).symm
  have hβL : HasDerivWithinAt
      (fun s ↦ overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)))
      (g M.R.sv * Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1))
        (Iic M.R.sv) M.R.sv := by
    have h := (hL.mul_const (Real.tan ((run cstar).psi0 (k + 1)))).div_const
        ((run cstar).psi0 (k + 1))
    have heq : ∀ t ∈ Icc 1 M.R.sv, overTilt ((run cstar).psi0 (k + 1)) (flatControl t)
        ((run cstar).childC k ((run cstar).ofSlow k t)) =
        f t * Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1) := by
      intro t ht
      rw [← hCz, ← hxz t ⟨by linarith [ht.1], ht.2⟩]
      unfold overTilt flatControl
      rw [ReducedSystem.flatStep_of_one_le t ht.1, mul_one]
    refine h.congr_of_eventuallyEq ?_ (heq M.R.sv ⟨hsv1.le, le_rfl⟩)
    filter_upwards [Icc_mem_nhdsLE hsv1] with t ht using heq t ht
  have hσeq : σv = ReducedSystem.dressedCoastSigma ((run cstar).psi0 (k + 1)) d M.R.sv
      (M.R.x M.R.sv) := by
    have := (uniqueDiffWithinAt_Iic M.R.sv).eq_deriv _ hder hβL
    rw [this]
    unfold ReducedSystem.dressedCoastSigma ReducedSystem.Dressing.η
    rfl
  have hΦsv : 0 < (M.R.x M.R.sv).Φ + d.η M.R.sv (M.R.x M.R.sv).C := by
    unfold ReducedSystem.dressedCoastSigma at hσpos
    rw [mul_div_assoc] at hσpos
    exact (pos_iff_pos_of_mul_pos hσpos).2 (div_pos htanpos hψ)
  obtain ⟨-, hσI⟩ := dressed_cert hD.lw k hk hbox d hd1 hbig hsmall M.R hΦsv
  rw [← hσeq] at hσI
  exact ⟨by linarith [hσI.1], hσI.2⟩

/-- The flat over-tilt is at most `1.35` when `C tan ψ0 / ψ0 ≤ 1.35` near the start of the hump. -/
private theorem theoremH_aux_betaex_aux_beta {ψ₀ σv D u C : ℝ} (hσ : 0 ≤ σv ∧ σv ≤ 1.4112)
    (hD : 0 < D ∧ D ≤ 1.60)
    (hu : 0 ≤ u ∧ u ≤ D) (hC : u ≤ 1 / 5 → C * Real.tan ψ₀ / ψ₀ ≤ 1.35) :
    ReducedSystem.flatBeta ψ₀ σv D u C ≤ 1.35 := by
  obtain ⟨hH0, hH1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
  obtain ⟨hG0, _⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux
      ((u - D + ReducedSystem.u0) / ReducedSystem.u0)
  have hb0 : 0 ≤ bProfile σv D u := bProfile_nonneg hσ.1 hu.1
  have hb1 : bProfile σv D u ≤ 4 * σv * D / 27 := bProfile_le_bhat hσ.1 hD.1 hu.1 hu.2
  have hb2 : 4 * σv * D / 27 ≤ 0.3346 := by nlinarith [hσ.1, hσ.2, hD.1, hD.2]
  have hT2 : 1 + ReducedSystem.flatHump σv D u ≤ 1.35 := by
    unfold ReducedSystem.flatHump
    nlinarith [mul_nonneg hb0 hG0]
  unfold ReducedSystem.flatBeta
  rcases le_or_gt u (1 / 5) with hle | hgt
  · have h1 := hC hle
    nlinarith [mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 hH1), mul_le_mul_of_nonneg_right hT2 hH0]
  · have hH : flatStep (u / ReducedSystem.u0) = 1 :=
      ReducedSystem.flatStep_of_one_le _
        (by unfold ReducedSystem.u0; rw [le_div_iff₀ (by norm_num)]; linarith)
    rw [hH]; linarith

/-- During the hump of the selected run the flat over-tilt stays at most `1.35`. -/
theorem theoremH_aux_betaex {κ : ℝ} {Pr : Profiles} (NStar Cg Cε Nrow : ℝ → ℝ) (Kexp : ℕ)
    (T : TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (hD : HStageHyps NStar Cg Cε Nrow Kexp T k βnext)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T.IsStageRun flatScheme (run c) k c βnext) (hdress : RunDressed T k run)
    (cstar : ControlMember flatScheme)
    (hrec : ∀ s ∈ Icc (T.t k) ((run cstar).t (k + 1)), StageRecords Cg Cε T (run cstar) k s) :
    ∀ sv σv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s)) < 1) →
      overTilt ((run cstar).psi0 (k + 1)) (flatControl sv)
        ((run cstar).childC k ((run cstar).ofSlow k sv)) = 1 →
      HasDerivWithinAt (fun s ↦
        overTilt ((run cstar).psi0 (k + 1)) (flatControl s)
        ((run cstar).childC k ((run cstar).ofSlow k s))) σv
        (Iic sv) sv →
      ∀ s ∈ Icc sv (sv + cstar.D),
        ReducedSystem.flatBeta ((run cstar).psi0 (k + 1)) σv cstar.D (s - sv)
          ((run cstar).childC k ((run cstar).ofSlow k s)) ≤ 1.35 := by
  intro sv σv hsv hbefore hcross hder s hs
  obtain ⟨hψ800, c₀, Θ₀, w, hbox, d, hd1, hbig, hsmall, M, hMD, htraj⟩ := hdress cstar
  have hψ0 : 0 < (run cstar).psi0 (k + 1) := hbox.1.ψ₀_pos
  have hψ01 : (run cstar).psi0 (k + 1) ≤ 1 / 100 := hbox.1.ψ₀_le
  have hψ001 : (run cstar).psi0 (k + 1) ≤ 0.01 := hψ800.trans (by norm_num)
  have hκ : 0 < κ := hD.kpos
  have hk : 1 ≤ k := hD.hk
  have hSR := hD.state.1
  have hDpos : 0 < cstar.D := cstar.pos
  have hD16 : cstar.D ≤ 1.60 := cstar.le
  obtain ⟨htan0, _, htan2⟩ := excursion_le_aux_tan _ hψ0 hψ001
  have hms_tD : (run cstar).manStart (k + 1) < (run cstar).t (k + 1) := (hrun cstar).tD_gt.2
  have htk_ms : T.t k < (run cstar).manStart (k + 1) := (hrun cstar).win_pos
  have hAflat : 0 < (run cstar).Aflat k := by
    rw [((TowerEstimates.TowerData.agrees_scalars T (run cstar) k
        (hrun cstar).agrees hSR.t_mono).1 k
        le_rfl).2.2.2.2.1]
    exact hSR.Aflat_pos k le_rfl
  have hAms : 0 < (run cstar).Agrad k ((run cstar).manStart (k + 1)) := by
    have h1 := ((hrec ((run cstar).manStart (k + 1)) ⟨htk_ms.le, hms_tD.le⟩).1.2.2.2.2.1
      ((run cstar).manStart (k + 1)) ⟨htk_ms.le, le_rfl⟩).1
    rw [le_div_iff₀ hAflat] at h1
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAflat) h1
  have hϖ : 0 < (run cstar).varpiS k := mul_pos hψ0 (Real.sqrt_pos.2 (mul_pos hκ hAms))
  have hslow_of : ∀ s, (run cstar).slow k ((run cstar).ofSlow k s) = s := by
    intro s
    unfold TowerData.slow TowerData.ofSlow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this, show (run cstar).manStart (k + 1) + s / (run cstar).varpiS k -
        (run cstar).manStart (k + 1) = s / (run cstar).varpiS k by ring, mul_div_cancel₀ _ hϖ.ne']
  have hof_slow : ∀ u, (run cstar).ofSlow k ((run cstar).slow k u) = u := by
    intro u
    unfold TowerData.slow TowerData.ofSlow
    have : (run cstar).psi0 (k + 1) *
        Real.sqrt (κ * (run cstar).Agrad k ((run cstar).manStart (k + 1))) =
        (run cstar).varpiS k := rfl
    rw [this]; field_simp; ring
  have hofs_le : ∀ a b, a ≤ b → (run cstar).ofSlow k a ≤ (run cstar).ofSlow k b := by
    intro a b h
    unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right h hϖ.le
    linarith
  have hofs0 : (run cstar).ofSlow k 0 = (run cstar).manStart (k + 1) := by
    unfold TowerData.ofSlow; simp
  obtain ⟨ψref, -, -, sv₀, σv₀, hsv₀, hbefore₀, hcross₀, -, -, hSD⟩ := (hrun cstar).manoeuvre
  have hsv0 : sv₀ = sv := Evolution.Tower.crossed_unique (run cstar) k ⟨hsv₀, hbefore₀, hcross₀⟩
      ⟨hsv, hbefore, hcross⟩
  rw [hsv0] at hSD
  have htD : (run cstar).ofSlow k (sv + cstar.D) = (run cstar).t (k + 1) := by rw [← hSD, hof_slow]
  have hofs_mem : ∀ s' ∈ Icc sv (sv + cstar.D), (run cstar).manStart (k + 1) ≤
      (run cstar).ofSlow k s' ∧
      (run cstar).ofSlow k s' ≤ (run cstar).t (k + 1) := fun s' hs' ↦
    ⟨by rw [← hofs0]; exact hofs_le _ _ (hsv.le.trans hs'.1),
      by rw [← htD]; exact hofs_le _ _ hs'.2⟩
  have hsizes : (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.ε₂ s| ≤ 0.0015 ∧ |d.ε₃ s| ≤ 0.0015) ∧
      (∀ s, |d.Λ s| ≤ 0.00032) ∧
      ∀ s, |d.ηadd s| ≤ 0.002 := by
    rcases Nat.lt_or_ge k 2 with h2 | h2
    · have h1 : k = 1 := by omega
      have hb := hbig h1
      exact ⟨fun s ↦ ⟨hb.eps1 s, hb.eps2 s, hb.eps3 s⟩, hb.lam, fun s ↦
          (hb.eta s).trans (by norm_num)⟩
    · have hb := hsmall h2
      exact ⟨fun s ↦ ⟨(hb.eps1 s).trans (by norm_num), (hb.eps2 s).trans (by norm_num),
          (hb.eps3 s).trans (by norm_num)⟩,
        fun s ↦ (hb.lam s).trans (by norm_num), fun s ↦ (hb.eta s).trans (by norm_num)⟩
  have hzC : ∀ s, ((run cstar).zOf k s).C = (run cstar).childC k ((run cstar).ofSlow k s) :=
    fun s ↦ by simp [TowerData.zOf, St.C]
  have hMSD : M.SD = M.R.sv + cstar.D := by rw [← hMD]; rfl
  have hxz : ∀ s ∈ Icc 0 M.R.sv, M.R.x s = (run cstar).zOf k s := by
    intro s hs
    have h := htraj s ⟨hs.1, by rw [hMSD]; exact hs.2.trans (le_add_of_nonneg_right hDpos.le)⟩
    unfold ReducedSystem.FlatManoeuvre.traj at h
    rwa [ite_eq_left hs.2] at h
  have hOTtraj := M.overTilt
  have hyz : ∀ s ∈ Icc M.R.sv (M.R.sv + cstar.D), M.y s = (run cstar).zOf k s := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h, hOTtraj.1]; exact hxz _ ⟨M.R.sv_pos.le, le_rfl⟩
    · have h' := htraj s ⟨M.R.sv_pos.le.trans hs.1, by rw [hMSD]; exact hs.2⟩
      unfold ReducedSystem.FlatManoeuvre.traj at h'
      rw [ite_eq_right (not_le.2 h), ite_eq_left (by rw [hMD]; exact hs.2)] at h'
      exact h'
  have hMsv : M.R.sv = sv := by
    rcases lt_trichotomy M.R.sv sv with h | h | h
    · exfalso
      have h1 := hbefore M.R.sv ⟨M.R.sv_pos.le, h⟩
      have h2 := M.R.crossing
      rw [hxz _ ⟨M.R.sv_pos.le, le_rfl⟩, hzC] at h2
      linarith
    · exact h
    · exfalso
      have h1 := M.R.before sv ⟨hsv.le, h⟩
      rw [hxz _ ⟨hsv.le, h.le⟩, hzC] at h1
      linarith [hcross]
  obtain ⟨hsv1, hCsv, -, -, -, -, hCvpos, hCv1le⟩ :=
    stretch_bound_run_aux ⟨hbox.1, hbox.2⟩ d hd1 hsizes.1 hsizes.2.1 hsizes.2.2 M.R
  rw [hMD] at hOTtraj
  rw [hMsv] at hOTtraj hxz hyz hsv1 hCsv hCvpos hCv1le
  set σM := ReducedSystem.dressedCoastSigma ((run cstar).psi0 (k + 1)) d sv (M.R.x sv) with hσMdef
  have hsol := M.R.solves
  rw [hMsv] at hsol
  obtain ⟨hxc, hxd⟩ := hsol
  have hzc0 : ContinuousOn ((run cstar).zOf k) (Icc 0 sv) := hxc.congr fun s hs ↦ (hxz s hs).symm
  have hzd0 : ∀ s ∈ Ioo 0 sv, HasDerivAt ((run cstar).zOf k)
      (ReducedSystem.dressedRsField ((run cstar).psi0 (k + 1)) d s (flatControl s)
        ((run cstar).zOf k s)) s := by
    intro s hs
    have h := hxd s hs
    rw [hxz s ⟨hs.1.le, hs.2.le⟩] at h
    exact h.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs.1 hs.2) fun s' hs' ↦
        (hxz s' ⟨hs'.1.le, hs'.2.le⟩).symm)
  have hσeq : σv = σM := by
    have h := hab_aux_landing_aux_sigma hd1 hψ0 hψ01 hsv1.le ((run cstar).zOf k) hzc0 hzd0
      (by simpa only [hzC] using hder)
    rw [h, hσMdef, hxz sv ⟨hsv.le, le_rfl⟩]
  obtain ⟨hσ1, hσ2⟩ := theoremH_aux_sigmav NStar Cg Cε Nrow Kexp T k βnext hD run hdress cstar sv σv
      hsv hbefore hcross hder
  have hσM : 0 ≤ σM ∧ σM ≤ 1.4112 := ⟨by rw [← hσeq]; linarith, by rw [← hσeq]; exact hσ2⟩
  have hfloor : ∀ s' ∈ Icc sv (sv + cstar.D),
      (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) ≤ (M.y s').C := by
    intro s' hs'
    obtain ⟨hms_u, hu_tD⟩ := hofs_mem s' hs'
    have hdrv := (hrec _ ⟨htk_ms.le.trans hms_u, hu_tD⟩).2.1
    rw [hyz s' hs', hzC]
    exact hdrv.2.2.1 hms_u ⟨sv, ⟨hsv.le, by rw [hslow_of]; exact hs'.1⟩, hcross⟩
  have hcap : ∀ s' ∈ Icc sv (sv + cstar.D), |(M.y s').C| ≤ 7 := by
    intro s' hs'
    obtain ⟨hms_u, hu_tD⟩ := hofs_mem s' hs'
    have hdrv := (hrec _ ⟨htk_ms.le.trans hms_u, hu_tD⟩).2.1
    have hlo := (div_pos hψ0 htan0).le.trans (hfloor s' hs')
    rw [abs_of_nonneg hlo, hyz s' hs', hzC]
    exact hdrv.2.2.2.2.1 hms_u
  have hyd : ∀ s' ∈ Ioo sv (sv + cstar.D),
      HasDerivAt M.y (ReducedSystem.dressedRsField ((run cstar).psi0 (k + 1)) d s'
      (ReducedSystem.flatRealizedControl ((run cstar).psi0 (k + 1)) σM cstar.D sv
        (fun τ ↦ (M.y τ).C) s')
        (M.y s')) s' := by
    intro s' hs'
    have h := hOTtraj.2.2 s' hs'
    have hC : 0 < (M.y s').C := (div_pos hψ0 htan0).trans_le (hfloor s' ⟨hs'.1.le, hs'.2.le⟩)
    have hctl : ReducedSystem.flatRealizedControl ((run cstar).psi0 (k + 1)) σM cstar.D sv
        (fun τ ↦ (M.y τ).C) s' =
        ReducedSystem.flatOverTiltControl ((run cstar).psi0 (k + 1)) σM cstar.D (s' - sv)
          (M.y s').C := by
      unfold ReducedSystem.flatRealizedControl; rw [ite_eq_right (not_le.2 hs'.1),
          ite_eq_left hs'.2.le]
    rw [hctl, ReducedSystem.flat_bridge _ _ _ _ _ d _ hψ0 hC]
    exact h
  have hpost := dressed_post_cap ((run cstar).psi0 (k + 1)) σM cstar.D sv (sv + cstar.D) hψ0 hψ001
      hσM ⟨hDpos, hD16⟩ hsv
    (by linarith) d hsizes.1 hsizes.2.1 hsizes.2.2 M.y hOTtraj.2.1 (fun τ ↦ (M.y τ).C)
      (fun _ _ ↦ rfl) hyd hfloor hcap
  have hysv : M.y sv = M.R.x sv := hOTtraj.1
  have hΦsv : (M.y sv).Φ ≤ 1.4136 := by
    rw [hysv]
    have hid : σM * ((run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1))) =
        (M.R.x sv).Φ + d.η sv (M.R.x sv).C := by
      have hψne := hψ0.ne'
      have htne := htan0.ne'
      rw [hσMdef]; unfold ReducedSystem.dressedCoastSigma; field_simp
    have hη : d.η sv (M.R.x sv).C = d.Λ sv * (M.R.x sv).C + d.ηadd sv := rfl
    have hΛ := abs_le.1 (hsizes.2.1 sv)
    have hηa := abs_le.1 (hsizes.2.2 sv)
    have hCv1 : (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) ≤ 1 := by
      rw [← hCsv]; exact hCv1le
    have hCv0 : 0 < (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) :=
      div_pos hψ0 htan0
    have h1 : σM * ((run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1))) ≤ 1.4112 :=
      calc σM * ((run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)))
          ≤ 1.4112 * ((run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1))) :=
            mul_le_mul_of_nonneg_right hσM.2 hCv0.le
        _ ≤ 1.4112 * 1 := mul_le_mul_of_nonneg_left hCv1 (by norm_num)
        _ = 1.4112 := by norm_num
    have h2 : -(d.Λ sv * (M.R.x sv).C) ≤ 0.00032 := by cega
    linarith [hηa.1]
  rw [← hzC, ← hyz s hs, hσeq]
  refine theoremH_aux_betaex_aux_beta hσM ⟨hDpos, hD16⟩
      ⟨by linarith [hs.1], by linarith [hs.2]⟩ fun hu ↦ ?_
  have h2 := (hpost s hs).2
  rw [hysv, hCsv] at h2
  rw [hysv] at hΦsv
  have hCv1 : (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) *
      (Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1)) = 1 := by
    have hψne := hψ0.ne'
    have htne := htan0.ne'
    field_simp
  have htr : Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1) ≤ 1.0001 := by
    rw [div_le_iff₀ hψ0]; exact htan2
  have htr0 : 0 < Real.tan ((run cstar).psi0 (k + 1)) / (run cstar).psi0 (k + 1) :=
    div_pos htan0 hψ0
  have hu0 : 0 ≤ s - sv := by linarith [hs.1]
  have hA : ((M.R.x sv).Φ + 0.0043) * (s - sv) ≤ 1.4179 * (1 / 5) :=
    calc ((M.R.x sv).Φ + 0.0043) * (s - sv) ≤
          1.4179 * (s - sv) := mul_le_mul_of_nonneg_right (by linarith) hu0
      _ ≤ 1.4179 * (1 / 5) := mul_le_mul_of_nonneg_left hu (by norm_num)
  have hB : (s - sv) ^ 2 ≤ (1 / 5) ^ 2 := pow_le_pow_left₀ hu0 hu 2
  have hinc : (M.y s).C - (run cstar).psi0 (k + 1) / Real.tan ((run cstar).psi0 (k + 1)) ≤
      0.3107 := by
    linarith
  rw [mul_div_assoc]
  have hm := mul_le_mul_of_nonneg_right hinc htr0.le
  nlinarith [hm, hCv1, htr, htr0]

/-- After rescaled time `1.15` of the free window, the ratio `W / Θ` of a perturbed gap solution is
at least `0.619`. -/
theorem theoremH_aux_win_aux_floor (om p q z Θ W : ℝ → ℝ) (μm μp νm νp Tw : ℝ)
    (hs : Fan.SolvesGapPert om p q z Θ W Tw)
    (hfeed : ∀ t ∈ Ioo 0 Tw, 1 - μm ≤ p t * (1 + z t ^ 2) ∧ p t * (1 + z t ^ 2) ≤ 1 + μp)
    (htorque : ∀ t ∈ Ioo 0 Tw, 1 - νm ≤ q t ∧ q t ≤ 1 + νp) (hμm1 : μm < 1)
    (hpos : ∀ t ∈ Icc 0 Tw, 0 < Θ t ∧ 0 ≤ W t) (hνm : νm ≤ 1 / 125) (hμp : μp ≤ 3 / 200) :
    ∀ t ∈ Icc 0 Tw, 1.15 ≤ t → 0.619 ≤ W t / Θ t := by
  have hΘ : ∀ t ∈ Icc 0 Tw, 0 < Θ t := fun t ht ↦ (hpos t ht).1
  have hric := Fan.pert_riccati om p q z Θ W Tw hs hΘ
  have hrate : ∀ t ∈ Ioo 0 Tw, W t / Θ t ≤ 0.6195 → 0.6024 ≤ q t - p t * (W t / Θ t) ^ 2 := by
    intro t ht hr
    have htI : t ∈ Icc 0 Tw := Ioo_subset_Icc_self ht
    obtain ⟨hf1, hf2⟩ := hfeed t ht
    obtain ⟨hq1, -⟩ := htorque t ht
    have hp0 : 0 < p t := by nlinarith
    have hp1 : p t ≤ 1 + μp := by nlinarith
    have hr0 : 0 ≤ W t / Θ t := div_nonneg (hpos t htI).2 (hΘ t htI).le
    have hr2 : (W t / Θ t) ^ 2 ≤ 0.6195 ^ 2 := pow_le_pow_left₀ hr0 hr 2
    have hpr : p t * (W t / Θ t) ^ 2 ≤ (1 + μp) * 0.6195 ^ 2 :=
      mul_le_mul hp1 hr2 (sq_nonneg _) (by linarith)
    nlinarith
  have hrc : ContinuousOn (fun s ↦ W s / Θ s) (Icc 0 Tw) :=
    hs.cont_W.div hs.cont_Θ (fun t ht ↦ (hΘ t ht).ne')
  have hfc : ContinuousOn (fun s ↦ -(W s / Θ s)) (Icc 0 Tw) := hrc.neg
  intro t ht h115
  have hT : (1.15 : ℝ) ≤ Tw := h115.trans ht.2
  have hd : ∀ x ∈ Ioo 0 Tw,
      HasDerivWithinAt (fun s ↦ -(W s / Θ s)) (-(q x - p x * (W x / Θ x) ^ 2)) (Ici x) x :=
    fun x hx ↦ ((hric x hx).1.neg).hasDerivWithinAt
  have h1 : 0.6195 ≤ W 1.15 / Θ 1.15 := by
    have h01 : (0.1 : ℝ) ∈ Icc 0 Tw := ⟨by norm_num, by linarith⟩
    have ha : -(W 0.1 / Θ 0.1) ≤ -0.59 * (0.1 : ℝ) + 0.059 := by
      have := div_nonneg (hpos 0.1 h01).2 (hΘ 0.1 h01).le
      norm_num; linarith
    have key := image_le_of_deriv_right_lt_deriv_boundary (a := 0.1) (b := 1.15)
      (f := fun s ↦ -(W s / Θ s)) (f' := fun s ↦ -(q s - p s * (W s / Θ s) ^ 2))
      (hfc.mono (Icc_subset_Icc (by norm_num) hT))
      (fun x hx ↦ hd x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (B := fun s ↦ -0.59 * s + 0.059) (B' := fun _ ↦ -0.59) ha
      (fun x ↦
        (((hasDerivAt_id' x).const_mul (-0.59 : ℝ)).add_const (0.059 : ℝ)).congr_deriv (by ring))
      (fun x hx heq ↦ by
        have hxI : x ∈ Ioo (0 : ℝ) Tw :=
          ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2.trans_le hT⟩
        have hr : W x / Θ x ≤ 0.6195 := by linarith only [heq, hx.2]
        have hb := hrate x hxI hr
        linarith only [hb])
    have h' : -(W 1.15 / Θ 1.15) ≤ -0.59 * (1.15 : ℝ) + 0.059 := key ⟨by norm_num, le_rfl⟩
    linarith
  have key2 := image_le_of_deriv_right_lt_deriv_boundary (a := 1.15) (b := Tw)
    (f := fun s ↦ -(W s / Θ s)) (f' := fun s ↦ -(q s - p s * (W s / Θ s) ^ 2))
    (hfc.mono (Icc_subset_Icc (by norm_num) le_rfl))
    (fun x hx ↦ hd x ⟨by linarith [hx.1], hx.2⟩)
    (B := fun _ ↦ -0.619) (B' := fun _ ↦ 0)
    (show -(W 1.15 / Θ 1.15) ≤ -0.619 by linarith)
    (fun x ↦ hasDerivAt_const x (-0.619))
    (fun x hx heq ↦ by
      have hxI : x ∈ Ioo (0 : ℝ) Tw := ⟨lt_of_lt_of_le (by norm_num) hx.1, hx.2⟩
      have hr : W x / Θ x ≤ 0.6195 := by linarith only [heq]
      have hb := hrate x hxI hr
      linarith only [hb])
  have h' : -(W t / Θ t) ≤ -0.619 := key2 ⟨h115, ht.2⟩
  linarith

end Tower
end BoussinesqBlowup
