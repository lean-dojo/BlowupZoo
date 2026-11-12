/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.LocalStep
import BoussinesqBlowup.Original.Evolution.Parity
import BoussinesqBlowup.Original.StageStep.TheoremH.ChildLayer.Hypotheses
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Tower.BaseRun.Built.Reduced
import BoussinesqBlowup.Original.Lit.PotentialTheory
public import BoussinesqBlowup.Original.Evolution.StageLaws.StageLaw.Regularity

/-!
# The local step of the base stage and the built child

Proves the local step of the base stage (`base_local_step`): every partial base run with its step
facts extends by a short time, before the crossing (`base_repack_man_pre`), at it
(`base_repack_man_atCross`) or after it (`base_repack_man_crossed`). It then checks the numbers,
the gauge hypotheses and the jet bounds of layer 1 and proves that the child of the base tower is
built (`base_built`). The base tower, its kinematics and the reduced equation `base_reduced` are in
`BoussinesqBlowup.Tower.BaseRun.Built.Reduced`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Pythagoras in the frame `frameE2 ψ`, `frameE2 ψ^⊥`. -/
theorem base_drive_aux_norm_sq (v : R2) (ψ : ℝ) :
    ‖v‖ ^ 2 = inner ℝ v (frameE2 ψ) ^ 2 + inner ℝ (perp v) (frameE2 ψ) ^ 2 := by
  have h0 : perp v 0 = -v 1 := by simp [perp, e]
  have h1 : perp v 1 = v 0 := by simp [perp, e]
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [frameE2, EuclideanSpace.inner_eq_star_dotProduct, e]
  simp [Fin.sum_univ_two, dotProduct, h0, h1]
  nlinarith [Real.sin_sq_add_cos_sq ψ, sq_nonneg (v 0), sq_nonneg (v 1)]

section B1e
open BoussinesqBlowup.Evolution.Tower

/-- The phase of the base stage at time `t₀`: before the crossing, in the hump, or after it. -/
private theorem base_local_step_aux_phase {κ : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData κ Pr) (βnext : ℝ)
    (c : ControlMember flatScheme) (Γ : StepConsts 0) (t₀ η : ℝ) (hη : 0 < η) (ht₀ : T₀.t 0 ≤ t₀)
    (hroom : t₀ + η < Γ.box.Tera) (hrun : IsPartialRun T₀ T' 0 c βnext t₀)
    (hSF : BaseStepFacts T₀ T' βnext c t₀ Γ)
    (hms : T'.manStart 1 ≤ t₀) :
    ∃ pd : PhaseData, pd.InBox Γ.box ∧ 1 ≤ svOf pd ∧
    PhaseConsistent T' 0 c t₀ η Γ.box pd ∧ 0 < pd.varpi ∧
      0 < pd.psi0 ∧ pd.psi0 < Real.pi / 2 ∧ pd.manStart ≤ pd.tCross ∧
      (pd.tCross ≤ t₀ → ∃ sv : ℝ, Crossed T' 0 sv ∧ pd.tCross = T'.ofSlow 0 sv ∧ svOf pd = sv) ∧
      ((pd.manStart ≤ t₀ ∧ t₀ + η < pd.tCross ∧ T'.manStart 1 ≤ t₀ ∧
          overTilt pd.psi0 (flatControl (slowOf pd t₀)) (T'.childC 0 t₀) < 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ < pd.tCross + pd.D / pd.varpi) ∨
        (pd.tCross + pd.D / pd.varpi ≤ t₀)) := by
  have hOK := hSF.boxOK
  have hmono : T₀.t (0 - 1) ≤ T₀.t 0 := hSF.tmono
  have hstpos : 0 < (T'.P 1).steer := hSF.steer_pos
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  set B := Γ.box
  set ms := T'.manStart 1 with hms_def
  have hψrun : 0 < T'.psi0 1 := by
    unfold Tower.TowerData.psi0 LayerParams.psi0
    exact mul_pos hstpos (Real.rpow_pos_of_pos (T'.P 1).aPrev_pos _)
  have hϖnn : 0 ≤ T'.varpiS 0 := by
    unfold Tower.TowerData.varpiS; exact mul_nonneg hψrun.le (Real.sqrt_nonneg _)
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow 0 s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖnn; rw [hms_def]; linarith
  obtain ⟨hψlo, hψhi⟩ := hSF.psiAtSwitch t₀ ⟨ht₀, le_rfl⟩ _ (mem_closedBall_self hSF.r_pos.le)
  set ψsw := (T'.P 1).steer *
    (κ * AgradOf (frameOf T₀ 0 βnext B.Tera) (historyOf T₀ T' 0 βnext B.Tera t₀)) ^ (-(1 / 3 : ℝ))
  have hvlo : 0 < B.varpiLo := hOK.varpi
  have hivlo : 0 < 1 / B.varpiLo := one_div_pos.mpr hvlo
  have hW : ms ≤ t₀ := hms
  obtain ⟨hψb1, hψb2⟩ := hSF.psi0 hW
  obtain ⟨hϖb1, hϖb2⟩ := hSF.varpi hW
  have hms0 : 0 ≤ ms := hSF.manStart hW
  have hϖ : 0 < T'.varpiS 0 := lt_of_lt_of_le hvlo hϖb1
  have hψ' : T'.psi0 1 < Real.pi / 2 := by linarith [hOK.psiHi]
  have hslow_eq : ∀ u, T'.slow 0 u = T'.varpiS 0 * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow 0 (T'.ofSlow 0 s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart 1 + s / T'.varpiS 0 - ms = s / T'.varpiS 0 by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.ofSlow 0 (T'.slow 0 u) = u := by grind
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow 0 s ≤ T'.ofSlow 0 s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hlev : ∀ t' ∈ Icc (T₀.t 0) t₀, inner ℝ (perp (T'.xiN 1 t')) (T'.xiN 0 t') ≠ 0 := by
    intro t' ht'
    have h := hSF.level t' ht' _ (mem_closedBall_self hSF.r_pos.le)
    have hr := historyOf_reads T₀ T' 0 βnext B.Tera t'
        (by unfold Tower.TowerData.tIn; simpa using ht'.1)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht'.1)
    rw [hr.2.2.1] at h
    exact (hOK.lev.trans h).ne'
  have hdich := base_cross_dichotomy T₀ T' βnext c t₀ hrun hSF.tk_nonneg hψrun hψ' hϖ t₀
      ⟨hW, le_rfl⟩ hlev
  have hTxb : B.Tera + 1 / T'.varpiS 0 ≤ B.TcrossHi := by
    have : 1 / T'.varpiS 0 ≤ 1 / B.varpiLo := one_div_le_one_div_of_le hvlo hϖb1
    linarith [hOK.Tx]
  by_cases hX : ∃ sv, Crossed T' 0 sv ∧ T'.ofSlow 0 sv ≤ t₀
  · obtain ⟨sv, hcr, hsvle⟩ := hX
    have hcoast : 1 ≤ sv := hSF.svCoast sv hcr hsvle
    obtain ⟨-, ψref, pe, C, SD, _, _, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hW
    have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
        (∀ s ∈ Ico 0 sv', overTilt (T'.psi0 1) (flatControl s) (C s) < 1) ∧
        overTilt (T'.psi0 1) (flatControl sv') (C sv') = 1 ∧
        HasDerivWithinAt (fun s ↦ overTilt (T'.psi0 1) (flatControl s) (C s)) σv (Iic sv') sv' ∧
        (∀ s, 0 ≤ s → pe s = T'.psi0 1 * ReducedSystem.flatRealizedControl
          (T'.psi0 1) σv c.D sv' C s) ∧
        SD = sv' + c.D := hexc
    obtain ⟨sv', σv, hsv'0, hb', h1', hd', -, -⟩ := hexc'
    have hCC : ∀ s, 0 ≤ s → T'.ofSlow 0 s ≤ t₀ → C s = T'.childC 0 (T'.ofSlow 0 s) := by grind
    have hsv_eq : sv' = sv := by
      rcases lt_trichotomy sv' sv with h | h | h
      · have a := hcr.2.1 sv' ⟨hsv'0.le, h⟩
        rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
        linarith [h1']
      · exact h
      · have a := hb' sv ⟨hcr.1.le, h⟩
        rw [hCC sv hcr.1.le hsvle] at a
        linarith [hcr.2.2]
    subst hsv_eq
    have hslope : HasDerivWithinAt (fun s ↦
        overTilt (T'.psi0 1) (flatControl s) (T'.childC 0 (T'.ofSlow 0 s)))
        σv (Iic sv') sv' := by
      refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
      have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
      filter_upwards [hmem] with s hs
      rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
    obtain ⟨hσ1, hσ2⟩ := hSF.slope sv' σv hcr hsvle hslope
    have hsvOf : T'.varpiS 0 * (T'.ofSlow 0 sv' - ms) = sv' := by grind
    refine ⟨⟨T'.psi0 1, T'.varpiS 0, ms, T'.ofSlow 0 sv', σv, c.D, B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', hofSlow_ge sv' hsv'0.le, fun _ ↦ ⟨sv', hcr, rfl, hsvOf⟩, ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩,
        ⟨hms0.trans (hofSlow_ge sv' hsv'0.le), by linarith [hOK.Tx]⟩, ⟨hσ1, hσ2⟩,
          hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.varpiS 0 * (T'.ofSlow 0 sv' - ms); rw [hsvOf]; exact hcoast
    · refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv₂ σv₂ hcr₂ hle₂ hder₂ ↦ ?_, fun h ↦ absurd (h sv' hcr) (not_lt.mpr hsvle)⟩
      have hsv₂ : sv' = sv₂ := crossed_unique T' 0 hcr hcr₂
      subst hsv₂
      exact ⟨rfl, (uniqueDiffOn_Iic sv' sv' self_mem_Iic).eq_deriv _ hslope hder₂⟩
    · by_cases hV : t₀ < T'.ofSlow 0 sv' + c.D / T'.varpiS 0
      · exact Or.inr (Or.inl ⟨hsvle, hV⟩)
      · exact Or.inr (Or.inr (not_lt.mp hV))
  · push Not at hX
    have hivpos : 0 < 1 / T'.varpiS 0 := one_div_pos.mpr hϖ
    have hβ : overTilt (T'.psi0 1) (flatControl (T'.varpiS 0 * (t₀ - ms)))
        (T'.childC 0 t₀) < 1 := by
      rcases hdich with hno | ⟨sv, hcr, hle⟩
      · have h := hno (T'.slow 0 t₀)
            ⟨by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith), le_rfl⟩
        rw [hos, hslow_eq] at h
        exact h
      · exact absurd hle (not_le.mpr (hX sv hcr))
    refine ⟨⟨T'.psi0 1, T'.varpiS 0, ms, B.Tera + 1 / T'.varpiS 0, B.sigLo, c.D,
        B.Cfloor, B.Chi, B.levFloor⟩,
      ?_, ?_, ?_, hϖ, hψrun, hψ', by change ms ≤ B.Tera + 1 / T'.varpiS 0; linarith,
      fun h ↦ absurd h (by change ¬ (B.Tera + 1 / T'.varpiS 0 ≤ t₀); push Not; linarith), ?_⟩
    · exact ⟨⟨hψb1, hψb2⟩, ⟨hϖb1, hϖb2⟩, ⟨hms0, by linarith⟩, ⟨by linarith [hOK.T], hTxb⟩,
          ⟨le_rfl, hOK.sig⟩,
        hSF.D, rfl, rfl, rfl⟩
    · change 1 ≤ T'.varpiS 0 * (B.Tera + 1 / T'.varpiS 0 - ms)
      have e : T'.varpiS 0 * (B.Tera + 1 / T'.varpiS 0 - ms) = T'.varpiS 0 * (B.Tera - ms) + 1 := by
        grind
      rw [e]
      have : 0 ≤ T'.varpiS 0 * (B.Tera - ms) := mul_nonneg hϖ.le (by linarith)
      linarith
    · exact ⟨fun _ ↦ rfl, fun _ ↦ rfl, rfl, ⟨rfl, rfl, rfl⟩, fun _ ↦ rfl, fun h ↦
          absurd h (not_lt.mpr hW),
        fun sv σv hcr hle _ ↦ absurd hle (not_le.mpr (hX sv hcr)),
        fun _ ↦ by change t₀ + η ≤ B.Tera + 1 / T'.varpiS 0; linarith⟩
    · refine Or.inl ⟨hW, by change t₀ + η < B.Tera + 1 / T'.varpiS 0; linarith, hW, ?_⟩
      change overTilt (T'.psi0 1) (flatControl (T'.varpiS 0 * (t₀ - ms))) (T'.childC 0 t₀) < 1
      exact hβ

/-- The local step of the base stage after the crossing: a solution of the tower equation repacks
into a partial run up to `t₀ + δ'` that agrees with the old one up to `t₀`. -/
private theorem base_repack_man_crossed {κ : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData κ Pr) (βnext : ℝ) (c : ControlMember flatScheme) (Γ : StepConsts 0)
    (t₀ η δ' : ℝ) (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T₀.t 0 ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : IsPartialRun T₀ T' 0 c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : BaseStepFacts T₀ T' βnext c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' 0 c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T₀ 0 βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T₀ T' 0 βnext Γ.box.Tera)
      (Region (frameOf T₀ 0 βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T₀ T' 0 βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T₀ 0 βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f t)) < 1)
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart 1 ≤ t₀) (hcr : ∃ sv : ℝ, Crossed T' 0 sv ∧ T'.ofSlow 0 sv ≤ t₀) :
    ∃ T'' : TowerData κ Pr, IsPartialRun T₀ T'' 0 c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    RunsAgreeUpTo T'' T' 0 t₀ ∧
      (δ' = η ∨ SwitchAt T'' 0 c (t₀ + δ')) := by
  have hmsb : pd.manStart = T'.manStart 1 := hcons.man_begun hB
  have hnw : ¬ t₀ < pd.manStart := fun h ↦ absurd (hmsb ▸ h) (not_lt.2 hB)
  have hfirst : t₀ = T₀.t 0 → T₀.SelfRun 0 := fun h ↦ absurd h (by have := hrun.2.2.2.2.1; linarith)
  exact local_step_repack_man_crossed T₀ T' 0 βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB' hSF hB
      hfirst pd hpd hsv hcons f hadm hball hode
    hψC hCdot (fun h ↦ absurd h hnw) hnocross (fun h ↦ absurd h hnw) hnocrossEnd
    (hend.imp_right Or.inr) hB hcr

/-- The local step of the base stage before the crossing. -/
private theorem base_repack_man_pre {κ : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData κ Pr) (βnext : ℝ) (c : ControlMember flatScheme) (Γ : StepConsts 0)
    (t₀ η δ' : ℝ) (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T₀.t 0 ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : IsPartialRun T₀ T' 0 c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : BaseStepFacts T₀ T' βnext c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' 0 c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T₀ 0 βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T₀ T' 0 βnext Γ.box.Tera)
      (Region (frameOf T₀ 0 βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T₀ T' 0 βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T₀ 0 βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f t)) < 1)
    (hend : δ' = η ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart 1 ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' 0 sv → t₀ < T'.ofSlow 0 sv)
    (hlt : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) < 1) :
    ∃ T'' : TowerData κ Pr, IsPartialRun T₀ T'' 0 c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    RunsAgreeUpTo T'' T' 0 t₀ ∧
      (δ' = η ∨ SwitchAt T'' 0 c (t₀ + δ')) := by
  have hnocrossEnd :
      pd.manStart ≤ t₀ → t₀ < pd.tCross → overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1 := by
    (intros; linarith)
  have hmsb : pd.manStart = T'.manStart 1 := hcons.man_begun hB
  have hnw : ¬ t₀ < pd.manStart := fun h ↦ absurd (hmsb ▸ h) (not_lt.2 hB)
  have hfirst : t₀ = T₀.t 0 → T₀.SelfRun 0 := fun h ↦ absurd h (by have := hrun.2.2.2.2.1; linarith)
  exact local_step_repack_man_pre T₀ T' 0 βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB' hSF hB
      hfirst pd hpd hsv hcons f hadm hball hode
    hψC hCdot (fun h ↦ absurd h hnw) hnocross (fun h ↦ absurd h hnw) hnocrossEnd
    (hend.imp_right Or.inr) hB hun hlt

/-- The local step of the base stage when it reaches the crossing. -/
private theorem base_repack_man_atCross {κ : ℝ} {Pr : Profiles}
    (T₀ T' : TowerData κ Pr) (βnext : ℝ) (c : ControlMember flatScheme) (Γ : StepConsts 0)
    (t₀ η δ' : ℝ) (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T₀.t 0 ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : IsPartialRun T₀ T' 0 c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : BaseStepFacts T₀ T' βnext c t₀ Γ) (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' 0 c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T₀ 0 βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T₀ T' 0 βnext Γ.box.Tera)
      (Region (frameOf T₀ 0 βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T₀ T' 0 βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T₀ 0 βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T₀ 0 βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T₀ 0 βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f t)) < 1)
    (hend : δ' = η ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart 1 ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' 0 sv → t₀ < T'.ofSlow 0 sv)
    (heq1 : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) :
    ∃ T'' : TowerData κ Pr, IsPartialRun T₀ T'' 0 c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    RunsAgreeUpTo T'' T' 0 t₀ ∧
      (δ' = η ∨ SwitchAt T'' 0 c (t₀ + δ')) := by
  have hnocrossEnd :
      pd.manStart ≤ t₀ → t₀ < pd.tCross → overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T₀ 0 βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1 := by
    (intros; linarith)
  have hmsb : pd.manStart = T'.manStart 1 := hcons.man_begun hB
  have hnw : ¬ t₀ < pd.manStart := fun h ↦ absurd (hmsb ▸ h) (not_lt.2 hB)
  have hfirst : t₀ = T₀.t 0 → T₀.SelfRun 0 := fun h ↦ absurd h (by have := hrun.2.2.2.2.1; linarith)
  exact local_step_repack_man_atCross T₀ T' 0 βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB' hSF hB
      hfirst pd hpd hsv hcons f hadm hball hode
    hψC hCdot (fun h ↦ absurd h hnw) hnocross (fun h ↦ absurd h hnw) hnocrossEnd
    (hend.imp_right Or.inr) hB hun heq1

/-- The local step of the base stage: there is a step length `δ` such that every partial base run
with its step facts extends by any `η ≤ δ`, or stops short exactly at a switch of the stage law. -/
theorem base_local_step {κ : ℝ} {Pr : Profiles} (T₀ : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (Γ : Evolution.Tower.StepConsts 0) :
    ∃ δ > 0, ∀ (T' : TowerData κ Pr) (t₀ η : ℝ), 0 < η → η ≤ δ → T₀.manStart 1 ≤ t₀ →
      IsPartialRun T₀ T' 0 c (1 / 80) t₀ → T'.BaseOK → BaseStepFacts T₀ T' (1 / 80) c t₀ Γ →
      RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1) →
      ∃ (T'' : TowerData κ Pr) (δ' : ℝ), 0 < δ' ∧ δ' ≤ η ∧
      IsPartialRun T₀ T'' 0 c (1 / 80) (t₀ + δ') ∧
        T''.BaseOK ∧ RunsAgreeUpTo T'' T' 0 t₀ ∧
        (δ' = η ∨ Evolution.Tower.SwitchAt T'' 0 c (t₀ + δ')) := by
  by_cases hOK : FrameOK (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ ∧
      Γ.box.Valid ∧ 0 < Γ.r
  swap
  · refine ⟨1, one_pos, ?_⟩
    intro T' t₀ η _ _ _ _ _ hSF _
    exact absurd ⟨hSF.frameOK, hSF.boxOK, hSF.r_pos⟩ hOK
  obtain ⟨hFr, hbox, hr⟩ := hOK
  obtain ⟨L, M, hL, hM, hfield⟩ :=
    local_step_aux_field T₀ 0 (1 / 80) Γ hFr hbox hFr.R_nonneg hFr.c_pos
  refine ⟨min (Γ.r / (M + 1)) (min (1 / (2 * (L + 1))) (Γ.r / 2)), by positivity, ?_⟩
  intro T' t₀ η hη hηδ hms hrun hB' hSF hag
  have ht00 : T₀.t 0 = 0 := hB₀.t_zero
  have hmsEq : T₀.manStart 1 = T'.manStart 1 := hag.2.2.2 (Or.inl le_rfl)
  have hms' : T'.manStart 1 ≤ t₀ := hmsEq ▸ hms
  have hkms : T₀.t 0 < T'.manStart 1 := hrun.2.2.2.2.1
  have ht₀ : T₀.t 0 ≤ t₀ := (hkms.le.trans hms')
  have ht0 : 0 ≤ t₀ := by rw [← ht00]; exact ht₀
  have ht₀pos : 0 < t₀ := by rw [← ht00]; exact hkms.trans_le hms'
  have hη1 : η ≤ Γ.r / (M + 1) := hηδ.trans (min_le_left _ _)
  have hη2 : η ≤ 1 / (2 * (L + 1)) := hηδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η ≤ Γ.r / 2 := hηδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hηM : M * η ≤ Γ.r := by
    have h1 : M * η ≤ M * (Γ.r / (M + 1)) := mul_le_mul_of_nonneg_left hη1 hM
    have h2 : M * (Γ.r / (M + 1)) ≤ Γ.r := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    exact h1.trans h2
  have hηL : L * η < 1 := by
    have h1 : L * η ≤ L * (1 / (2 * (L + 1))) := mul_le_mul_of_nonneg_left hη2 hL
    have h2 : L * (1 / (2 * (L + 1))) < 1 := by grind
    exact h1.trans_lt h2
  have hroom : t₀ + η < Γ.box.Tera := by linarith [hSF.room]
  have hroom' : t₀ + η ≤ Γ.box.Tera := hroom.le
  obtain ⟨pd, hpd, hsv, hcons, hϖ, hψ0, hψ1, _, hcrossW, hcase⟩ :=
    base_local_step_aux_phase T₀ T' (1 / 80) c Γ t₀ η hη ht₀ hroom hrun hSF hms'
  have hVF := hfield pd hpd hsv t₀ (t₀ + η) (historyOf T₀ T' 0 (1 / 80) Γ.box.Tera) ht0
      (by linarith) hroom'
    hSF.cont (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)) hSF.histOK
  obtain ⟨f, hadm, hball, hode⟩ :=
    local_step_aux_solve T₀ T' 0 (1 / 80) c Γ t₀ η L M hL hM hη hηM hηL ht₀ hSF pd hVF
  have hlevf : ∀ t ∈ Icc t₀ (t₀ + η), Γ.box.levFloor <
      level (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (f t) := fun t ht ↦
    hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  have hlevne : ∀ t ∈ Icc t₀ (t₀ + η), level (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (f t) ≠
      0 := fun t ht ↦
    (hbox.lev.trans (hlevf t ht)).ne'
  have hfcont : ContinuousOn f (Icc t₀ (t₀ + η)) := hadm.cont.mono (Icc_subset_Icc_left ht0)
  have hregion : ∀ t ∈ Icc (T₀.t 0) (t₀ + η), f t ∈
      Region (frameOf T₀ 0 (1 / 80) Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀ := by
    intro t ht
    rcases le_or_gt t t₀ with h | h
    · rw [hadm.hist t ⟨hSF.tk_nonneg.trans ht.1, h⟩]
      exact hSF.mem t ⟨hSF.tk_nonneg.trans ht.1, h⟩ (mem_closedBall_self hr.le)
    · exact hadm.mem t ⟨h.le, ht.2⟩
  have hDϖ : 0 ≤ pd.D / pd.varpi := div_nonneg (by rw [hcons.D]; exact (c.pos).le) hϖ.le
  have htc0_of : ∀ t, t ≤ t₀ + η → pd.tCross ≤ t → pd.tCross ≤ t₀ := by grind
  have htraj : ∀ t ∈ Icc (T₀.t 0) (t₀ + η),
      (slowOf pd t < svOf pd ∧ parentXi (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (f t) ≠ 0) ∨
      (pd.levFloor < level (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (f t) ∧
        pd.Cfloor < Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd.psi0 (f t) ∧
        Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd.psi0 (f t) < pd.Chi) := by
    intro t ht
    rcases lt_or_ge t pd.tCross with hlt | hge
    · left
      refine ⟨?_, local_step_aux_parentXi_ne _ _ _ _ _ hFr.c_pos _ (hregion t ht)⟩
      unfold slowOf svOf
      exact mul_lt_mul_of_pos_left (by linarith) hϖ
    · right
      have htc0 : pd.tCross ≤ t₀ := htc0_of t ht.2 hge
      obtain ⟨sv, hcr, htceq, -⟩ := hcrossW htc0
      rw [hcons.psi0 hms', hcons.clamps.1, hcons.clamps.2.1, hcons.clamps.2.2]
      rcases le_or_gt t t₀ with h | h
      · have hs : t ∈ Icc (T'.ofSlow 0 sv) t₀ := ⟨htceq ▸ hge, h⟩
        have hz : f t ∈ closedBall (historyOf T₀ T' 0 (1 / 80) Γ.box.Tera t) Γ.r := by
          rw [hadm.hist t ⟨hSF.tk_nonneg.trans ht.1, h⟩]; exact mem_closedBall_self hr.le
        exact ⟨hSF.level t ⟨ht.1, h⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t hs _ hz⟩
      · have hs : t₀ ∈ Icc (T'.ofSlow 0 sv) t₀ := ⟨htceq ▸ htc0, le_rfl⟩
        have hz := hball t ⟨h.le, ht.2⟩
        exact ⟨hSF.level t₀ ⟨ht₀, le_rfl⟩ _ hz, hSF.reads sv hcr (htceq ▸ htc0) t₀ hs _ hz⟩
  have hjoin : t₀ = T₀.t 0 → ∃ ε > 0, T₀.t 0 + ε ≤ t₀ + η ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (T₀.t 0 + ε)) := fun heq ↦ by linarith
  obtain ⟨-, -, -, -, -, -, -, -, -, hsmooth, -, -, -, -⟩ := id hrun
  have hpre : SolvesStagePre T₀ T' 0 (1 / 80) c t₀ Γ :=
    run_solvesStagePre T₀ T' 0 (1 / 80) c t₀ Γ hrun hB' hSF
  have hwfc : ∀ s ∈ Ioo (T₀.t 0) t₀, (T'.bg (0 + 1) s).WellFormed := by
    intro s hs
    have hs0 : 0 < s := by rw [← ht00]; exact hs.1
    exact wf_base T' hB' s hs0 (hsmooth.mono (Icc_subset_Icc_right hs.2.le))
      (((hsmooth.differentiableOn (by simp)) s ⟨hs0.le, hs.2.le⟩).differentiableAt
        (Icc_mem_nhds hs0 hs.2))
  have hpost : SolvesStagePost T₀ T' 0 (1 / 80) c t₀ Γ :=
    run_solvesStagePost (fun _ ↦ 0) (fun _ ↦ 0) T₀ T' 0 (1 / 80) c t₀ Γ hrun hB' hSF
      (fun h ↦ absurd h (by omega)) hwfc
  have hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + η)) :=
    local_step_aux_smooth T₀ T' 0 (1 / 80) c Γ t₀ η hη ht₀ hroom' hrun hB' hSF ht₀pos hpre hpost
      pd hpd hsv hcons f hadm
      hode hjoin htraj
  have hread0 : Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (T'.psi0 1) (f t₀) = T'.childC 0 t₀ := by
    rw [hadm.hist t₀ ⟨ht0, le_rfl⟩]
    have hs : T₀.tIn (0 + 1) ≤ t₀ := by change T₀.t (0 + 1 - 1) ≤ t₀; simpa using ht₀
    have hs' : T₀.tIn 0 ≤ t₀ := by change T₀.t (0 - 1) ≤ t₀; simpa using ht₀
    exact (historyOf_reads T₀ T' 0 (1 / 80) Γ.box.Tera t₀ hs hs').2.2.2
  have hrestr : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T₀ T' 0 (1 / 80) Γ.box.Tera)
        (Region (frameOf T₀ 0 (1 / 80) Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall (historyOf T₀ T' 0 (1 / 80) Γ.box.Tera t₀) Γ.r) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ'), HasDerivWithinAt f (G (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
        (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t) ∧
      ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')) := by
    intro δ' _ hδ'η
    have hsub : Icc t₀ (t₀ + δ') ⊆ Icc t₀ (t₀ + η) := Icc_subset_Icc_right (by linarith)
    exact ⟨⟨hadm.hist, hadm.cont.mono (Icc_subset_Icc_right (by linarith)), fun t ht ↦
        hadm.mem t (hsub ht)⟩,
      fun t ht ↦ hball t (hsub ht), fun t ht ↦ (hode t (hsub ht)).mono hsub,
      hψC.mono (Icc_subset_Icc_right (by linarith))⟩
  have hwrap : ∀ δ' : ℝ, 0 < δ' → δ' ≤ η →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
        overTilt pd.psi0 (flatControl (slowOf pd t))
          (pd.psi0 * Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1 (f t)) < 1) →
      (pd.manStart ≤ t₀ → t₀ < pd.tCross →
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1) →
      (pd.tCross ≤ t₀ → t₀ < pd.tCross + pd.D / pd.varpi → t₀ + δ' ≤ pd.tCross + pd.D / pd.varpi) →
      (δ' = η ∨
        (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
          overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
            (pd.psi0 * Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
        (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) →
      ∃ (T'' : TowerData κ Pr), IsPartialRun T₀ T'' 0 c (1 / 80) (t₀ + δ') ∧ T''.BaseOK ∧
        RunsAgreeUpTo T'' T' 0 t₀ ∧ (δ' = η ∨ SwitchAt T'' 0 c (t₀ + δ')) := by
    intro δ' hδ' hδ'η hnocross hnocrossEnd _ hend
    obtain ⟨hadm', hball', hode', hψC'⟩ := hrestr δ' hδ' hδ'η
    have hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
        HasDerivWithinAt (fun t ↦ Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd.psi0 (f t))
          (Cdot (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd.psi0 pd.levFloor (f t)
            (siteGrads (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t := by
      intro t ht _
      have hlevlam : ∀ s ∈ Icc t₀ (t₀ + δ'), pd.levFloor ≤
          level (frameOf T₀ 0 (1 / 80) Γ.box.Tera) (f s) :=
        fun s hs ↦ by
          rw [hcons.clamps.2.2]; exact (hlevf s ⟨hs.1, hs.2.trans (by linarith)⟩).le
      obtain ⟨Rb, hRb0, hlayers⟩ :=
        tower_layers_reg (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ hFr
      have hδT : t₀ + δ' ≤ Γ.box.Tera := by linarith
      obtain ⟨-, hjet, hsg, hsl, -, hsgc⟩ :=
        hlayers t₀ (t₀ + δ') (historyOf T₀ T' 0 (1 / 80) Γ.box.Tera) f ht0 (by linarith)
        hδT hSF.cont (fun s hs ↦ hSF.mem s hs (mem_closedBall_self hr.le)) hSF.histOK hadm'
      have hFψ : ContinuousOn (fun s ↦ Fψ (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
          (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd) f s) (Icc t₀ (t₀ + δ')) := by
        obtain ⟨Lφ, Mφ, -, -, hregU⟩ :=
          lawU_reg (frameOf T₀ 0 (1 / 80) Γ.box.Tera) Γ.box hbox Γ.R Γ.γ Γ.c Γ.r₀ hFr.R_nonneg
          hFr.c_pos hRb0
        have hreg := (hregU pd hpd hsv).cont
        have hpath : ContinuousOn (fun s ↦
            (s, f s, siteGrads (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr f s))
            (Icc t₀ (t₀ + δ')) :=
          continuousOn_id.prodMk ((hadm'.cont.mono (Icc_subset_Icc_left ht0)).prodMk
            (continuousOn_pi.2 fun i ↦ hsgc i))
        have hmaps : MapsTo (fun s ↦
            (s, f s, siteGrads (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr f s)) (Icc t₀ (t₀ + δ'))
            (Icc 0 Γ.box.Tera ×ˢ Region (frameOf T₀ 0 (1 / 80) Γ.box.Tera) Γ.R Γ.γ Γ.c
              Γ.r₀ ×ˢ closedBall 0 Rb) := by
          intro s hs
          refine ⟨⟨ht0.trans hs.1, hs.2.trans hδT⟩, hadm'.mem s hs, ?_⟩
          rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hRb0]
          exact fun i ↦ hsg i s hs
        have hcomp : ContinuousOn ((fun w : ℝ × E (frameOf T₀ 0 (1 / 80) Γ.box.Tera) ×
            (Fin ((frameOf T₀ 0 (1 / 80) Γ.box.Tera).k + 1) → (R2 →L[ℝ] R2)) ↦
            lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd w.1 w.2.1 w.2.2) ∘
            (fun s ↦ (s, f s, siteGrads (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr f s))) (Icc
              t₀ (t₀ + δ')) :=
          hreg.comp hpath hmaps
        exact hcomp.congr fun s _ ↦ rfl
      have htInF : ∀ m, m ≤ (frameOf T₀ 0 (1 / 80) Γ.box.Tera).k + 1 →
          (frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn m ≤ t₀ := by
        intro m hm
        have h1 : (frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn m ≤
            (frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn (0 + 1) :=
          hFr.tIn_mono m (0 + 1) hm
        have h2 : (frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn (0 + 1) = T₀.t 0 := by rfl
        linarith
      have htIn0 : ∀ m, m ≤ (frameOf T₀ 0 (1 / 80) Γ.box.Tera).k + 1 →
          0 ≤ (frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn m :=
        fun m hm ↦ (hFr.tIn_mem m hm).1
      have hslice : ∀ i : Fin (0 + 1), ∀ s ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
          ContDiff ℝ ∞ (fun x ↦
            (bg0 (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr f (i.val + 1)).U s x q) := fun i s hs q ↦
        ((hsl i s
          ⟨(htInF (i.val + 1) (by change i.val + 1 ≤ 0 + 1; have := i.isLt; omega)).trans hs.1,
            hs.2⟩).2.1 q)
      have hXrow : ∀ i : Fin (0 + 1), ∀ s ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (XtOf (frameOf T₀ 0 (1 / 80) Γ.box.Tera) f i)
            (Analysis.truncField ((frameOf T₀ 0 (1 / 80) Γ.box.Tera).P (i.val + 1)).M
              ((frameOf T₀ 0 (1 / 80) Γ.box.Tera).P (i.val + 1)).M
              (Ufull (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
                (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd) f (i.val + 1)) s
              (XtOf (frameOf T₀ 0 (1 / 80) Γ.box.Tera) f i s))
            (Icc t₀ (t₀ + δ')) s := by
        intro i s hs
        have h4 :=
          ((hasFDerivWithinAt_pi'.1 (hode' s hs).hasFDerivWithinAt.snd.snd) i).fst.hasDerivWithinAt
        refine h4.congr_deriv ?_
        simp [G, XtOf, -Fin.val_eq_zero]
        rfl
      have hhist : ∀ i : Fin (0 + 1),
          ∀ s ∈ Icc ((frameOf T₀ 0 (1 / 80) Γ.box.Tera).tIn (i.val + 1)) t₀,
          Analysis.IsOdd (Analysis.Poly.eval (XtOf (frameOf T₀ 0 (1 / 80) Γ.box.Tera) f i s)) := by
        intro i s hs
        have hs0 : 0 ≤ s :=
          (htIn0 (i.val + 1) (by change i.val + 1 ≤ 0 + 1; have := i.isLt; omega)).trans hs.1
        change Analysis.IsOdd (Analysis.Poly.eval ((f s).2.2 i).1)
        rw [hadm.hist s ⟨hs0, hs.2⟩]
        exact hSF.histOdd s ⟨hs0, hs.2⟩ i
      have hstag : ∀ s ∈ Icc t₀ (t₀ + δ'), ∀ n : ℕ, n ≤ (frameOf T₀ 0 (1 / 80) Γ.box.Tera).k + 1 →
          Ufull (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
            (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd) f n s 0 = 0 :=
        fun s hs n hn ↦
        (solution_site_stagnation (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
          (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd)
          t₀ (t₀ + δ') f (by linarith) htInF hFr.tIn_mono
          (fun i s hs q ↦ (hsl i s hs).2.1 q) hFψ (fun i q a b hab ↦ (hjet i a b hab).2.1 q) hhist
          hXrow).2.1 n hn s hs
      exact Cof_deriv_along (frameOf T₀ 0 (1 / 80) Γ.box.Tera) κ Pr
          (lawU (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd) f t₀
        (t₀ + δ') pd.psi0 pd.levFloor (by rw [hcons.clamps.2.2]; exact hbox.lev) hode' hlevlam
          hslice hstag t ht
    by_cases hcr : ∃ sv : ℝ, Crossed T' 0 sv ∧ T'.ofSlow 0 sv ≤ t₀
    · exact base_repack_man_crossed T₀ T' (1 / 80) c Γ t₀ η δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF
          pd hpd hsv hcons f
        hadm' hball' hode' hψC' hCdot hnocross hnocrossEnd hend hms' hcr
    · push Not at hcr
      have hpdB : pd.manStart ≤ t₀ := (hcons.man_begun hms').trans_le hms'
      have htc : t₀ < pd.tCross := by have := hcons.uncrossed hcr; linarith
      rcases (hnocrossEnd hpdB htc).lt_or_eq with hlt | heq
      · exact base_repack_man_pre T₀ T' (1 / 80) c Γ t₀ η δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF pd
            hpd hsv hcons f
          hadm' hball' hode' hψC' hCdot hnocross hend hms' hcr hlt
      · exact base_repack_man_atCross T₀ T' (1 / 80) c Γ t₀ η δ' hδ' hδ'η ht₀ hroom' hrun hB' hSF
            pd hpd hsv hcons f
          hadm' hball' hode' hψC' hCdot hnocross hend hms' hcr heq
  have hC1 : ContinuousOn (fun t ↦ Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1 (f t))
      (Icc t₀ (t₀ + η)) :=
    (local_step_aux_Cof_continuousOn (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1).comp hfcont fun t ht ↦
      hlevne t ht
  rcases hcase with ⟨hO1, hO2, hO3, hO4⟩ | ⟨hV1, hV2⟩ | hH
  · have hψeq : pd.psi0 = T'.psi0 1 := hcons.psi0 hO3
    obtain ⟨δ', hδ', hδ'η, hneg, hend⟩ := local_step_aux_cut t₀ η hη
      (fun t ↦ overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T₀ 0 (1 / 80) Γ.box.Tera) 1 (f t)) - 1)
      ((local_step_aux_overTilt_cont (frameOf T₀ 0 (1 / 80) Γ.box.Tera) pd hψ0
        hψ1 f _ hfcont hlevne).sub
        continuousOn_const)
      (by rw [← local_step_repack_man_crossed_aux_Cof_one, hψeq, hread0, ← hψeq]; linarith)
    obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun _ _ t ht ↦ by linarith [hneg t ht])
      (fun _ _ ↦ by
        rcases hend with ⟨heq, h⟩ | h
        · subst heq; exact (sub_neg.mp h).le
        · exact (sub_eq_zero.mp h).le)
      (fun h ↦ absurd h (by linarith))
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inl ⟨hO1, by linarith, by linarith⟩))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h3, h4⟩
  · obtain ⟨δ', hδ', hδ'η, _, hend⟩ := local_step_aux_cut t₀ η hη
      (fun t ↦ t - (pd.tCross + pd.D / pd.varpi)) (by fun_prop) (by linarith)
    obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap δ' hδ' hδ'η
      (fun _ h ↦ absurd h (by linarith))
      (fun _ h ↦ absurd h (by linarith))
      (fun _ _ ↦ by
        rcases hend with ⟨-, h⟩ | h
        · linarith
        · linarith)
      (hend.elim (fun h ↦ Or.inl h.1) fun h ↦ Or.inr (Or.inr ⟨hV1, by linarith⟩))
    exact ⟨T'', δ', hδ', hδ'η, h1, h2, h3, h4⟩
  · obtain ⟨T'', h1, h2, h3, h4⟩ := hwrap η hη le_rfl
      (fun _ h ↦ absurd h (by linarith))
      (fun _ h ↦ absurd h (by linarith))
      (fun _ h ↦ absurd h (by linarith)) (Or.inl rfl)
    exact ⟨T'', η, hη, le_rfl, h1, h2, h3, h4⟩

end B1e

/-- The numbers of the base tower: `A0 = 1e5 / κ`, `N0 = sqrt 1e5`, `κ A0 = 1e5`,
`psi0 1 ∈ [0.0068, 0.0069]` and `γ⋆ ∈ [1449, 1471]` for layer 1. -/
private theorem base_built_aux_numbers {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1e5) {Pr : Profiles} (L : ℝ)
    (hL : 0 < L) (T : TowerData κ Pr)
    (hbase : T.base = baseParamsOf κ hκ hκ' L hL) (hB : T.BaseOK) :
    T.base.A0 = 1e5 / κ ∧ T.base.N0 = Real.sqrt 1e5 ∧ κ * T.base.A0 = 1e5 ∧
      0 < (T.P 1).psi0 ∧ (0.0068 : ℝ) ≤ (T.P 1).psi0 ∧ (T.P 1).psi0 ≤ 0.0069 ∧
      (1449 : ℝ) ≤ (T.P 1).gammaStar ∧ (T.P 1).gammaStar ≤ 1471 := by
  have hA0 : T.base.A0 = 1e5 / κ := by rw [hbase]; rfl
  have hN0 : T.base.N0 = Real.sqrt 1e5 := by rw [hbase]; rfl
  have hnorm : κ * T.base.A0 = 1e5 := hB.normalisation
  have hψ : (T.P 1).psi0 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold LayerParams.psi0; rw [hB.steer1, hB.units1, hnorm]
  have hs2lo : (1.4142 : ℝ) ≤ Real.sqrt 2 := by cega
  have hs2hi : Real.sqrt 2 ≤ 1.4143 := by cas
  have hcube : ∀ {y : ℝ}, 0 < y → (y ^ (3 : ℕ) ≤ 1e5 → y ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ)) ∧
      (1e5 ≤ y ^ (3 : ℕ) → (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ y) := by
    intro y hy
    have hroot : ((1e5 : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = 1e5 := by cas
    have hr0 : 0 ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by norm_num) _
    constructor
    · intro h; by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hr0 (by norm_num : (3 : ℕ) ≠ 0); rw [hroot] at this; linarith
    · intro h; by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hy.le (by norm_num : (3 : ℕ) ≠ 0); rw [hroot] at this; linarith
  have hclo : (46.4 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 3 : ℝ) :=
    (hcube (by norm_num : (0 : ℝ) < 46.4)).1 (by norm_num)
  have hchi : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.5 :=
    (hcube (by norm_num : (0 : ℝ) < 46.5)).2 (by norm_num)
  have hinv : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) = ((1e5 : ℝ) ^ (1 / 3 : ℝ))⁻¹ :=
    Real.rpow_neg (by norm_num) _
  have hc0 : 0 < (1e5 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hψ' : (T.P 1).psi0 = 0.45 / (Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ)) := by grind
  have hden_lo : (1.4142 * 46.4 : ℝ) ≤ Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) :=
    mul_le_mul hs2lo hclo (by norm_num) (Real.sqrt_nonneg _)
  have hden_hi : Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.4143 * 46.5 :=
    mul_le_mul hs2hi hchi hc0.le (by norm_num)
  have hden0 : 0 < Real.sqrt 2 * (1e5 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hψlo : (0.0068 : ℝ) ≤ (T.P 1).psi0 := by
    rw [hψ', le_div_iff₀ hden0]; nlinarith
  have hψhi : (T.P 1).psi0 ≤ 0.0069 := by
    rw [hψ', div_le_iff₀ hden0]; nlinarith
  have hψpos : 0 < (T.P 1).psi0 := lt_of_lt_of_le (by norm_num) hψlo
  refine ⟨hA0, hN0, hnorm, hψpos, hψlo, hψhi, ?_, ?_⟩
  · unfold LayerParams.gammaStar; rw [le_div_iff₀ hψpos]; nlinarith
  · unfold LayerParams.gammaStar; rw [div_le_iff₀ hψpos]; nlinarith

/-- Layer 1 satisfies the gauge hypotheses of chapter 07 with the phase constant `CX` built from
`C43`. -/
private theorem base_built_aux_gauge {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1e5) {Pr : Profiles} (Lf : ℝ)
    (hLf : 0 < Lf) (T : TowerData κ Pr)
    (hbase : T.base = baseParamsOf κ hκ hκ' Lf hLf) (hB : T.BaseOK) (hβ : (T.P 1).β = 1 / 80)
    (Cg Ct : ℝ → ℝ)
    (hCg2 : 2 ≤ Cg (1 / 80)) (hCt : 0 ≤ Ct (1 / 80) ∧ Tower.CgLower Ct (1 / 80) ≤ Cg (1 / 80))
    (hN3 : Real.exp 80 ≤ T.N 1)
    (hN4 : (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 ≤ Real.log (T.N 1))
    (τ : ℝ) (hAflat : (T.bg 1 τ).Aflat = T.base.A0)
    (CR' : ℝ) (hCR'pos : 0 < CR') (hCR'le : CR' ≤ (T.P 1).gauge (Cg (1 / 80))) :
    ∃ K : S4Const, K.CR' = CR' ∧ K.P = Real.log (T.P 1).N ^ Cg (T.P 1).β ∧
    K.Tera = 2 * Real.log (T.P 1).N ∧
      K.CX = Tower.C43 (T.P 1).β * ((T.P 1).gammaStar * (1 + 2 * Real.log (T.P 1).N) *
        ((((T.P 1).M : ℝ) + 1) * (Real.log (T.P 1).N ^ Ct (T.P 1).β) ^ ((T.P 1).M + 1))) ^
          Tower.e43 (T.P 1).β ∧
      GaugeHyp κ (T.P 1) (T.bg 1 τ) K (T.N 0) (Cg (T.P 1).β) := by
  obtain ⟨hA0, hN0, hnorm, hψpos, hψlo, hψhi, _, hγhi⟩ :=
    base_built_aux_numbers hκ hκ' Lf hLf T hbase hB
  have hN1 : T.N 1 = (T.P 1).N := by simp [TowerData.N]
  have hN0' : T.N 0 = T.base.N0 := by simp [TowerData.N]
  set L : ℝ := Real.log (T.N 1) with hLdef
  have hL80 : 80 ≤ L := by
    have := Real.log_le_log (Real.exp_pos 80) hN3; rwa [Real.log_exp] at this
  have hA0ge : 1 ≤ T.base.A0 := T.base.A0_ge
  have hσ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hnorm]
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsum1 : T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) ≤ L := by
    have h1 : (1 : ℝ) ≤ T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) := by linarith
    nlinarith
  have hL5 : (1e5 : ℝ) ≤ L := by nlinarith
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hA0L : T.base.A0 ≤ L := by linarith
  have hN0L : T.base.N0 ≤ L := by linarith
  have hN01 : 1 ≤ T.base.N0 := by rw [hN0]; linarith
  have hgauge : (T.P 1).gauge (Cg (T.P 1).β) = L ^ Cg (1 / 80) := by
    unfold LayerParams.gauge; rw [hβ, hLdef, hN1]
  have hLg : L ≤ L ^ Cg (1 / 80) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ Cg (1 / 80) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  have hg1 : 1 ≤ L ^ Cg (1 / 80) := hL1.trans hLg
  set K₀ : S4Const := ⟨CR', 1, 1, 1, hCR'pos, le_rfl, one_pos, one_pos⟩
  have hβpos : 0 < (T.P 1).β := (T.P 1).β_pos
  have hG₀ : GaugeHyp κ (T.P 1) (T.bg 1 τ) K₀ (T.N 0) (Cg (T.P 1).β) := by
    refine
      { N_ge := ?_, psi0_le := by linarith, CR' := ?_, P := ?_, Tera := ?_, CX := ?_,
         gammaStar := ?_,
        psi0_pos := hψpos, Aflat := ?_, kappa := ?_, Nprev := ?_ }
    · rw [← hN1]; exact le_trans (Real.exp_le_exp.2 (by norm_num)) hN3
    · change CR' ≤ _; rw [hgauge]
      have h := hCR'le
      unfold LayerParams.gauge at h
      rwa [← hN1] at h
    · change (1 : ℝ) ≤ _; rw [hgauge]; exact hg1
    · change (1 : ℝ) ≤ _; rw [hgauge]; exact hg1
    · change (1 : ℝ) ≤ _; rw [hgauge]; exact hg1
    · rw [hgauge]; linarith
    · rw [hAflat, hgauge]; exact ⟨hA0ge, hA0L.trans hLg⟩
    · rw [hgauge]
      refine ⟨hκ, hκ'.trans (hL5.trans hLg), ?_⟩
      have hκeq : κ = 1e5 / T.base.A0 := by grind
      have h1 : (L ^ Cg (1 / 80))⁻¹ ≤ L⁻¹ := by
        rw [inv_le_inv₀ (by positivity) hL0]; exact hLg
      have h2 : L⁻¹ ≤ κ := by
        rw [hκeq, inv_eq_one_div, div_le_div_iff₀ hL0 (by linarith)]; nlinarith
      exact h1.trans h2
    · rw [hN0', hgauge]; exact ⟨hN01, hN0L.trans hLg⟩
  have hCt' : 0 ≤ Ct (T.P 1).β ∧ Tower.CgLower Ct (T.P 1).β ≤ Cg (T.P 1).β := by rw [hβ]; exact hCt
  have hCR'le' : CR' ≤ (T.P 1).gauge (Cg (T.P 1).β) := by rw [hβ]; exact hCR'le
  have hL3 : 3 ≤ Real.log (T.P 1).N := by rw [← hN1]; linarith
  have hγ : (T.P 1).gammaStar ≤ Real.log (T.P 1).N ^ (8 / (T.P 1).β + 4) := by
    rw [← hN1, ← hLdef, hβ]
    have : L ≤ L ^ (8 / (1 / 80 : ℝ) + 4) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (8 / (1 / 80 : ℝ) + 4) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    linarith
  exact chain_pde_layer_gauge Cg Ct (T.P 1) hβpos (T.bg 1 τ) (T.bg 1 τ) K₀ (T.N 0) hG₀ rfl hCt' CR'
      hCR'pos hCR'le' hL3 hγ

/-- The flat value of layer 1's background is `A0`. -/
private theorem base_built_aux_Aflat {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (hB : T.BaseOK)
    (τ : ℝ) (hτ : 0 ≤ τ) :
    (T.bg 1 τ).Aflat = T.base.A0 := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have hN0 : 0 < T.base.N0 := T.base.N0_pos
  have hA0 : 1 ≤ T.base.A0 := T.base.A0_ge
  have hSJ := TowerEstimates.TowerData.siteJets_base T hB (fun _ ↦ 0) rfl 0 le_rfl
  have hθ := hSJ.theta
  simp only [zero_mul] at hθ
  have heq : (pd 0 (T.θL 0 0) 0) • e 0 + (pd 1 (T.θL 0 0) 0) • e 1 = T.Theta 0 0 • T.xi 0 0 :=
    sub_eq_zero.1 (norm_le_zero_iff.1 hθ)
  have hTh : (T.bg 1 τ).Th (T.bg 1 τ).tIn = T.θL 0 0 := by
    change T.Thlt 1 (min (T.tIn 1) τ) = _
    have : min (T.tIn 1) τ = 0 := by change min (T.t 0) τ = 0; rw [ht0, min_eq_left hτ]
    rw [this]; funext x; simp [TowerData.Thlt]
  unfold Background.Aflat Background.G
  rw [hTh, heq, norm_smul]
  have hT : T.Theta 0 0 = T.base.Theta0 := by simp [TowerData.Theta]
  have hx : ‖T.xi 0 0‖ = T.base.N0 := by
    have : T.xi 0 0 = T.base.N0 • frameE2 (T.ψ 0) := by
      simp [TowerData.xi, TowerData.N, TowerData.xiN]
    rw [this, norm_smul, Real.norm_of_nonneg hN0.le,
        TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, mul_one]
  rw [hT, hx, BaseParams.Theta0, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos (by linarith), abs_of_pos hN0]
  field_simp

/-- The analytic rows give the jets of layer 1's background on the disc of radius `2` up to the
gauge `log N 1 ^ Cg β` and the Taylor gauge `log N 1 ^ Ct β`, together with the global hypotheses.
-/
private theorem base_built_aux_rows {κ : ℝ} {Pr : Profiles}
    (Cg Ct Nrow : ℝ → ℝ)
    (hBGR : BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow)
    (hTR : TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow)
    (T : TowerData κ Pr) (hB : T.BaseOK) (hNrow : Nrow (T.P 1).β ≤ T.N 1)
    (hbs : 2 ≤ Real.log (T.N 1) ∧ T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
      Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1))
    (ts : ℝ) (hOm0 : ∀ u ∈ Icc 0 ts, |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0))
    (hsteer : ∀ u ∈ Icc 0 ts, |deriv T.ψ u| ≤ 1) :
    (∀ u ∈ Icc (T.tIn 1) ts, ∀ j ≤ (T.P 1).m0 + 2 + ((T.P 1).M + 1) * (2 * (T.P 1).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T.bg 1 ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T.N 1) ^ Cg (T.P 1).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T.bg 1 ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T.N 1) ^ Cg (T.P 1).β) ^ (j + 1))) ∧
    (∀ u ∈ Icc (T.tIn 1) ts, ∀ j ≤ (T.P 1).m0 + 2 + ((T.P 1).M + 1) * (2 * (T.P 1).M + 2),
      (∀ i : Fin 2, Analysis.cnormOn (Metric.ball (0 : R2) 2) j (fun x ↦ (T.bg 1 ts).U u x i) ≤
        ENNReal.ofReal ((Real.log (T.N 1) ^ Ct (T.P 1).β) ^ (j + 1))) ∧
      Analysis.cnormOn (Metric.ball (0 : R2) 2) j ((T.bg 1 ts).Th u) ≤
        ENNReal.ofReal ((Real.log (T.N 1) ^ Ct (T.P 1).β) ^ (j + 1))) ∧
    (∀ K : S4Const, K.P = Real.log (T.N 1) ^ Cg (T.P 1).β →
      Layer.S4GlobalHyp (T.bg 1 ts) (T.P 1) K) := by
  have hP := Lit.potential_theory_R2
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact hB.t_zero
  have hβ0 : 0 < (T.P 1).β := (T.P 1).β_pos
  have hβ80 : (T.P 1).β ≤ 1 / 80 := (T.P 1).β_le
  have htIn0 : 0 ≤ T.tIn 1 := by rw [htIn]
  have hA2 : 2 ≤ Real.log (T.N 1) ∧ T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
      Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
      ∀ u ∈ Icc (T.tIn 1) ts, |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0) :=
    ⟨hbs.1, hbs.2.1, hbs.2.2.1, hbs.2.2.2, fun u hu ↦ hOm0 u (by rwa [htIn] at hu)⟩
  have hA3 : ∀ u ∈ Icc (T.tIn 1) ts, |deriv T.ψ u| ≤ Real.log (T.N 1) := fun u hu ↦
    (hsteer u (by rwa [htIn] at hu)).trans (by linarith [hbs.1])
  have hold : ∀ i, 1 ≤ i → i < 1 → ∀ u ∈ Icc (T.tIn 1) ts,
      1 ≤ (T.bg i u).Aflat ∧
      tsupport (T.θL i u) ⊆ Metric.closedBall (0 : R2) (Real.log (T.N 1)) ∧
      tsupport (T.omL i u) ⊆ Metric.closedBall (0 : R2) (Real.log (T.N 1)) ∧
      ∀ k ≤ (T.P 1).m0 + 2 + ((T.P 1).M + 1) * (2 * (T.P 1).M + 2),
        Analysis.cnorm k (T.θL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T.P i).β (Cg (T.P i).β) k * Real.log (T.N i) ^
            CszOf Pr (T.P i).β (Cg (T.P i).β) k *
            (T.P i).thetaPark * T.N i ^ (k : ℝ)) ∧
        Analysis.cnorm k (T.omL i u) ≤ ENNReal.ofReal
          (CszOf Pr (T.P i).β (Cg (T.P i).β) k * Real.log (T.N i) ^
            CszOf Pr (T.P i).β (Cg (T.P i).β) k *
            (T.bg i u).nu κ (T.N i) * (T.P i).thetaPark * T.N i ^ (k : ℝ)) := fun i hi hi1 ↦
              absurd hi1 (by omega)
  have hreal : ∀ i, 1 ≤ i → i < 1 → ∀ u ∈ Icc (T.tIn 1) ts,
      T.uL i u = biotSavart (T.omL i u) ∧ ContDiff ℝ ∞ (T.omL i u) ∧ ContDiff ℝ ∞ (T.θL i u) :=
    fun i hi hi1 ↦ absurd hi1 (by omega)
  have hsch : ∀ i, 1 ≤ i → i < 1 → Real.exp 1 ≤ T.N i ∧ Nrow (T.P i).β ≤ T.N i ∧
      T.N i ≤ (Real.log (T.N 1) / (2 * (T.P (i + 1)).β)) ^ (4 / (T.P i).β) ∧
      T.N i ^ 2 ≤ T.N (i + 1) ∧
      0 < (T.P i).β ∧ (T.P i).β ≤ 1 / 80 ∧ ∃ h : ℕ, (T.P i).β = 2 ^ h * (T.P 1).β :=
    fun i hi hi1 ↦ absurd hi1 (by omega)
  have hbgr := hBGR T 1 ts le_rfl hB hNrow hβ0 hβ80 htIn0 hA2 hA3 hold hreal hP hsch
  have htr := hTR T 1 ts le_rfl hB hNrow hβ0 hβ80 htIn0 hA2 hA3 hold hreal hP hsch
  exact ⟨hbgr.1, htr, hbgr.2⟩

/-- The era of layer 1 is short: `log N 1 ≥ 3`, its stage lasts at most `2 log N 1`, and its ramp
ends in time. -/
private theorem base_built_aux_era {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1e5) {Pr : Profiles} (Lf : ℝ)
    (hLf2 : 2 ≤ Lf) (h0 : 0 < Lf)
    (T : TowerData κ Pr) (hbase : T.base = baseParamsOf κ hκ hκ' Lf h0) (hB : T.BaseOK)
    (hms : T.manStart 1 < T.t 1) (hslow : T.slow 0 (T.t 1) ≤ 3.8)
    (hN4 : (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 ≤ Real.log (T.N 1))
    (hNL : Lf ≤ Real.log (T.N 1)) :
    3 ≤ Real.log (T.P 1).N ∧ T.t 1 - T.tIn 1 ≤ 2 * Real.log (T.P 1).N ∧ 1 ≤ (T.P 1).gammaStar ∧
      (0 < (T.P 1).gammaStar * (T.P 1).ell ∧ (T.P 1).gammaStar * (T.P 1).ell ≤ 1) ∧
      (T.N 0)⁻¹ ≤ 2 / (T.bg 1 (T.t 1)).sigma κ ∧ (T.bg 1 (T.t 1)).tIn + (T.N 0)⁻¹ ≤ T.t 1 := by
  obtain ⟨hA0, hN0, hnorm, hψpos, hψlo, hψhi, hγlo, hγhi⟩ :=
    base_built_aux_numbers hκ hκ' Lf h0 T hbase hB
  have hN1 : T.N 1 = (T.P 1).N := by simp [TowerData.N]
  have hN0' : T.N 0 = T.base.N0 := by simp [TowerData.N]
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact hB.t_zero
  set L : ℝ := Real.log (T.N 1) with hLdef
  have hσ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hnorm]
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := Real.le_sqrt_of_sq_le (by norm_num)
  have h317 : Real.sqrt 1e5 ≤ (317 : ℝ) := by cega
  have hA0ge : 1 ≤ T.base.A0 := T.base.A0_ge
  have hsum : 317 ≤ T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) := by linarith
  have hsumL : T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) ≤ L := by nlinarith
  have hL5 : (1e5 : ℝ) ≤ L := by nlinarith
  have hLfL : Lf ≤ L := hNL
  have hmsdef : T.manStart 1 = Lf / Real.sqrt 1e5 := by
    rw [hB.manStart1, hσ, hbase]; rfl
  have hs0 : 0 < Real.sqrt 1e5 := by linarith
  have hmsle : T.manStart 1 ≤ Lf := by
    rw [hmsdef, div_le_iff₀ hs0]; nlinarith
  have hslow' : T.slow 0 (T.t 1) = (T.P 1).psi0 * Real.sqrt 1e5 * (T.t 1 - T.manStart 1) := by
    unfold TowerData.slow; rw [chain_drive_man_budget_aux_Agrad0, hnorm]; rfl
  have hdur : T.t 1 - T.manStart 1 ≤ 1.8 := by
    rw [hslow'] at hslow
    have hc : (0.0068 * 316 : ℝ) ≤ (T.P 1).psi0 * Real.sqrt 1e5 :=
      mul_le_mul hψlo h316 (by norm_num) hψpos.le
    by_contra h; push Not at h
    have : (0.0068 * 316 : ℝ) * 1.8 < (T.P 1).psi0 * Real.sqrt 1e5 * (T.t 1 - T.manStart 1) := by
      nlinarith
    linarith
  have hera : T.t 1 - T.tIn 1 ≤ 2 * L := by rw [htIn]; linarith
  have hNpos : 0 < (T.P 1).N := Real.exp_pos _
  have hβ : (T.P 1).β = 1 / 80 := hB.beta1
  have hell : (T.P 1).ell = Real.exp (-(L / 40)) := by
    unfold LayerParams.ell
    rw [hβ, Real.rpow_def_of_pos hNpos, ← hN1, ← hLdef]; congr 1; ring
  have hℓpos : 0 < (T.P 1).ell := by rw [hell]; exact Real.exp_pos _
  have hℓsmall : (T.P 1).ell * 1471 ≤ 1 := by
    rw [hell]
    have h1 : (1471 : ℝ) ≤ Real.exp (L / 40) :=
      le_trans (by linarith) (Real.add_one_le_exp (L / 40))
    have h2 : Real.exp (-(L / 40)) * Real.exp (L / 40) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-(L / 40)) * 1471 ≤ Real.exp (-(L / 40)) * Real.exp (L / 40) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = 1 := h2
  have ht1pos : 0 ≤ T.t 1 := by
    have : 0 ≤ T.manStart 1 := by rw [hmsdef]; positivity
    linarith
  have hsig : (T.bg 1 (T.t 1)).sigma κ = Real.sqrt 1e5 := by
    unfold Background.sigma; rw [base_built_aux_Aflat T hB (T.t 1) ht1pos, hnorm]
  refine ⟨by rw [← hN1]; linarith, by rw [← hN1]; exact hera, by linarith,
      ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right hγhi hℓpos.le) (by linarith)⟩, ?_, ?_⟩
  · rw [hN0', hN0, hsig, div_eq_mul_inv]; have := inv_pos.2 hs0; linarith
  · change T.tIn 1 + (T.N 0)⁻¹ ≤ T.t 1
    rw [htIn, hN0', hN0, zero_add]
    have h2 : (Real.sqrt 1e5)⁻¹ ≤ T.manStart 1 := by
      rw [hmsdef, inv_eq_one_div, div_le_div_iff₀ hs0 hs0]; nlinarith
    linarith

/-- The site jet bounds of layer 1, from the jet row `R1primeRow`. -/
private theorem base_built_aux_jets {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1e5) {Pr : Profiles} (Lf : ℝ)
    (h0 : 0 < Lf) (T : TowerData κ Pr)
    (hbase : T.base = baseParamsOf κ hκ hκ' Lf h0) (hB : T.BaseOK) (hβ : (T.P 1).β = 1 / 80)
    (Cg Cε Nrow : ℝ → ℝ)
    (hR1 : R1primeRow (κ := κ) (Pr := Pr) Cg Cε Nrow) (hP : PotentialTheoryR2)
    (hNrow : Nrow (T.P 1).β ≤ T.N 1)
    (R : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1))) (K : S4Const) (hK : T.IsKinOn 1 (T.t 1) R)
    (hS4 : S4Hyp R (T.P 1) K)
    (hGK : GaugeHyp κ (T.P 1) (T.bg 1 (T.t 1)) K (T.N 0) (Cg (T.P 1).β))
    (hGl : Layer.S4GlobalHyp (T.bg 1 (T.t 1)) (T.P 1) K)
    (hAmp : Layer.AmpBound (T.P 1) R)
    (hreal : ∀ t' ∈ Icc (T.tIn 1) (T.t 1), ∀ x,
      T.θL 1 t' x = Layer.thetaLayer Pr (T.P 1) R (T.N 0) t' x ∧
      T.omL 1 t' x = Layer.omegaLayer Pr (T.P 1) R (T.N 0) t' x ∧
      T.uL 1 t' x = Layer.uLayer Pr (T.P 1) R (T.N 0) t' x)
    (hIL : T.IntervalL 1 0 (T.t 1)) (hlam : (T.P 1).Λ = Real.log (T.growth 1 (T.t 1)))
    (hgrowth : 0 < T.growth 1 (T.t 1))
    (hW3lo : 3.2 ≤ T.psi0 1 * ‖T.xiN 1 (T.t 1)‖) (hrampEnd : T.tIn 1 + (T.N 0)⁻¹ ≤ T.t 1)
    (ht1 : 0 < T.t 1) :
    ∀ i, i ≤ 1 → ∀ s ∈ Icc (T.t i) (T.t 1), SiteJetBounds T (T.epsJ Cε) i s := by
  obtain ⟨hA0, hN0, hnorm, hψpos, hψlo, hψhi, hγlo, hγhi⟩ :=
    base_built_aux_numbers hκ hκ' Lf h0 T hbase hB
  have ht0 : T.t 0 = 0 := hB.t_zero
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact ht0
  have hN1eq : T.N 1 = (T.P 1).N := by simp [TowerData.N]
  have hN0' : T.N 0 = T.base.N0 := by simp [TowerData.N]
  intro i hi s hs
  rcases Nat.eq_zero_or_pos i with h0i | hi1
  · subst h0i
    exact TowerEstimates.TowerData.siteJets_base T hB (T.epsJ Cε) (by simp [TowerData.epsJ]) s
        (by rw [← ht0]; exact hs.1)
  obtain rfl : i = 1 := le_antisymm hi hi1
  obtain rfl : s = T.t 1 := le_antisymm hs.2 hs.1
  have hβpos : 0 < (T.P 1).β := (T.P 1).β_pos
  have hβle : (T.P 1).β ≤ 1 / 80 := (T.P 1).β_le
  have hNprev : 0 < T.N (1 - 1) := by rw [show 1 - 1 = 0 from rfl, hN0']; exact T.base.N0_pos
  have htIn_le : T.tIn 1 ≤ T.t 1 := by rw [htIn]; exact ht1.le
  have hramp : T.tIn 1 + (T.N (1 - 1))⁻¹ ≤ T.t 1 := by rw [show 1 - 1 = 0 from rfl]; exact hrampEnd
  have hOm : |T.Omega 1 (T.t 1)| ≤ 3.3 * T.sigmaFlat 1 :=
    hIL.Omega_le (T.t 1) ⟨ht1.le, le_rfl⟩ le_rfl
  obtain ⟨hθL, homL, huL⟩ :
      (∀ x, T.θL 1 (T.t 1) x = Layer.thetaLayer Pr (T.P 1) R (T.N (1 - 1)) (T.t 1) x) ∧
      (∀ x, T.omL 1 (T.t 1) x = Layer.omegaLayer Pr (T.P 1) R (T.N (1 - 1)) (T.t 1) x) ∧
      (T.uL 1 (T.t 1) = Layer.uLayer Pr (T.P 1) R (T.N (1 - 1)) (T.t 1)) := by grind
  have hNpos : 0 < T.N 1 := by rw [hN1eq]; exact Real.exp_pos _
  have hm0 : (T.P 1).m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hseed : (T.P 1).thetaSeed = (T.N 1)⁻¹ := by
    unfold LayerParams.thetaSeed; rw [hm0, ← hN1eq]; simp [Real.rpow_neg_one]
  have hG : T.growth 1 (T.t 1) = T.N 1 ^ (T.P 1).β := by
    rw [← Real.exp_log hgrowth, ← hlam, hN1eq]
    unfold LayerParams.N
    rw [← Real.exp_mul, hm0]; congr 1
    have hβne : (T.P 1).β ≠ 0 := hβpos.ne'
    push_cast
    rw [zero_add, div_mul_cancel₀ _ hβne]
  have hrampv : T.ramp 1 (T.t 1) = 1 := by
    change Pr.wb (T.N (1 - 1) * (T.t 1 - T.tIn 1)) = 1
    apply Pr.hw.one
    rw [show 1 - 1 = 0 from rfl, htIn, sub_zero]
    have h := hrampEnd; rw [htIn, zero_add] at h
    have hN0p : 0 < T.N 0 := by rw [hN0']; exact T.base.N0_pos
    calc (1 : ℝ) = T.N 0 * (T.N 0)⁻¹ := by field_simp
      _ ≤ T.N 0 * T.t 1 := mul_le_mul_of_nonneg_left h hN0p.le
  have hΘ : T.Theta 1 (T.t 1) = -(T.N 1 ^ (T.P 1).β / T.N 1) := by
    have : T.Theta 1 (T.t 1) =
        TowerData.sgnAmp * (T.ramp 1 (T.t 1) * (T.P 1).thetaSeed * T.growth 1 (T.t 1)) := by
      rfl
    rw [this, hrampv, hseed, hG, TowerData.sgnAmp]; field_simp
  have hAflat1 : T.Aflat 1 = T.N 1 ^ (T.P 1).β * ‖T.xiN 1 (T.t 1)‖ := by
    change |T.Theta 1 (T.t 1)| * ‖T.N 1 • T.xiN 1 (T.t 1)‖ = _
    rw [hΘ, abs_neg, abs_div, abs_of_nonneg (Real.rpow_nonneg hNpos.le _),
        abs_of_pos hNpos, norm_smul,
      Real.norm_of_nonneg hNpos.le]
    field_simp
  have hξlo : 4 ≤ ‖T.xiN 1 (T.t 1)‖ := by
    have hψ1 : T.psi0 1 = (T.P 1).psi0 := rfl
    rw [hψ1] at hW3lo
    by_contra h; push Not at h
    have : (T.P 1).psi0 * ‖T.xiN 1 (T.t 1)‖ < 0.0069 * 4 := by
      calc (T.P 1).psi0 * ‖T.xiN 1 (T.t 1)‖ ≤ 0.0069 * ‖T.xiN 1 (T.t 1)‖ :=
            mul_le_mul_of_nonneg_right hψhi (norm_nonneg _)
        _ < 0.0069 * 4 := by nlinarith
    linarith
  have hAf : 4 * T.N 1 ^ (T.P 1).β ≤ T.Aflat 1 := by
    rw [hAflat1]; nlinarith [Real.rpow_nonneg hNpos.le (T.P 1).β]
  have hAf1 : 1 ≤ T.Aflat 1 := by
    have hN1 : 1 ≤ T.N 1 := by
      rw [hN1eq]; exact le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hGK.N_ge
    have : 1 ≤ T.N 1 ^ (T.P 1).β := Real.one_le_rpow hN1 hβpos.le
    linarith
  have hgrowthR : R.growth (T.t 1) = T.growth 1 (T.t 1) := by
    change R.Rhat (T.t 1) (T.tIn 1) (e 0) 0 = T.Rhat 1 (T.t 1) (T.tIn 1) (e 0) 0
    rw [hK.Rhat_eq (T.tIn 1) ⟨le_rfl, htIn_le⟩ (T.t 1) ⟨htIn_le, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ :=
    hAmp (T.t 1) (show T.t 1 ∈ Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ from ⟨htIn_le, le_rfl⟩)
  rw [hgrowthR] at hg0 hg2
  have hseedpos : 0 < (T.P 1).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hθle : |T.Theta 1 (T.t 1)| ≤ 2 * (T.P 1).thetaPark := by
    have hfun : T.Theta 1 (T.t 1) =
        TowerData.sgnAmp * (T.ramp 1 (T.t 1) * (T.P 1).thetaSeed * T.growth 1 (T.t 1)) := by
      rfl
    rw [hfun, hrampv, TowerData.sgnAmp, abs_mul, abs_neg, abs_one, one_mul, one_mul,
      abs_of_nonneg (mul_nonneg hseedpos.le hg0)]
    calc (T.P 1).thetaSeed * T.growth 1 (T.t 1) = T.growth 1 (T.t 1) * (T.P 1).thetaSeed := by ring
      _ ≤ 2 * (T.P 1).thetaPark := hg2
  have hgauge : (T.P 1).gauge (Cg (T.P 1).β) = T.gaugeJ Cg 1 := by rfl
  have hA4 : 1 ≤ (T.bg 1 (T.t 1)).Aflat ∧ (T.bg 1 (T.t 1)).Aflat ≤ T.gaugeJ Cg 1 := by
    rw [← hgauge]; exact hGK.Aflat
  obtain ⟨hc1, hc2⟩ := chain_jets_aux_cmp (θ := T.Theta 1 (T.t 1)) hκ hA4 hNpos hAf hAf1 hθle
    (by rw [hN1eq]; rfl : (T.P 1).thetaPark = T.N 1 ^ (-1 + (T.P 1).β))
  have hc1' : (T.bg 1 (T.t 1)).nu κ (T.N 1) * |T.Theta 1 (T.t 1)| ≤
      T.N 1 ^ ((T.P 1).β / 2) * T.gaugeJ Cg 1 * T.sigmaFlat 1 := by
    unfold Background.nu TowerData.sigmaFlat; exact hc1
  have hc2' : (T.bg 1 (T.t 1)).sigma κ ≤ T.gaugeJ Cg 1 * T.sigmaFlat 1 := by
    unfold Background.sigma TowerData.sigmaFlat; exact hc2
  exact hR1 T 1 (T.t 1) (T.t 1) R K le_rfl hβpos hβle hNrow hNprev ⟨htIn_le, le_rfl⟩ hramp hK hS4
      hGK hGl hAmp hP hθL huL homL
    hOm hc1' hc2'

/-- The scheduled jet bounds hold up to stage `2` for the base tower. -/
private theorem base_built_aux_abs10 {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1e5) {Pr : Profiles} (Lf : ℝ)
    (hLf : 1 ≤ Lf) (T : TowerData κ Pr)
    (hbase : T.base = baseParamsOf κ hκ hκ' Lf (zero_lt_one.trans_le hLf)) (hB : T.BaseOK)
    (Cε : ℝ → ℝ) (hCε : 0 ≤ Cε (1 / 80))
    (hNabs : Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T.N 1) (hms : T.manStart 1 ≤ T.t 1)
    (hlam : (T.P 1).Λ = Real.log (T.growth 1 (T.t 1))) (hgrowth : 0 < T.growth 1 (T.t 1))
    (hW3 : T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7) :
    T.Abs10Sched Cε 2 := by
  have h0 : 0 < Lf := zero_lt_one.trans_le hLf
  obtain ⟨_, hN0, hnorm, hψpos, hψlo, hψhi, -, -⟩ := base_built_aux_numbers hκ hκ' Lf h0 T hbase hB
  have hβ : (T.P 1).β = 1 / 80 := hB.beta1
  set p : LayerParams := T.P 1 with hp
  set N : ℝ := p.N with hNdef
  clear_value p N
  have hNk : T.N 1 = N := by rw [hNdef, hp]; simp [TowerData.N]
  rw [hNk] at hNabs
  obtain ⟨hNe, -, hthr⟩ := nthrAbs_spec (1 / 80) (Cε (1 / 80)) N hNabs (by norm_num) (by norm_num)
  have hNpos : 0 < N := (Real.exp_pos 1).trans_le hNe
  set L : ℝ := Real.log N with hLdef
  clear_value L
  have hL1 : 1 ≤ L := by rw [hLdef, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe
  have hL0 : 0 < L := by linarith
  set Q : ℝ := N ^ (-((1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) * (L / (1 / 80)) ^ 2 with hQ
  clear_value Q
  have hQ1 : Q ≤ 1e-6 := hthr
  have hLC : 1 ≤ L ^ (Cε (1 / 80)) := Real.one_le_rpow hL1 hCε
  have hNβ2 : 0 < N ^ (-((1 / 80 : ℝ) / 2)) := Real.rpow_pos_of_pos hNpos _
  have hsmall : N ^ (-((1 / 80 : ℝ) / 2)) ≤ 1e-6 := by
    have h1 : N ^ (-((1 / 80 : ℝ) / 2)) * 1 * 1 ≤ Q := by
      rw [hQ]
      refine mul_le_mul (mul_le_mul_of_nonneg_left hLC hNβ2.le) ?_ zero_le_one (by positivity)
      have : (80 : ℝ) ≤ L / (1 / 80) := by rw [le_div_iff₀ (by norm_num)]; linarith
      exact one_le_pow₀ (by linarith)
    linarith
  have hL2 : 2 ≤ L := by
    by_contra hlt
    push Not at hlt
    have hexp : N ^ (-((1 / 80 : ℝ) / 2)) = Real.exp (-(L / 160)) := by
      rw [Real.rpow_def_of_pos hNpos, hLdef]; congr 1; ring
    have h1 : Real.exp (-(1 / 80 : ℝ)) ≤ Real.exp (-(L / 160)) := Real.exp_le_exp.2 (by linarith)
    have h2 : -(1 / 80 : ℝ) + 1 ≤ Real.exp (-(1 / 80 : ℝ)) := Real.add_one_le_exp _
    linarith [hexp ▸ hsmall]
  have hε : T.epsJ Cε 1 = N ^ (-(3 * (1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) := by
    unfold TowerData.epsJ TowerData.gaugeJ; rw [ite_eq_right one_ne_zero, hNk, ← hp, hβ, ← hLdef]
  have hε0 : 0 ≤ T.epsJ Cε 1 := by rw [hε]; positivity
  have hNβ : 0 < N ^ (-(1 / 80 : ℝ)) := Real.rpow_pos_of_pos hNpos _
  have hεenv : T.epsJ Cε 1 ≤ N ^ (-(1 / 80 : ℝ)) * (1e-6 / (6400 * L ^ 2)) := by
    have hsplit : N ^ (-(3 * (1 / 80 : ℝ) / 2)) =
        N ^ (-(1 / 80 : ℝ)) * N ^ (-((1 / 80 : ℝ) / 2)) := by
      rw [← Real.rpow_add hNpos]; congr 1; ring
    have hkey : N ^ (-((1 / 80 : ℝ) / 2)) * L ^ (Cε (1 / 80)) = Q / (6400 * L ^ 2) := by grind
    rw [hε, hsplit, mul_assoc, hkey]
    refine mul_le_mul_of_nonneg_left ?_ hNβ.le
    exact div_le_div_of_nonneg_right hQ1 (by positivity)
  have hNβle : N ^ (-(1 / 80 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.add_one_le_exp (1 : ℝ), hNe]) (by norm_num)
  have hm0 : p.m0 = 0 := by
    unfold LayerParams.m0; rw [hβ]; norm_num
  have hexpΛ : p.thetaSeed * Real.exp p.Λ = N ^ ((1 / 80 : ℝ) - 1) := by
    have hN' : N = Real.exp (p.Λ / ((p.m0 : ℝ) + p.β)) := by rw [hNdef]; rfl
    rw [hm0, hβ, Nat.cast_zero, zero_add] at hN'
    have heΛ : Real.exp p.Λ = N ^ (1 / 80 : ℝ) := by
      rw [hN', ← Real.exp_mul]; congr 1; field_simp
    unfold LayerParams.thetaSeed
    rw [← hNdef, hm0, Nat.cast_zero, sub_zero, heΛ, ← Real.rpow_add hNpos]
    congr 1; ring
  have htIn : T.tIn 1 = 0 := by unfold TowerData.tIn; rw [show 1 - 1 = 0 from rfl]; exact hB.t_zero
  have hsq : 0 < Real.sqrt 1e5 := Real.sqrt_pos.2 (by norm_num)
  have hms1 : T.manStart 1 = Lf / Real.sqrt 1e5 := by
    rw [hB.manStart1, hnorm]; congr 1; rw [hbase]; rfl
  have hramp : T.ramp 1 (T.t 1) = 1 := by
    unfold TowerData.ramp
    apply Pr.hw.one
    rw [show 1 - 1 = 0 from rfl, htIn, sub_zero]
    have hN0' : T.N 0 = Real.sqrt 1e5 := by simp [TowerData.N, hN0]
    rw [hN0']
    have ht1 : Lf / Real.sqrt 1e5 ≤ T.t 1 := hms1 ▸ hms
    calc (1 : ℝ) ≤ Lf := hLf
      _ = Real.sqrt 1e5 * (Lf / Real.sqrt 1e5) := by field_simp
      _ ≤ Real.sqrt 1e5 * T.t 1 := mul_le_mul_of_nonneg_left ht1 hsq.le
  have hseedpos : 0 < p.thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (by rw [← hNdef]; exact hNpos) _
  have hTheta : |T.Theta 1 (T.t 1)| = N ^ ((1 / 80 : ℝ) - 1) := by
    unfold TowerData.Theta
    rw [ite_eq_right one_ne_zero, hramp, one_mul, TowerData.sgnAmp, abs_mul, abs_neg, abs_one,
        one_mul, abs_mul, ← hp,
      abs_of_pos hseedpos, ← hexpΛ, hlam, Real.exp_log hgrowth, abs_of_pos hgrowth]
  have hψeq : T.psi0 1 = p.psi0 := by unfold TowerData.psi0; rw [hp]
  try rw [hψeq] at hW3
  have hxiN : ‖T.xiN 1 (T.t 1)‖ ≤ 5.7 / p.psi0 := by rw [le_div_iff₀ hψpos]; linarith [hW3.2]
  have hxiNpos : 0 < ‖T.xiN 1 (T.t 1)‖ := by
    by_contra h; push Not at h
    have : p.psi0 * ‖T.xiN 1 (T.t 1)‖ ≤ 0 := mul_nonpos_iff.2 (Or.inl ⟨hψpos.le, h⟩)
    linarith [hW3.1]
  have hNβ' : 0 < N ^ (1 / 80 : ℝ) := Real.rpow_pos_of_pos hNpos _
  have hAflat : T.Aflat 1 = N ^ (1 / 80 : ℝ) * ‖T.xiN 1 (T.t 1)‖ := by
    unfold TowerData.Aflat TowerData.Agrad TowerData.xi
    rw [norm_smul, hNk, Real.norm_eq_abs, abs_of_pos hNpos, hTheta, ← mul_assoc,
      show N ^ ((1 / 80 : ℝ) - 1) * N = N ^ (1 / 80 : ℝ) by
        nth_rw 2 [← Real.rpow_one N]; rw [← Real.rpow_add hNpos]; norm_num]
  have hF : T.frakA 1 ≤ 8.4e7 * N ^ (1 / 80 : ℝ) := by
    unfold TowerData.frakA
    rw [hAflat]
    have h1 : ‖T.xiN 1 (T.t 1)‖ ≤ 5.7 / 0.0068 :=
      hxiN.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hψlo)
    have h2 : κ * (N ^ (1 / 80 : ℝ) * ‖T.xiN 1 (T.t 1)‖) =
        (κ * ‖T.xiN 1 (T.t 1)‖) * N ^ (1 / 80 : ℝ) := by ring
    rw [h2]
    refine mul_le_mul_of_nonneg_right ?_ hNβ'.le
    calc κ * ‖T.xiN 1 (T.t 1)‖ ≤
          1e5 * (5.7 / 0.0068) := mul_le_mul hκ' h1 (norm_nonneg _) (by norm_num)
      _ ≤ 8.4e7 := by norm_num
  have hFpos : 0 < T.frakA 1 := by
    unfold TowerData.frakA; rw [hAflat]; exact mul_pos hκ (mul_pos hNβ' hxiNpos)
  set M3 : ℝ := 438 * N ^ ((1 / 80 : ℝ) / 3) with hM3
  have hM3pos : 0 < M3 := by rw [hM3]; positivity
  have hFcube : T.frakA 1 ≤ M3 ^ 3 := by
    have h3 : (N ^ ((1 / 80 : ℝ) / 3)) ^ 3 = N ^ (1 / 80 : ℝ) := by cas
    calc T.frakA 1 ≤ 8.4e7 * N ^ (1 / 80 : ℝ) := hF
      _ ≤ 438 ^ 3 * N ^ (1 / 80 : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) hNβ'.le
      _ = M3 ^ 3 := by rw [hM3, mul_pow, h3]
  have hF13 : T.frakA 1 ^ (1 / 3 : ℝ) ≤ M3 := by
    calc T.frakA 1 ^ (1 / 3 : ℝ) ≤
          (M3 ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow hFpos.le hFcube (by norm_num)
      _ = M3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hM3pos.le]; norm_num
  have hψS : T.psi0Sched 2 = 0.45 / Real.sqrt 2 * (T.frakA 1) ^ (-(1 / 3 : ℝ)) := by rfl
  have ha : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
  have hψSlow : 0.318 / M3 ≤ T.psi0Sched 2 := by
    rw [hψS, Real.rpow_neg hFpos.le, ← div_eq_mul_inv]
    have hF13pos : 0 < T.frakA 1 ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hFpos _
    calc 0.318 / M3 ≤ 0.318 / T.frakA 1 ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_left
          (by norm_num) hF13pos hF13
      _ ≤ (0.45 / Real.sqrt 2) / T.frakA 1 ^ (1 / 3 : ℝ) := div_le_div_of_nonneg_right ha hF13pos.le
  have hNcmp : M3 ^ 2 * N ^ (-(1 / 80 : ℝ)) ≤ 438 ^ 2 := by
    have h1 : M3 ^ 2 * N ^ (-(1 / 80 : ℝ)) = 438 ^ 2 * N ^ (-(1 / 80 : ℝ) / 3) := by
      rw [hM3, mul_pow, ← Real.rpow_natCast (N ^ ((1/80 : ℝ)/3)) 2, ← Real.rpow_mul hNpos.le,
          mul_assoc, ← Real.rpow_add hNpos]
      norm_num
    rw [h1]
    have h2 : N ^ (-(1 / 80 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [Real.add_one_le_exp (1 : ℝ), hNe]) (by norm_num)
    calc (438 : ℝ) ^ 2 * N ^ (-(1 / 80 : ℝ) / 3) ≤
          438 ^ 2 * 1 := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 438 ^ 2 := mul_one _
  have hclauseA : T.epsJ Cε 1 ≤ 2.7e-4 * (Real.exp (-0.05) * T.psi0Sched 2) ^ 2 := by
    have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by
      have := Real.add_one_le_exp (-0.05 : ℝ); linarith only [this]
    have hL4 : 4 ≤ L ^ 2 := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL2 2
    have h1 : T.epsJ Cε 1 ≤ N ^ (-(1 / 80 : ℝ)) * 3.91e-11 := by
      refine hεenv.trans (mul_le_mul_of_nonneg_left ?_ hNβ.le)
      rw [div_le_iff₀ (by positivity)]; linarith only [hL4]
    have h2 : 2.7e-4 * (0.95 * (0.318 / M3)) ^ 2 ≤
        2.7e-4 * (Real.exp (-0.05) * T.psi0Sched 2) ^ 2 := by
      have : 0.95 * (0.318 / M3) ≤ Real.exp (-0.05) * T.psi0Sched 2 :=
        mul_le_mul hexp hψSlow (by positivity) (Real.exp_pos _).le
      have h0 : 0 ≤ 0.95 * (0.318 / M3) := by positivity
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 this 2) (by norm_num)
    refine le_trans h1 (le_trans ?_ h2)
    rw [show 2.7e-4 * (0.95 * (0.318 / M3)) ^ 2 =
        (2.7e-4 * 0.95 ^ 2 * 0.318 ^ 2) / M3 ^ 2 by field_simp,
      le_div_iff₀ (by positivity)]
    calc N ^ (-(1 / 80 : ℝ)) * 3.91e-11 * M3 ^ 2 =
          3.91e-11 * (M3 ^ 2 * N ^ (-(1 / 80 : ℝ))) := by ring
      _ ≤ 3.91e-11 * 438 ^ 2 := mul_le_mul_of_nonneg_left hNcmp (by norm_num)
      _ ≤ 2.7e-4 * 0.95 ^ 2 * 0.318 ^ 2 := by norm_num
  have hclauseB : T.epsJ Cε 1 ≤ 1e-8 * (2 : ℝ) ^ (-(((1 : ℕ) : ℝ) + 1)) := by
    rw [show (-(((1 : ℕ) : ℝ) + 1)) = -((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have h1 : T.epsJ Cε 1 ≤ 1 * (1e-6 / (6400 * L ^ 2)) :=
      hεenv.trans (mul_le_mul_of_nonneg_right hNβle (by positivity))
    have hL4 : 1 ≤ L ^ 2 := one_le_pow₀ hL1
    have h2 : 1e-6 / (6400 * L ^ 2) ≤ 1e-6 / 6400 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith only [hL4])
    rw [one_mul] at h1
    exact h1.trans (h2.trans (by norm_num))
  have hε00 : T.epsJ Cε 0 = 0 := by simp [TowerData.epsJ]
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0; rw [hε00]; exact ⟨le_rfl, by positivity⟩
    · have hj1 : j = 1 := by omega
      subst hj1; exact ⟨hε0, hclauseA⟩
  · rcases Nat.lt_or_ge j 1 with h | h
    · have hj0 : j = 0 := by omega
      subst hj0; rw [hε00]; positivity
    · have hj1 : j = 1 := by omega
      subst hj1; exact hclauseB

/-- The child of the base tower is built. For gauges above a constant and with the analytic rows, a
landed base run whose layer 1 has its stage records and a frequency above all thresholds satisfies
`ChildBuiltAt`, `StatePDE` at stage `1`, the scheduled jet bounds up to stage `2`, the site jet
bounds, `N 1 ≥ 139 sqrt (κ A0)` and the base size bounds. -/
theorem base_built (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles) :
    ∃ C₁ : ℝ, ∀ Cg Cε : ℝ → ℝ, C₁ ≤ Cg (1 / 80) → (∀ β : ℝ, Cg β ≤ Cε β) → ∀ Nrow : ℝ → ℝ,
      BackgroundGaugeRows (κ := κ) (Pr := Pr) Cg Nrow ∧ R1primeRow (κ := κ) (Pr := Pr) Cg Cε Nrow →
      (∃ Ct : ℝ → ℝ, (∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 0 ≤ Ct β ∧ Tower.CgLower Ct β ≤ Cg β) ∧
        TaylorRows (κ := κ) (Pr := Pr) Cg Ct Nrow) →
      ∀ (L : ℝ) (hL : 2 ≤ L) (T : TowerData κ Pr) (c : ControlMember flatScheme),
        T.base = baseParamsOf κ hκ hκ' L (by linarith) → T.BaseOK → (T.P 1).β = 1 / 80 →
        T.IsStageRun flatScheme T 0 c (1 / 80) → T.whatD 1 (T.t 1) = 0 → 0 < T.growth 1 (T.t 1) →
        T.psi0 1 * ‖T.xiN 1 (T.t 1)‖ ∈ Icc (3.2 : ℝ) 5.7 → T.slow 0 (T.t 1) ≤ 3.8 →
        (T.P 1).Λ = Real.log (T.growth 1 (T.t 1)) →
        ∀ (CR' : ℝ), 0 < CR' → 2 * CR' ≤ (T.P 1).gauge (Cg (1 / 80)) → T.H1m 1 CR' (T.t 1) →
        T.H2m 1 (T.t 1) →
        T.IntervalL 1 0 (T.t 1) →
        ∀ (tv : ℝ), T.tIn 1 < tv ∧ tv < T.t 1 →
        (∀ t' ∈ Icc (T.tIn 1) (T.tIn 1 + (T.base.N0)⁻¹), ‖T.Rhat 1 t' (T.tIn 1)‖ ≤ Real.exp 3) →
        (MonotoneOn (T.growth 1) (Icc tv (T.t 1)) ∧ (∀ t' ∈ Ico tv (T.t 1), 0 < T.whatD 1 t') ∧
          T.whatD 1 (T.t 1) = 0) →
        (∀ u ∈ Icc (T.tIn 1) (T.t 1), 0 ≤ T.growth 1 u ∧ T.growth 1 u * (T.P 1).thetaSeed ≤
          2 * (T.P 1).thetaPark) →
        (∀ u ∈ Icc 0 (T.t 1), |deriv T.ψ u| ≤ 1) →
        (∀ u ∈ Icc 0 (T.t 1), |T.Om0 u| ≤ 3.3 * Real.sqrt (κ * T.base.A0)) →
        T.Abandoned 0 (T.t 1) (T.t 1) →
        Tower.NStar (Tower.thr4Of Pr Cg 1) Cg (1 / 80) ≤ T.N 1 → Nrow (1 / 80) ≤ T.N 1 →
        Tower.NthrAbs (1 / 80) (Cε (1 / 80)) ≤ T.N 1 →
        Real.exp (Cε (1 / 80) + 80) ≤ T.N 1 →
        (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 ≤ Real.log (T.N 1) →
        L ≤ Real.log (T.N 1) →
        T.ChildBuiltAt Cg 1 ∧ T.StatePDE Cg 1 ∧ T.Abs10Sched Cε 2 ∧
          (∀ i, i ≤ 1 → ∀ s ∈ Icc (T.t i) (T.t 1), SiteJetBounds T (T.epsJ Cε) i s) ∧
          139 * Real.sqrt (κ * T.base.A0) ≤ T.N 1 ∧
          T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) ∧
          (T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
            Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1)) := by
  have hP := Lit.potential_theory_R2
  refine ⟨2, ?_⟩
  intro Cg Cε hC1 hCgε Nrow hRows hCtex L hL T c hbase hB hβ hrun _ hgrowth hW3 hslow hlam CR'
      hCR'pos hCR'le hH1 hH2 hIL
    tv htv hramp3 hsel hamp hsteer hOm0 habd hN1 hN2 hNabs hN3 hN4 hNL
  obtain ⟨Ct, hCtall, hTR⟩ := hCtex
  have hCt : 0 ≤ Ct (1 / 80) ∧ Tower.CgLower Ct (1 / 80) ≤ Cg (1 / 80) :=
    hCtall (1 / 80) (by norm_num) (by norm_num)
  obtain ⟨_, hN0, hnorm, hψpos, _, hψhi, _, _⟩ :=
    base_built_aux_numbers hκ hκ' L (by linarith) T hbase hB
  have hN1eq : T.N 1 = (T.P 1).N := by simp [TowerData.N]
  have hN0' : T.N 0 = T.base.N0 := by simp [TowerData.N]
  have htIn : T.tIn 1 = 0 := by change T.t 0 = 0; exact hB.t_zero
  obtain ⟨hms0, hms1⟩ := hrun.tD_gt
  have ht0 : T.t 0 = 0 := hB.t_zero
  rw [ht0] at hms0
  have ht1pos : 0 < T.t 1 := hms0.trans hms1
  have hβpos : 0 < (T.P 1).β := (T.P 1).β_pos
  have hCg0 : 0 ≤ Cg (T.P 1).β := by rw [hβ]; linarith
  obtain ⟨hL3, hera, hγ1, hℓ, hburn, hrampEnd⟩ :=
    base_built_aux_era hκ hκ' L hL (by linarith) T hbase hB hms1 hslow hN4 hNL
  have hAflat := base_built_aux_Aflat T hB (T.t 1) ht1pos.le
  have hN3' : Real.exp 80 ≤ T.N 1 := by
    have : (0 : ℝ) ≤ Cε (1 / 80) := le_trans (by linarith) (hCgε (1 / 80))
    exact le_trans (Real.exp_le_exp.2 (by linarith)) hN3
  have hCR'le1 : CR' ≤ (T.P 1).gauge (Cg (1 / 80)) := by linarith
  obtain ⟨K, hKCR, hKP, hKT, hKCX, hGK⟩ :=
    base_built_aux_gauge hκ hκ' L (by linarith) T hbase hB hβ Cg Ct hC1 hCt hN3' hN4
    (T.t 1) hAflat CR' hCR'pos hCR'le1
  have hσ : Real.sqrt (κ * T.base.A0) = Real.sqrt 1e5 := by rw [hnorm]
  have h316 : (316 : ℝ) ≤ Real.sqrt 1e5 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsum1 : 1 ≤ T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) := by
    rw [hN0, hσ]; have := T.base.A0_ge; linarith
  have hsumL : T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) :=
    (le_self_pow₀ hsum1 (by norm_num : (2 : ℕ) ≠ 0)).trans hN4
  have hbs : 2 ≤ Real.log (T.N 1) ∧ T.base.N0 ≤ Real.log (T.N 1) ∧ T.base.A0 ≤ Real.log (T.N 1) ∧
      Real.sqrt (κ * T.base.A0) ≤ Real.log (T.N 1) := by
    have hN0p := T.base.N0_pos; have hA0p := T.base.A0_ge
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hNrow : Nrow (T.P 1).β ≤ T.N 1 := by rw [hβ]; exact hN2
  obtain ⟨hrowsCg, hrowsCt, hglob⟩ :=
    base_built_aux_rows Cg Ct Nrow hRows.1 hTR T hB hNrow hbs (T.t 1) hOm0 hsteer
  have hglobK : Layer.S4GlobalHyp (T.bg 1 (T.t 1)) (T.P 1) K := hglob K (by rw [hKP, hN1eq])
  obtain ⟨R, hK⟩ := hrun.kin 1 le_rfl le_rfl
  have hwf : (T.bg 1 (T.t 1)).WellFormed :=
    wf_base T hB (T.t 1) ht1pos hrun.smooth hrun.smooth_ends.2.1
  have hgr : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      ∀ s ∈ Icc (T.tIn 1) (T.t 1), R'.growth s = T.growth 1 s ∧ R'.whatD s = T.whatD 1 s ∧
        R'.Rhat s (T.tIn 1) = T.Rhat 1 s (T.tIn 1) := by
    intro R' hK' s hs
    have h := hK'.Rhat_eq (T.tIn 1) ⟨le_rfl, hs.1.trans hs.2⟩ s hs
    exact ⟨by change R'.Rhat s (T.tIn 1) (e 0) 0 = T.Rhat 1 s (T.tIn 1) (e 0) 0; rw [h],
      by change R'.Rhat s (T.tIn 1) (e 0) 1 = T.Rhat 1 s (T.tIn 1) (e 0) 1; rw [h], h⟩
  have hampOf : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      Layer.AmpBound (T.P 1) R' := by
    intro R' hK' t ht
    rw [(hgr R' hK' t ht).1]
    exact hamp t ht
  have hrampOf : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      ∀ t ∈ Icc (T.bg 1 (T.t 1)).tIn (T.bg 1 (T.t 1)).τ, t ≤ (T.bg 1 (T.t 1)).tIn +
        (T.N (1 - 1))⁻¹ →
        ‖R'.Rhat t (T.bg 1 (T.t 1)).tIn‖ ≤ Real.exp 3 := by
    intro R' hK' t ht htr
    have ht' : t ∈ Icc (T.tIn 1) (T.t 1) := ht
    rw [show (T.bg 1 (T.t 1)).tIn = T.tIn 1 from rfl, (hgr R' hK' t ht').2.2]
    refine hramp3 t ⟨ht'.1, ?_⟩
    have : (T.N (1 - 1))⁻¹ = (T.base.N0)⁻¹ := by rw [show 1 - 1 = 0 from rfl, hN0']
    rw [← this]; exact htr
  have hselOf : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      Layer.HabSel R' tv (T.t 1) := by
    intro R' hK'
    have hsub : Icc tv (T.t 1) ⊆ Icc (T.tIn 1) (T.t 1) := Icc_subset_Icc htv.1.le le_rfl
    refine ⟨?_, fun t ht ↦ ?_, ?_⟩
    · intro a ha b hb hab
      rw [(hgr R' hK' a (hsub ha)).1, (hgr R' hK' b (hsub hb)).1]
      exact hsel.1 ha hb hab
    · rw [(hgr R' hK' t (hsub (Ico_subset_Icc_self ht))).2.1]; exact hsel.2.1 t ht
    · rw [(hgr R' hK' (T.t 1) (hsub (right_mem_Icc.2 htv.2.le))).2.1]; exact hsel.2.2
  have hΛ : Real.exp (T.P 1).Λ = T.growth 1 (T.t 1) := by rw [hlam, Real.exp_log hgrowth]
  have hΛOf : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      Layer.ReadsOffLambda (T.P 1) R' (T.t 1) := by
    intro R' hK'
    change Real.exp (T.P 1).Λ = R'.growth (T.t 1)
    rw [(hgr R' hK' (T.t 1) ⟨by rw [htIn]; exact ht1pos.le, le_rfl⟩).1]; exact hΛ
  have hH1K : T.H1m 1 K.CR' (T.t 1) := by rw [hKCR]; exact hH1
  have hS4of : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      S4Hyp R' (T.P 1) K :=
    fun R' hK' ↦ chain_pde_layer_s4hyp Cg Ct T 1 le_rfl (T.t 1) R' hK' hwf K (by rw [hKP, hN1eq])
      (by rw [hKT, hN1eq])
      (by rw [hKCX, hN1eq]) (by rw [hβ]; exact hCt.1) (by rw [hN1eq]; exact hL3)
        (by rw [hN1eq]; exact hera) hγ1 hℓ hH1K hH2
      hrowsCg hrowsCt
  have hthr1 : Tower.NStar (Tower.thr4Of Pr Cg 1) Cg (T.P 1).β ≤ T.N 1 := by rw [hβ]; exact hN1
  obtain ⟨hthr4, -⟩ := Tower.nstar_spec (Tower.thr4Of Pr Cg 1) Cg (T.P 1).β (T.N 1) hβpos hCg0 hthr1
  have hspec := Tower.thr4_spec Pr Cg 1 (T.P 1).β
  have hN49 : Classical.choose (Layer.exists_stageOutput Pr (T.P 1).β (Cg (T.P 1).β)) ≤
      (T.P 1).N := by linarith
  have hsizes : ∀ R' : RecipeKin κ (T.P 1).M (T.bg 1 (T.t 1)), T.IsKinOn 1 (T.t 1) R' →
      ∃ tv' : ℝ, Layer.StageOutput Pr (T.P 1) (T.bg 1 (T.t 1)) R' (T.N (1 - 1)) tv' (T.t 1)
        (CszOf Pr (T.P 1).β (Cg (T.P 1).β)) (CshOf Pr (T.P 1).β (Cg (T.P 1).β)) := by
    intro R' hK'
    exact ⟨tv, Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Layer.exists_stageOutput Pr (T.P 1).β (Cg (T.P 1).β)))) (T.P 1) rfl hN49 R' K (T.N (1
        - 1)) tv (T.t 1)
      hGK (hS4of R' hK') hglobK (hampOf R' hK') hP (hrampOf R' hK') (hselOf R' hK') (hΛOf R' hK')
        hburn hrampEnd⟩
  have hL5 : (1e5 : ℝ) ≤ Real.log (T.N 1) := by
    have h317 : 317 ≤ T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0) := by
      rw [hN0, hσ]; have := T.base.A0_ge; linarith
    have hS2 : (317 : ℝ) ^ 2 ≤ (T.base.N0 + T.base.A0 + Real.sqrt (κ * T.base.A0)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) h317 2
    have h5 : (1e5 : ℝ) ≤ 317 ^ 2 := by norm_num
    linarith only [h5, hS2, hN4]
  have hNbig : Real.exp 1e5 ≤ T.N 1 := by
    have hNp : 0 < T.N 1 := lt_of_lt_of_le (Real.exp_pos _) hN3
    rw [← Real.exp_log hNp]; exact Real.exp_le_exp.2 hL5
  refine ⟨fun R' hK' ↦ hsizes R' hK', ?_, ?_, ?_, ?_, ?_, hbs.2⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro m hm1 hm
      obtain rfl : m = 1 := le_antisymm hm hm1
      refine ⟨R, hK, fun t' ht' ↦ ?_, K, hS4of R hK, hGK, hglobK⟩
      have h := (hgr R hK t' ht').1
      rw [h]; exact hamp t' ht'
    · intro m hm1 hm
      obtain rfl : m = 1 := le_antisymm hm hm1
      rw [htIn]; exact hIL
    · intro m hm1 hm
      obtain rfl : m = 1 := le_antisymm hm hm1
      refine ⟨CR', hCR'pos, by rw [hβ]; exact hCR'le, hH1, ?_⟩
      intro s hs u hu
      have h := hH1 s hs u hu
      have hg : 0 ≤ T.growth 1 u := (hamp u ⟨hs.1.trans hu.1, hu.2⟩).1
      have hR : 0 ≤ ‖T.Rhat 1 u s‖ * T.growth 1 s := by
        have := (hamp s ⟨hs.1, hs.2⟩).1; positivity
      have hCg : 0 ≤ CR' * T.growth 1 u := mul_nonneg hCR'pos.le hg
      linarith only [h, hCg, hR]
    · intro m hm1 hm
      obtain rfl : m = 1 := le_antisymm hm hm1
      refine ⟨tv, htv.1, htv.2, ?_, hsel.1, hsel.2.1, hsel.2.2, hΛ⟩
      intro t' ht'
      refine hramp3 t' ⟨ht'.1, ?_⟩
      have : (T.N (1 - 1))⁻¹ = (T.base.N0)⁻¹ := by rw [show 1 - 1 = 0 from rfl, hN0']
      rw [← this]; exact ht'.2
    · intro m hm
      obtain rfl : m = 0 := by omega
      exact habd
  · have hCε0 : 0 ≤ Cε (1 / 80) := le_trans (by linarith) (hCgε (1 / 80))
    exact base_built_aux_abs10 hκ hκ' L (by linarith) T hbase hB Cε hCε0 hNabs hms1.le
        hlam hgrowth hW3
  · exact base_built_aux_jets hκ hκ' L (by linarith) T hbase hB hβ Cg Cε Nrow hRows.2 hP hNrow R K
        hK (hS4of R hK) hGK hglobK
      (hampOf R hK) (hrun.realised 1 le_rfl le_rfl R hK) hIL hlam hgrowth hW3.1 hrampEnd ht1pos
  · have h317 : Real.sqrt (κ * T.base.A0) ≤ 317 := by
      rw [hσ, show (317 : ℝ) = Real.sqrt (317 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    have h1 : (139 * 317 : ℝ) ≤ Real.exp 1e5 := le_trans (by norm_num) (Real.add_one_le_exp _)
    linarith
  · have hLf : T.base.firstFreeLength = L := by rw [hbase]; rfl
    rw [hσ]
    have hs0 : 0 < Real.sqrt 1e5 := by linarith
    rw [div_le_iff₀ hs0, hLf]
    have hLle : L ≤ Real.log (T.N 1) := hNL
    have h1' : Real.log (T.N 1) * 1 ≤ Real.log (T.N 1) * Real.sqrt 1e5 :=
      mul_le_mul_of_nonneg_left (by linarith only [h316]) (by linarith only [hL5])
    linarith only [hLle, h1']

end Tower
end BoussinesqBlowup
