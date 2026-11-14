/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.HistoryDict
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Evolution.Repack.Phases.WindowManoeuvre

/-!
# Repacking in each phase of the stage

We repack a step that reaches the crossing (`local_step_repack_man_atCross`). With the window and
the manoeuvre before and after the crossing this gives `local_step_repack`: a solved step in any
phase of the stage extends the partial run, keeps the base and agrees with the old run. The
repacking in the window and the manoeuvre is in
`EulerBlowup.Evolution.Repack.Phases.WindowManoeuvre`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace Evolution
open BoussinesqBlowup.Layer BoussinesqBlowup.ReducedSystem
open BoussinesqBlowup.Evolution.Tower
    (PhaseData PhaseBox pNorm dPu dPC dHold slowOf svOf PsiProf dPsiS dPsiC)

/-- `Cof` is smooth where the level is nonzero. -/
private theorem local_step_repack_man_atCross_aux_Cof_contDiffAtR {g : RingGeom}
    (F : Frame g) (ψ₀ : ℝ)
    (z : E F) (hz : level F z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : E F ↦ Cof F ψ₀ z) z := by
  unfold Cof
  have h1 : ContDiff ℝ ∞ (fun z : E F ↦ ψ₀ * inner ℝ (childXi F z) (parentXi F z)) :=
    contDiff_const.mul ((lawU_smooth_aux_childXi F).inner ℝ
      (lawU_smooth_aux_parentXi F))
  exact h1.contDiffAt.div (lawU_smooth_aux_level F).contDiffAt hz

/-- Repacking a step that reaches the crossing. -/
theorem local_step_repack_man_atCross {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.pl.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFactsCore Kop χ₀ hχ T T' b k pn c t₀ Γ) (hms1 : T'.pl.manStart 1 ≤ t₀)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ)
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t₀ (t₀ + δ'))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T'))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t)) < 1)
    (hB : T'.pl.manStart (k + 1) ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' k sv → t₀ < T'.pl.ofSlow k sv)
    (heq1 : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (k + 1) ∧ T''.pl.P = T'.pl.P := by
  have hmono : T.pl.t (k - 1) ≤ T.pl.t k := hSF.tmono
  have hOK := hSF.boxOK
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  set ms := T'.pl.manStart (k + 1) with hms_def
  have hlt : T.pl.t k < ms := hrun.2.2.2.2.1
  have htk' : T'.pl.t k = T.pl.t k := (hrun.1.pl.times k le_rfl).1
  have htk1' : T'.pl.t (k - 1) = T.pl.t (k - 1) := (hrun.1.pl.times (k - 1) (Nat.sub_le k 1)).1
  have hψpd : pd.psi0 = (T'.pl.psi0 (k + 1)) := hcons.psi0 hB
  have hϖpd : pd.varpi = T'.pl.varpiS k := hcons.varpi hB
  have hmanpd : pd.manStart = ms := hcons.man_begun hB
  have hDpd : pd.D = c.D := hcons.D
  obtain ⟨hCfl, hChi, _⟩ := hcons.clamps
  have hϖ : 0 < T'.pl.varpiS k := by rw [← hϖpd]; exact lt_of_lt_of_le hOK.varpi hpd.varpi.1
  have hψpos : 0 < (T'.pl.psi0 (k + 1)) := by rw [← hψpd]; exact lt_of_lt_of_le hOK.psi hpd.psi.1
  have hψlt : (T'.pl.psi0 (k + 1)) < Real.pi / 2 := by
    rw [← hψpd]; linarith [hpd.psi.2, hOK.psiHi, Real.pi_gt_three]
  have hDpos : 0 < c.D := c.pos
  have hslow_eq : ∀ u, T'.pl.slow k u = T'.pl.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.pl.slow k (T'.pl.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.pl.manStart (k + 1) + s / T'.pl.varpiS k - ms =
        s / T'.pl.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.pl.ofSlow k (T'.pl.slow k u) = u := by
    intro u
    rw [hslow_eq]
    unfold Tower.TowerData.ofSlow
    rw [mul_div_cancel_left₀ _ hϖ.ne', hms_def]
    ring
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.pl.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.pl.ofSlow k s ≤ T'.pl.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hslow_mono : ∀ a b, a ≤ b → T'.pl.slow k a ≤ T'.pl.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hslow_smono : ∀ a b, a < b → T'.pl.slow k a < T'.pl.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hslowOf : ∀ u, slowOf pd u = T'.pl.slow k u := by
    intro u; unfold Evolution.Tower.slowOf; rw [hϖpd, hmanpd, hslow_eq]
  have hs00 : 0 ≤ T'.pl.slow k t₀ := by rw [hslow_eq]; exact mul_nonneg hϖ.le (sub_nonneg.mpr hB)
  set s₀ := T'.pl.slow k (t₀ + δ')
  have hs₀gt : T'.pl.slow k t₀ < s₀ := hslow_smono _ _ (by linarith)
  have hs₀pos : 0 < s₀ := lt_of_le_of_lt hs00 hs₀gt
  have hos₀ : T'.pl.ofSlow k s₀ = t₀ + δ' := hos _
  have htC : t₀ + η ≤ pd.tCross := hcons.uncrossed hun
  have hsvOf_ge : s₀ ≤ svOf pd := by
    have : svOf pd = T'.pl.slow k pd.tCross := by
      unfold Evolution.Tower.svOf; rw [hϖpd, hmanpd, hslow_eq]
    rw [this]; exact hslow_mono _ _ (by linarith)
  obtain ⟨ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hB
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
      (∀ s ∈ Ico 0 sv', overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
      overTilt (T'.pl.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (C s)) σv
        (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = (T'.pl.psi0 (k + 1)) * flatRealizedControl
        (T'.pl.psi0 (k + 1)) σv c.D sv' C s) ∧
      SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', -, hpe, -⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.pl.ofSlow k s ≤ t₀ → C s = T'.pl.childC k (T'.pl.ofSlow k s) := by
    intro s hs hst
    have := (hC (T'.pl.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).1
    rwa [hso] at this
  have hsv'gt : T'.pl.slow k t₀ < sv' := by
    by_contra h
    push Not at h
    have hle : T'.pl.ofSlow k sv' ≤ t₀ := by have := hofSlow_mono _ _ h; rwa [hos] at this
    have hcr : Crossed T' k sv' := by
      refine ⟨hsv'0, fun s hs ↦ ?_, ?_⟩
      · rw [← hCC s hs.1 ((hofSlow_mono _ _ hs.2.le).trans hle)]; exact hb' s hs
      · rw [← hCC sv' hsv'0.le hle]; exact h1'
    exact absurd hle (not_le.mpr (hun sv' hcr))
  have hpe_pre : ∀ s, 0 ≤ s → s ≤ T'.pl.slow k t₀ → pe s = (T'.pl.psi0 (k + 1)) * flatStep s := by
    intro s hs0 hs
    rw [hpe s hs0]; unfold flatRealizedControl flatControl; rw [ite_eq_left (hs.trans hsv'gt.le)]
  obtain ⟨T'', hP1, hPm, hPall, hbase, ht, htk1'', hms'', -, -, hagT, hBOK, hagree, -, hrep, hψold,
      hψf, hψC'', hψder, -, hends, hgeo,
    hSold, hSnew, hkc, hreal, hsteer'', hnodeK, husesK, hregO, hfreeO, hcwtO⟩ :=
    local_step_repack_core Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ δ' ht₀ hδ hδr hrun hB' hSF hms1
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) Lφ Mφ hφ hcompat f hadm
      hode hψC
      (fun t ht ↦ ⟨fun i ↦ ((hclamp t ht).1 i).2,
        lt_trans (by norm_num) (hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht))⟩) hslice hfree
      ms (fun _ ↦ rfl) hmsle (Or.inl ⟨hms_def, hB⟩) hcwOK
  have hRJpos : 0 < Γ.RJ := by
    have h := (norm_nonneg _).trans ((hSF.gradJ (T.pl.t k) ⟨le_rfl, ht₀⟩ ⟨0, by omega⟩).2)
    linarith [hSF.ρ_pos]
  set υ : ℝ → ℝ := rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f
  have hτ' : t₀ < t₀ + δ' := by linarith
  have hrate : ∀ t ∈ Icc t₀ (t₀ + δ'), υ t = lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ t (f t)
        (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t) := by
    intro t ht
    have h1 : HasDerivWithinAt (fun r ↦ (f r).1)
        (rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) f υ t) (Icc t₀ (t₀ + δ')) t := by
      exact (ContinuousLinearMap.fst ℝ ℝ _).hasFDerivAt.comp_hasDerivWithinAt t (hode t ht)
    have h2 : HasDerivWithinAt (fun r ↦ (f r).1) (υ t) (Icc t₀ (t₀ + δ')) t :=
      ((hψder t ht).hasDerivWithinAt).congr (fun r hr ↦
        (hψf r ⟨(hSF.tk_nonneg.trans ht₀).trans hr.1, hr.2⟩).symm)
        (hψf t ⟨(hSF.tk_nonneg.trans ht₀).trans ht.1, ht.2⟩).symm
    exact (uniqueDiffOn_Icc hτ' t ht).eq_deriv _ h2 h1
  obtain ⟨Epsi, _, _, Eslow, EofSlow, _, EchildC, ExiN⟩ :=
    Evolution.Tower.local_step_repack_man_crossed_aux_agree T''.pl T'.pl k t₀ hagree.1
      (hP1.trans hSF.pn_eq.symm) hPm hbase ht hms'' (by rw [htk', htk1']; exact hmono)
      (by rw [htk']; exact hlt.le) hB
  rw [htk'] at EchildC ExiN
  have hwin' : ms ∈ Icc (T.pl.t k) t₀ := ⟨hlt.le, hB⟩
  have hreads0 := historyOf_reads T T' b k pn Γ.box.Tera t₀
      (by unfold Tower.TowerData.tIn; simpa using ht₀)
    (by unfold Tower.TowerData.tIn; exact hmono.trans ht₀)
  have hf0 : f t₀ = historyOf T T' b k pn Γ.box.Tera t₀ :=
    hadm.hist t₀ ⟨by linarith [hSF.tk_nonneg], le_rfl⟩
  have hCt₀ : C (T'.pl.slow k t₀) =
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t₀) := by
    rw [hf0, hreads0.2.2.2]
    have := hCC (T'.pl.slow k t₀) hs00 (by rw [hos]); rw [hos] at this; exact this
  have hlevpos : ∀ t ∈ Icc t₀ (t₀ + δ'), Γ.box.levFloor <
      level (frameOf T b k pn Γ.box.Tera) (f t) :=
    fun t ht ↦ hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  let Cx : ℝ → ℝ := fun s ↦ if s ≤ T'.pl.slow k t₀ then C s else
    Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s))
  have hCx_le : ∀ s, s ≤ T'.pl.slow k t₀ → Cx s = C s := fun s hs ↦ by
    simp only [Cx, ite_eq_left hs]
  have hCx_gt : ∀ s, T'.pl.slow k t₀ < s →
      Cx s = Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)) :=
    fun s hs ↦ by simp only [Cx, ite_eq_right (not_le.mpr hs)]
  have hCx_Icc : ∀ s ∈ Icc (T'.pl.slow k t₀) s₀, Cx s =
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hCx_le _ le_rfl, hCt₀, hos]
    · exact hCx_gt s h
  have hCf : ∀ t ∈ Icc t₀ (t₀ + δ'), Cx (T'.pl.slow k t) =
      Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f t) := by
    intro t ht; rw [hCx_Icc _ ⟨hslow_mono _ _ ht.1, hslow_mono _ _ ht.2⟩, hos]
  let βx : ℝ → ℝ := fun s ↦ overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (Cx s)
  have hβ_old : ∀ s ∈ Icc 0 (T'.pl.slow k t₀), βx s < 1 := by
    intro s hs
    change overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (Cx s) < 1
    rw [hCx_le s hs.2]; exact hb' s ⟨hs.1, lt_of_le_of_lt hs.2 hsv'gt⟩
  have hβ_new : ∀ t ∈ Ico t₀ (t₀ + δ'), βx (T'.pl.slow k t) < 1 := by
    intro t ht
    have h := hnocross (by rw [hmanpd]; exact hB) (by linarith) t ht
    rw [hslowOf, hψpd, ← local_step_repack_man_crossed_aux_Cof_oneR] at h
    change overTilt (T'.pl.psi0 (k + 1)) (flatControl (T'.pl.slow k t)) (Cx (T'.pl.slow k t)) < 1
    rw [hCf t ⟨ht.1, ht.2.le⟩]; exact h
  have hβ_lt : ∀ s ∈ Ico 0 s₀, βx s < 1 := by
    intro s hs
    rcases le_or_gt s (T'.pl.slow k t₀) with h | h
    · exact hβ_old s ⟨hs.1, h⟩
    · have hlt' : T'.pl.ofSlow k s < t₀ + δ' := by
        have : T'.pl.ofSlow k s < T'.pl.ofSlow k s₀ := by
          unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right hs.2 hϖ; linarith
        rwa [hos₀] at this
      have := hβ_new (T'.pl.ofSlow k s) ⟨by have := hofSlow_mono _ _ h.le; rwa [hos] at this, hlt'⟩
      rwa [hso] at this
  have hβ_one : βx s₀ = 1 := by
    have h := heq1
    rw [hslowOf, hψpd, ← local_step_repack_man_crossed_aux_Cof_oneR] at h
    change overTilt (T'.pl.psi0 (k + 1)) (flatControl s₀) (Cx s₀) = 1
    rw [hCf (t₀ + δ') ⟨by linarith, le_rfl⟩]; exact h
  have hβ_diff : DifferentiableWithinAt ℝ βx (Iic s₀) s₀ := by
    have hsub : Icc (T'.pl.slow k t₀) s₀ ∈ 𝓝[Iic s₀] s₀ := Icc_mem_nhdsLE hs₀gt
    apply DifferentiableWithinAt.mono_of_mem_nhdsWithin _ hsub
    have hg : DifferentiableWithinAt ℝ (fun s ↦
        Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)) *
        Real.tan ((T'.pl.psi0 (k + 1)) * flatStep s) / (T'.pl.psi0 (k + 1))) (Icc
          (T'.pl.slow k t₀) s₀) s₀ := by
      suffices hsuf : DifferentiableWithinAt ℝ (fun s ↦
          Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)) *
          Real.tan ((T'.pl.psi0 (k + 1)) * flatStep s)) (Icc (T'.pl.slow k t₀) s₀)
            s₀ from hsuf.div_const _
      have hof : DifferentiableWithinAt ℝ (T'.pl.ofSlow k) (Icc (T'.pl.slow k t₀) s₀) s₀ := by
        have : T'.pl.ofSlow k = fun s ↦ ms + s / T'.pl.varpiS k := funext fun s ↦ by
          unfold Tower.TowerData.ofSlow; rw [hms_def]
        rw [this]; fun_prop
      have hmaps : MapsTo (T'.pl.ofSlow k) (Icc (T'.pl.slow k t₀) s₀) (Icc t₀ (t₀ + δ')) := by
        intro s hs
        exact ⟨by have := hofSlow_mono _ _ hs.1; rwa [hos] at this,
            by have := hofSlow_mono _ _ hs.2; rwa [hos] at this⟩
      have hfd : DifferentiableWithinAt ℝ f (Icc t₀ (t₀ + δ')) (T'.pl.ofSlow k s₀) := by
        rw [hos₀]; exact (hode (t₀ + δ') ⟨by linarith, le_rfl⟩).differentiableWithinAt
      have hcomp : DifferentiableWithinAt ℝ (fun s ↦ f (T'.pl.ofSlow k s))
          (Icc (T'.pl.slow k t₀) s₀) s₀ := hfd.comp s₀ hof hmaps
      have hCofd : DifferentiableAt ℝ (fun z ↦
          Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z) (f (T'.pl.ofSlow k s₀)) := by
        refine (local_step_repack_man_atCross_aux_Cof_contDiffAtR _ _ _ ?_).differentiableAt
            (by simp)
        rw [hos₀]; exact (hOK.lev.trans (hlevpos _ ⟨by linarith, le_rfl⟩)).ne'
      have h1 : DifferentiableWithinAt ℝ (fun s ↦
          Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) (f (T'.pl.ofSlow k s)))
          (Icc (T'.pl.slow k t₀) s₀) s₀ :=
        DifferentiableAt.comp_differentiableWithinAt (g := fun z ↦
          Cof (frameOf T b k pn Γ.box.Tera) (T'.pl.psi0 (k + 1)) z)
          s₀ hCofd hcomp
      have htan : DifferentiableAt ℝ (fun s ↦ Real.tan ((T'.pl.psi0 (k + 1)) * flatStep s)) s₀ := by
        have hH : DifferentiableAt ℝ flatStep s₀ :=
          (flatStep_contDiff.differentiable (by simp)).differentiableAt
        have hcos : Real.cos ((T'.pl.psi0 (k + 1)) * flatStep s₀) ≠ 0 := by
          obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s₀
          have h1 : |(T'.pl.psi0 (k + 1)) * flatStep s₀| < Real.pi / 2 := by
            rw [abs_of_nonneg (mul_nonneg hψpos.le hH0)]
            calc (T'.pl.psi0 (k + 1)) * flatStep s₀ ≤
                  (T'.pl.psi0 (k + 1)) * 1 := mul_le_mul_of_nonneg_left hH1 hψpos.le
              _ < Real.pi / 2 := by rw [mul_one]; exact hψlt
          exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp h1)).ne'
        have hin : DifferentiableAt ℝ (fun s ↦ (T'.pl.psi0 (k + 1)) * flatStep s) s₀ :=
          hH.const_mul _
        have hc := DifferentiableAt.comp (g := Real.tan)
            (f := fun s ↦ (T'.pl.psi0 (k + 1)) * flatStep s) s₀
          (Real.differentiableAt_tan.mpr hcos) hin
        exact hc
      exact h1.mul htan.differentiableWithinAt
    refine hg.congr (fun s hs ↦ ?_) ?_
    · change overTilt (T'.pl.psi0 (k + 1)) (flatControl s) (Cx s) = _
      unfold overTilt flatControl; rw [hCx_Icc s hs]
    · change overTilt (T'.pl.psi0 (k + 1)) (flatControl s₀) (Cx s₀) = _
      unfold overTilt flatControl; rw [hCx_Icc s₀ ⟨hs₀gt.le, le_rfl⟩]
  set σx := derivWithin βx (Iic s₀) s₀
  have hβ_der : HasDerivWithinAt βx σx (Iic s₀) s₀ := hβ_diff.hasDerivWithinAt
  let pex : ℝ → ℝ := fun s ↦
       (T'.pl.psi0 (k + 1)) * flatRealizedControl (T'.pl.psi0 (k + 1)) σx c.D s₀ Cx s
  let ψrx : ℝ → ℝ := fun t ↦ if t ≤ t₀ then ψref t else T''.pl.ψ t - pex (T'.pl.slow k t)
  have hpex_pre : ∀ s, s ≤ s₀ → pex s = (T'.pl.psi0 (k + 1)) * flatStep s := by
    intro s hs
    change (T'.pl.psi0 (k + 1)) * flatRealizedControl (T'.pl.psi0 (k + 1)) σx c.D s₀ Cx s = _
    unfold flatRealizedControl flatControl; rw [ite_eq_left hs]
  have hms'' : T''.pl.manStart (k + 1) = ms := hms''
  have hman : ∃ ψref'' pe'' C'' : ℝ → ℝ, ∃ SD'' : ℝ,
      ψref'' (T''.pl.manStart (k + 1)) = T''.pl.ψ (T''.pl.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T''.pl.manStart (k + 1)) (t₀ + δ'),
        HasDerivWithinAt ψref'' (-(T''.StrueR k t')) (Icc (T''.pl.manStart (k + 1)) (t₀ + δ')) t') ∧
      Tower.flatScheme.IsExcursion (T''.pl.psi0 (k + 1)) c.D pe'' C'' SD'' ∧
      (∀ t' ∈ Icc (T''.pl.manStart (k + 1)) (t₀ + δ'), C'' (T''.pl.slow k t') = T''.pl.childC k t' ∧
        T''.pl.ψ t' = ψref'' t' + pe'' (T''.pl.slow k t')) := by
    refine ⟨ψrx, pex, Cx, s₀ + c.D, ?_, ?_, ?_, ?_⟩
    · rw [hms'']
      change (if ms ≤ t₀ then ψref ms else T''.pl.ψ ms - pex (T'.pl.slow k ms)) = T''.pl.ψ ms
      rw [ite_eq_left hB, hψold ms hB, h0]
    · rw [hms'']
      have hnew : ∀ t ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (fun t ↦ T''.pl.ψ t - pex (T'.pl.slow k t)) (-(T''.StrueR k t))
            (Icc t₀ (t₀ + δ')) t := by
        intro t ht
        have h1 : HasDerivWithinAt T''.pl.ψ (υ t) (Icc t₀ (t₀ + δ')) t :=
          (hψder t ht).hasDerivWithinAt
        have hγ1 : HasDerivWithinAt (T'.pl.slow k) (T'.pl.varpiS k) (Icc t₀ (t₀ + δ')) t := by
          have : T'.pl.slow k = fun u ↦ T'.pl.varpiS k * (u - ms) := funext hslow_eq
          rw [this]
          have h := ((hasDerivAt_id t).sub_const ms).const_mul (T'.pl.varpiS k)
          simp only [mul_one] at h
          exact h.hasDerivWithinAt
        have hH : HasDerivAt flatStep (deriv flatStep (T'.pl.slow k t)) (T'.pl.slow k t) :=
          (flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2' : HasDerivWithinAt (fun u ↦ (T'.pl.psi0 (k + 1)) * flatStep (T'.pl.slow k u))
            ((T'.pl.psi0 (k + 1)) * (deriv flatStep (T'.pl.slow k t) * T'.pl.varpiS k))
              (Icc t₀ (t₀ + δ')) t :=
          (hH.comp_hasDerivWithinAt t hγ1).const_mul _
        have h2 : HasDerivWithinAt (fun u ↦ pex (T'.pl.slow k u))
            ((T'.pl.psi0 (k + 1)) * (deriv flatStep (T'.pl.slow k t) * T'.pl.varpiS k))
              (Icc t₀ (t₀ + δ')) t :=
          h2'.congr (fun u hu ↦ hpex_pre _ (hslow_mono _ _ hu.2)) (hpex_pre _ (hslow_mono _ _ ht.2))
        have hsle : T'.pl.slow k t ≤ svOf pd := (hslow_mono _ _ ht.2).trans hsvOf_ge
        have hclampne : clampC (frameOf T b k pn Γ.box.Tera) pd (f t) ≠ 0 := by
          have : pd.Cfloor ≤ clampC (frameOf T b k pn Γ.box.Tera) pd (f t) := by
            unfold clampC
            rw [hCfl, hChi]
            exact le_min (le_max_right _ _) hOK.CC
          rw [hCfl] at this
          exact (hOK.C.trans_le this).ne'
        have hDne : pd.D ≠ 0 := by rw [hDpd]; exact hDpos.ne'
        have hψpd1 : 0 < pd.psi0 := by rw [hψpd]; exact hψpos
        have hψpd2 : pd.psi0 < Real.pi / 2 := by rw [hψpd]; exact hψlt
        have hdS :=
          BoussinesqBlowup.Evolution.Tower.local_step_repack_man_atCross_aux_dPsiS_pre pd hψpd1
            hψpd2 hsv hDne (s := T'.pl.slow k t) hsle hclampne
        have hdC :=
          BoussinesqBlowup.Evolution.Tower.local_step_repack_man_atCross_aux_dPsiC_pre pd hsle
            (clampC (frameOf T b k pn Γ.box.Tera) pd (f t))
        have hvalue : υ t -
            (T'.pl.psi0 (k + 1)) * (deriv flatStep (T'.pl.slow k t) * T'.pl.varpiS k) =
              -(T''.StrueR k t) := by
          have hcl := hclamp t ht
          have hσ := hSF.sigW_ok t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
          have hn := local_step_repack_window_aux_n_ne _ _ hσ
          have hL := local_step_repack_window_aux_lawU_rel (frameOf T b k pn Γ.box.Tera)
              pd Γ.RJ t (f t)
            (siteGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
              (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f υ t)
              hRJpos (fun i ↦ (hcl.1 i).2) hcl.2
          rw [← hrate t ht, hslowOf, hdS, hdC, hϖpd, hψpd, mul_zero, add_zero] at hL
          have hsol := local_step_repack_window_aux_solve (frameOf T b k pn Γ.box.Tera) (f t) _ hn
              hL (hSnew t ht)
          linear_combination hsol
        exact (h1.sub h2).congr_deriv hvalue
      have hglue := Evolution.Tower.glue_hasDerivWithinAt_Icc ψref (fun t ↦
          T''.pl.ψ t - pex (T'.pl.slow k t)) ψrx
        (fun t ↦ -(T'.StrueR k t)) (fun t ↦ -(T''.StrueR k t)) hB
          (by linarith : t₀ ≤ t₀ + δ') hder hnew
        (by
          show ψref t₀ = T''.pl.ψ t₀ - pex (T'.pl.slow k t₀)
          rw [hψold t₀ le_rfl, hpex_pre _ hs₀gt.le, ← hpe_pre _ hs00 le_rfl,
              (hC t₀ ⟨hB, le_rfl⟩).2]; ring)
        (by rw [hSold t₀ ⟨ht₀, le_rfl⟩]) (fun t ht ↦ by simp only [ψrx, ite_eq_left ht])
        (fun t ht ↦ by simp only [ψrx, ite_eq_right (not_le.mpr ht)])
      intro t' ht'
      have h := hglue t' ht'
      split_ifs at h with hle
      · rw [hSold t' ⟨hlt.le.trans ht'.1, hle⟩]; exact h
      · exact h
    · rw [Epsi]
      exact ⟨s₀, σx, hs₀pos, hβ_lt, hβ_one, hβ_der, fun s _ ↦ rfl, rfl⟩
    · rw [hms'', Eslow]
      intro t' ht'
      constructor
      · rcases le_or_gt t' t₀ with hle | hgt
        · rw [hCx_le _ (hslow_mono _ _ hle), (hC t' ⟨ht'.1, hle⟩).1,
              EchildC t' ⟨hlt.le.trans ht'.1, hle⟩]
        · rw [hCx_gt _ (hslow_smono _ _ hgt), hos,
              local_step_repack_man_crossed_aux_Cof_oneR, ← Epsi]
          exact ((hgeo t' ⟨by linarith, ht'.2⟩).2.2.2).symm
      · change T''.pl.ψ t' = (if t' ≤ t₀ then ψref t' else T''.pl.ψ t' - pex (T'.pl.slow k t')) +
            pex (T'.pl.slow k t')
        split_ifs with hle
        · have hs0' : 0 ≤ T'.pl.slow k t' := by
            rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
          rw [hψold t' hle, hpex_pre _ ((hslow_mono _ _ hle).trans hs₀gt.le),
              ← hpe_pre _ hs0' (hslow_mono _ _ hle)]
          exact (hC t' ⟨ht'.1, hle⟩).2
        · ring
  have hreadx : ∀ s ∈ Icc 0 s₀, T''.pl.childC k (T'.pl.ofSlow k s) = Cx s := by
    intro s hs
    rcases le_or_gt s (T'.pl.slow k t₀) with h | h
    · have hle : T'.pl.ofSlow k s ≤ t₀ := by have := hofSlow_mono _ _ h; rwa [hos] at this
      rw [EchildC _ ⟨hlt.le.trans (hofSlow_ge s hs.1), hle⟩, ← hCC s hs.1 hle, hCx_le s h]
    · have hmem : T'.pl.ofSlow k s ∈ Icc (T.pl.t k) (t₀ + δ') :=
        ⟨hlt.le.trans (hofSlow_ge s hs.1), by have := hofSlow_mono _ _ hs.2; rwa [hos₀] at this⟩
      rw [(hgeo _ hmem).2.2.2, Epsi, ← local_step_repack_man_crossed_aux_Cof_oneR, hCx_gt s h]
  have hcrx : Crossed T'' k s₀ := by
    refine ⟨hs₀pos, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi, EofSlow, hreadx s ⟨hs.1, hs.2.le⟩]; exact hβ_lt s hs
    · rw [Epsi, EofSlow, hreadx s₀ ⟨hs₀pos.le, le_rfl⟩]; exact hβ_one
  refine ⟨T'', ⟨hagT, by rw [hP1], by rw [hP1, ← hSF.pn_eq]; exact hrun.2.2.1, by linarith,
      by rw [hms'']; exact hlt,
    fun h ↦ absurd h (not_lt.2 htk1''), by rw [hP1], by rw [hP1],
    ?_, ?_, ?_, ?_, hψC'', ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, fun _ ↦ hman,
    hsteer'', hreal, hnodeK, husesK⟩,
    hBOK, hagree, hrep, Or.inr (Or.inr (Or.inl ⟨s₀, hcrx, by rw [EofSlow, hos₀]⟩)), hregO, hfreeO,
    fun h ↦ absurd h (by rw [hms'']; linarith), hcwtO, htk1'', hPall⟩
  · rw [EchildC _ ⟨le_rfl, ht₀⟩, Epsi]; exact hrun.2.2.2.2.2.2.2.2.1
  · intro hk' t' ht' hlt'
    rw [hms''] at hlt'
    rw [EchildC _ ⟨ht'.1, hlt'.le.trans hB⟩, Epsi]
    exact hrun.2.2.2.2.2.2.2.2.2.1 hk' t' ⟨ht'.1, hlt'.le.trans hB⟩ hlt'
  · intro _
    rw [hms'', EchildC _ hwin', Epsi]; exact hrun.2.2.2.2.2.2.2.2.2.2.1 hB
  · rw [hms'', min_eq_right (by linarith : ms ≤ t₀ + δ')]
    intro t' ht'
    have h9 := hrun.2.2.2.2.2.2.2.2.2.2.2.1
    rw [min_eq_right hB] at h9
    have h := h9 t' ht'
    have hψeq : ∀ u ∈ Icc (T.pl.t k) ms, T''.pl.ψ u = T'.pl.ψ u :=
      fun u hu ↦ hψold u (hu.2.trans hB)
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr hψeq (hψeq t' ht')

/-- Repacking a solved step in any phase of the stage: the solution `f` gives tower data `T''` that
extend the partial run, keep the base and agree with the old run up to `t₀`, related to `f` by
`RingRepack`. -/
theorem local_step_repack {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (Kop : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (ηc : ℝ → ℝ) (T T' : Tower.TowerData g κc Pr)
    (b : Tower.RingBaseParams g) (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = ηc (s / g.R₀)) (k : ℕ)
    (pn : LayerParams) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.pl.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera)
    (hrun : T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop T' k c
      pn.β pn.Λ pn.aPrev t₀) (hB' : T'.BaseOKRing Cg b)
    (hSF : StepFacts Kop χ₀ hχ T T' b k pn c t₀ Γ)
    (hfirst : t₀ = T.pl.t k → T.SelfRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop k)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T b k pn Γ.box.Tera))
    (Lφ Mφ : ℝ)
    (hφ : LawReg (frameOf T b k pn Γ.box.Tera) (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      Γ.box.Tera Γ.R Γ.γ Γ.c Γ.r₀ Lφ Mφ)
    (hcompat : rateHist T' t₀ =
      rateMap (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
      (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ)
      (historyOf T T' b k pn Γ.box.Tera) (rateHist T') t₀)
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' b k pn Γ.box.Tera)
      (Region (frameOf T b k pn Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' b k pn Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) (Tower.TowerData.cwt T') t₀ (rateHist T') t f)
      (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hclamp : ClampsInactive (frameOf T b k pn Γ.box.Tera) Kop Pr κc
      (recipeOps g Pr κc χ₀ hχ) pd Γ.RJ f
      (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
        (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t₀ (t₀ + δ'))
    (hslice : ∀ n, n ≤ k + 1 → ∀ t ∈ Icc t₀ (t₀ + δ'), ∀ q : Fin 2,
      ContDiffOn ℝ ∞ (fun x ↦
        (bg (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
          (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
            (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) n).U t x q)
        (Metric.ball 0 (g.r₀ / 2)))
    (hfree : ∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ → T'.node j t = T'.xc t)
    (hχ0 : t₀ < T'.pl.manStart (k + 1) → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.chiK T' k t = 0)
    (hmsle : ∀ m, 1 ≤ m → m ≤ k → T'.pl.manStart m ≤ t₀)
    (hcwOK : CentreWeightOK (Tower.TowerData.cwt T'))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T b k pn Γ.box.Tera) pd.psi0 (f t))
        (CdotAt (frameOf T b k pn Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (nodeGrads (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ) f
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) t)
            (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
              (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f t)) (Icc
            t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.pl.psi0 (k + 1) * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.pl.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T b k pn Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) :
    ∃ T'' : Tower.TowerData g κc Pr,
      T.IsPartialRun (Tower.PDEIface.ofPDE g κc Pr Kop hK χ₀ hχ ηc b) Kop
      T'' k c pn.β pn.Λ pn.aPrev (t₀ + δ') ∧ T''.BaseOKRing Cg b ∧ RunsAgreeUpTo T'' T' k t₀ ∧
      RingRepack (frameOf T b k pn Γ.box.Tera) T' T'' f
        (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f)
        t₀ (t₀ + δ') ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) ∧
      (T'.RunRegular k t₀ → PathClass (frameOf T b k pn Γ.box.Tera) ⊤ f (t₀ + δ') →
        ContDiffOn ℝ ∞ (rateOf (frameOf T b k pn Γ.box.Tera) Kop Pr κc (recipeOps g Pr κc χ₀ hχ)
          (lawU (frameOf T b k pn Γ.box.Tera) pd Γ.RJ) t₀ (rateHist T') f) (Icc 0 (t₀ + δ')) →
        T''.RunRegular k (t₀ + δ')) ∧
      (∀ j, k + 2 ≤ j → ∀ t, T.pl.t k < t → t ≤ t₀ + δ' → T''.node j t = T''.xc t) ∧
      (t₀ + δ' < T''.pl.manStart (k + 1) → t₀ + δ' + 1 ≤ T''.pl.manStart (k + 1)) ∧
      (∀ m, m ≤ k + 1 → ∀ t ∈ Icc 0 (t₀ + δ'), Tower.TowerData.cwt T'' m t =
        Tower.TowerData.cwt T' m t) ∧
      t₀ + δ' ≤ T''.pl.t (k + 1) ∧ T''.pl.P = T'.pl.P := by
  by_cases hA : t₀ < T'.pl.manStart (k + 1)
  · exact local_step_repack_window Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η δ' hδ hδη ht₀ hroom
        hrun hB' hSF pd hpd hsv hcons f Lφ Mφ hφ hcompat hadm hball hode hψC hclamp hslice hfree
        (hχ0 hA) hmsle hcwOK hwin hwinEnd hend hA
  · push Not at hA
    by_cases hcr : ∃ sv : ℝ, Crossed T' k sv ∧ T'.pl.ofSlow k sv ≤ t₀
    · exact local_step_repack_man_crossed Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η δ' hδ hδη ht₀
          hroom hrun hB' hSF.toStepFactsCore
          (by rw [(hrun.1.pl.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀) pd hpd hsv hcons f
          Lφ Mφ hφ hcompat hadm hball hode hψC hclamp hslice hfree hmsle hcwOK hCdot hend hA hcr
    · push Not at hcr
      have hpdB : pd.manStart ≤ t₀ := (hcons.man_begun hA).trans_le hA
      have htc : t₀ < pd.tCross := by have := hcons.uncrossed hcr; linarith
      rcases (hnocrossEnd hpdB htc).lt_or_eq with hlt | heq
      · exact local_step_repack_man_pre Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η δ' hδ hδη ht₀
            hroom hrun hB' hSF.toStepFactsCore
            (by rw [(hrun.1.pl.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀) hfirst pd hpd hsv
            hcons f Lφ Mφ hφ hcompat hadm hball hode hψC hclamp hslice hfree hmsle hcwOK hCdot hwin
            hnocross hwinEnd hnocrossEnd hend hA hcr hlt
      · exact local_step_repack_man_atCross Cg Kop hK χ₀ hχ ηc T T' b hηb k pn c Γ t₀ η δ' hδ hδη
            ht₀ hroom hrun hB' hSF.toStepFactsCore
            (by rw [(hrun.1.pl.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀) pd hpd hsv hcons f
            Lφ Mφ hφ hcompat hadm hball hode hψC hclamp hslice hfree hmsle hcwOK hnocross hA hcr heq

end Evolution
end Ring
end EulerBlowup
