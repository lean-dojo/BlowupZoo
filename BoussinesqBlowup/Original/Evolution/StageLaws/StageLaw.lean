/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.HistoryDict
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.Evolution.StageLaws.StageLaw.Regularity

/-!
# The local step around the crossing

With the stage law `lawU` a partial run extends by a local step during the manoeuvre and before
the crossing (`local_step_repack_man_pre`), exactly at the crossing when the over-tilt reaches `1`
(`local_step_repack_man_atCross`), and after the crossing (`local_step_repack_man_crossed`). These
combine with the step before the manoeuvre into `local_step_repack`. The definition of `lawU` and
its agreement with the phase laws are in `BoussinesqBlowup.Evolution.StageLaws.StageLaw.Phases`,
its smoothness and regularity in `BoussinesqBlowup.Evolution.StageLaws.StageLaw.Regularity`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Evolution
namespace Tower
open Layer ReducedSystem
variable (F : Frame)

/-- The local step after the crossing. A solution of the tower equation that follows the stage law
repacks as a partial run up to `t₀ + δ'` that agrees with the old one up to `t₀`, and the step has
full length `η` or ends at a phase switch. -/
theorem local_step_repack_man_crossed {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (hms1 : T'.manStart 1 ≤ t₀)
    (hfirst : t₀ = T.t k → T.SelfRun k)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart (k + 1) ≤ t₀) (hcr : ∃ sv : ℝ, Crossed T' k sv ∧ T'.ofSlow k sv ≤ t₀) :
    ∃ T'' : Tower.TowerData κ Pr, Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  have hmono : T.t (k - 1) ≤ T.t k := hSF.tmono
  have hOK := hSF.boxOK
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  set ms := T'.manStart (k + 1) with hms_def
  have hlt : T.t k < ms := hrun.2.2.2.2.1
  have htk' : T'.t k = T.t k := (hrun.1.times k le_rfl).1
  have htk1' : T'.t (k - 1) = T.t (k - 1) := (hrun.1.times (k - 1) (Nat.sub_le k 1)).1
  have hψpd : pd.psi0 = (T'.psi0 (k + 1)) := hcons.psi0 hB
  have hϖpd : pd.varpi = T'.varpiS k := hcons.varpi hB
  have hmanpd : pd.manStart = ms := hcons.man_begun hB
  have hDpd : pd.D = c.D := hcons.D
  obtain ⟨hCfl, hChi, hlevf⟩ := hcons.clamps
  have hϖ : 0 < T'.varpiS k := by rw [← hϖpd]; exact lt_of_lt_of_le hOK.varpi hpd.varpi.1
  have hψpos : 0 < (T'.psi0 (k + 1)) := by rw [← hψpd]; exact lt_of_lt_of_le hOK.psi hpd.psi.1
  have hψlt : (T'.psi0 (k + 1)) < Real.pi / 2 := by
    rw [← hψpd]; linarith [hpd.psi.2, hOK.psiHi, Real.pi_gt_three]
  have hψle1 : (T'.psi0 (k + 1)) ≤ 1 := by rw [← hψpd]; exact hpd.psi.2.trans hOK.psiHi
  have hDpos : 0 < c.D := c.pos
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.ofSlow k (T'.slow k u) = u := by grind
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hslow0 : T'.slow k ms = 0 := by rw [hslow_eq]; simp
  have hslowOf : ∀ u, slowOf pd u = T'.slow k u := by
    intro u; unfold slowOf; rw [hϖpd, hmanpd, hslow_eq]
  obtain ⟨sv, hcrv, hsvle⟩ := hcr
  obtain ⟨haP, ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hB
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
      (∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
      overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = (T'.psi0 (k + 1)) * flatRealizedControl
        (T'.psi0 (k + 1)) σv c.D sv' C s) ∧ SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', hd', hpe, _⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₀ → C s = T'.childC k (T'.ofSlow k s) := by
    intro s hs hst
    have := (hC (T'.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).1
    rwa [hso] at this
  have hsv_eq : sv' = sv := by
    rcases lt_trichotomy sv' sv with h | h | h
    · have a := hcrv.2.1 sv' ⟨hsv'0.le, h⟩
      rw [← hCC sv' hsv'0.le ((hofSlow_mono _ _ h.le).trans hsvle)] at a
      linarith [h1']
    · exact h
    · have a := hb' sv ⟨hcrv.1.le, h⟩
      rw [hCC sv hcrv.1.le hsvle] at a
      linarith [hcrv.2.2]
  subst hsv_eq
  have hslope : HasDerivWithinAt (fun s ↦
      overTilt (T'.psi0 (k + 1)) (flatControl s) (T'.childC k (T'.ofSlow k s)))
      σv (Iic sv') sv' := by
    refine hd'.congr_of_eventuallyEq ?_ (by rw [← hCC sv' hsv'0.le hsvle])
    have hmem : Ioc 0 sv' ∈ 𝓝[Iic sv'] sv' := Ioc_mem_nhdsLE hsv'0
    filter_upwards [hmem] with s hs
    rw [hCC s hs.1.le ((hofSlow_mono _ _ hs.2).trans hsvle)]
  obtain ⟨htCross, hsigv⟩ := hcons.crossed sv' σv hcrv hsvle hslope
  have hsv1 : 1 ≤ sv' := hSF.svCoast sv' hcrv hsvle
  have hsvslow : sv' ≤ T'.slow k t₀ := by have := hslow_mono _ _ hsvle; rwa [hso] at this
  have hsvOf : svOf pd = sv' := by
    unfold svOf; rw [hϖpd, htCross, hmanpd, ← hslow_eq, hso]
  obtain ⟨T'', hP1, hPm, hbase, ht, hms'', -, -, hagT, hBOK, hagree, -, hψold, _, hψC'', hψder,
      -, hends, hgeo,
    hSold, hSnew, hkc, hkin⟩ :=
    local_step_repack_core T T' k βnext c Γ t₀ δ' ht₀ hδ hδr hrun hB' hSF hms1
      (lawU (frameOf T k βnext Γ.box.Tera) pd) f hadm hode hψC ms
      (fun _ ↦ rfl) (T'.P (k + 1)) rfl (fun h ↦ by subst h; rfl)
  obtain ⟨Epsi, _, _, Eslow, EofSlow, Efrak, EchildC, ExiN⟩ :=
    local_step_repack_man_crossed_aux_agree T'' T' k t₀ hagree hP1 hPm hbase
      (fun m _ ↦ congrFun ht m) hms'' (by rw [htk', htk1']; exact hmono)
      (by rw [htk']; exact hlt.le) hB
  rw [htk'] at EchildC ExiN
  have hwin' : ms ∈ Icc (T.t k) t₀ := ⟨hlt.le, hB⟩
  have hman : ∃ ψref'' pe'' C'' : ℝ → ℝ, ∃ SD'' : ℝ,
      ψref'' (T''.manStart (k + 1)) = T''.ψ (T''.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T''.manStart (k + 1)) (t₀ + δ'),
        HasDerivWithinAt ψref'' (-(T''.Strue k t')) (Icc (T''.manStart (k + 1)) (t₀ + δ')) t') ∧
      Tower.flatScheme.IsExcursion (T''.psi0 (k + 1)) c.D pe'' C'' SD'' ∧
      (∀ t' ∈ Icc (T''.manStart (k + 1)) (t₀ + δ'), C'' (T''.slow k t') = T''.childC k t' ∧
        T''.ψ t' = ψref'' t' + pe'' (T''.slow k t')) := by
    have hu0D : ReducedSystem.u0 ≤ c.D := by
      have h := c.lo; rw [Tower.flatScheme.u0_eq] at h; norm_num [ReducedSystem.u0] at h ⊢; linarith
    let Cx : ℝ → ℝ := fun s ↦ if s ≤ T'.slow k t₀ then C s else
      Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s))
    let pex : ℝ → ℝ := fun s ↦
        (T'.psi0 (k + 1)) * flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv' Cx s
    let ψrx : ℝ → ℝ := fun t ↦ if t ≤ t₀ then ψref t else T''.ψ t - pex (T'.slow k t)
    have hCx_le : ∀ s, s ≤ T'.slow k t₀ → Cx s = C s := fun s hs ↦ by simp only [Cx, ite_eq_left hs]
    have hCx_gt : ∀ s, T'.slow k t₀ < s →
        Cx s = Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)) :=
      fun s hs ↦ by simp only [Cx, ite_eq_right (not_le.mpr hs)]
    have hpex_old : ∀ s, 0 ≤ s → s ≤ T'.slow k t₀ → pex s = pe s := by
      intro s hs0 hs
      change (T'.psi0 (k + 1)) * flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv' Cx s = pe s
      rw [hpe s hs0]
      unfold flatRealizedControl; rw [hCx_le s hs]
    have hreads0 := historyOf_reads T T' k βnext Γ.box.Tera t₀
        (by unfold Tower.TowerData.tIn; simpa using ht₀)
      (by unfold Tower.TowerData.tIn; exact hmono.trans ht₀)
    have hf0 : f t₀ = historyOf T T' k βnext Γ.box.Tera t₀ :=
      hadm.hist t₀ ⟨by linarith [hSF.tk_nonneg], le_rfl⟩
    have hCf : ∀ t ∈ Icc t₀ (t₀ + δ'), Cx (T'.slow k t) =
        Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) := by
      intro t ht
      have hs00 : 0 ≤ T'.slow k t₀ := by rw [hslow_eq]; exact mul_nonneg hϖ.le (sub_nonneg.mpr hB)
      rcases ht.1.eq_or_lt with h | h
      · rw [← h, hCx_le _ le_rfl, hf0, hreads0.2.2.2]
        have := hCC (T'.slow k t₀) hs00 (by rw [hos])
        rw [hos] at this
        exact this
      · have : T'.slow k t₀ < T'.slow k t := by
          rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
        rw [hCx_gt _ this, hos]
    have hCrd : ∀ t ∈ Icc t₀ (t₀ + δ'), Γ.box.Cfloor <
        Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) ∧
        Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) < Γ.box.Chi :=
      fun t ht ↦ hSF.reads sv' hcrv hsvle t₀ ⟨hsvle, le_rfl⟩ (f t) (hball t ht)
    have hCpos : ∀ t ∈ Icc t₀ (t₀ + δ'), 0 <
        Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) :=
      fun t ht ↦ hOK.C.trans (hCrd t ht).1
    have hclamp : ∀ t ∈ Icc t₀ (t₀ + δ'), clampC (frameOf T k βnext Γ.box.Tera) pd (f t) =
        Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) := by
      intro t ht
      have hl := hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
      refine clampC_eq _ pd (f t) (by rw [hlevf]; exact hl.le) ?_ ?_
      · rw [hCfl, hψpd]; exact (hCrd t ht).1.le
      · rw [hChi, hψpd]; exact (hCrd t ht).2.le
    let Psi : ℝ × ℝ → ℝ := fun w ↦ pd.psi0 * (flatStep w.1 - 1) +
      pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (w.1 - svOf pd) w.2
    have hpex_new : ∀ t ∈ Icc t₀ (t₀ + δ'),
        pex (T'.slow k t) = Psi (T'.slow k t,
          Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t)) := by
      intro t ht
      have hs : sv' ≤ T'.slow k t := hsvslow.trans (hslow_mono _ _ ht.1)
      have hH : flatStep (T'.slow k t) = 1 := flatStep_of_one_le _ (hsv1.trans hs)
      have hCne : Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) ≠ 0 := (hCpos t ht).ne'
      change (T'.psi0 (k + 1)) * flatRealizedControl (T'.psi0 (k + 1)) σv c.D sv' Cx (T'.slow k t) =
          pd.psi0 * (flatStep (T'.slow k t) - 1) +
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (T'.slow k t - svOf pd)
          (Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t))
      rw [hH, sub_self, mul_zero, zero_add, hψpd, hsigv, hDpd, hsvOf]
      unfold flatRealizedControl
      rw [hCf t ht]
      split_ifs with h1 h2
      · have heq : T'.slow k t = sv' := le_antisymm h1 hs
        rw [heq, sub_self, lawU_smooth_aux_PD_nonpos (T'.psi0 (k + 1)) σv c.D 0 _
            hψpos hψlt hCne le_rfl]
        change (T'.psi0 (k + 1)) * flatStep sv' = (T'.psi0 (k + 1)) * 1
        rw [flatStep_of_one_le _ hsv1]
      · rfl
      · push Not at h2
        rw [lawU_eq_on_phases_aux_hold (T'.psi0 (k + 1)) σv c.D _ _ hu0D (by linarith)]
    have hms'' : T''.manStart (k + 1) = ms := hms''
    refine ⟨ψrx, pex, Cx, sv' + c.D, ?_, ?_, ?_, ?_⟩
    · rw [hms'']
      change (if ms ≤ t₀ then ψref ms else T''.ψ ms - pex (T'.slow k ms)) = T''.ψ ms
      rw [ite_eq_left hB, hψold ms hB, h0]
    · rw [hms'']
      have hnew : ∀ t ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (fun t ↦ T''.ψ t - pex (T'.slow k t)) (-(T''.Strue k t))
            (Icc t₀ (t₀ + δ')) t := by
        intro t ht
        have hϖne : T'.varpiS k ≠ 0 := hϖ.ne'
        have h1 : HasDerivWithinAt T''.ψ
            (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t)
            (Icc t₀ (t₀ + δ')) t := (hψder t ht).hasDerivWithinAt
        have hγ1 : HasDerivWithinAt (T'.slow k) (T'.varpiS k) (Icc t₀ (t₀ + δ')) t := by
          have : T'.slow k = fun u ↦ T'.varpiS k * (u - ms) := funext hslow_eq
          rw [this]
          have h := ((hasDerivAt_id t).sub_const ms).const_mul (T'.varpiS k)
          simp only [mul_one] at h
          exact h.hasDerivWithinAt
        have hγ2 := hCdot t ht (by rw [htCross]; exact hsvle.trans ht.1)
        have hγ := hγ1.prodMk hγ2
        have hCpos' : 0 < Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) := by
          rw [hψpd]; exact hCpos t ht
        have hCne : Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t) ≠ 0 := hCpos'.ne'
        have hΩ : IsOpen {w : ℝ × ℝ | w.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
        have hDne : pd.D ≠ 0 := by rw [hDpd]; exact hDpos.ne'
        have hψpd1 : 0 < pd.psi0 := by rw [hψpd]; exact hψpos
        have hψpd2 : pd.psi0 < Real.pi / 2 := by rw [hψpd]; exact hψlt
        have hmemΩ : ((T'.slow k t, Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) : ℝ × ℝ) ∈
            {w : ℝ × ℝ | w.2 ≠ 0} :=
          hCne
        have hPsi :
            HasFDerivAt Psi (fderiv ℝ Psi (T'.slow k t,
              Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)))
            (T'.slow k t, Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) :=
          ((((lawU_smooth_aux_Psi_smooth pd hDne).differentiableOn (by simp)) _
            hmemΩ).differentiableAt
            (hΩ.mem_nhds hmemΩ)).hasFDerivAt
        have hcomp := hPsi.comp_hasDerivWithinAt t hγ
        obtain ⟨hdS, hdC⟩ := lawU_smooth_aux_slices pd hψpd1 hψpd2 hsv hDne
            (s := T'.slow k t) hCpos'
        have hval : fderiv ℝ Psi (T'.slow k t, Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
            (T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
              (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) =
            T'.varpiS k * dPsiS pd (T'.slow k t)
              (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) +
              Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t) *
                dPsiC pd (T'.slow k t) (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) := by
          have e : ((T'.varpiS k, Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
              (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) : ℝ × ℝ) =
              (T'.varpiS k) • ((1 : ℝ), (0 : ℝ)) +
                (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) • ((0 : ℝ), (1 : ℝ)) := by
            ext <;> simp
          rw [e, map_add, map_smul, map_smul, ← hdS, ← hdC, smul_eq_mul, smul_eq_mul]
        rw [hval] at hcomp
        have h2 : HasDerivWithinAt (fun u ↦ pex (T'.slow k u))
            (T'.varpiS k * dPsiS pd (T'.slow k t)
              (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) +
              Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t) *
                dPsiC pd (T'.slow k t) (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))) (Icc t₀
                  (t₀ + δ')) t := by
          refine hcomp.congr (fun u hu ↦ ?_) ?_
          · change pex (T'.slow k u) =
                Psi (T'.slow k u, Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f u))
            rw [hpex_new u hu, hψpd]
          · change pex (T'.slow k t) =
                Psi (T'.slow k t, Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
            rw [hpex_new t ht, hψpd]
        have hvalue : Fψ (frameOf T k βnext Γ.box.Tera) κ Pr
            (lawU (frameOf T k βnext Γ.box.Tera) pd) f t -
            (T'.varpiS k * dPsiS pd (T'.slow k t)
              (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t)) +
              Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
                (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t) *
                dPsiC pd (T'.slow k t) (Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))) =
                  -(T''.Strue k t) := by
          rw [hSnew t ht, neg_neg]
          unfold Fψ lawU
          rw [hclamp t ht, hslowOf, hϖpd]
          field_simp
          ring
        exact (h1.sub h2).congr_deriv hvalue
      have hglue := glue_hasDerivWithinAt_Icc ψref (fun t ↦ T''.ψ t - pex (T'.slow k t)) ψrx
        (fun t ↦ -(T'.Strue k t)) (fun t ↦ -(T''.Strue k t)) hB
          (by linarith : t₀ ≤ t₀ + δ') hder hnew
        (by
          show ψref t₀ = T''.ψ t₀ - pex (T'.slow k t₀)
          rw [hψold t₀ le_rfl, hpex_old _
              (by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith)) le_rfl,
            (hC t₀ ⟨hB, le_rfl⟩).2]; ring)
        (by rw [hSold t₀ ⟨ht₀, le_rfl⟩]) (fun t ht ↦ by simp only [ψrx, ite_eq_left ht])
        (fun t ht ↦ by simp only [ψrx, ite_eq_right (not_le.mpr ht)])
      intro t' ht'
      have h := hglue t' ht'
      split_ifs at h with hle
      · rw [hSold t' ⟨hlt.le.trans ht'.1, hle⟩]; exact h
      · exact h
    · rw [Epsi]
      refine ⟨sv', σv, hsv'0, fun s hs ↦ ?_, ?_, ?_, fun s _ ↦ rfl, rfl⟩
      · rw [hCx_le s (hs.2.le.trans hsvslow)]; exact hb' s hs
      · rw [hCx_le sv' hsvslow]; exact h1'
      · exact hd'.congr (fun s hs ↦ by rw [hCx_le s (le_trans hs hsvslow)])
            (by rw [hCx_le sv' hsvslow])
    · rw [hms'', Eslow]
      intro t' ht'
      constructor
      · rcases le_or_gt t' t₀ with hle | hgt
        · rw [hCx_le _ (hslow_mono _ _ hle), (hC t' ⟨ht'.1, hle⟩).1,
              EchildC t' ⟨hlt.le.trans ht'.1, hle⟩]
        · have : T'.slow k t₀ < T'.slow k t' := by
            rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
          rw [hCx_gt _ this, hos, local_step_repack_man_crossed_aux_Cof_one, ← Epsi]
          exact ((hgeo t' ⟨by linarith, ht'.2⟩).2.2.2).symm
      · change T''.ψ t' = (if t' ≤ t₀ then ψref t' else T''.ψ t' - pex (T'.slow k t')) +
            pex (T'.slow k t')
        split_ifs with hle
        · rw [hψold t' hle, hpex_old _
              (by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1]))
            (hslow_mono _ _ hle)]
          exact (hC t' ⟨ht'.1, hle⟩).2
        · ring
  have hcrv'' : Crossed T'' k sv' := by
    refine ⟨hcrv.1, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi, EofSlow, EchildC _ ⟨(hofSlow_ge s hs.1).trans' hlt.le |> fun _ ↦
          hlt.le.trans (hofSlow_ge s hs.1),
        (hofSlow_mono _ _ hs.2.le).trans hsvle⟩]
      exact hcrv.2.1 s hs
    · rw [Epsi, EofSlow, EchildC _ ⟨hlt.le.trans (hofSlow_ge sv' hsv'0.le), hsvle⟩]; exact hcrv.2.2
  refine ⟨T'', ⟨hagT, by rw [hP1]; exact hrun.2.1, by rw [hP1]; exact hrun.2.2.1, by linarith,
      by rw [hms'']; exact hlt,
    ?_, ?_, ?_, ?_, hψC'', ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, fun _ ↦
      ⟨by rw [hP1, Efrak]; exact haP, hman⟩, hkin⟩,
    hBOK, hagree, ?_⟩
  · rw [EchildC _ ⟨le_rfl, ht₀⟩, Epsi]; exact hrun.2.2.2.2.2.1
  · intro hk' t' ht' hlt'
    rw [hms''] at hlt'
    rw [EchildC _ ⟨ht'.1, hlt'.le.trans hB⟩, Epsi]
    exact hrun.2.2.2.2.2.2.1 hk' t' ⟨ht'.1, hlt'.le.trans hB⟩ hlt'
  · intro _
    rw [hms'', EchildC _ hwin', Epsi]; exact hrun.2.2.2.2.2.2.2.1 hB
  · rw [hms'', min_eq_right (by linarith : ms ≤ t₀ + δ')]
    intro t' ht'
    have h9 := hrun.2.2.2.2.2.2.2.2.1
    rw [min_eq_right hB] at h9
    have h := h9 t' ht'
    have hψeq : ∀ u ∈ Icc (T.t k) ms, T''.ψ u = T'.ψ u := fun u hu ↦ hψold u (hu.2.trans hB)
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr hψeq (hψeq t' ht')
  · rcases hend with h | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h⟩
    · exact Or.inl h
    · exact absurd h (by rw [hmanpd]; exact not_lt.mpr hB)
    · exact absurd h (by rw [htCross]; exact not_lt.mpr hsvle)
    · refine Or.inr (Or.inr (Or.inr ⟨sv', hcrv'', ?_⟩))
      rw [EofSlow, h, htCross, hDpd, hϖpd]
      unfold Tower.TowerData.ofSlow; rw [add_div]; ring

/-- The local step during the manoeuvre and before the crossing, when the over-tilt stays below `1`
at the end of the step. It repacks as a partial run up to `t₀ + δ'` that agrees with the old one,
and the step has full length `η` or ends at a phase switch. -/
theorem local_step_repack_man_pre {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (hms1 : T'.manStart 1 ≤ t₀)
    (hfirst : t₀ = T.t k → T.SelfRun k)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart (k + 1) ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' k sv → t₀ < T'.ofSlow k sv)
    (hlt : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) < 1) :
    ∃ T'' : Tower.TowerData κ Pr, Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  classical
  obtain ⟨hagr, hβ', hst', -, hmsgt', h6', h7', h8', h9', -, -, -, h13', -⟩ := id hrun
  have hτ : t₀ < t₀ + δ' := by linarith
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  have hbox := hSF.boxOK
  have hpdψ : pd.psi0 = T'.psi0 (k + 1) := hcons.psi0 hB
  have hpdϖ : pd.varpi = T'.varpiS k := hcons.varpi hB
  have hpdms : pd.manStart = T'.manStart (k + 1) := hcons.man_begun hB
  have hpdD : pd.D = c.D := hcons.D
  have htc : t₀ + δ' ≤ pd.tCross := by have := hcons.uncrossed hun; linarith
  have hϖ : 0 < T'.varpiS k := by rw [← hpdϖ]; exact hbox.varpi.trans_le hpd.varpi.1
  have hψ₀ : 0 < T'.psi0 (k + 1) := by rw [← hpdψ]; exact hbox.psi.trans_le hpd.psi.1
  have hψ₀1 : T'.psi0 (k + 1) ≤ 1 := by rw [← hpdψ]; exact hpd.psi.2.trans hbox.psiHi
  have hψ₀pi : T'.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hslow_pd : ∀ t, slowOf pd t = T'.slow k t := fun t ↦ by
    change pd.varpi * (t - pd.manStart) = T'.varpiS k * (t - T'.manStart (k + 1)); rw [hpdϖ, hpdms]
  have hsv_slow : ∀ t, t ≤ t₀ + δ' → slowOf pd t ≤ svOf pd := fun t ht ↦ by
    unfold slowOf svOf; rw [hpdϖ]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have htk0 : 0 ≤ T.t k := hSF.tk_nonneg
  have hist : ∀ s ∈ Icc 0 t₀, f s = (historyOf T T' k βnext Γ.box.Tera) s := hadm.hist
  have hCof1 : ∀ (ψ₀ : ℝ) (z : E (frameOf T k βnext Γ.box.Tera)),
      Cof (frameOf T k βnext Γ.box.Tera) ψ₀ z = ψ₀ * Cof (frameOf T k βnext Γ.box.Tera) 1 z :=
    fun ψ₀ z ↦ by unfold Cof; ring
  have htkk : T.tIn (k + 1) = T.t k := by change T.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]
  have hTk : T.tIn k ≤ T.t k := by
    have := hSF.frameOK.tIn_mono k (k + 1) (by omega)
    simp only [frameOf, min_eq_left (le_refl (k + 1)), min_eq_left (Nat.le_succ k)] at this
    rwa [htkk] at this
  have hCrun : ∀ t ∈ Icc (T.t k) t₀, T'.childC k t =
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) := by
    intro t ht
    have h :=
      (historyOf_reads T T' k βnext Γ.box.Tera t (by rw [htkk]; exact ht.1) (hTk.trans ht.1)).2.2.2
    rw [← hist t ⟨htk0.trans ht.1, ht.2⟩] at h
    rw [← h, hCof1]
  obtain ⟨T'', hP1, hPm, hbase'', ht'', hms'', -, -, hagr'', hB'', hruns, hhist, hψle, -, hψC'',
      hψrate, -, hends,
    hgeom, hSold, hSnew, hkc, hkin⟩ := local_step_repack_core T T' k βnext c Γ t₀ δ' ht₀ hδ hδr
      hrun hB' hSF hms1 (lawU (frameOf T k βnext Γ.box.Tera) pd) f hadm hode hψC
        (T'.manStart (k + 1)) (fun _ ↦ rfl) (T'.P (k + 1)) rfl
      (fun h ↦ by subst h; rfl)
  have hψ₀'' : T''.psi0 (k + 1) = T'.psi0 (k + 1) := by
    change (T''.P (k + 1)).psi0 = (T'.P (k + 1)).psi0; rw [hP1]
  have hmsle : T.t k < T'.manStart (k + 1) := hmsgt'
  have hCagree : ∀ t ∈ Icc (T.t k) t₀, T''.childC k t = T'.childC k t := fun t ht ↦ by
    rw [(hgeom t ⟨ht.1, ht.2.trans hτ.le⟩).2.2.2, hψ₀'', hCrun t ht]
  have hCnew : ∀ t ∈ Icc (T.t k) (t₀ + δ'), T''.childC k t =
      Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) := fun t ht ↦ by
    rw [(hgeom t ht).2.2.2, hψ₀'', hCof1 (T'.psi0 (k + 1))]
  have hms0 : T'.manStart (k + 1) ∈ Icc (T.t k) t₀ := ⟨hmsle.le, hB⟩
  have hAgms : T''.Agrad k (T'.manStart (k + 1)) = T'.Agrad k (T'.manStart (k + 1)) := by
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · subst hk0
      have hψe : T''.ψ (T'.manStart (0 + 1)) = T'.ψ (T'.manStart (0 + 1)) := hψle _ hB
      simp [Tower.TowerData.Agrad, Tower.TowerData.Theta, Tower.TowerData.xi, Tower.TowerData.xiN,
          Tower.TowerData.N, hbase'', hψe]
    · obtain ⟨-, -, hkinAg, -⟩ := hruns
      have htInk : T''.tIn k = T'.tIn k := congrFun ht'' (k - 1)
      have htInk' : T'.tIn k ≤ T'.manStart (k + 1) := by
        rw [show T'.tIn k = T.tIn k from (hagr.times (k - 1) (by omega)).1];
            exact hTk.trans hmsle.le
      obtain ⟨hXe, hRe⟩ := hkinAg k hk (by omega) (T'.manStart (k + 1)) ⟨htInk ▸ htInk', hB⟩
      have hX : T''.X k (T'.manStart (k + 1)) = T'.X k (T'.manStart (k + 1)) := funext hXe
      have hR := (hRe (T''.tIn k) ⟨le_rfl, htInk ▸ (htInk'.trans hB)⟩).2
      have hN1 : T''.N (k - 1) = T'.N (k - 1) := by
        unfold Tower.TowerData.N; rw [hbase'']
        by_cases h0 : k - 1 = 0
        · rw [ite_eq_left h0, ite_eq_left h0]
        · rw [ite_eq_right h0, ite_eq_right h0, hPm (k - 1) (by omega)]
      have hNk : T''.N k = T'.N k := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega),
            ite_eq_right (by omega), hPm k le_rfl]
      have hrampk : T''.ramp k (T'.manStart (k + 1)) = T'.ramp k (T'.manStart (k + 1)) := by
        unfold Tower.TowerData.ramp; rw [hN1, htInk]
      have hgrk : T''.growth k (T'.manStart (k + 1)) = T'.growth k (T'.manStart (k + 1)) := by
        unfold Tower.TowerData.growth; rw [hR, htInk]
      have hTh : T''.Theta k (T'.manStart (k + 1)) = T'.Theta k (T'.manStart (k + 1)) := by
        unfold Tower.TowerData.Theta; rw [ite_eq_right (by omega), ite_eq_right (by omega),
            hrampk, hgrk, hPm k le_rfl]
      have hxik : T''.xi k (T'.manStart (k + 1)) = T'.xi k (T'.manStart (k + 1)) := by
        unfold Tower.TowerData.xi Tower.TowerData.xiN; rw [ite_eq_right (by omega),
            ite_eq_right (by omega), hX, hNk]
      unfold Tower.TowerData.Agrad; rw [hTh, hxik]
  have hϖ'' : T''.varpiS k = T'.varpiS k := by
    change T''.psi0 (k + 1) * Real.sqrt (κ * T''.Agrad k (T''.manStart (k + 1))) =
        T'.psi0 (k + 1) * Real.sqrt (κ * T'.Agrad k (T'.manStart (k + 1)))
    rw [hψ₀'', hms'', hAgms]
  have hslow'' : ∀ t, T''.slow k t = T'.slow k t := fun t ↦ by
    change T''.varpiS k * (t - T''.manStart (k + 1)) =
        T'.varpiS k * (t - T'.manStart (k + 1)); rw [hϖ'', hms'']
  have hofSlow'' : ∀ s, T''.ofSlow k s = T'.ofSlow k s := fun s ↦ by
    change T''.manStart (k + 1) + s / T''.varpiS k = T'.manStart (k + 1) +
        s / T'.varpiS k; rw [hϖ'', hms'']
  have hϖne : T'.varpiS k ≠ 0 := hϖ.ne'
  have hslow_of : ∀ s, T'.slow k (T'.ofSlow k s) = s := fun s ↦ by
    change T'.varpiS k * (T'.manStart (k + 1) + s / T'.varpiS k - T'.manStart (k + 1)) =
        s; field_simp; ring
  have hof_slow : ∀ t, T'.ofSlow k (T'.slow k t) = t := fun t ↦ by
    change T'.manStart (k + 1) + T'.varpiS k * (t - T'.manStart (k + 1)) / T'.varpiS k =
        t; field_simp; ring
  have hof_mono : ∀ {a b : ℝ}, a ≤ b → T'.ofSlow k a ≤ T'.ofSlow k b := fun {a b} h ↦ by
    change T'.manStart (k + 1) + a / T'.varpiS k ≤ T'.manStart (k + 1) + b / T'.varpiS k; gcongr
  have hof_lt : ∀ {a b : ℝ}, a < b → T'.ofSlow k a < T'.ofSlow k b := fun {a b} h ↦ by
    change T'.manStart (k + 1) + a / T'.varpiS k < T'.manStart (k + 1) + b / T'.varpiS k; gcongr
  have hslow_nn : ∀ t, T'.manStart (k + 1) ≤ t → 0 ≤ T'.slow k t := fun t ht ↦
    show 0 ≤ T'.varpiS k * (t - T'.manStart (k + 1)) from mul_nonneg hϖ.le (by linarith)
  obtain ⟨haPrev', ψref', pe', C', SD', href0', hrefD',
      ⟨sv', σv', hsv'0, hβ'lt, hβ'eq, hβ'der, hpe', hSD'⟩, hrel'⟩ :=
    h13' hB
  set s₁ : ℝ := T'.slow k t₀ with hs₁
  set s₀ : ℝ := T'.slow k (t₀ + δ') with hs₀
  have hs₁0 : 0 ≤ s₁ := hslow_nn t₀ hB
  have hs₁s₀ : s₁ < s₀ := by
    rw [hs₁, hs₀]; change T'.varpiS k * (t₀ - T'.manStart (k + 1)) <
        T'.varpiS k * (t₀ + δ' - T'.manStart (k + 1)); gcongr
  have hofs₁ : T'.ofSlow k s₁ = t₀ := hof_slow t₀
  have hofs₀ : T'.ofSlow k s₀ = t₀ + δ' := hof_slow (t₀ + δ')
  have hC'run : ∀ s ∈ Icc 0 s₁, C' s = T'.childC k (T'.ofSlow k s) := fun s hs ↦ by
    have h :=
      (hrel' (T'.ofSlow k s) ⟨show T'.manStart (k + 1) ≤ T'.manStart (k + 1) + s / T'.varpiS k by
        linarith [div_nonneg hs.1 hϖ.le],
      hofs₁ ▸ hof_mono hs.2⟩).1
    rwa [hslow_of] at h
  have hsv'gt : s₁ < sv' := by
    by_contra hle; push Not at hle
    have hcr : Crossed T' k sv' := by
      refine ⟨hsv'0, fun s hs ↦ ?_, ?_⟩
      · rw [← hC'run s ⟨hs.1, hs.2.le.trans hle⟩]; exact hβ'lt s hs
      · rw [← hC'run sv' ⟨hsv'0.le, hle⟩]; exact hβ'eq
    have := hun sv' hcr
    rw [← hofs₁] at this
    exact absurd (hof_mono hle) (not_le.2 this)
  set ψ₀ : ℝ := T'.psi0 (k + 1) with hψ₀def
  have htan : 0 < Real.tan ψ₀ := Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀ hψ₀pi
  set s₂ : ℝ := max s₀ 1 + 1 with hs₂
  have hs₂1 : 1 < s₂ := by rw [hs₂]; linarith [le_max_right s₀ 1]
  have hs₀s₂ : s₀ < s₂ := by rw [hs₂]; linarith [le_max_left s₀ 1]
  set CN : ℝ → ℝ := fun s ↦
      if s ≤
      s₁ then C' s else if s ≤ s₀ then Cof (frameOf T k βnext Γ.box.Tera) ψ₀ (f (T'.ofSlow k s))
    else if s ≤ s₂ then 0 else (s - s₂) * (ψ₀ / Real.tan ψ₀) with hCN
  set peN : ℝ → ℝ := fun s ↦ ψ₀ * flatRealizedControl ψ₀ 1 c.D (s₂ + 1) CN s with hpeN
  set ψrefN : ℝ → ℝ := fun t ↦ T''.ψ t - ψ₀ * flatStep (T''.slow k t) with hψrefN
  have hCN1 : ∀ s, s ≤ s₁ → CN s = C' s := fun s hs ↦ ite_eq_left hs
  have hCN2 : ∀ s, s₁ < s → s ≤ s₀ →
      CN s = Cof (frameOf T k βnext Γ.box.Tera) ψ₀ (f (T'.ofSlow k s)) := fun s h1 h2 ↦ by
    change (if s ≤ s₁ then _ else if s ≤ s₀ then _ else _) =
        _; rw [ite_eq_right (not_le.2 h1), ite_eq_left h2]
  have hCN3 : ∀ s, s₀ < s → s ≤ s₂ → CN s = 0 := fun s h1 h2 ↦ by grind
  have hCN4 : ∀ s, s₂ < s → CN s = (s - s₂) * (ψ₀ / Real.tan ψ₀) := fun s h1 ↦ by grind
  have hCNrun : ∀ t ∈ Icc (T'.manStart (k + 1)) (t₀ + δ'), CN (T'.slow k t) = T''.childC k t := by
    intro t ht
    by_cases hle : t ≤ t₀
    · have hs : T'.slow k t ≤ s₁ := by
        rw [hs₁]; change T'.varpiS k * (t - _) ≤ T'.varpiS k * (t₀ - _); gcongr
      rw [hCN1 _ hs, hC'run _ ⟨hslow_nn t ht.1, hs⟩, hof_slow, hCagree t ⟨hmsle.le.trans ht.1, hle⟩]
    · push Not at hle
      have hs1 : s₁ < T'.slow k t := by
        rw [hs₁]; change T'.varpiS k * (t₀ - _) < T'.varpiS k * (t - _); gcongr
      have hs0 : T'.slow k t ≤ s₀ := by
        rw [hs₀]; change T'.varpiS k * (t - _) ≤ T'.varpiS k * (t₀ + δ' - _); gcongr; exact ht.2
      rw [hCN2 _ hs1 hs0, hof_slow, hCnew t ⟨hmsle.le.trans ht.1, ht.2⟩]
  have hcoast : ∀ s, s₂ < s → overTilt ψ₀ (flatControl s) (CN s) = s - s₂ := by
    intro s hs
    rw [hCN4 s hs]
    simp only [overTilt, flatControl, flatStep_of_one_le s (by linarith), mul_one]
    field_simp
  have hβlt : ∀ s ∈ Ico 0 (s₂ + 1), overTilt ψ₀ (flatControl s) (CN s) < 1 := by
    intro s hs
    rcases le_or_gt s s₁ with h1 | h1
    · rw [hCN1 s h1]; exact hβ'lt s ⟨hs.1, lt_of_le_of_lt h1 hsv'gt⟩
    rcases le_or_gt s s₀ with h2 | h2
    · rw [hCN2 s h1 h2]
      have ht : T'.ofSlow k s ∈ Ioc t₀ (t₀ + δ') := ⟨hofs₁ ▸ hof_lt h1, hofs₀ ▸ hof_mono h2⟩
      rcases lt_or_eq_of_le ht.2 with hlt' | heq
      · have h := hnocross (by rw [hpdms]; exact hB) (by linarith) (T'.ofSlow k s) ⟨ht.1.le, hlt'⟩
        rwa [hslow_pd, hslow_of, hpdψ, ← hCof1] at h
      · have hs' : s = s₀ := by rw [← hslow_of s, heq]
        have h := hlt
        rw [hslow_pd, hpdψ, ← hCof1] at h
        rw [heq, hs']; exact h
    rcases le_or_gt s s₂ with h3 | h3
    · rw [hCN3 s h2 h3]; simp [overTilt]
    · rw [hcoast s h3]; linarith [hs.2]
  have hExc : Tower.flatScheme.IsExcursion ψ₀ c.D peN CN (s₂ + 1 + c.D) := by
    refine ⟨s₂ + 1, 1, by linarith, hβlt, by rw [hcoast _ (by linarith)]; ring,
        ?_, fun s _ ↦ rfl, rfl⟩
    have hev : (fun s ↦ overTilt ψ₀ (flatControl s) (CN s)) =ᶠ[𝓝 (s₂ + 1)] fun s ↦ s - s₂ :=
      Filter.eventually_of_mem (Ioi_mem_nhds (by linarith : s₂ < s₂ + 1)) fun s hs ↦ hcoast s hs
    exact (((hasDerivAt_id (s₂ + 1)).sub_const s₂).congr_of_eventuallyEq hev).hasDerivWithinAt
  have hpeN0 : ∀ s, s ≤ s₀ → peN s = ψ₀ * flatStep s := fun s hs ↦ by
    change ψ₀ * flatRealizedControl ψ₀ 1 c.D (s₂ + 1) CN s = _
    unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith)]
  have hpe'0 : ∀ s ∈ Icc 0 s₁, pe' s = ψ₀ * flatStep s := fun s hs ↦ by
    rw [hpe' s hs.1]; unfold flatRealizedControl flatControl; rw [ite_eq_left (by linarith [hs.2])]
  have hrefOld : ∀ t ∈ Icc (T'.manStart (k + 1)) t₀, ψrefN t = ψref' t := by
    intro t ht
    have hs : T'.slow k t ∈ Icc 0 s₁ := ⟨hslow_nn t ht.1, by
      rw [hs₁]; change T'.varpiS k * (t - _) ≤ T'.varpiS k * (t₀ - _); gcongr; exact ht.2⟩
    have h := (hrel' t ht).2
    change T''.ψ t - ψ₀ * flatStep (T''.slow k t) = ψref' t
    rw [hψle t ht.2, hslow'', h, hpe'0 _ hs]; ring
  have hpdCf : 0 < pd.Cfloor := by rw [hpd.Cfloor]; exact hbox.C
  have hpdCC : pd.Cfloor ≤ pd.Chi := by rw [hpd.Cfloor, hpd.Chi]; exact hbox.CC
  have hpdDne : pd.D ≠ 0 := by rw [hpdD]; exact c.pos.ne'
  have hdN : ∀ t' ∈ Icc t₀ (t₀ + δ'), HasDerivAt ψrefN (-(T''.Strue k t')) t' := by
    intro t' ht'
    have hsl : HasDerivAt (fun t ↦ T''.slow k t) (T'.varpiS k) t' := by
      have : (fun t ↦ T''.slow k t) = fun t ↦ T'.varpiS k * (t - T'.manStart (k + 1)) :=
        funext fun t ↦ hslow'' t
      rw [this]; simpa using ((hasDerivAt_id t').sub_const (T'.manStart (k + 1))).const_mul
          (T'.varpiS k)
    have hH : HasDerivAt (fun t ↦ ψ₀ * flatStep (T''.slow k t))
        (ψ₀ * (deriv flatStep (T''.slow k t') * T'.varpiS k)) t' :=
      (((flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).comp t'
        hsl).const_mul ψ₀
    have hval : Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f
        t' = -(T''.Strue k t') + ψ₀ * (deriv flatStep (T''.slow k t') * T'.varpiS k) := by
      unfold Fψ
      rw [lawU_pre_value (frameOf T k βnext Γ.box.Tera) pd (hpdψ ▸ hψ₀) (hpdψ ▸ hψ₀pi) hsv hpdDne
          hpdCf hpdCC t' (hsv_slow t' ht'.2), hSnew t' ht',
        hslow_pd, hpdψ, hpdϖ, hslow'']
      ring
    have h := (hψrate t' ht').sub hH
    rw [hval, add_sub_cancel_right] at h
    exact h
  have hdNall : ∀ t' ∈ Icc (T'.manStart (k + 1)) (t₀ + δ'),
      HasDerivWithinAt ψrefN (-(T''.Strue k t')) (Icc (T'.manStart (k + 1)) (t₀ + δ')) t' := by
    intro t' ht'
    by_cases hlt : t' < t₀
    · have h := hrefD' t' ⟨ht'.1, hlt.le⟩
      have h1 : HasDerivWithinAt ψref' (-(T'.Strue k t'))
          (Icc (T'.manStart (k + 1)) (t₀ + δ')) t' :=
        h.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨Iio t₀, Iio_mem_nhds hlt, fun y hy ↦ ⟨hy.2.1, le_of_lt hy.1⟩⟩)
      have hev : ψrefN =ᶠ[𝓝[Icc (T'.manStart (k + 1)) (t₀ + δ')] t'] ψref' :=
        Filter.eventually_of_mem (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun y hy ↦
          hrefOld y ⟨hy.1.1, le_of_lt hy.2⟩
      rw [hSold t' ⟨hmsle.le.trans ht'.1, hlt.le⟩]
      exact h1.congr_of_eventuallyEq hev (hrefOld t' ⟨ht'.1, hlt.le⟩)
    · push Not at hlt
      exact (hdN t' ⟨hlt, ht'.2⟩).hasDerivWithinAt
  refine ⟨T'', ⟨hagr'', by rw [hP1]; exact hβ', by rw [hP1]; exact hst', by linarith, ?_, ?_,
      ?_, ?_, ?_, hψC'',
    ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, ?_, hkin⟩, hB'', hruns, ?_⟩
  · rw [hms'']; exact hmsle
  · rw [hCagree _ ⟨le_rfl, ht₀⟩, hψ₀'']; exact h6'
  · intro hk' t' ht' hlt
    rw [hms''] at hlt
    have hle : t' ≤ t₀ := hlt.le.trans hB
    rw [hCagree t' ⟨ht'.1, hle⟩, hψ₀'']; exact h7' hk' t' ⟨ht'.1, hle⟩ hlt
  · intro _; rw [hms'', hCagree _ hms0, hψ₀'']; exact h8' hB
  · intro t' ht'
    have hmin : min (t₀ + δ') (T''.manStart (k + 1)) = T'.manStart (k + 1) := by
      rw [hms'']; exact min_eq_right (hB.trans hτ.le)
    rw [hmin] at ht' ⊢
    have hmin' : min t₀ (T'.manStart (k + 1)) = T'.manStart (k + 1) := min_eq_right hB
    have h := h9' t' (by rw [hmin']; exact ht')
    rw [hmin'] at h
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr (fun y hy ↦ hψle y (hy.2.trans hB)) (hψle t' (ht'.2.trans hB))
  · intro _
    refine ⟨?_, ψrefN, peN, CN, s₂ + 1 + c.D, ?_, ?_, by rw [hψ₀'']; exact hExc, fun t' ht' ↦ ?_⟩
    · change (T''.P (k + 1)).aPrev = κ * T''.Agrad k (T''.manStart (k + 1))
      rw [hP1, hms'', hAgms]; exact haPrev'
    · rw [hms'']
      change T''.ψ (T'.manStart (k + 1)) - ψ₀ * flatStep (T''.slow k (T'.manStart (k + 1))) =
          T''.ψ (T'.manStart (k + 1))
      rw [hslow'', show T'.slow k (T'.manStart (k + 1)) = 0 from by
        change T'.varpiS k * (T'.manStart (k + 1) - T'.manStart (k + 1)) = 0; simp,
            flatStep_of_nonpos 0 le_rfl]
      ring
    · rw [hms'']; exact hdNall
    · rw [hms''] at ht'
      refine ⟨by rw [hslow'']; exact hCNrun t' ht', ?_⟩
      have hs0 : T'.slow k t' ≤ s₀ := by
        rw [hs₀]; change T'.varpiS k * (t' - _) ≤ T'.varpiS k * (t₀ + δ' - _); gcongr; exact ht'.2
      change T''.ψ t' = (T''.ψ t' - ψ₀ * flatStep (T''.slow k t')) + peN (T''.slow k t')
      rw [hslow'', hpeN0 _ hs0]; ring
  · rcases hend with h | ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact Or.inl h
    · rw [hpdms] at h; exact absurd hB (not_le.2 h)
    · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
    · exact absurd (h.trans_lt hτ) (not_lt.2 htc)

/-- The coefficient `Cof` is smooth at states with nonzero level. -/
private theorem local_step_repack_man_atCross_aux_Cof_contDiffAt (F : Frame) (ψ₀ : ℝ) (z : E F)
    (hz : level F z ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : E F ↦ Cof F ψ₀ z) z := by
  unfold Cof
  have h1 : ContDiff ℝ ∞ (fun z : E F ↦ ψ₀ * inner ℝ (childXi F z) (parentXi F z)) :=
    contDiff_const.mul ((lawU_smooth_aux_childXi F).inner ℝ (lawU_smooth_aux_parentXi F))
  exact h1.contDiffAt.div (lawU_smooth_aux_level F).contDiffAt hz

/-- Up to the crossing the tilt profile does not depend on the coefficient. -/
theorem local_step_repack_man_atCross_aux_dPsiC_pre (pd : PhaseData) {s : ℝ} (hs : s ≤ svOf pd)
    (C : ℝ) : dPsiC pd s C = 0 := by
  unfold dPsiC PsiProf
  simp only [ite_eq_left hs]
  exact deriv_const C _

/-- Up to and at the crossing the slow derivative of the tilt profile is `ψ₀ H'(s)`. -/
theorem local_step_repack_man_atCross_aux_dPsiS_pre (pd : PhaseData) (hψ : 0 < pd.psi0)
    (hψ' : pd.psi0 < Real.pi / 2) (hsv : 1 ≤ svOf pd)
    (hD : pd.D ≠ 0) {s C : ℝ} (hs : s ≤ svOf pd) (hC : C ≠ 0) :
    dPsiS pd s C = pd.psi0 * deriv flatStep s := by
  unfold dPsiS
  rcases hs.lt_or_eq with hlt | heq
  · have hev : (fun s' ↦ PsiProf pd s' C) =ᶠ[𝓝 s] fun s' ↦ pd.psi0 * flatStep s' := by
      filter_upwards [Iio_mem_nhds hlt] with s' hs'
      unfold PsiProf; rw [ite_eq_left (le_of_lt hs')]
    rw [hev.deriv_eq]
    have hd : HasDerivAt flatStep (deriv flatStep s) s :=
      (flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
    exact (hd.const_mul pd.psi0).deriv
  · subst heq
    have hform : (fun s' ↦ PsiProf pd s' C) = fun s' ↦ pd.psi0 * (flatStep s' - 1) +
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C :=
      funext fun s' ↦ lawU_smooth_aux_Psi_eq pd hψ hψ' hsv hC
    rw [hform]
    have hH0 : deriv flatStep (svOf pd) = 0 := by
      rcases hsv.eq_or_lt with h1 | h1
      · rw [← h1]; have := (flatStep_iteratedDeriv_endpoints 1 le_rfl).2;
            rwa [iteratedDeriv_one] at this
      · exact Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (Ioi_mem_nhds h1) fun y hy ↦
          (flatStep_of_one_le y (le_of_lt hy)).trans (flatStep_of_one_le (svOf pd) hsv).symm) ▸
            deriv_const (svOf pd) _
    let P : ℝ → ℝ := fun u ↦ flatOverTiltControl pd.psi0 pd.sigv pd.D u C
    have hPdiff : DifferentiableAt ℝ P 0 := by
      have hg : ContDiff ℝ ∞ (fun u : ℝ ↦ ((pd.D, u, C) : ℝ × ℝ × ℝ)) :=
        contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)
      have hmem : ((pd.D, (0 : ℝ), C) : ℝ × ℝ × ℝ) ∈ {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
        ⟨hD, hC⟩
      have hΩ : IsOpen {w : ℝ × ℝ × ℝ | w.1 ≠ 0 ∧ w.2.2 ≠ 0} :=
        (isOpen_ne_fun continuous_fst continuous_const).inter
          (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const)
      have h :=
        ((flatOverTiltControl_contDiffOn pd.psi0 pd.sigv).contDiffAt (hΩ.mem_nhds hmem)).comp
            (0 : ℝ)
        hg.contDiffAt
      exact h.differentiableAt (by simp)
    have hP0 : deriv P 0 = 0 := by
      have h1 : HasDerivWithinAt P (deriv P 0) (Iic 0) 0 := hPdiff.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt P 0 (Iic 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (1 : ℝ)).congr (fun u hu ↦ ?_) ?_
        · exact lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC hu
        · exact lawU_smooth_aux_PD_nonpos _ _ _ _ _ hψ hψ' hC le_rfl
      exact (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ h1 h2
    have hdH : HasDerivAt (fun s' ↦ pd.psi0 * (flatStep s' - 1))
        (pd.psi0 * deriv flatStep (svOf pd)) (svOf pd) := by
      have :=
        ((flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
            (x := svOf pd)).sub_const 1
      exact this.const_mul pd.psi0
    have hdP : HasDerivAt (fun s' ↦
        pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C)
        (pd.psi0 * (deriv P 0 * 1)) (svOf pd) := by
      have hP' : HasDerivAt P (deriv P 0) (svOf pd - svOf pd) := by
        rw [sub_self]; exact hPdiff.hasDerivAt
      have h := HasDerivAt.comp_sub_const (svOf pd) (svOf pd) hP'
      have h' := h.const_mul pd.psi0
      simp only [mul_one]
      exact h'
    rw [show (fun s' ↦ pd.psi0 * (flatStep s' - 1) + pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv
        pd.D (s' - svOf pd) C) =
        ((fun s' ↦ pd.psi0 * (flatStep s' - 1)) + fun s' ↦
          pd.psi0 * flatOverTiltControl pd.psi0 pd.sigv pd.D (s' - svOf pd) C) from rfl,
      (hdH.add hdP).deriv, hP0, hH0]; ring

/-- The local step that ends exactly at the crossing, when the over-tilt reaches `1` at `t₀ + δ'`.
It repacks as a partial run up to `t₀ + δ'` that agrees with the old one, and the step has full
length `η` or ends at a phase switch. -/
theorem local_step_repack_man_atCross {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFactsCore T T' k βnext c t₀ Γ) (hms1 : T'.manStart 1 ≤ t₀)
    (hfirst : t₀ = T.t k → T.SelfRun k)
    (pd : PhaseData) (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi))
    (hB : T'.manStart (k + 1) ≤ t₀) (hun : ∀ sv : ℝ, Crossed T' k sv → t₀ < T'.ofSlow k sv)
    (heq1 : overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
      (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) :
    ∃ T'' : Tower.TowerData κ Pr, Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  have hmono : T.t (k - 1) ≤ T.t k := hSF.tmono
  have hOK := hSF.boxOK
  have hδr : t₀ + δ' ≤ Γ.box.Tera := by linarith
  set ms := T'.manStart (k + 1) with hms_def
  have hlt : T.t k < ms := hrun.2.2.2.2.1
  have htk' : T'.t k = T.t k := (hrun.1.times k le_rfl).1
  have htk1' : T'.t (k - 1) = T.t (k - 1) := (hrun.1.times (k - 1) (Nat.sub_le k 1)).1
  have hψpd : pd.psi0 = (T'.psi0 (k + 1)) := hcons.psi0 hB
  have hϖpd : pd.varpi = T'.varpiS k := hcons.varpi hB
  have hmanpd : pd.manStart = ms := hcons.man_begun hB
  have hDpd : pd.D = c.D := hcons.D
  obtain ⟨hCfl, hChi, hlevf⟩ := hcons.clamps
  have hϖ : 0 < T'.varpiS k := by rw [← hϖpd]; exact lt_of_lt_of_le hOK.varpi hpd.varpi.1
  have hψpos : 0 < (T'.psi0 (k + 1)) := by rw [← hψpd]; exact lt_of_lt_of_le hOK.psi hpd.psi.1
  have hψlt : (T'.psi0 (k + 1)) < Real.pi / 2 := by
    rw [← hψpd]; linarith [hpd.psi.2, hOK.psiHi, Real.pi_gt_three]
  have hψle1 : (T'.psi0 (k + 1)) ≤ 1 := by rw [← hψpd]; exact hpd.psi.2.trans hOK.psiHi
  have hDpos : 0 < c.D := c.pos
  have hslow_eq : ∀ u, T'.slow k u = T'.varpiS k * (u - ms) := by
    intro u; unfold Tower.TowerData.slow Tower.TowerData.varpiS; ring
  have hso : ∀ s, T'.slow k (T'.ofSlow k s) = s := by
    intro s; rw [hslow_eq]; unfold Tower.TowerData.ofSlow
    rw [show T'.manStart (k + 1) + s / T'.varpiS k - ms = s / T'.varpiS k by rw [hms_def]; ring,
      mul_div_cancel₀ _ hϖ.ne']
  have hos : ∀ u, T'.ofSlow k (T'.slow k u) = u := by
    intro u; rw [hslow_eq]; unfold Tower.TowerData.ofSlow;
        rw [mul_div_cancel_left₀ _ hϖ.ne', hms_def]; ring
  have hofSlow_ge : ∀ s, 0 ≤ s → ms ≤ T'.ofSlow k s := by
    intro s hs; unfold Tower.TowerData.ofSlow; have := div_nonneg hs hϖ.le; rw [hms_def]; linarith
  have hofSlow_mono : ∀ s s', s ≤ s' → T'.ofSlow k s ≤ T'.ofSlow k s' := by
    intro s s' h; unfold Tower.TowerData.ofSlow; have :=
      div_le_div_of_nonneg_right h hϖ.le; linarith
  have hslow_mono : ∀ a b, a ≤ b → T'.slow k a ≤ T'.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hslow_smono : ∀ a b, a < b → T'.slow k a < T'.slow k b := by
    intro a b hab; rw [hslow_eq, hslow_eq]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hslowOf : ∀ u, slowOf pd u = T'.slow k u := by
    intro u; unfold slowOf; rw [hϖpd, hmanpd, hslow_eq]
  have hs00 : 0 ≤ T'.slow k t₀ := by rw [hslow_eq]; exact mul_nonneg hϖ.le (sub_nonneg.mpr hB)
  set s₀ := T'.slow k (t₀ + δ') with hs₀_def
  have hs₀gt : T'.slow k t₀ < s₀ := hslow_smono _ _ (by linarith)
  have hs₀pos : 0 < s₀ := lt_of_le_of_lt hs00 hs₀gt
  have hos₀ : T'.ofSlow k s₀ = t₀ + δ' := hos _
  have htC : t₀ + η ≤ pd.tCross := hcons.uncrossed hun
  have hsvOf_ge : s₀ ≤ svOf pd := by
    have : svOf pd = T'.slow k pd.tCross := by unfold svOf; rw [hϖpd, hmanpd, hslow_eq]
    rw [this]; exact hslow_mono _ _ (by linarith)
  obtain ⟨haP, ψref, pe, C, SD, h0, hder, hexc, hC⟩ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.1 hB
  have hexc' : ∃ sv' σv : ℝ, 0 < sv' ∧
      (∀ s ∈ Ico 0 sv', overTilt (T'.psi0 (k + 1)) (flatControl s) (C s) < 1) ∧
      overTilt (T'.psi0 (k + 1)) (flatControl sv') (C sv') = 1 ∧
      HasDerivWithinAt (fun s ↦ overTilt (T'.psi0 (k + 1)) (flatControl s) (C s)) σv (Iic sv') sv' ∧
      (∀ s, 0 ≤ s → pe s = (T'.psi0 (k + 1)) * flatRealizedControl
        (T'.psi0 (k + 1)) σv c.D sv' C s) ∧
      SD = sv' + c.D := hexc
  obtain ⟨sv', σv, hsv'0, hb', h1', -, hpe, -⟩ := hexc'
  have hCC : ∀ s, 0 ≤ s → T'.ofSlow k s ≤ t₀ → C s = T'.childC k (T'.ofSlow k s) := by
    intro s hs hst
    have := (hC (T'.ofSlow k s) ⟨hofSlow_ge s hs, hst⟩).1
    rwa [hso] at this
  have hsv'gt : T'.slow k t₀ < sv' := by
    by_contra h
    push Not at h
    have hle : T'.ofSlow k sv' ≤ t₀ := by have := hofSlow_mono _ _ h; rwa [hos] at this
    have hcr : Crossed T' k sv' := by
      refine ⟨hsv'0, fun s hs ↦ ?_, ?_⟩
      · rw [← hCC s hs.1 ((hofSlow_mono _ _ hs.2.le).trans hle)]; exact hb' s hs
      · rw [← hCC sv' hsv'0.le hle]; exact h1'
    exact absurd hle (not_le.mpr (hun sv' hcr))
  have hpe_pre : ∀ s, 0 ≤ s → s ≤ T'.slow k t₀ → pe s = (T'.psi0 (k + 1)) * flatStep s := by
    intro s hs0 hs
    rw [hpe s hs0]; unfold flatRealizedControl flatControl; rw [ite_eq_left (hs.trans hsv'gt.le)]
  obtain ⟨T'', hP1, hPm, hbase, ht, hms'', -, -, hagT, hBOK, hagree, -, hψold, _, hψC'', hψder,
      -, hends, hgeo,
    hSold, hSnew, hkc, hkin⟩ :=
    local_step_repack_core T T' k βnext c Γ t₀ δ' ht₀ hδ hδr hrun hB' hSF hms1
      (lawU (frameOf T k βnext Γ.box.Tera) pd) f hadm
      hode hψC ms (fun _ ↦ rfl) (T'.P (k + 1)) rfl (fun h ↦ by subst h; rfl)
  obtain ⟨Epsi, _, _, Eslow, EofSlow, Efrak, EchildC, ExiN⟩ :=
    local_step_repack_man_crossed_aux_agree T'' T' k t₀ hagree hP1 hPm hbase
      (fun m _ ↦ congrFun ht m) hms'' (by rw [htk', htk1']; exact hmono)
      (by rw [htk']; exact hlt.le) hB
  rw [htk'] at EchildC ExiN
  have hwin' : ms ∈ Icc (T.t k) t₀ := ⟨hlt.le, hB⟩
  have hreads0 := historyOf_reads T T' k βnext Γ.box.Tera t₀
      (by unfold Tower.TowerData.tIn; simpa using ht₀)
    (by unfold Tower.TowerData.tIn; exact hmono.trans ht₀)
  have hf0 : f t₀ = historyOf T T' k βnext Γ.box.Tera t₀ :=
    hadm.hist t₀ ⟨by linarith [hSF.tk_nonneg], le_rfl⟩
  have hCt₀ : C (T'.slow k t₀) = Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t₀) := by
    rw [hf0, hreads0.2.2.2]
    have := hCC (T'.slow k t₀) hs00 (by rw [hos]); rw [hos] at this; exact this
  have hlevpos : ∀ t ∈ Icc t₀ (t₀ + δ'), Γ.box.levFloor <
      level (frameOf T k βnext Γ.box.Tera) (f t) :=
    fun t ht ↦ hSF.level t₀ ⟨ht₀, le_rfl⟩ (f t) (hball t ht)
  let Cx : ℝ → ℝ := fun s ↦ if s ≤ T'.slow k t₀ then C s else
    Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s))
  have hCx_le : ∀ s, s ≤ T'.slow k t₀ → Cx s = C s := fun s hs ↦ by simp only [Cx, ite_eq_left hs]
  have hCx_gt : ∀ s, T'.slow k t₀ < s →
      Cx s = Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)) :=
    fun s hs ↦ by simp only [Cx, ite_eq_right (not_le.mpr hs)]
  have hCx_Icc : ∀ s ∈ Icc (T'.slow k t₀) s₀, Cx s =
      Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)) := by
    intro s hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hCx_le _ le_rfl, hCt₀, hos]
    · exact hCx_gt s h
  have hCf : ∀ t ∈ Icc t₀ (t₀ + δ'), Cx (T'.slow k t) =
      Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f t) := by
    intro t ht; rw [hCx_Icc _ ⟨hslow_mono _ _ ht.1, hslow_mono _ _ ht.2⟩, hos]
  let βx : ℝ → ℝ := fun s ↦ overTilt (T'.psi0 (k + 1)) (flatControl s) (Cx s)
  have hβ_old : ∀ s ∈ Icc 0 (T'.slow k t₀), βx s < 1 := by
    intro s hs
    change overTilt (T'.psi0 (k + 1)) (flatControl s) (Cx s) < 1
    rw [hCx_le s hs.2]; exact hb' s ⟨hs.1, lt_of_le_of_lt hs.2 hsv'gt⟩
  have hβ_new : ∀ t ∈ Ico t₀ (t₀ + δ'), βx (T'.slow k t) < 1 := by
    intro t ht
    have h := hnocross (by rw [hmanpd]; exact hB) (by linarith) t ht
    rw [hslowOf, hψpd, ← local_step_repack_man_crossed_aux_Cof_one] at h
    change overTilt (T'.psi0 (k + 1)) (flatControl (T'.slow k t)) (Cx (T'.slow k t)) < 1
    rw [hCf t ⟨ht.1, ht.2.le⟩]; exact h
  have hβ_lt : ∀ s ∈ Ico 0 s₀, βx s < 1 := by
    intro s hs
    rcases le_or_gt s (T'.slow k t₀) with h | h
    · exact hβ_old s ⟨hs.1, h⟩
    · have hlt' : T'.ofSlow k s < t₀ + δ' := by
        have : T'.ofSlow k s < T'.ofSlow k s₀ := by
          unfold Tower.TowerData.ofSlow; have := div_lt_div_of_pos_right hs.2 hϖ; linarith
        rwa [hos₀] at this
      have := hβ_new (T'.ofSlow k s) ⟨by have := hofSlow_mono _ _ h.le; rwa [hos] at this, hlt'⟩
      rwa [hso] at this
  have hβ_one : βx s₀ = 1 := by
    have h := heq1
    rw [hslowOf, hψpd, ← local_step_repack_man_crossed_aux_Cof_one] at h
    change overTilt (T'.psi0 (k + 1)) (flatControl s₀) (Cx s₀) = 1
    rw [hCf (t₀ + δ') ⟨by linarith, le_rfl⟩]; exact h
  have hβ_diff : DifferentiableWithinAt ℝ βx (Iic s₀) s₀ := by
    have hsub : Icc (T'.slow k t₀) s₀ ∈ 𝓝[Iic s₀] s₀ := Icc_mem_nhdsLE hs₀gt
    apply DifferentiableWithinAt.mono_of_mem_nhdsWithin _ hsub
    have hg : DifferentiableWithinAt ℝ (fun s ↦
        Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)) *
        Real.tan ((T'.psi0 (k + 1)) * flatStep s) / (T'.psi0 (k + 1))) (Icc
          (T'.slow k t₀) s₀) s₀ := by
      suffices hsuf : DifferentiableWithinAt ℝ (fun s ↦
          Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)) *
          Real.tan ((T'.psi0 (k + 1)) * flatStep s)) (Icc (T'.slow k t₀) s₀)
            s₀ from hsuf.div_const _
      have hof : DifferentiableWithinAt ℝ (T'.ofSlow k) (Icc (T'.slow k t₀) s₀) s₀ := by
        have : T'.ofSlow k = fun s ↦ ms + s / T'.varpiS k := funext fun s ↦ by
          unfold Tower.TowerData.ofSlow; rw [hms_def]
        rw [this]; fun_prop
      have hmaps : MapsTo (T'.ofSlow k) (Icc (T'.slow k t₀) s₀) (Icc t₀ (t₀ + δ')) := by
        intro s hs
        exact ⟨by have := hofSlow_mono _ _ hs.1; rwa [hos] at this,
            by have := hofSlow_mono _ _ hs.2; rwa [hos] at this⟩
      have hfd : DifferentiableWithinAt ℝ f (Icc t₀ (t₀ + δ')) (T'.ofSlow k s₀) := by
        rw [hos₀]; exact (hode (t₀ + δ') ⟨by linarith, le_rfl⟩).differentiableWithinAt
      have hcomp : DifferentiableWithinAt ℝ (fun s ↦ f (T'.ofSlow k s)) (Icc (T'.slow k t₀) s₀)
          s₀ := hfd.comp s₀ hof hmaps
      have hCofd : DifferentiableAt ℝ (fun z ↦
          Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) z) (f (T'.ofSlow k s₀)) := by
        refine (local_step_repack_man_atCross_aux_Cof_contDiffAt _ _ _ ?_).differentiableAt
            (by simp)
        rw [hos₀]; exact (hOK.lev.trans (hlevpos _ ⟨by linarith, le_rfl⟩)).ne'
      have h1 : DifferentiableWithinAt ℝ (fun s ↦
          Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) (f (T'.ofSlow k s)))
          (Icc (T'.slow k t₀) s₀) s₀ :=
        DifferentiableAt.comp_differentiableWithinAt (g := fun z ↦
          Cof (frameOf T k βnext Γ.box.Tera) (T'.psi0 (k + 1)) z)
          s₀ hCofd hcomp
      have htan : DifferentiableAt ℝ (fun s ↦ Real.tan ((T'.psi0 (k + 1)) * flatStep s)) s₀ := by
        have hH : DifferentiableAt ℝ flatStep s₀ :=
          (flatStep_contDiff.differentiable (by simp)).differentiableAt
        have hcos : Real.cos ((T'.psi0 (k + 1)) * flatStep s₀) ≠ 0 := by
          obtain ⟨hH0, hH1⟩ := flatRealizedControl_smooth_step_aux s₀
          have h1 : |(T'.psi0 (k + 1)) * flatStep s₀| < Real.pi / 2 := by cega
          exact (Real.cos_pos_of_mem_Ioo (abs_lt.mp h1)).ne'
        have hin : DifferentiableAt ℝ (fun s ↦ (T'.psi0 (k + 1)) * flatStep s) s₀ := hH.const_mul _
        have hc := DifferentiableAt.comp (g := Real.tan)
            (f := fun s ↦ (T'.psi0 (k + 1)) * flatStep s) s₀
          (Real.differentiableAt_tan.mpr hcos) hin
        exact hc
      exact h1.mul htan.differentiableWithinAt
    refine hg.congr (fun s hs ↦ ?_) ?_
    · change overTilt (T'.psi0 (k + 1)) (flatControl s) (Cx s) = _
      unfold overTilt flatControl; rw [hCx_Icc s hs]
    · change overTilt (T'.psi0 (k + 1)) (flatControl s₀) (Cx s₀) = _
      unfold overTilt flatControl; rw [hCx_Icc s₀ ⟨hs₀gt.le, le_rfl⟩]
  set σx := derivWithin βx (Iic s₀) s₀
  have hβ_der : HasDerivWithinAt βx σx (Iic s₀) s₀ := hβ_diff.hasDerivWithinAt
  let pex : ℝ → ℝ := fun s ↦
      (T'.psi0 (k + 1)) * flatRealizedControl (T'.psi0 (k + 1)) σx c.D s₀ Cx s
  let ψrx : ℝ → ℝ := fun t ↦ if t ≤ t₀ then ψref t else T''.ψ t - pex (T'.slow k t)
  have hpex_pre : ∀ s, s ≤ s₀ → pex s = (T'.psi0 (k + 1)) * flatStep s := by
    intro s hs
    change (T'.psi0 (k + 1)) * flatRealizedControl (T'.psi0 (k + 1)) σx c.D s₀ Cx s = _
    unfold flatRealizedControl flatControl; rw [ite_eq_left hs]
  have hms'' : T''.manStart (k + 1) = ms := hms''
  have hman : ∃ ψref'' pe'' C'' : ℝ → ℝ, ∃ SD'' : ℝ,
      ψref'' (T''.manStart (k + 1)) = T''.ψ (T''.manStart (k + 1)) ∧
      (∀ t' ∈ Icc (T''.manStart (k + 1)) (t₀ + δ'),
        HasDerivWithinAt ψref'' (-(T''.Strue k t')) (Icc (T''.manStart (k + 1)) (t₀ + δ')) t') ∧
      Tower.flatScheme.IsExcursion (T''.psi0 (k + 1)) c.D pe'' C'' SD'' ∧
      (∀ t' ∈ Icc (T''.manStart (k + 1)) (t₀ + δ'), C'' (T''.slow k t') = T''.childC k t' ∧
        T''.ψ t' = ψref'' t' + pe'' (T''.slow k t')) := by
    refine ⟨ψrx, pex, Cx, s₀ + c.D, ?_, ?_, ?_, ?_⟩
    · rw [hms'']
      change (if ms ≤ t₀ then ψref ms else T''.ψ ms - pex (T'.slow k ms)) = T''.ψ ms
      rw [ite_eq_left hB, hψold ms hB, h0]
    · rw [hms'']
      have hnew : ∀ t ∈ Icc t₀ (t₀ + δ'),
          HasDerivWithinAt (fun t ↦ T''.ψ t - pex (T'.slow k t)) (-(T''.Strue k t))
            (Icc t₀ (t₀ + δ')) t := by
        intro t ht
        have h1 : HasDerivWithinAt T''.ψ
            (Fψ (frameOf T k βnext Γ.box.Tera) κ Pr (lawU (frameOf T k βnext Γ.box.Tera) pd) f t)
            (Icc t₀ (t₀ + δ')) t := (hψder t ht).hasDerivWithinAt
        have hγ1 : HasDerivWithinAt (T'.slow k) (T'.varpiS k) (Icc t₀ (t₀ + δ')) t := by
          have : T'.slow k = fun u ↦ T'.varpiS k * (u - ms) := funext hslow_eq
          rw [this]
          have h := ((hasDerivAt_id t).sub_const ms).const_mul (T'.varpiS k)
          simp only [mul_one] at h
          exact h.hasDerivWithinAt
        have hH : HasDerivAt flatStep (deriv flatStep (T'.slow k t)) (T'.slow k t) :=
          (flatStep_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2' : HasDerivWithinAt (fun u ↦ (T'.psi0 (k + 1)) * flatStep (T'.slow k u))
            ((T'.psi0 (k + 1)) * (deriv flatStep (T'.slow k t) * T'.varpiS k))
              (Icc t₀ (t₀ + δ')) t :=
          (hH.comp_hasDerivWithinAt t hγ1).const_mul _
        have h2 : HasDerivWithinAt (fun u ↦ pex (T'.slow k u))
            ((T'.psi0 (k + 1)) * (deriv flatStep (T'.slow k t) * T'.varpiS k))
              (Icc t₀ (t₀ + δ')) t :=
          h2'.congr (fun u hu ↦ hpex_pre _ (hslow_mono _ _ hu.2)) (hpex_pre _ (hslow_mono _ _ ht.2))
        have hsle : T'.slow k t ≤ svOf pd := (hslow_mono _ _ ht.2).trans hsvOf_ge
        have hclampne : clampC (frameOf T k βnext Γ.box.Tera) pd (f t) ≠ 0 := by
          have : pd.Cfloor ≤ clampC (frameOf T k βnext Γ.box.Tera) pd (f t) := by
            unfold clampC
            rw [hCfl, hChi]
            exact le_min (le_max_right _ _) hOK.CC
          rw [hCfl] at this
          exact (hOK.C.trans_le this).ne'
        have hDne : pd.D ≠ 0 := by rw [hDpd]; exact hDpos.ne'
        have hψpd1 : 0 < pd.psi0 := by rw [hψpd]; exact hψpos
        have hψpd2 : pd.psi0 < Real.pi / 2 := by rw [hψpd]; exact hψlt
        have hdS := local_step_repack_man_atCross_aux_dPsiS_pre pd hψpd1 hψpd2 hsv hDne
            (s := T'.slow k t) hsle hclampne
        have hdC := local_step_repack_man_atCross_aux_dPsiC_pre pd hsle
            (clampC (frameOf T k βnext Γ.box.Tera) pd (f t))
        have hvalue : Fψ (frameOf T k βnext Γ.box.Tera) κ Pr
            (lawU (frameOf T k βnext Γ.box.Tera) pd) f t -
            (T'.psi0 (k + 1)) * (deriv flatStep (T'.slow k t) * T'.varpiS k) =
              -(T''.Strue k t) := by
          rw [hSnew t ht, neg_neg]
          unfold Fψ lawU
          rw [hslowOf, hdS, hdC, hϖpd, hψpd]
          ring
        exact (h1.sub h2).congr_deriv hvalue
      have hglue := glue_hasDerivWithinAt_Icc ψref (fun t ↦ T''.ψ t - pex (T'.slow k t)) ψrx
        (fun t ↦ -(T'.Strue k t)) (fun t ↦ -(T''.Strue k t)) hB
          (by linarith : t₀ ≤ t₀ + δ') hder hnew
        (by
          show ψref t₀ = T''.ψ t₀ - pex (T'.slow k t₀)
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
              local_step_repack_man_crossed_aux_Cof_one, ← Epsi]
          exact ((hgeo t' ⟨by linarith, ht'.2⟩).2.2.2).symm
      · change T''.ψ t' = (if t' ≤ t₀ then ψref t' else T''.ψ t' - pex (T'.slow k t')) +
            pex (T'.slow k t')
        split_ifs with hle
        · have hs0' :
              0 ≤ T'.slow k t' := by rw [hslow_eq]; exact mul_nonneg hϖ.le (by linarith [ht'.1])
          rw [hψold t' hle, hpex_pre _ ((hslow_mono _ _ hle).trans hs₀gt.le),
              ← hpe_pre _ hs0' (hslow_mono _ _ hle)]
          exact (hC t' ⟨ht'.1, hle⟩).2
        · ring
  have hreadx : ∀ s ∈ Icc 0 s₀, T''.childC k (T'.ofSlow k s) = Cx s := by
    intro s hs
    rcases le_or_gt s (T'.slow k t₀) with h | h
    · have hle : T'.ofSlow k s ≤ t₀ := by have := hofSlow_mono _ _ h; rwa [hos] at this
      rw [EchildC _ ⟨hlt.le.trans (hofSlow_ge s hs.1), hle⟩, ← hCC s hs.1 hle, hCx_le s h]
    · have hmem : T'.ofSlow k s ∈ Icc (T.t k) (t₀ + δ') :=
        ⟨hlt.le.trans (hofSlow_ge s hs.1), by have := hofSlow_mono _ _ hs.2; rwa [hos₀] at this⟩
      rw [(hgeo _ hmem).2.2.2, Epsi, ← local_step_repack_man_crossed_aux_Cof_one, hCx_gt s h]
  have hcrx : Crossed T'' k s₀ := by
    refine ⟨hs₀pos, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi, EofSlow, hreadx s ⟨hs.1, hs.2.le⟩]; exact hβ_lt s hs
    · rw [Epsi, EofSlow, hreadx s₀ ⟨hs₀pos.le, le_rfl⟩]; exact hβ_one
  refine ⟨T'', ⟨hagT, by rw [hP1]; exact hrun.2.1, by rw [hP1]; exact hrun.2.2.1, by linarith,
      by rw [hms'']; exact hlt,
    ?_, ?_, ?_, ?_, hψC'', ⟨hends.2.1, hends.1, hends.2.2⟩, hkc, fun _ ↦
      ⟨by rw [hP1, Efrak]; exact haP, hman⟩, hkin⟩,
    hBOK, hagree, Or.inr (Or.inr (Or.inl ⟨s₀, hcrx, by rw [EofSlow, hos₀]⟩))⟩
  · rw [EchildC _ ⟨le_rfl, ht₀⟩, Epsi]; exact hrun.2.2.2.2.2.1
  · intro hk' t' ht' hlt'
    rw [hms''] at hlt'
    rw [EchildC _ ⟨ht'.1, hlt'.le.trans hB⟩, Epsi]
    exact hrun.2.2.2.2.2.2.1 hk' t' ⟨ht'.1, hlt'.le.trans hB⟩ hlt'
  · intro _
    rw [hms'', EchildC _ hwin', Epsi]; exact hrun.2.2.2.2.2.2.2.1 hB
  · rw [hms'', min_eq_right (by linarith : ms ≤ t₀ + δ')]
    intro t' ht'
    have h9 := hrun.2.2.2.2.2.2.2.2.1
    rw [min_eq_right hB] at h9
    have h := h9 t' ht'
    have hψeq : ∀ u ∈ Icc (T.t k) ms, T''.ψ u = T'.ψ u := fun u hu ↦ hψold u (hu.2.trans hB)
    rw [hSold t' ⟨ht'.1, ht'.2.trans hB⟩]
    exact h.congr hψeq (hψeq t' ht')

/-- The local step. A solution of the tower equation with the stage law on `[t₀, t₀ + δ']`, with the
phase data consistent with the run, repacks as a partial run up to `t₀ + δ'` that agrees with the
old one up to `t₀`. The step has full length `η` or ends where the law changes phase. -/
theorem local_step_repack {κ : ℝ} {Pr : Profiles}
    (T T' : Tower.TowerData κ Pr) (k : ℕ)
    (βnext : ℝ) (c : Tower.ControlMember Tower.flatScheme) (Γ : StepConsts k) (t₀ η δ' : ℝ)
    (hδ : 0 < δ') (hδη : δ' ≤ η)
    (ht₀ : T.t k ≤ t₀) (hroom : t₀ + η ≤ Γ.box.Tera) (hrun : Tower.IsPartialRun T T' k c βnext t₀)
    (hB' : T'.BaseOK)
    (hSF : StepFacts T T' k βnext c t₀ Γ) (hfirst : t₀ = T.t k → T.SelfRun k) (pd : PhaseData)
    (hpd : pd.InBox Γ.box)
    (hsv : 1 ≤ svOf pd) (hcons : PhaseConsistent T' k c t₀ η Γ.box pd)
    (f : ℝ → E (frameOf T k βnext Γ.box.Tera))
    (hadm : Kit.VolterraAdm 0 t₀ (t₀ + δ') (historyOf T T' k βnext Γ.box.Tera)
      (Region (frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀) f)
    (hball : ∀ t ∈ Icc t₀ (t₀ + δ'), f t ∈ closedBall ((historyOf T T' k βnext Γ.box.Tera) t₀) Γ.r)
    (hode : ∀ t ∈ Icc t₀ (t₀ + δ'),
      HasDerivWithinAt f (G (frameOf T k βnext Γ.box.Tera) κ Pr
        (lawU (frameOf T k βnext Γ.box.Tera) pd) t f) (Icc t₀ (t₀ + δ')) t)
    (hψC : ContDiffOn ℝ ∞ (fun t ↦ (f t).1) (Icc 0 (t₀ + δ')))
    (hCdot : ∀ t ∈ Icc t₀ (t₀ + δ'), pd.tCross ≤ t →
      HasDerivWithinAt (fun t ↦ Cof (frameOf T k βnext Γ.box.Tera) pd.psi0 (f t))
        (Cdot (frameOf T k βnext Γ.box.Tera) pd.psi0 pd.levFloor (f t)
          (siteGrads (frameOf T k βnext Γ.box.Tera) κ Pr f t)) (Icc t₀ (t₀ + δ')) t)
    (hwin : t₀ < pd.manStart → ∀ t ∈ Ico t₀ (t₀ + δ'),
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t) <
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocross : pd.manStart ≤ t₀ → t₀ < pd.tCross → ∀ t ∈ Ico t₀ (t₀ + δ'),
      overTilt pd.psi0 (flatControl (slowOf pd t))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f t)) < 1)
    (hwinEnd : t₀ < pd.manStart →
      T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) ≤
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1))
    (hnocrossEnd : pd.manStart ≤ t₀ → t₀ < pd.tCross →
      overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
        (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) ≤ 1)
    (hend : δ' = η ∨
      (t₀ < pd.manStart ∧ T'.psi0 (k + 1) * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ')) =
        Tower.TowerData.entryXOf (k + 1) * T'.psi0 (k + 1)) ∨
      (pd.manStart ≤ t₀ ∧ t₀ < pd.tCross ∧
        overTilt pd.psi0 (flatControl (slowOf pd (t₀ + δ')))
          (pd.psi0 * Cof (frameOf T k βnext Γ.box.Tera) 1 (f (t₀ + δ'))) = 1) ∨
      (pd.tCross ≤ t₀ ∧ t₀ + δ' = pd.tCross + pd.D / pd.varpi)) :
    ∃ T'' : Tower.TowerData κ Pr, Tower.IsPartialRun T T'' k c βnext (t₀ + δ') ∧ T''.BaseOK ∧
    Tower.RunsAgreeUpTo T'' T' k t₀ ∧
      (δ' = η ∨ SwitchAt T'' k c (t₀ + δ')) := by
  by_cases hA : t₀ < T'.manStart (k + 1)
  · exact local_step_repack_window T T' k βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB' hSF pd hpd
        hsv hcons f hadm hball hode hψC hwin hwinEnd hend hA
  · push Not at hA
    by_cases hcr : ∃ sv : ℝ, Crossed T' k sv ∧ T'.ofSlow k sv ≤ t₀
    · exact local_step_repack_man_crossed T T' k βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB'
          hSF.toStepFactsCore (by rw [(hrun.1.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀)
          hfirst pd hpd hsv hcons f hadm hball hode hψC hCdot hwin hnocross hwinEnd
          hnocrossEnd hend hA hcr
    · push Not at hcr
      have hpdB : pd.manStart ≤ t₀ := (hcons.man_begun hA).trans_le hA
      have htc : t₀ < pd.tCross := by have := hcons.uncrossed hcr; linarith
      rcases (hnocrossEnd hpdB htc).lt_or_eq with hlt | heq
      · exact local_step_repack_man_pre T T' k βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB'
            hSF.toStepFactsCore (by rw [(hrun.1.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀)
            hfirst pd hpd hsv hcons f hadm hball hode hψC hCdot hwin hnocross hwinEnd hnocrossEnd
            hend hA hcr hlt
      · exact local_step_repack_man_atCross T T' k βnext c Γ t₀ η δ' hδ hδη ht₀ hroom hrun hB'
            hSF.toStepFactsCore (by rw [(hrun.1.times 1 hSF.hk).2]; exact hSF.manStart1.trans ht₀)
            hfirst pd hpd hsv hcons f hadm hball hode hψC hCdot hwin hnocross hwinEnd hnocrossEnd
            hend hA hcr heq

end Tower
end Evolution
end BoussinesqBlowup
