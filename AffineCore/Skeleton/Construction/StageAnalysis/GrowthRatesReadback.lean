/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import AffineCore.Framework.ODE.ElementaryBounds
import AffineCore.Skeleton.Framework.StageAux.ReadoutAlong
import Mathlib.Analysis.Calculus.Deriv.Prod

import AffineCore.Skeleton.Construction.StageAnalysis.GrowthRun
public import AffineCore.Skeleton.Construction.StageAnalysis.GrowthGoals

/-!
# The rate goal of Step G

We prove `GoalRates`, the rate part of Step G (`StageAnalysis.GrowthRates`): during growth the
logarithmic derivatives of `a` and `b` of the newest layer are each at most `kLogCoef 𝔰_m` and
together at most `2 kLogCoef εs Γ_m / L_m`. The bounds of
`AffineCore.Construction.StageAnalysis.GrowthRun` hold on the open window. `rates_Icc_of_standing`
extends them to one-sided derivatives on the closed window `[t_in, t']`.
-/

public section

noncomputable section
open Real Set Filter Topology
open scoped ContDiff

namespace AffineCore.Construction.StageAnalysis.GrowthRatesReadback

open AffineCore AffineCore.StageAnalysis AffineCore.Leaves AffineCore.Skeleton
open AffineCore.Skeleton.StageAux
open Protocol GrowthRun GrowthGoals

/-- On a subsingleton window every function has derivative `0` there, so the rate bounds hold for
any nonnegative caps. -/
private theorem rates_of_subsingleton {f g : ℝ → ℝ} {s : Set ℝ} (hs : s.Subsingleton) (t : ℝ)
    {ca cs : ℝ} (hca : 0 ≤ ca) (hcs : 0 ≤ cs) :
    ∃ da db : ℝ, HasDerivWithinAt f da s t ∧ HasDerivWithinAt g db s t ∧
      |da / f t| ≤ ca ∧ |db / g t| ≤ ca ∧ |da / f t| + |db / g t| ≤ cs := by
  have hd : ∀ u : ℝ → ℝ, HasDerivWithinAt u 0 s t := fun u ↦ by
    simpa using (HasFDerivWithinAt.of_subsingleton (f := u)
      (f' := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) (x := t) hs).hasDerivWithinAt
  refine ⟨0, 0, hd f, hd g, ?_, ?_, ?_⟩ <;> simp only [zero_div, abs_zero, add_zero] <;> assumption

/-- The caps of the closed-window rates: the recovered rates `raG`, `rbG` are at most
`kLogCoef 𝔰`, their sum is at most `2 kLogCoef εs Γ / L`, and both caps are nonnegative. -/
private theorem rates_Icc_caps (d : LeafData) (hst : GenStanding d) (lam : ℝ) :
    RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
      d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
    RecoverGTop.rbG d ≤
      d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
    RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
      2 * d.L.kLogCoef * d.epsS *
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
        logGain d.P d.N1 d.k (d.j + 1) ∧
    0 ≤ d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
    0 ≤ 2 * d.L.kLogCoef * d.epsS *
          (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
        logGain d.P d.N1 d.k (d.j + 1) := by
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  have hj := hst.one_le
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have hK0 : 0 ≤ d.L.kLogCoef := hst.hL.kLogCoef_pos.le
  have hcapA : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) ≤
      d.L.kLogCoef * frakS d.P d.N1 d.k R (d.j + 1) := by
    rcases Nat.lt_or_ge d.j 2 with h1 | h2
    · rw [RecoverGTop.raG_eq_zero_of_j_lt_two d h1, hR, frakS_eq_zero d lam (by omega), mul_zero]
    · rw [hR, frakS_eq_frakSG d lam h2]; exact RecoverGTop.raG_le_kLogCoef_frak d hst hv
  have hcapB : RecoverGTop.rbG d ≤ d.L.kLogCoef * frakS d.P d.N1 d.k R (d.j + 1) := by
    rcases Nat.lt_or_ge d.j 2 with h1 | h2
    · rw [RecoverGTop.rbG_eq_zero_of_j_lt_two d h1, hR, frakS_eq_zero d lam (by omega), mul_zero]
    · rw [hR, frakS_eq_frakSG d lam h2]; exact RecoverGTop.rbG_le_kLogCoef d hst hv
  have hcapS : RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) + RecoverGTop.rbG d ≤
      2 * d.L.kLogCoef * d.epsS * R.Gam d.P d.N1 d.k (d.j + 1) / logGain d.P d.N1 d.k
        (d.j + 1) := by
    rw [hR, ← GamTopG_eq_rec d lam, ← LTopG_eq_rec d]; exact RecoverGTop.raG_add_rbG_le d hst hv
  have hfr0 : 0 ≤ d.L.kLogCoef * frakS d.P d.N1 d.k R (d.j + 1) := by
    rcases Nat.lt_or_ge d.j 2 with h1 | h2
    · rw [hR, frakS_eq_zero d lam (by omega), mul_zero]
    · rw [hR, frakS_eq_frakSG d lam h2]; exact mul_nonneg hK0 (RecoverGTop.frakSG_pos d hst).le
  have hΓ : 0 < R.Gam d.P d.N1 d.k (d.j + 1) := by
    rw [hR, ← GamTopG_eq_rec d lam]
    exact (show 0 < (Protocol.readout d.W d.P d.N1 d.k).Gam d.P d.N1 d.k
        (d.j + 1) from hst.sched.Gam_pos)
  have hLg : 0 < logGain d.P d.N1 d.k (d.j + 1) := by
    rw [← LTopG_eq_rec d]; exact lt_of_lt_of_le zero_lt_one (RecoverGTop.one_le_LTopG d hst)
  have hεs := hst.hεs
  have hsum0 : 0 ≤ 2 * d.L.kLogCoef * d.epsS * R.Gam d.P d.N1 d.k (d.j + 1) / logGain d.P d.N1 d.k
      (d.j + 1) := by
    positivity
  exact ⟨hcapA, hcapB, hcapS, hfr0, hsum0⟩

/-- Rates on the closed window: for a member of the kick family under the bootstrap boxes and the
growth control up to `t'`, at every `t ∈ [t_in, t']` the coefficients `a` and `b` have one-sided
derivatives `da`, `db` with `|da / a|` and `|db / b|` at most `kLogCoef 𝔰` and their sum at most
`2 kLogCoef εs Γ / L`. -/
private theorem rates_Icc_of_standing (d : LeafData) (hst : GenStanding d)
    (hC : StageSetup.StageConclusions d.pd.pr d.pd.th (su d) ((recordOf d).runData d.pd d.j))
    {lam : ℝ} (hl : lam ∈ Icc 0 (su d).inp.lamMax) {t' : ℝ}
    (hBJ : BootBJ d.W (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hB : BootB d.W d.P d.eps d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) t')
    (hctrl : ∀ t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t',
      (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).psidot t =
        (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).feedback d.P d.N1 d.k d.j t)
    {t : ℝ} (ht : t ∈ Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') :
    ∃ da db : ℝ,
      HasDerivWithinAt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef
        d.P d.N1 d.k (d.j + 1)) da
        (Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') t ∧
      HasDerivWithinAt ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1)) db
        (Icc ((familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).tIn (d.j + 1)) t') t ∧
      |da / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t| ≤
        d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
      |db / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t| ≤
        d.L.kLogCoef * frakS d.P d.N1 d.k (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam) (d.j + 1) ∧
      |da / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).acoef d.P d.N1 d.k (d.j + 1) t| +
          |db / (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).bcoef d.P d.N1 (d.j + 1) t| ≤
        2 * d.L.kLogCoef * d.epsS *
            (familyReadout d.W d.P d.N1 d.k (d.j + 1) lam).Gam d.P d.N1 d.k (d.j + 1) /
          logGain d.P d.N1 d.k (d.j + 1) := by
  obtain ⟨hcapA, hcapB, hcapS, hfr0, hsum0⟩ := rates_Icc_caps d hst lam
  set R := familyReadout d.W d.P d.N1 d.k (d.j + 1) lam with hR
  have hj := hst.one_le
  have hth := hst.thNonneg
  have hv := RecoverGTop.growthValues_ofLetters d hst.hcGeq
  have H := regularInputs_top d hst
  have ht' := window_of_bootB_J d hBJ
  have htimes := Bridge.stage_times_eq d.pd d.j
  have htin : R.tIn (d.j + 1) = (su d).tin := famR_tIn d lam
  rcases lt_or_ge (su d).tin t' with hlt | hge
  swap
  · exact rates_of_subsingleton (by rw [htin]; exact Set.subsingleton_Icc_of_ge hge)
      t hfr0 hsum0
  have hctrl' : ∀ s ∈ Icc (Readout.tIn d.pd d.j) t', R.psidot s =
      R.feedback d.P d.N1 d.k d.j s := by
    grind
  have heq := family_eqOn_virtualGrowth_of_control d hst hC hl ht' hB hctrl'
  have ht'b : t' ≤ (su d).tb d.pd.pr d.pd.th := htimes.2.2.2.1 ▸ ht'.2
  have hc : t' ∈ Icc (su d).tin (su d).thor := ⟨hlt.le, ht'b.trans hC.tb_le_thor⟩
  have hx := growth_solvesOn d hC hc
  have hx0 := growth_tin d
  have hrec : ∀ s ∈ Icc (su d).tin t',
      ((recordOf d).gBoxes d.pd d.j).InRecovered ((su d).virtualGrowth d.pd.pr d.pd.th s) :=
    fun s hs ↦ growth_inRecovered d hC s ⟨hs.1, hs.2.trans hc.2⟩
  have hass := fun s hs ↦ RecoverGTop.gAssumed_of_gRecovered d hst (hrec s hs)
  have hF := fun s hs ↦ RecoverGTop.growthRecAt_of_recovered d hst (hrec s hs)
  have hcb := RecoverGTop.chartBudgetG_of_standing d hst
  have hI : Icc (R.tIn (d.j + 1)) t' = Icc (su d).tin t' := by rw [htin]
  have htI : t ∈ Icc (su d).tin t' := hI ▸ ht
  have hintA0 : ∀ s ∈ Ioo (su d).tin t',
      |deriv (fun r ↦ Readings.acoef d.pd.pr.eta (su d).P r ((su d).virtualGrowth d.pd.pr d.pd.th r)
        (Fin.last d.j)) s| ≤ RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) *
        Readings.acoef d.pd.pr.eta (su d).P s ((su d).virtualGrowth d.pd.pr d.pd.th s)
          (Fin.last d.j) :=
    fun s hs ↦ RecoverGTop.acoef_rate_of d hst hv ⟨hx, hx0, hass⟩ hF hs
      (RecoverGOldRates.oldLayerRates_of d hst hcb ⟨hx, hx0, hass⟩ s hs)
  have hintB0 : ∀ s ∈ Ioo (su d).tin t',
      |deriv (fun r ↦ Readings.bcoef (su d).P
          ((su d).virtualGrowth d.pd.pr d.pd.th r) (Fin.last d.j)) s| ≤
        RecoverGTop.rbG d * Readings.bcoef (su d).P ((su d).virtualGrowth d.pd.pr d.pd.th s)
          (Fin.last d.j) :=
    fun s hs ↦ RecoverGTop.bcoef_rate_of d hst hv ⟨hx, hx0, hass⟩ hF s hs
  generalize hxg : (su d).virtualGrowth d.pd.pr d.pd.th = x at hx heq hintA0 hintB0
  set A : ℝ × StageState (d.j + 1) → ℝ :=
    fun p ↦ Readings.acoef d.pd.pr.eta (su d).P p.1 p.2 (Fin.last d.j)
  set Bf : ℝ × StageState (d.j + 1) → ℝ := fun p ↦ Readings.bcoef (su d).P p.2 (Fin.last d.j)
  set y : ℝ → ℝ × StageState (d.j + 1) := fun s ↦ (s, x s)
  have hopen : IsOpen (Regularity.W (su d).P d.pd.th) := isOpen_univ.prod (StageSetup.isOpen_U H)
  have hyW : ∀ s ∈ Icc (su d).tin t', y s ∈ Regularity.W (su d).P d.pd.th :=
    fun s hs ↦ Regularity.mem_W.2 (hx.mem s hs)
  have hA : ContDiffOn ℝ ∞ A (Regularity.W (su d).P d.pd.th) :=
    Regularity.contDiffOn_acoef (P := (su d).P) hth H.profiles.eta_smooth H.freq (Fin.last d.j)
  have hBc : ContDiffOn ℝ ∞ Bf (Regularity.W (su d).P d.pd.th) :=
    Regularity.contDiffOn_bcoef (P := (su d).P) hth (Fin.last d.j)
  have hFcont : ContinuousOn (fun p : ℝ × StageState (d.j + 1) ↦
      StageField.growthField d.pd.pr (su d).P p.1 p.2)
      (Icc (su d).tin t' ×ˢ (su d).U d.pd.th) :=
    (StageSetup.smooth_growthField H).continuousOn.mono (Set.prod_mono (subset_univ _) subset_rfl)
  have hxw : ∀ s ∈ Icc (su d).tin t',
      HasDerivWithinAt x (StageField.growthField d.pd.pr (su d).P s (x s)) (Icc (su d).tin t') s :=
    hx.hasDerivWithinAt_Icc hFcont
  have hycont : ContinuousOn y (Icc (su d).tin t') := continuousOn_id.prodMk hx.continuousOn
  have hyw : ∀ s ∈ Icc (su d).tin t',
      HasDerivWithinAt y ((1 : ℝ), StageField.growthField d.pd.pr (su d).P s (x s))
      (Icc (su d).tin t') s :=
    fun s hs ↦ (hasDerivWithinAt_id s _).prodMk (hxw s hs)
  set daF : ℝ → ℝ := fun s ↦
      (fderiv ℝ A (y s)) ((1 : ℝ), StageField.growthField d.pd.pr (su d).P s (x s))
  set dbF : ℝ → ℝ := fun s ↦
      (fderiv ℝ Bf (y s)) ((1 : ℝ), StageField.growthField d.pd.pr (su d).P s (x s))
  have hfa : ∀ s ∈ Icc (su d).tin t', HasDerivWithinAt (A ∘ y) (daF s) (Icc (su d).tin t') s := by
    intro s hs
    have hd : HasFDerivAt A (fderiv ℝ A (y s)) (y s) :=
      ((hA.contDiffAt (hopen.mem_nhds (hyW s hs))).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivWithinAt s (hyw s hs)
  have hfb : ∀ s ∈ Icc (su d).tin t', HasDerivWithinAt (Bf ∘ y) (dbF s) (Icc (su d).tin t') s := by
    intro s hs
    have hd : HasFDerivAt Bf (fderiv ℝ Bf (y s)) (y s) :=
      ((hBc.contDiffAt (hopen.mem_nhds (hyW s hs))).differentiableAt (by simp)).hasFDerivAt
    exact hd.comp_hasDerivWithinAt s (hyw s hs)
  have hmaps : MapsTo y (Icc (su d).tin t') (Regularity.W (su d).P d.pd.th) := hyW
  have hvcont : ContinuousOn (fun s ↦ ((1 : ℝ), StageField.growthField d.pd.pr (su d).P s (x s)))
      (Icc (su d).tin t') := by
    refine continuousOn_const.prodMk ?_
    have hm2 : MapsTo y (Icc (su d).tin t') (Icc (su d).tin t' ×ˢ (su d).U d.pd.th) :=
      fun s hs ↦ ⟨hs, hx.mem s hs⟩
    have h := hFcont.comp hycont hm2
    exact h.congr (fun s _ ↦ rfl)
  have hdaFcont : ContinuousOn daF (Icc (su d).tin t') :=
    ((hA.continuousOn_fderiv_of_isOpen hopen (by simp)).comp hycont hmaps).clm_apply hvcont
  have hdbFcont : ContinuousOn dbF (Icc (su d).tin t') :=
    ((hBc.continuousOn_fderiv_of_isOpen hopen (by simp)).comp hycont hmaps).clm_apply hvcont
  have hfacont : ContinuousOn (A ∘ y) (Icc (su d).tin t') := hA.continuousOn.comp hycont hmaps
  have hfbcont : ContinuousOn (Bf ∘ y) (Icc (su d).tin t') := hBc.continuousOn.comp hycont hmaps
  have hintA : ∀ s ∈ Ioo (su d).tin t',
      |daF s| ≤ RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) * (A ∘ y) s := by
    intro s hs
    have h := hintA0 s hs
    have hder : deriv (A ∘ y) s = daF s :=
      ((hfa s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have e : (fun r ↦ Readings.acoef d.pd.pr.eta (su d).P r (x r) (Fin.last d.j)) = A ∘ y := rfl
    rw [e, hder] at h
    exact h
  have hintB : ∀ s ∈ Ioo (su d).tin t', |dbF s| ≤ RecoverGTop.rbG d * (Bf ∘ y) s := by
    intro s hs
    have h := hintB0 s hs
    have hder : deriv (Bf ∘ y) s = dbF s :=
      ((hfb s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv
    have e : (fun r ↦ Readings.bcoef (su d).P (x r) (Fin.last d.j)) = Bf ∘ y := rfl
    rw [e, hder] at h
    exact h
  have hallA : ∀ s ∈ Icc (su d).tin t',
      |daF s| ≤ RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) * (A ∘ y) s :=
    ODE.le_on_Icc_of_Ioo hlt
      (continuous_abs.comp_continuousOn hdaFcont) (continuousOn_const.mul hfacont) hintA
  have hallB : ∀ s ∈ Icc (su d).tin t', |dbF s| ≤ RecoverGTop.rbG d * (Bf ∘ y) s :=
    ODE.le_on_Icc_of_Ioo hlt
      (continuous_abs.comp_continuousOn hdbFcont) (continuousOn_const.mul hfbcont) hintB
  have hwin : ∀ s ∈ Icc (su d).tin t', Readout.tIn d.pd d.j ≤ s ∧ s ≤ Readout.tB d.pd d.j :=
    fun s hs ↦ ⟨by rw [htimes.1]; exact hs.1, hs.2.trans ht'.2⟩
  have hxs : ∀ s ∈ Icc (su d).tin t', (su d).family d.pd.pr d.pd.th lam s = x s := fun s hs ↦ heq hs
  have eqa : ∀ s ∈ Icc (su d).tin t', R.acoef d.P d.N1 d.k (d.j + 1) s = (A ∘ y) s := by
    intro s hs
    have e := ReadoutAlong.familyReadout_acoef_eq d.W d.P d.N1 d.k lam (hwin s hs) (Fin.last d.j)
      (charts_of_bootB d hB ⟨(hwin s hs).1, hs.2⟩)
    rw [Fin.val_last] at e
    rw [hR, e]
    change _ = Readings.acoef d.pd.pr.eta (su d).P s (x s) (Fin.last d.j)
    rw [← hxs s hs]; rfl
  have eqb : ∀ s ∈ Icc (su d).tin t', R.bcoef d.P d.N1 (d.j + 1) s = (Bf ∘ y) s := by
    intro s hs
    have e := ReadoutAlong.familyReadout_bcoef_eq d.W d.P d.N1 d.k lam (hwin s hs) (Fin.last d.j)
    rw [Fin.val_last] at e
    rw [hR, e]
    change _ = Readings.bcoef (su d).P (x s) (Fin.last d.j)
    rw [← hxs s hs]; rfl
  obtain ⟨hapos, hbpos⟩ := coeff_pos_of_standing d hst hC hl hBJ hB hctrl ht
  simp only [← hR] at hapos hbpos
  have hDa : HasDerivWithinAt (R.acoef d.P d.N1 d.k (d.j + 1)) (daF t)
      (Icc (R.tIn (d.j + 1)) t') t := by
    rw [hI]; exact (hfa t htI).congr (fun s hs ↦ eqa s hs) (eqa t htI)
  have hDb : HasDerivWithinAt (R.bcoef d.P d.N1 (d.j + 1)) (dbF t)
      (Icc (R.tIn (d.j + 1)) t') t := by
    rw [hI]; exact (hfb t htI).congr (fun s hs ↦ eqb s hs) (eqb t htI)
  have ra : |daF t / R.acoef d.P d.N1 d.k (d.j + 1) t| ≤
      RecoverGTop.raG d (RecoverGOldRates.alphaCapG d) := by
    rw [abs_div, abs_of_pos hapos, div_le_iff₀ hapos, eqa t htI]; exact hallA t htI
  have rb : |dbF t / R.bcoef d.P d.N1 (d.j + 1) t| ≤ RecoverGTop.rbG d := by
    rw [abs_div, abs_of_pos hbpos, div_le_iff₀ hbpos, eqb t htI]; exact hallB t htI
  exact ⟨daF t, dbF t, hDa, hDb, ra.trans hcapA, rb.trans hcapB, (add_le_add ra rb).trans hcapS⟩

/-- The rate goal for every datum in standing with its stage conclusions. -/
theorem goalRates_of_standing (d : LeafData) (hst : GenStanding d) (hC : Concl d) :
    GoalRates d := by
  intro lam hl t' _ hBJ _ hB hctrl t ht
  have hl' : lam ∈ Icc 0 (su d).inp.lamMax := by
    have e := lamDom_eq d
    simpa [lamDom, e] using hl
  exact rates_Icc_of_standing d hst hC hl' hBJ hB hctrl ht

end AffineCore.Construction.StageAnalysis.GrowthRatesReadback
