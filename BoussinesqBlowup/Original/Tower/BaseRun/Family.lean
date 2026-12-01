/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Evolution.MemberRuns
import BoussinesqBlowup.Original.StageStep.StepRecords.Suppliers
import BoussinesqBlowup.Original.StageStep.NextStage.ChildLayer.Hypotheses
import BoussinesqBlowup.Original.StageStep.NextStage.StageFamily
import BoussinesqBlowup.Original.Tower.BaseRun.Drive.Estimates

public import BoussinesqBlowup.Original.Tower.BaseRun.Family.StepFacts

/-!
# The family of base runs

Every landed base run extends a little past its end with its records intact (`base_extend`), and
the landing function of a family of base runs agreeing before the manoeuvre is continuous on
`[0.2, 1.60]` (`base_landing_continuous`). Together they make the base runs a family of runs, one
for every hump length (`base_family`). The step facts of the base stage (`base_stepFacts`) are in
`BoussinesqBlowup.Tower.BaseRun.Family.StepFacts`.
-/

public section

noncomputable section
open Real Set MeasureTheory Metric
open scoped ContDiff Topology
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- A partial base run has the slow rate of `T₀`, which is positive. -/
private theorem base_extend_aux_g_varpi {κ : ℝ} {Pr : Profiles} (T₀ T' : TowerData κ Pr)
    (hB₀ : T₀.BaseOK)
    (c : ControlMember flatScheme) (t₁ : ℝ)
    (hst₀ : (T₀.P 1).steer = T₀.steerSched 1)
    (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁) (hms : T'.manStart 1 ≤ t₁) :
    T'.varpiS 0 = T₀.varpiS 0 ∧ 0 < T₀.varpiS 0 := by
  have hbase : T'.base = T₀.base := (stepFacts_suppliers_aux_pr_agrees hrun).base
  have hκA : κ * T₀.base.A0 = 1e5 := hB₀.normalisation
  have hst' : (T'.P 1).steer = T₀.steerSched 1 := stepFacts_suppliers_aux_pr_steer hrun
  have hap' : (T'.P 1).aPrev = κ * T₀.base.A0 := by
    rw [((stepFacts_suppliers_aux_pr_man hrun) hms).1]; unfold TowerData.frakAman;
        rw [chain_drive_man_budget_aux_Agrad0, hbase]
  have hap₀ : (T₀.P 1).aPrev = κ * T₀.base.A0 := hB₀.units1
  have hsched : T₀.steerSched 1 = 0.45 / Real.sqrt 2 := by
    unfold TowerData.steerSched Schedule.steerR; simp
  have e' : T'.varpiS 0 = T₀.steerSched 1 * (κ * T₀.base.A0) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κ * T₀.base.A0) := by
    unfold TowerData.varpiS TowerData.psi0 LayerParams.psi0
    rw [hst', hap', chain_drive_man_budget_aux_Agrad0, hbase]
  have e₀ : T₀.varpiS 0 = T₀.steerSched 1 * (κ * T₀.base.A0) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κ * T₀.base.A0) := by
    unfold TowerData.varpiS TowerData.psi0 LayerParams.psi0
    rw [hst₀, hap₀, chain_drive_man_budget_aux_Agrad0]
  refine ⟨e'.trans e₀.symm, ?_⟩
  rw [e₀, hsched, hκA]
  positivity

/-- Agreement of base runs up to a time is transitive along a longer agreement. -/
private theorem base_extend_aux_g_agree_trans {κ : ℝ} {Pr : Profiles} (T₀ T₁ T₂ : TowerData κ Pr)
    (c : ControlMember flatScheme) (t₂ τ τ' : ℝ)
    (h₂ : IsPartialRun T₀ T₂ 0 c (1 / 80) t₂)
    (hττ' : τ ≤ τ') (hag₁ : RunsAgreeUpTo T₀ T₁ 0 τ) (hag₂ : RunsAgreeUpTo T₂ T₁ 0 τ') :
    RunsAgreeUpTo T₀ T₂ 0 τ := by
  obtain ⟨aψ, af, aX, ams⟩ := hag₁
  obtain ⟨bψ, bf, bX, bms⟩ := hag₂
  have htIn : ∀ m, m ≤ 1 → T₂.tIn m = T₀.tIn m := by
    intro m hm; unfold TowerData.tIn;
        rw [((stepFacts_suppliers_aux_pr_agrees h₂).times (m - 1) (by omega)).1]
  refine ⟨fun t' ht' ↦ (aψ t' ht').trans (bψ t' (ht'.trans hττ')).symm, fun m hm t' ht' x ↦ ?_,
    fun m hm1 hm2 t' ht' ↦ ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩, fun h ↦ ?_⟩
  · obtain ⟨a1, a2, a3⟩ := af m hm t' ht' x
    have ht'' : t' ∈ Icc (T₂.tIn m) τ' := by rw [htIn m (by omega)]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    obtain ⟨b1, b2, b3⟩ := bf m hm t' ht'' x
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  · have ht'' : t' ∈ Icc (T₂.tIn m) τ' := by rw [htIn m hm2]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    exact ((aX m hm1 hm2 t' ht').1 x).trans ((bX m hm1 hm2 t' ht'').1 x).symm
  · have ht'' : t' ∈ Icc (T₂.tIn m) τ' := by rw [htIn m hm2]; exact ⟨ht'.1, ht'.2.trans hττ'⟩
    have hs'' : s ∈ Icc (T₂.tIn m) τ' := by rw [htIn m hm2]; exact ⟨hs.1, hs.2.trans hττ'⟩
    obtain ⟨a1, a2⟩ := (aX m hm1 hm2 t' ht').2 s hs
    obtain ⟨b1, b2⟩ := (bX m hm1 hm2 t' ht'').2 s hs''
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  · rcases h with h | h
    · have e1 := ams (Or.inl h)
      have e2 := bms (Or.inr (by rw [← e1]; exact h.trans hττ'))
      exact e1.trans e2.symm
    · have e2 := bms (Or.inl (h.trans hττ'))
      have e1 := ams (Or.inr (by rw [← e2]; exact h))
      exact e1.trans e2.symm

/-- Every tower agrees with itself up to any time. -/
private theorem base_extend_aux_g_agree_refl {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr)
    (k : ℕ) (τ : ℝ) :
    RunsAgreeUpTo T T k τ :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ _ _ ↦
    ⟨fun _ ↦ rfl, fun _ _ ↦ ⟨rfl, rfl⟩⟩, fun _ ↦ rfl⟩

/-- The slow time of the base stage in closed form. -/
theorem base_extend_aux_g_slow_eq {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (u : ℝ) :
    T.slow 0 u = T.varpiS 0 * (u - T.manStart 1) := by
  rfl

/-- The assembly step of `base_extend`: a landed base run extends a little past `t 1` as a partial
run with a smooth stirrer following the window law and with its drive records. -/
private theorem base_extend_aux_g_assemble {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ T' : TowerData κ Pr) (hB₀ : T₀.BaseOK) (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1)
    (c : ControlMember flatScheme) (hst₀ : (T₀.P 1).steer = T₀.steerSched 1)
    (t₁ : ℝ) (hrun : IsPartialRun T₀ T' 0 c (1 / 80) t₁) (hB : T'.BaseOK)
    (hms₁ : T₀.manStart 1 ≤ t₁)
    (hag₀ : RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1))
    (hclk : ∃ t₀ ∈ Icc (T₀.manStart 1) t₁, t₁ - t₀ ≤ (1 / 20) / T₀.varpiS 0 ∧
      ∀ sv, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₀ ≤ sv + c.D)
    (sv : ℝ) (hsv : Evolution.Tower.Crossed T' 0 sv) (hland : T'.ofSlow 0 (sv + c.D) < t₁) :
    ∃ Tf : TowerData κ Pr, T₀.IsStageRun flatScheme Tf 0 c (1 / 80) ∧ Tf.BaseOK ∧
    Tf.base = T₀.base ∧
      RunsAgreeUpTo T₀ Tf 0 (T₀.manStart 1) ∧
      ∃ ε > 0, IsPartialRun T₀ Tf 0 c (1 / 80) (Tf.t 1 + ε) ∧
      ContDiffOn ℝ ∞ Tf.ψ (Icc 0 (Tf.t 1 + ε)) ∧
        (∀ t' ∈ Icc (Tf.t 1) (Tf.t 1 + ε),
          HasDerivWithinAt Tf.ψ (-(Tf.Strue 1 t')) (Icc (Tf.t 1) (Tf.t 1 + ε)) t') ∧
        BaseDrive T₀ Tf (Tf.t 1 + ε) := by
  have hmono' : MonotoneOn T₀.t {i | i ≤ 0} := by norm_num
  have hms₀ : 0 < T₀.manStart 1 := by
    rw [hB₀.manStart1]
    exact div_pos T₀.base.firstFreeLength_pos
        (Real.sqrt_pos.mpr (by rw [hB₀.normalisation]; norm_num))
  have hmsEq : T'.manStart 1 = T₀.manStart 1 := (hag₀.2.2.2 (Or.inl le_rfl)).symm
  have hDpos : 0 < c.D := c.pos
  obtain ⟨Eϖ, hϖ₀⟩ := base_extend_aux_g_varpi T₀ T' hB₀ c t₁ hst₀ hrun (by rw [hmsEq]; exact hms₁)
  have hϖ : 0 < T'.varpiS 0 := by rw [Eϖ]; exact hϖ₀
  set tD := T'.ofSlow 0 (sv + c.D) with htD
  set Λ := Real.log (T'.growth 1 tD)
  have hofSlow_ge : ∀ s, 0 ≤ s → T'.manStart 1 ≤ T'.ofSlow 0 s := by
    intro s hs; unfold TowerData.ofSlow; have := div_nonneg hs hϖ.le; linarith
  have hms_tD : T'.manStart 1 ≤ tD := hofSlow_ge _ (by linarith [hsv.1])
  have hms_lt_tD : T'.manStart 1 < tD := by
    rw [htD]; unfold TowerData.ofSlow; have :=
      div_pos (show 0 < sv + c.D by linarith [hsv.1]) hϖ; linarith
  obtain ⟨Tf, hrunf, hBf, Eψ, Emsf, Epsi0, EchildC, EvarpiS, Eslow, EofSlow, Et, Edsel, EΛ, Egrowth,
      EX, EPhi, ERhat, Efields⟩ :=
    stageSystem_extend_aux_relabel_run T₀ T' 0 c (1 / 80) t₁ tD Λ hrun hB
  have Ems : Tf.manStart 1 = T'.manStart 1 := by rw [Emsf]
  have hagf : RunsAgreeUpTo T₀ Tf 0 (T₀.manStart 1) := by
    obtain ⟨aψ, af, aX, ams⟩ := hag₀
    refine ⟨fun t' ht' ↦ by rw [Eψ]; exact aψ t' ht', fun m hm t' ht' x ↦ ?_, fun m hm1 hm2 t' ht' ↦
        ⟨fun x ↦ ?_, fun s hs ↦ ?_⟩,
      fun h ↦ ?_⟩
    · obtain ⟨e1, e2, e3⟩ := Efields m hm
      rw [e1, e2, e3]; exact af m hm t' ht' x
    · rw [EX]; exact (aX m hm1 hm2 t' ht').1 x
    · rw [EPhi, ERhat]; exact (aX m hm1 hm2 t' ht').2 s hs
    · rw [Ems]; exact ams (by rcases h with h | h; exacts [Or.inl h, Or.inr (by rwa [Ems] at h)])
  obtain ⟨t₀, _, hcap, hnl0⟩ := hclk
  set ε := (t₁ - tD) / 2 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  have htDε : tD + ε < t₁ := by rw [hε]; linarith
  have hdiffAt : ∀ u, T'.manStart 1 ≤ u → u < t₁ → DifferentiableAt ℝ Tf.ψ u := fun u hu hut ↦
    ((stepFacts_along_aux_pr_smooth hrunf).differentiableOn (by simp)).differentiableAt
      (Icc_mem_nhds (by rw [hmsEq] at hu; linarith) hut)
  have hrunf' : IsPartialRun T₀ Tf 0 c (1 / 80) (tD + ε) :=
    Evolution.Tower.isPartialRun_restrict T₀ Tf 0 c (1 / 80) t₁ (tD + ε) hrunf hmono'
      ⟨by rw [hB₀.t_zero]; linarith, htDε.le⟩ (hdiffAt _ (by linarith) htDε)
  have hrunfD : IsPartialRun T₀ Tf 0 c (1 / 80) tD :=
    Evolution.Tower.isPartialRun_restrict T₀ Tf 0 c (1 / 80) t₁ tD hrunf hmono'
      ⟨by rw [hB₀.t_zero]; linarith, hland.le⟩
      (hdiffAt _ hms_tD hland)
  have hovf : ∀ sv' : ℝ, Evolution.Tower.Crossed Tf 0 sv' → Tf.slow 0 (tD + ε) ≤
      sv' + c.D + 1 / 20 := by
    intro sv' hcr'
    have hcrT : Evolution.Tower.Crossed T' 0 sv' := by
      obtain ⟨h0, hb', ha⟩ := hcr'
      refine ⟨h0, fun s hs ↦ ?_, ?_⟩
      · have := hb' s hs; rwa [Epsi0, EofSlow, EchildC] at this
      · rwa [Epsi0, EofSlow, EchildC] at ha
    have h1 := hnl0 sv' hcrT
    have h2 : T'.slow 0 (tD + ε) ≤ T'.slow 0 t₁ := by
      rw [base_extend_aux_g_slow_eq, base_extend_aux_g_slow_eq]; exact mul_le_mul_of_nonneg_left
          (by linarith) hϖ.le
    have h3 : T'.slow 0 t₁ = T'.slow 0 t₀ + T'.varpiS 0 * (t₁ - t₀) := by
      rw [base_extend_aux_g_slow_eq, base_extend_aux_g_slow_eq]; ring
    have h4 : T'.varpiS 0 * (t₁ - t₀) ≤ 1 / 20 := by
      rw [Eϖ]
      calc T₀.varpiS 0 * (t₁ - t₀) ≤
            T₀.varpiS 0 * ((1 / 20) / T₀.varpiS 0) := mul_le_mul_of_nonneg_left hcap hϖ₀.le
        _ = 1 / 20 := mul_div_cancel₀ _ hϖ₀.ne'
    rw [Eslow]; linarith
  have hdrive : BaseDrive T₀ Tf (tD + ε) :=
    base_drive hW T₀ Tf hB₀ hψ₀ hb c (tD + ε) hrunf' hBf (by rw [← hmsEq]; linarith) hagf hfw₀ hovf
  have hsvf : Evolution.Tower.Crossed Tf 0 sv := by
    refine ⟨hsv.1, fun s hs ↦ ?_, ?_⟩
    · rw [Epsi0, EchildC, EofSlow]; exact hsv.2.1 s hs
    · rw [Epsi0, EchildC, EofSlow]; exact hsv.2.2
  have hϖf : 0 < Tf.varpiS 0 := by rw [EvarpiS]; exact hϖ
  obtain ⟨ψref, h0, hder, hexc⟩ :=
    stageSystem_extend_aux_manoeuvre_of_partial T₀ Tf 0 c (1 / 80) t₁ hrunf hϖf sv hsv.1
        hsvf.2.1 hsvf.2.2
    (by rw [EofSlow]; exact hland.le)
  have EtD : Tf.ofSlow 0 (sv + c.D) = tD := by rw [EofSlow]
  rw [EtD] at hder hexc
  have hmsf_tD : Tf.manStart 1 ≤ tD := by rw [Ems]; exact hms_tD
  have hwl := stepFacts_along_aux_pr_wlaw hrunfD
  rw [min_eq_right hmsf_tD] at hwl
  have hkin := stepFacts_suppliers_aux_pr_kin hrunfD
  have F_tD : T₀.t 0 < Tf.manStart 1 ∧ Tf.manStart 1 < Tf.t 1 :=
    ⟨stepFacts_suppliers_aux_pr_lt hrunfD, by rw [Et, Ems]; exact hms_lt_tD⟩
  have F_lam : (Tf.P 1).Λ = Real.log (Tf.growth 1 (Tf.t 1)) := by rw [Et, EΛ, Egrowth]
  have F_first : 1 ≤ 0 → ∀ t' ∈ Ico (T₀.t 0) (Tf.manStart 1), Tf.childC 0 t' <
      TowerData.entryXOf 1 * Tf.psi0 1 :=
    fun hk' ↦ absurd hk' (by norm_num)
  have F_man : ∃ ψref : ℝ → ℝ, ψref (Tf.manStart 1) = Tf.ψ (Tf.manStart 1) ∧
      (∀ t' ∈ Icc (Tf.manStart 1) (Tf.t 1),
        HasDerivWithinAt ψref (-(Tf.Strue 0 t')) (Icc (Tf.manStart 1) (Tf.t 1)) t') ∧
      flatScheme.IsExcursion (Tf.psi0 1) c.D (fun s ↦ Tf.ψ (Tf.ofSlow 0 s) - ψref (Tf.ofSlow 0 s))
        (fun s ↦ Tf.childC 0 (Tf.ofSlow 0 s)) (Tf.slow 0 (Tf.t 1)) := by
    rw [Et]; exact ⟨ψref, h0, hder, hexc⟩
  have F_smooth : ContDiffOn ℝ ∞ Tf.ψ (Icc 0 (Tf.t 1)) := by
    rw [Et]; exact stepFacts_along_aux_pr_smooth hrunfD
  have F_ends : DifferentiableAt ℝ Tf.ψ (T₀.t 0) ∧ DifferentiableAt ℝ Tf.ψ (Tf.t 1) ∧
      deriv Tf.ψ (T₀.t 0) = -(Tf.Strue 0 (T₀.t 0)) := by
        rw [Et]; exact stepFacts_along_aux_pr_ends hrunfD
  have F_kincont : ∀ m, 1 ≤ m → m ≤ 0 + 1 →
      ContinuousOn (fun p : ℝ × ℝ ↦ Tf.Phi m p.1 p.2)
        (Icc (Tf.tIn m) (Tf.t 1) ×ˢ Icc (Tf.tIn m) (Tf.t 1)) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ Tf.Rhat m p.1 p.2)
        (Icc (Tf.tIn m) (Tf.t 1) ×ˢ Icc (Tf.tIn m) (Tf.t 1)) ∧
      (∀ s ∈ Icc (Tf.tIn m) (Tf.t 1), ∀ t' ∈ Icc (Tf.tIn m) (Tf.t 1),
        IsUnit (Tf.Phi m s (Tf.tIn m)) ∧
        Tf.Phi m t' s = (Tf.Phi m t' (Tf.tIn m)).comp (Ring.inverse (Tf.Phi m s (Tf.tIn m))) ∧
        IsUnit (Tf.Rhat m s (Tf.tIn m)) ∧
        Tf.Rhat m t' s = (Tf.Rhat m t' (Tf.tIn m)).comp
          (Ring.inverse (Tf.Rhat m s (Tf.tIn m)))) := by
    rw [Et]; exact stepFacts_along_aux_pr_kincont hrunfD
  have F_kin : ∀ m, 1 ≤ m → m ≤ 0 + 1 →
      ∃ R : RecipeKin κ (Tf.P m).M (Tf.bg m (Tf.t 1)), Tf.IsKinOn m (Tf.t 1) R := by
    rw [Et]; exact fun m hm1 hm ↦ (hkin m hm1 hm).imp fun R h ↦ h.1
  have F_real : ∀ m, 1 ≤ m → m ≤ 0 + 1 →
      ∀ R : RecipeKin κ (Tf.P m).M (Tf.bg m (Tf.t 1)), Tf.IsKinOn m (Tf.t 1) R →
        ∀ t' ∈ Icc (Tf.tIn m) (Tf.t 1), ∀ x,
          Tf.θL m t' x = Layer.thetaLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x ∧
          Tf.omL m t' x = Layer.omegaLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x ∧
          Tf.uL m t' x = Layer.uLayer Pr (Tf.P m) R (Tf.N (m - 1)) t' x := by
    rw [Et]
    intro m hm1 hm R hR t' ht' x
    obtain ⟨R₀, hR₀, hreal⟩ := hkin m hm1 hm
    obtain ⟨a, b', cc⟩ := hreal t' ht' x
    obtain ⟨e1, e2, e3, -, -⟩ := layer_congr_of_isKinOn Tf m tD (Tf.N (m - 1)) R₀ R hR₀ hR t' ht' x
    exact ⟨a.trans e1, b'.trans e2, cc.trans e3⟩
  have hSR : T₀.IsStageRun flatScheme Tf 0 c (1 / 80) :=
    ⟨stepFacts_suppliers_aux_pr_agrees hrunfD, F_tD, stepFacts_along_aux_pr_beta hrunfD, Edsel,
      ⟨stepFacts_suppliers_aux_pr_steer hrunfD,
        ((stepFacts_suppliers_aux_pr_man hrunfD) hmsf_tD).1⟩, F_lam, hwl,
      stepFacts_suppliers_aux_pr_lt hrunfD, stepFacts_along_aux_pr_pin_in hrunfD, F_first,
        stepFacts_along_aux_pr_pin_out hrunfD hmsf_tD, F_man, F_smooth, F_ends, F_kincont, F_kin,
      F_real⟩
  have hwin := base_hold_is_window_law T₀ Tf hB₀ c (tD + ε) hSR hrunf' hBf
      (by rw [Et]; linarith) hdrive
  refine ⟨Tf, hSR, hBf, (stepFacts_suppliers_aux_pr_agrees hrunf).base, hagf, ε, hεpos,
      by rw [Et]; exact hrunf', by rw [Et]; exact stepFacts_along_aux_pr_smooth hrunf',
    by rw [Et] at hwin ⊢; exact hwin, by rw [Et]; exact hdrive⟩

/-- Every landed base run extends a little past its end with its records intact. -/
private theorem base_extend {κ : ℝ} {Pr : Profiles} (hW : FlatWindowsUndressed)
    (T₀ : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hψ₀ : T₀.ψ = fun _ ↦ 0)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hpr₀ : ∀ c : ControlMember flatScheme, IsPartialRun T₀ T₀ 0 c (1 / 80) (T₀.manStart 1))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1)
    (c : ControlMember flatScheme) :
    ∃ T' : TowerData κ Pr, T₀.IsStageRun flatScheme T' 0 c (1 / 80) ∧ T'.BaseOK ∧
    T'.base = T₀.base ∧
      RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1) ∧
      ∃ ε > 0, IsPartialRun T₀ T' 0 c (1 / 80) (T'.t 1 + ε) ∧
      ContDiffOn ℝ ∞ T'.ψ (Icc 0 (T'.t 1 + ε)) ∧
        (∀ t' ∈ Icc (T'.t 1) (T'.t 1 + ε),
          HasDerivWithinAt T'.ψ (-(T'.Strue 1 t')) (Icc (T'.t 1) (T'.t 1 + ε)) t') ∧
        BaseDrive T₀ T' (T'.t 1 + ε) := by
  have hrun₀ := hpr₀ c
  have hst₀ : (T₀.P 1).steer = T₀.steerSched 1 := stepFacts_suppliers_aux_pr_steer hrun₀
  have hsteer : 0 < T₀.steerSched 1 := by
    unfold TowerData.steerSched Schedule.steerR
    simp only [show (1 : ℕ) ≤ 2 from by norm_num, ite_true]
    have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    positivity
  have hmono : T₀.t (0 - 1) ≤ T₀.t 0 := le_rfl
  obtain ⟨-, hϖ₀⟩ := base_extend_aux_g_varpi T₀ T₀ hB₀ c (T₀.manStart 1) hst₀ hrun₀ le_rfl
  obtain ⟨ΓOf, huni, _, hΓ⟩ := base_stepFacts T₀ hB₀ hb hfw₀
  set Tmax := T₀.manStart 1 + 4 / T₀.varpiS 0
  set Te := Tmax + (ΓOf 0).r with hTe
  have hr : (ΓOf Te).r = (ΓOf 0).r := (huni Te 0).1
  set Γ := ΓOf Te
  obtain ⟨δ₁, hδ₁, hstep⟩ := base_local_step T₀ hB₀ c Γ
  set η := min δ₁ ((1 / 20) / T₀.varpiS 0)
  have hcap0 : 0 < (1 / 20) / T₀.varpiS 0 := div_pos (by norm_num) hϖ₀
  have hηpos : 0 < η := lt_min hδ₁ hcap0
  have hηδ : η ≤ δ₁ := min_le_left _ _
  have hclock : ∀ (T' : TowerData κ Pr) (t : ℝ), IsPartialRun T₀ T' 0 c (1 / 80) t →
      RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1) →
      T₀.manStart 1 ≤ t → T'.manStart 1 = T₀.manStart 1 ∧ T'.varpiS 0 = T₀.varpiS 0 := by
    intro T' t hrun hag hms
    have hmsEq : T'.manStart 1 = T₀.manStart 1 := (hag.2.2.2 (Or.inl le_rfl)).symm
    exact ⟨hmsEq, (base_extend_aux_g_varpi T₀ T' hB₀ c t hst₀ hrun (by rw [hmsEq]; exact hms)).1⟩
  have hdrive : ∀ (T' : TowerData κ Pr) (t t₀ : ℝ), IsPartialRun T₀ T' 0 c (1 / 80) t → T'.BaseOK →
      RunsAgreeUpTo T₀ T' 0 (T₀.manStart 1) → T₀.manStart 1 ≤ t → t₀ ≤ t →
      t - t₀ ≤ (1 / 20) / T₀.varpiS 0 →
      (∀ sv, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t₀ ≤ sv + c.D) →
      (∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t ≤ sv + c.D + 1 / 20) ∧
      BaseDrive T₀ T' t := by
    intro T' t t₀ hrun hB hag hms _ hcap hnl0
    obtain ⟨_, Eϖ⟩ := hclock T' t hrun hag hms
    have hov : ∀ sv : ℝ, Evolution.Tower.Crossed T' 0 sv → T'.slow 0 t ≤ sv + c.D + 1 / 20 := by
      intro sv hsv
      have h1 := hnl0 sv hsv
      have h3 : T'.slow 0 t = T'.slow 0 t₀ + T'.varpiS 0 * (t - t₀) := by
        rw [base_extend_aux_g_slow_eq, base_extend_aux_g_slow_eq]; ring
      have h4 : T'.varpiS 0 * (t - t₀) ≤ 1 / 20 := by
        rw [Eϖ]
        calc T₀.varpiS 0 * (t - t₀) ≤
              T₀.varpiS 0 * ((1 / 20) / T₀.varpiS 0) := mul_le_mul_of_nonneg_left hcap hϖ₀.le
          _ = 1 / 20 := mul_div_cancel₀ _ hϖ₀.ne'
      linarith
    exact ⟨hov, base_drive hW T₀ T' hB₀ hψ₀ hb c t hrun hB hms hag hfw₀ hov⟩
  let good : TowerData κ Pr × ℝ → Prop := fun p ↦ T₀.manStart 1 ≤ p.2 ∧
      IsPartialRun T₀ p.1 0 c (1 / 80) p.2 ∧ p.1.BaseOK ∧
    RunsAgreeUpTo T₀ p.1 0 (T₀.manStart 1) ∧
    ∃ t₀ ∈ Icc (T₀.manStart 1) p.2, p.2 - t₀ ≤ (1 / 20) / T₀.varpiS 0 ∧
      (∀ sv, Evolution.Tower.Crossed p.1 0 sv → p.1.slow 0 t₀ ≤ sv + c.D)
  let landed : TowerData κ Pr × ℝ → Prop := fun p ↦ ∃ sv, Evolution.Tower.Crossed p.1 0 sv ∧
      p.1.ofSlow 0 (sv + c.D) < p.2
  obtain ⟨⟨T₁, t₁⟩, ⟨hms₁, hrun₁, hB₁, hag₁, hclk₁⟩, ⟨sv, hsv, hl⟩⟩ :=
    stageSystem_extend_aux_iterate good landed (fun p ↦ p.2)
      (fun p ↦ ((@ite ℕ (p.1.manStart (0 + 1) ≤ p.2) (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1 0 sv ∧ p.1.ofSlow 0 sv ≤ p.2)
          (Classical.dec _) 1 0) +
        (@ite ℕ (∃ sv, Evolution.Tower.Crossed p.1 0 sv ∧ p.1.ofSlow 0 (sv + c.D) ≤ p.2)
          (Classical.dec _) 1 0))) η
      (4 / T₀.varpiS 0) (T₀.manStart 1) hηpos
      (fun p _ ↦ stageSystem_extend_aux_evCount_le p.1 0 c p.2)
      (fun p hg _ ↦ by
        obtain ⟨hms, hrun, hB, hag, t₀, ht₀, hcap, hnl0⟩ := hg
        obtain ⟨hmsEq, Eϖ⟩ := hclock p.1 p.2 hrun hag hms
        have h := (hdrive p.1 p.2 t₀ hrun hB hag hms ht₀.2 hcap hnl0).2.2
        rw [hmsEq, Eϖ] at h; exact h)
      (fun p hg hnl ↦ by
        obtain ⟨hms, hrun, hB, hag, t₀, ht₀, hcap, hnl0⟩ := hg
        obtain ⟨hmsEq, Eϖ⟩ := hclock p.1 p.2 hrun hag hms
        have hnl' : Evolution.Tower.NotLandedBefore p.1 0 c p.2 := fun sv hsv ↦ not_lt.mp fun h ↦
            hnl ⟨sv, hsv, h⟩
        obtain ⟨hov, hdr⟩ := hdrive p.1 p.2 t₀ hrun hB hag hms ht₀.2 hcap hnl0
        have hTm : p.2 ≤ Tmax := by have h := hdr.2; rw [hmsEq, Eϖ] at h; exact h
        have hF := hΓ c p.1 p.2 Te hms hrun hB hag hdr hov (by rw [hr, hTe]; linarith)
        obtain ⟨T'', δ', hδ'0, hδ'η, hrun'', hB'', hag', hsw⟩ :=
          hstep p.1 p.2 η hηpos hηδ hms hrun hB hF hag
        have hag'' : RunsAgreeUpTo T₀ T'' 0 (T₀.manStart 1) :=
          base_extend_aux_g_agree_trans T₀ p.1 T'' c (p.2 + δ') (T₀.manStart 1) p.2
            hrun'' hms hag hag'
        have hnl0'' : ∀ sv, Evolution.Tower.Crossed T'' 0 sv → T''.slow 0 p.2 ≤ sv + c.D :=
          stageSystem_extend_aux_nl_transfer T₀ p.1 T'' 0 c (1 / 80) p.2 (p.2 + δ') p.2 hmono hrun
            hrun'' le_rfl (by linarith) hag'
            (stageSystem_extend_aux_varpiS_nonneg T₀ T'' 0 c (1 / 80) (p.2 + δ') hrun'' hsteer) hnl'
        have E := stageSystem_extend_aux_evCount_step T₀ p.1 T'' 0 c (1 / 80) p.2 (p.2 + δ') p.2
            (p.2 + δ') hmono hrun hrun'' le_rfl (by linarith)
          hag' (stageSystem_extend_aux_varpiS_nonneg T₀ p.1 0 c (1 / 80) p.2 hrun hsteer)
          (by linarith)
        refine ⟨⟨T'', p.2 + δ'⟩, ⟨by change T₀.manStart 1 ≤ p.2 + δ'; linarith, hrun'', hB'', hag'',
            p.2, ⟨hms, by linarith⟩,
          by linarith [min_le_right δ₁ ((1 / 20) / T₀.varpiS 0)], hnl0''⟩, E.1, ?_⟩
        rcases hsw with h | h
        · left; change p.2 + δ' = p.2 + η; rw [h]
        · right; exact ⟨show p.2 < p.2 + δ' by linarith, E.2 (by linarith) h⟩)
      ⟨T₀, T₀.manStart 1⟩ ⟨le_rfl, hrun₀, hB₀, base_extend_aux_g_agree_refl T₀ 0 _, T₀.manStart 1,
              ⟨le_rfl, le_rfl⟩,
        by linarith [hcap0.le], fun sv hsv ↦ by
          have : T₀.slow 0 (T₀.manStart 1) = 0 := by rw [base_extend_aux_g_slow_eq]; simp
          rw [this]; linarith [hsv.1, c.pos]⟩ le_rfl
  exact base_extend_aux_g_assemble hW T₀ T₁ hB₀ hψ₀ hb hfw₀ c hst₀ t₁ hrun₁ hB₁ hms₁ hag₁
      hclk₁ sv hsv hl

/-- A base run crosses at some slow time `sv` with a slope `σv`, and ends at slow time `sv + D`. -/
private theorem base_landing_continuous_aux_cross {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (c : ControlMember flatScheme) (βnext : ℝ) (hrun : T.IsStageRun flatScheme T' 0 c βnext) :
    ∃ sv σv : ℝ, Evolution.Tower.Crossed T' 0 sv ∧ Evolution.Tower.CrossSlope T' 0 sv σv ∧
    T'.slow 0 (T'.t 1) = sv + c.D := by
  obtain ⟨ψref, -, -, hexc⟩ := hrun.manoeuvre
  obtain ⟨sv, σv, hsv, hlt, heq, hder, -, hSD⟩ := hexc
  exact ⟨sv, σv, ⟨hsv, hlt, heq⟩, hder, hSD⟩

/-- The landing function of the base family is the child's `whatD` at the end of the run. -/
theorem base_landing_continuous_aux_fn {κ : ℝ} {Pr : Profiles}
    (run : ControlMember flatScheme → TowerData κ Pr)
    (c : ControlMember flatScheme) :
    TowerData.landingFn flatScheme 0 run c.D = (run c).whatD 1 ((run c).t 1) := by
  unfold TowerData.landingFn
  rw [dite_eq_left ⟨c.lo, c.le⟩]

/-- The landing function of a family of base runs agreeing before the manoeuvre is continuous on
`[0.2, 1.60]`. -/
private theorem base_landing_continuous {κ : ℝ} {Pr : Profiles}
    (T₀ : TowerData κ Pr) (hB₀ : T₀.BaseOK)
    (hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith))
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1)
    (run : ControlMember flatScheme → TowerData κ Pr)
    (hrun : ∀ c, T₀.IsStageRun flatScheme (run c) 0 c (1 / 80))
    (hB : ∀ c, (run c).BaseOK) (hag : ∀ c, RunsAgreeUpTo T₀ (run c) 0 (T₀.manStart 1))
    (hdrive : ∀ c, BaseDrive T₀ (run c) ((run c).t 1)) :
    ContinuousOn (TowerData.landingFn flatScheme 0 run) (Icc flatScheme.u0 flatScheme.Dhi) := by
  have ht00 : T₀.t 0 = 0 := hB₀.t_zero
  have ht0 : 0 ≤ T₀.t 0 := le_of_eq ht00.symm
  obtain ⟨ΓOf, huni, _, hΓ⟩ := base_stepFacts T₀ hB₀ hb hfw₀
  set r := (ΓOf 0).r
  have hr : ∀ Te, (ΓOf Te).r = r := fun Te ↦ (huni Te 0).1
  have hmsEq : ∀ c, T₀.manStart 1 = (run c).manStart 1 := fun c ↦ (hag c).2.2.2 (Or.inl le_rfl)
  have ht1 : ∀ c, T₀.t 0 < (run c).t 1 := fun c ↦ (hrun c).tD_gt.1.trans (hrun c).tD_gt.2
  have hpr : ∀ c, IsPartialRun T₀ (run c) 0 c (1 / 80) ((run c).t 1) := fun c ↦
    isPartialRun_of_isStageRun T₀ (run c) 0 c (1 / 80) (hrun c) ht0 _ ⟨(ht1 c).le, le_rfl⟩
  have hman : ∀ c, T₀.manStart 1 ≤ (run c).t 1 := fun c ↦ by rw [hmsEq c]; exact (hrun c).tD_gt.2.le
  have hman' : ∀ c, (run c).manStart (0 + 1) ≤ (run c).t (0 + 1) := fun c ↦ (hrun c).tD_gt.2.le
  have hnl : ∀ c, ∀ sv : ℝ, Evolution.Tower.Crossed (run c) 0 sv → (run c).slow 0 ((run c).t 1) ≤
      sv + c.D + 1 / 20 := by
    intro c sv hsv
    obtain ⟨sv', σv', hx', -, hSD⟩ :=
      base_landing_continuous_aux_cross T₀ (run c) c (1 / 80) (hrun c)
    rw [hSD, Evolution.Tower.crossed_unique (run c) 0 hx' hsv]; norm_num
  have hSF : ∀ c Te, (run c).t 1 + r ≤ Te →
      BaseStepFacts T₀ (run c) (1 / 80) c ((run c).t 1) (ΓOf Te) :=
    fun c Te hTe ↦ hΓ c (run c) _ Te (hman c) (hpr c) (hB c) (hag c) (hdrive c) (hnl c)
      (by rw [hr Te]; exact hTe)
  have hrecI : ∀ c : ControlMember flatScheme,
      1 ≤ 0 → ∀ s ∈ Ico (T₀.t 0) ((run c).t (0 + 1)),
        StageRecords (fun _ ↦ 0) (fun _ ↦ 0) T₀ (run c) 0 s :=
    fun c h ↦ absurd h (by omega)
  have hwf : ∀ c, ∀ s ∈ Ioo (T₀.t 0) ((run c).t (0 + 1)), ((run c).bg (0 + 1) s).WellFormed := by
    intro c s hs
    obtain ⟨-, -, -, -, -, -, -, -, -, hsmooth, -, -, -, -⟩ := id (hpr c)
    have hs0 : 0 < s := by rw [← ht00]; exact hs.1
    exact wf_base (run c) (hB c) s hs0 (hsmooth.mono (Icc_subset_Icc_right hs.2.le))
      (((hsmooth.differentiableOn (by simp)) s ⟨hs0.le, hs.2.le⟩).differentiableAt
        (Icc_mem_nhds hs0 hs.2))
  have hϖ : ∀ c, 0 < (run c).varpiS 0 := fun c ↦ by
    have hΓc := hSF c _ le_rfl
    exact hΓc.boxOK.varpi.trans_le (hΓc.varpi (hman' c)).1
  have hland : ∀ c, ∃ sv σv : ℝ, Evolution.Tower.Crossed (run c) 0 sv ∧
      Evolution.Tower.CrossSlope (run c) 0 sv σv ∧
      (run c).t 1 = (run c).ofSlow 0 (sv + c.D) ∧ (run c).manStart 1 ≤ (run c).ofSlow 0 sv ∧
      (run c).ofSlow 0 sv ≤ (run c).t 1 := by
    intro c
    obtain ⟨sv, σv, hx, hsl, hSD⟩ :=
      base_landing_continuous_aux_cross T₀ (run c) c (1 / 80) (hrun c)
    have ht : (run c).t 1 = (run c).ofSlow 0 (sv + c.D) := by
      rw [← hSD, landing_continuous_aux_clock _ _ (hϖ c).ne']
    refine ⟨sv, σv, hx, hsl, ht, ?_, ?_⟩
    · unfold TowerData.ofSlow; have := div_nonneg hx.1.le (hϖ c).le; linarith
    · rw [ht]; unfold TowerData.ofSlow
      have := div_le_div_of_nonneg_right (show sv ≤ sv + c.D by linarith [c.pos])
          (hϖ c).le; linarith
  rw [Metric.continuousOn_iff]
  intro D₀ hD₀ ε hε
  set c₀ : ControlMember flatScheme := ⟨D₀, hD₀.1, hD₀.2⟩
  obtain ⟨sv, σv, hx₀, hsl₀, ht₀, hms₀, hsvt₀⟩ := hland c₀
  have stepA : ∀ c : ControlMember flatScheme, ∃ σ : ℝ,
      Evolution.Tower.Crossed (run c) 0 sv ∧ Evolution.Tower.CrossSlope (run c) 0 sv σ ∧
      Evolution.Tower.CrossSlope (run c₀) 0 sv σ ∧
      (run c).varpiS 0 = (run c₀).varpiS 0 ∧ (run c).psi0 (0 + 1) = (run c₀).psi0 (0 + 1) ∧
      (run c).manStart (0 + 1) = (run c₀).manStart (0 + 1) ∧
      RunsAgreeUpTo (run c₀) (run c) 0 ((run c₀).ofSlow 0 sv) ∧
      (run c).t 1 = (run c₀).ofSlow 0 (sv + c.D) := by
    intro c
    obtain ⟨sv', σv', hx', hsl', ht', hms', hsvt'⟩ := hland c
    set Te := max ((run c₀).t 1) ((run c).t 1) + r with hTe
    have hΓ₀ := hSF c₀ Te (by rw [hTe]; linarith [le_max_left ((run c₀).t 1) ((run c).t 1)])
    have hΓ' := hSF c Te (by rw [hTe]; linarith [le_max_right ((run c₀).t 1) ((run c).t 1)])
    obtain ⟨X1, X2⟩ := Evolution.Tower.members_agree_preCrossing T₀ (run c₀) (run c) 0 (1 / 80)
        c₀ c _ _ (ΓOf Te)
      (hpr c₀) (hB c₀) hΓ₀ (hpr c) (hB c) hΓ'
    obtain ⟨_, Y2⟩ := Evolution.Tower.members_agree_preCrossing T₀ (run c) (run c₀) 0 (1 / 80) c
        c₀ _ _ (ΓOf Te)
      (hpr c) (hB c) hΓ' (hpr c₀) (hB c₀) hΓ₀
    have key : Evolution.Tower.Crossed (run c) 0 sv ∧
        ∃ σ, Evolution.Tower.CrossSlope (run c) 0 sv σ ∧
        Evolution.Tower.CrossSlope (run c₀) 0 sv σ ∧
        (run c).varpiS 0 = (run c₀).varpiS 0 ∧ (run c).psi0 (0 + 1) = (run c₀).psi0 (0 + 1) ∧
        (run c).manStart (0 + 1) = (run c₀).manStart (0 + 1) := by
      rcases le_total ((run c₀).ofSlow 0 sv) ((run c).ofSlow 0 sv') with hle | hle
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := X2 sv σv
            (le_min (hms₀.trans hsvt₀) (hms₀.trans (hle.trans hsvt')))
          hx₀ hsl₀ (le_min hsvt₀ (hle.trans hsvt'))
        exact ⟨hxc, σv, hslc, hsl₀, hϖe, hψe, hme⟩
      · obtain ⟨hxc, hslc, -, hϖe, hψe, hme⟩ := Y2 sv' σv'
            (le_min (hms'.trans hsvt') (hms'.trans (hle.trans hsvt₀)))
          hx' hsl' (le_min hsvt' (hle.trans hsvt₀))
        have hss : sv' = sv := Evolution.Tower.crossed_unique (run c₀) 0 hxc hx₀
        subst hss
        exact ⟨hx', σv', hsl', hslc, hϖe.symm, hψe.symm, hme.symm⟩
    obtain ⟨hxc, σ, hslc, hsl0, hϖe, hψe, hme⟩ := key
    have hag' : RunsAgreeUpTo (run c₀) (run c) 0 ((run c₀).ofSlow 0 sv) :=
      X1 _ (le_min hsvt₀ (by
          have hss : sv' = sv := Evolution.Tower.crossed_unique (run c) 0 hx' hxc
          have hofs : (run c).ofSlow 0 sv = (run c₀).ofSlow 0 sv := by grind
          rw [← hofs, ← hss]; exact hsvt'))
        (fun sv'' hx'' ↦ by rw [Evolution.Tower.crossed_unique (run c₀) 0 hx'' hx₀])
    refine ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag', ?_⟩
    have hss : sv' = sv := Evolution.Tower.crossed_unique (run c) 0 hx' hxc
    rw [ht', hss]
    unfold TowerData.ofSlow; rw [hϖe, hme]
  set ϖ₀ := (run c₀).varpiS 0
  have hϖ₀pos : 0 < ϖ₀ := hϖ c₀
  set TeS := (run c₀).t 1 + (flatScheme.Dhi - flatScheme.u0) / ϖ₀ + r with hTeS
  have hTeS : ∀ c : ControlMember flatScheme, (run c).t 1 + r ≤ TeS := by
    intro c
    obtain ⟨-, -, -, -, -, -, -, -, htc⟩ := stepA c
    have h1 : (run c).t 1 - (run c₀).t 1 = (c.D - c₀.D) / ϖ₀ := by
      rw [htc, ht₀]; exact Evolution.Tower.ofSlow_sub (run c₀) 0 sv c.D c₀.D
    have h2 : (c.D - c₀.D) / ϖ₀ ≤ (flatScheme.Dhi - flatScheme.u0) / ϖ₀ :=
      div_le_div_of_nonneg_right (by linarith [c.le, c₀.lo]) hϖ₀pos.le
    rw [hTeS]; linarith
  set Γ := ΓOf TeS
  obtain ⟨K, M, hK, hM, hTMC⟩ :=
    Evolution.Tower.members_close_overTilt (fun _ ↦ 0) (fun _ ↦ 0) T₀ 0 (1 / 80) Γ
  have hden : 0 < K + 2 * M / ϖ₀ + 1 := by positivity
  refine ⟨ε / (K + 2 * M / ϖ₀ + 1), div_pos hε hden, fun D' hD' hdist ↦ ?_⟩
  set c' : ControlMember flatScheme := ⟨D', hD'.1, hD'.2⟩ with hc'
  obtain ⟨σ, hxc, hslc, hsl0, hϖe, hψe, hme, hag', htc⟩ := stepA c'
  have hΓ₀ := hSF c₀ TeS (hTeS c₀)
  have hΓ' := hSF c' TeS (hTeS c')
  have hofs : ∀ s, (run c').ofSlow 0 s = (run c₀).ofSlow 0 s := by
    intro s; unfold TowerData.ofSlow; rw [hϖe, hme]
  have hmono : ∀ a b, a ≤ b → (run c₀).ofSlow 0 a ≤ (run c₀).ofSlow 0 b := by
    intro a b hab; unfold TowerData.ofSlow
    have := div_le_div_of_nonneg_right hab hϖ₀pos.le; linarith
  have hag'' : RunsAgreeUpTo (run c') (run c₀) 0 ((run c').ofSlow 0 sv) := by
    set Te := max ((run c').t 1) ((run c₀).t 1) + r with hTe
    have hΓa := hSF c' Te (by rw [hTe]; linarith [le_max_left ((run c').t 1) ((run c₀).t 1)])
    have hΓb := hSF c₀ Te (by rw [hTe]; linarith [le_max_right ((run c').t 1) ((run c₀).t 1)])
    refine (Evolution.Tower.members_agree_preCrossing T₀ (run c') (run c₀) 0 (1 / 80) c'
        c₀ _ _ (ΓOf Te)
      (hpr c') (hB c') hΓa (hpr c₀) (hB c₀) hΓb).1 _ (le_min ?_ ?_)
      (fun sv'' hx'' ↦ by rw [Evolution.Tower.crossed_unique (run c') 0 hx'' hxc])
    · rw [hofs, htc]; exact hmono _ _ (by linarith [c'.pos])
    · rw [hofs, ht₀]; exact hmono _ _ (by linarith [c₀.pos])
  have hl₀ : (run c₀).ofSlow 0 (sv + c₀.D) ≤ (run c₀).t 1 := le_of_eq ht₀.symm
  have hl' : (run c').ofSlow 0 (sv + c'.D) ≤ (run c').t 1 := by rw [hofs]; exact le_of_eq htc.symm
  obtain ⟨C1, L1⟩ := hTMC (run c₀) (run c') c₀ c' _ _ sv σ (hpr c₀) (hB c₀) hΓ₀ (hrecI c₀) (hwf c₀)
      (hpr c') (hB c')
    hΓ' (hrecI c') (hwf c') hx₀ hsl0 hxc hslc hl₀ hl' hag' hϖe hψe hme hϖ₀pos
  obtain ⟨-, L2⟩ := hTMC (run c') (run c₀) c' c₀ _ _ sv σ (hpr c') (hB c') hΓ' (hrecI c') (hwf c')
      (hpr c₀) (hB c₀)
    hΓ₀ (hrecI c₀) (hwf c₀) hxc hslc hx₀ hsl0 hl' hl₀ hag'' hϖe.symm hψe.symm hme.symm (hϖ c')
  set F := Evolution.Tower.frameOf T₀ 0 (1 / 80) Γ.box.Tera with hFdef
  set Z₀ := Evolution.Tower.historyOf T₀ (run c₀) 0 (1 / 80) Γ.box.Tera with hZ₀
  set Z' := Evolution.Tower.historyOf T₀ (run c') 0 (1 / 80) Γ.box.Tera with hZ'
  have htin : ∀ c, (run c).tIn (0 + 1) = T₀.tIn (0 + 1) := fun c ↦ by
    change (run c).t (0 + 1 - 1) = T₀.t (0 + 1 - 1)
    rw [Nat.add_sub_cancel]; exact ((hrun c).agrees.times 0 le_rfl).1
  have htk : ∀ c, T₀.tIn (0 + 1) ≤ (run c).t 1 := fun c ↦ by
    change T₀.t (0 + 1 - 1) ≤ _; rw [Nat.add_sub_cancel]; exact (ht1 c).le
  have hW₀ := Evolution.Tower.whatD_eq_coord T₀ (run c₀) 0 (1 / 80) Γ.box.Tera ((run c₀).t 1)
      (htk c₀) (htin c₀)
  have hW' := Evolution.Tower.whatD_eq_coord T₀ (run c') 0 (1 / 80) Γ.box.Tera ((run c').t 1)
      (htk c') (htin c')
  obtain ⟨t1, ht1'⟩ : ∃ t1, t1 = (run c₀).t 1 := ⟨_, rfl⟩
  obtain ⟨t2, ht2⟩ : ∃ t2, t2 = (run c').t 1 := ⟨_, rfl⟩
  obtain ⟨tm, htm⟩ : ∃ tm, tm = (run c₀).ofSlow 0 (sv + min c₀.D c'.D) := ⟨_, rfl⟩
  have hΔ1 : |tm - t1| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht1', ht₀, Evolution.Tower.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).1 hϖ₀pos.le
  have hΔ2 : |t2 - tm| ≤ |D' - D₀| / ϖ₀ := by
    rw [htm, ht2, htc, Evolution.Tower.ofSlow_sub, abs_div, abs_of_pos hϖ₀pos]
    exact div_le_div_of_nonneg_right (landing_continuous_aux_min c₀.D c'.D).2 hϖ₀pos.le
  have hmin0 : 0 ≤ min c₀.D c'.D := (lt_min c₀.pos c'.pos).le
  have htm_mem : tm ∈ Icc ((run c₀).ofSlow 0 sv) ((run c₀).ofSlow 0 (sv + min c₀.D c'.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), le_rfl⟩
  have htm1 : tm ∈ Icc ((run c₀).ofSlow 0 sv) ((run c₀).ofSlow 0 (sv + c₀.D)) := by
    rw [htm]; exact ⟨hmono _ _ (by linarith), hmono _ _ (by linarith [min_le_left c₀.D c'.D])⟩
  have ht1mem : t1 ∈ Icc ((run c₀).ofSlow 0 sv) ((run c₀).ofSlow 0 (sv + c₀.D)) := by
    rw [ht1', ht₀]; exact ⟨hmono _ _ (by linarith [c₀.pos]), le_rfl⟩
  have htm2 : tm ∈ Icc ((run c').ofSlow 0 sv) ((run c').ofSlow 0 (sv + c'.D)) := by
    rw [hofs, hofs, htm]; exact ⟨hmono _ _ (by linarith),
        hmono _ _ (by linarith [min_le_right c₀.D c'.D])⟩
  have ht2mem : t2 ∈ Icc ((run c').ofSlow 0 sv) ((run c').ofSlow 0 (sv + c'.D)) := by
    rw [hofs, hofs, ht2, htc]; exact ⟨hmono _ _ (by linarith [c'.pos]), le_rfl⟩
  have e1 : ‖Z' t2 - Z' tm‖ ≤ M * |t2 - tm| := L2 t2 ht2mem tm htm2
  have e2 : ‖Z₀ tm - Z' tm‖ ≤ K * |c₀.D - c'.D| := C1 tm htm_mem
  have e3 : ‖Z₀ tm - Z₀ t1‖ ≤ M * |tm - t1| := L1 tm htm1 t1 ht1mem
  have hcd : |c₀.D - c'.D| = |D' - D₀| := abs_sub_comm D₀ D'
  rw [Real.dist_eq] at hdist ⊢
  rw [base_landing_continuous_aux_fn run c', base_landing_continuous_aux_fn run c₀,
      hW', hW₀, ← ht1', ← ht2]
  calc |(Evolution.Tower.YROf F Z' (Fin.last 0) t2) (e 0) 1 -
        (Evolution.Tower.YROf F Z₀ (Fin.last 0) t1) (e 0) 1|
      ≤ ‖Z' t2 - Z₀ t1‖ := Evolution.Tower.coord_sub_le F (Z' t2) (Z₀ t1) (Fin.last 0)
    _ = ‖(Z' t2 - Z' tm) - (Z₀ tm - Z' tm) + (Z₀ tm - Z₀ t1)‖ := by congr 1; abel
    _ ≤ ‖Z' t2 - Z' tm‖ + ‖Z₀ tm - Z' tm‖ + ‖Z₀ tm - Z₀ t1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ M * (|D' - D₀| / ϖ₀) + K * |D' - D₀| + M * (|D' - D₀| / ϖ₀) := by
        rw [← hcd] at hΔ1 hΔ2 ⊢
        exact add_le_add (add_le_add (e1.trans (mul_le_mul_of_nonneg_left hΔ2 hM)) e2)
          (e3.trans (mul_le_mul_of_nonneg_left hΔ1 hM))
    _ = (K + 2 * M / ϖ₀) * |D' - D₀| := by ring
    _ < ε := by
        have h1 : (K + 2 * M / ϖ₀) * |D' - D₀| ≤ (K + 2 * M / ϖ₀ + 1) * |D' - D₀| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        refine h1.trans_lt ?_
        rwa [lt_div_iff₀ hden, mul_comm] at hdist

/-- The family of base runs: for every hump length a base run from the base tower, agreeing with it
before the manoeuvre, with its drive records, extensible past its end, a continuous landing
function, and stirrer angle in `[0, 1.35 psi0 1]` during the manoeuvre. -/
theorem base_family (κ : ℝ) (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (Pr : Profiles) (hW : FlatWindowsUndressed)
    (L : ℝ) (hL : 2 ≤ L) :
    ∃ run : ControlMember flatScheme → TowerData κ Pr,
      (∀ c, (run c).base = baseParamsOf κ hκ hκ' L (by linarith) ∧ (run c).BaseOK ∧
        ((run c).P 1).β = 1 / 80 ∧
        (run c).IsStageRun flatScheme (run c) 0 c (1 / 80)) ∧
      (∀ c, ∀ s ∈ Icc 0 ((run c).t 1), BaseDrive (run c) (run c) s) ∧
      (∀ c, ∃ ε > 0, IsPartialRun (run c) (run c) 0 c (1 / 80) ((run c).t 1 + ε) ∧
        ContDiffOn ℝ ∞ (run c).ψ (Icc 0 ((run c).t 1 + ε)) ∧
        ∀ t' ∈ Icc ((run c).t 1) ((run c).t 1 + ε),
          HasDerivWithinAt (run c).ψ (-((run c).Strue 1 t'))
            (Icc ((run c).t 1) ((run c).t 1 + ε)) t') ∧
      (∀ c, ReducedSystem.SolvesDressedRs ((run c).psi0 1) ReducedSystem.Dressing.trivial (fun s ↦
        (run c).ψ ((run c).ofSlow 0 s) / (run c).psi0 1)
          ((run c).zOf 0) 0 ((run c).slow 0 ((run c).t 1)) ∧
        (run c).zOf 0 0 = rsInit ((run c).psi0 1) 0 ((run c).growth 1 ((run c).manStart 1))
          (Real.tanh (Real.sqrt (κ * (run c).base.A0) * (run c).manStart 1) *
            (run c).growth 1 ((run c).manStart 1))) ∧
      ContinuousOn (TowerData.landingFn flatScheme 0 run) (Icc flatScheme.u0 flatScheme.Dhi) ∧
      (∀ c, (baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr).IsStageRun flatScheme
        (run c) 0 c (1 / 80) ∧
        RunsAgreeUpTo (baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr) (run c) 0
          ((baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr).manStart 1) ∧
        BaseDrive (baseTower κ (baseParamsOf κ hκ hκ' L (by linarith)) hκ Pr) (run c)
          ((run c).t 1) ∧
        ∀ u ∈ Icc ((run c).manStart 1) ((run c).t 1), 0 ≤ (run c).ψ u ∧
        (run c).ψ u ≤ 1.35 * (run c).psi0 1) := by
  obtain ⟨T₀, hT₀, hbase₀, hB₀, _, hψ₀, ht00, _, hfw, hpr₀⟩ := base_prefix κ hκ hκ' Pr L hL
  have hb : ∃ (hκ : 0 < κ) (hκ' : κ ≤ 1e5) (L : ℝ) (hL : 2 ≤ L), T₀.base =
      baseParamsOf κ hκ hκ' L (by linarith) :=
    ⟨hκ, hκ', L, hL, hbase₀⟩
  have hfw₀ : ∀ t' ∈ Icc 0 (T₀.manStart 1), (∀ x, T₀.X 1 t' x = x 0) ∧ T₀.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.xiN 1 t')) (T₀.xiN 0 t') = 1 := fun t' ht' ↦
    ⟨(hfw t' ht').1, (hfw t' ht').2.2.2.2.1, (hfw t' ht').2.2.2.2.2.2⟩
  have hext := fun c ↦ base_extend hW T₀ hB₀ hψ₀ hb hpr₀ hfw₀ c
  choose run hrun hB hbase hag ε hε hpr hsm hder hdrive using hext
  have hrefl : ∀ T' : TowerData κ Pr, T'.AgreesUpTo T' 0 := fun T' ↦
    ⟨rfl, fun _ _ ↦ ⟨rfl, fun _ ↦ rfl⟩, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl,
      fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩
  have htk : ∀ c, T₀.t 0 = (run c).t 0 := fun c ↦ ((hrun c).agrees.times 0 le_rfl).1.symm
  have hss : ∀ c, T₀.steerSched (0 + 1) = (run c).steerSched (0 + 1) := fun _ ↦ by rfl
  have hpartial : ∀ c (t₁ : ℝ), IsPartialRun T₀ (run c) 0 c (1 / 80) t₁ →
      IsPartialRun (run c) (run c) 0 c (1 / 80) t₁ := by
    intro c t₁ h
    have h' := h
    unfold IsPartialRun at h' ⊢
    rw [htk c, hss c] at h'
    obtain ⟨-, rest⟩ := h'
    exact ⟨hrefl (run c), rest⟩
  have hstage : ∀ c, (run c).IsStageRun flatScheme (run c) 0 c (1 / 80) := by
    intro c
    have h := hrun c
    have a2 := h.tD_gt; have a7 := h.window_law; have a8 := h.win_pos; have a9 := h.slope_in
    have a10 := h.slope_first; have a14 := h.smooth_ends; have a5 := h.sched
    rw [htk c] at a2 a7 a8 a9 a10 a14
    rw [hss c] at a5
    exact ⟨hrefl (run c), a2, h.beta, h.dsel, a5, h.lam, a7, a8, a9, a10, h.slope_out,
      h.manoeuvre, h.smooth, a14, h.kin_cont, h.kin, h.realised⟩
  have hdrive' : ∀ c (s : ℝ), s ≤ (run c).t 1 + ε c → (∀ u ∈ Icc 0 s, StageDrive T₀ (run c) 0 u ∧
      |(run c).ψ u| ≤ 1 / 4 + 2 * (run c).psi0Sched 1 ∧
          (DifferentiableAt ℝ (run c).ψ u ∧ |deriv (run c).ψ u| ≤ 1) ∧
      |(run c).Om0 u| ≤ 33 / 10 * Real.sqrt (κ * (run c).base.A0) ∧
      ((2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖(run c).xiN 1 u‖ ∧ ‖(run c).xiN 1 u‖ ≤ 8 / (run c).psi0 1)) ∧
      s ≤ (run c).manStart 1 + 4 / (run c).varpiS 0 := by
    intro c s hs
    obtain ⟨h1, h2⟩ := hdrive c
    exact ⟨fun u hu ↦ h1 u ⟨hu.1, hu.2.trans hs⟩, hs.trans h2⟩
  have hSD : ∀ c (u : ℝ), StageDrive T₀ (run c) 0 u → StageDrive (run c) (run c) 0 u := by
    intro c u h
    obtain ⟨-, d2, d3, d4, d5, -, d7, d8, d9⟩ := h
    refine ⟨fun h ↦ absurd h (by omega), d2, d3, d4, d5, fun h ↦ absurd h (by omega), ?_, ?_, ?_⟩
    · rw [← htk c]; exact d7
    · rw [← htk c]; exact d8
    · rw [← htk c]; exact d9
  have hms : ∀ c, T₀.manStart 1 ≤ (run c).t 1 := fun c ↦ by
    rw [(hag c).2.2.2 (Or.inl le_rfl)]; exact (hrun c).tD_gt.2.le
  have hprS : ∀ c, IsPartialRun T₀ (run c) 0 c (1 / 80) ((run c).t 1) := fun c ↦
    isPartialRun_of_isStageRun T₀ (run c) 0 c (1 / 80) (hrun c) (le_of_eq ht00.symm) _
      ⟨((hrun c).tD_gt.1.trans (hrun c).tD_gt.2).le, le_rfl⟩
  refine ⟨run, fun c ↦ ⟨by rw [hbase c, hbase₀], hB c, (hrun c).beta, hstage c⟩, fun c s hs ↦
      ?_, fun c ↦ ?_,
    fun c ↦ base_reduced T₀ (run c) hB₀ c _ (hprS c) (hB c) (hms c) (hag c), ?_, fun c ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hdrive' c s (hs.2.trans (by linarith [hε c]))
    exact ⟨fun u hu ↦ ⟨hSD c u (h1 u hu).1, (h1 u hu).2⟩, h2⟩
  · exact ⟨ε c, hε c, hpartial c _ (hpr c), hsm c, hder c⟩
  · refine base_landing_continuous T₀ hB₀ hb hfw₀ run hrun hB hag fun c ↦ ?_
    exact hdrive' c _ (by linarith [hε c])
  · rw [← hT₀]
    refine ⟨hrun c, hag c, hdrive' c _ (by linarith [hε c]), fun u hu ↦ ?_⟩
    have hov : ∀ sv : ℝ, BoussinesqBlowup.Evolution.Tower.Crossed (run c) 0 sv →
        (run c).slow 0 ((run c).t 1) ≤ sv + c.D + 1 / 20 := by
      intro sv hsv
      obtain ⟨ψref, -, -, hexc⟩ := (hrun c).manoeuvre
      obtain ⟨sv', σv', hsv', hlt', heq', -, -, hSD⟩ := hexc
      rw [hSD, BoussinesqBlowup.Evolution.Tower.crossed_unique (run c) 0 ⟨hsv', hlt', heq'⟩ hsv];
          norm_num
    have hms0' : 0 ≤ (run c).manStart 1 := by
      have h := (hrun c).tD_gt.1; rw [ht00] at h; exact h.le
    obtain ⟨h1, h2, -⟩ := base_drive_aux_excursion hW T₀ (run c) hB₀ hψ₀ c _ (hprS c) (hB c)
        (hms c) (hag c) hov u
      ⟨hms0'.trans hu.1, hu.2⟩ hu.1
    exact ⟨h1, h2⟩

end Tower
end BoussinesqBlowup
