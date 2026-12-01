/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Regularity.RecipeRegPieces
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.StageStep.StepRecords.RunFacts.ParkingTime

/-!
# The step facts that a partial run supplies

Derives the remaining facts of a step from the data and the times of a partial run: every crossing
comes at slow time at least `1` (`stepFacts_suppliers_aux_svCoast`), the parent's readings stay in
their windows (`stepFacts_suppliers_aux_lever_path`), the layers are smooth in space and the
background gradients are bounded (`stepFacts_suppliers_aux_KDG`). The history lies in the half
region and small balls around it in the region of the tower equation
(`stepFacts_suppliers_aux_halfRegion_a`, `stepFacts_suppliers_aux_hmem_a`). The two branches
`stepFacts_suppliers_aux_branch_a` and `stepFacts_suppliers_aux_branch_b` collect them for the
supplier lemma. The half region `RegionHalf` and the history facts are in
`BoussinesqBlowup.StageStep.StepRecords.RunFacts.History`, and the facts at the parking time in
`BoussinesqBlowup.StageStep.StepRecords.RunFacts.ParkingTime`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Along a partial run with its records, every crossing happens at slow time at least `1`. -/
private theorem stepFacts_suppliers_aux_svCoast {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s)
    (hψpos : 0 < T'.psi0 (k + 1))
    (hψsmall : T'.manStart (k + 1) ≤ t₁ → T'.psi0 (k + 1) ≤ 1 / 100) :
    ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → T'.ofSlow k sv ≤ t₁ → 1 ≤ sv := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro sv hsv hsvt
  obtain ⟨hA, -, -, -, htkm, -⟩ := id hrun
  by_contra hlt
  push Not at hlt
  have hϖ0 : 0 ≤ T'.varpiS k := by
    unfold TowerData.varpiS; exact mul_nonneg hψpos.le (Real.sqrt_nonneg _)
  have hofs : T'.manStart (k + 1) ≤ T'.ofSlow k sv := by
    unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
  have hman1 : T'.manStart (k + 1) ≤ t₁ := hofs.trans hsvt
  have hmst : T'.manStart (k + 1) ∈ Icc (T.t k) t₁ := ⟨htkm.le, hman1⟩
  obtain ⟨hcondm, -⟩ := hrec _ hmst
  have hAw := (hcondm.2.2.2.2.1 (T'.manStart (k + 1)) ⟨htkm.le, le_rfl⟩).1
  have hAflat' : T'.Aflat k = T.Aflat k :=
    (stepFacts_suppliers_aux_agree T T' k hk hA hSR).2.2.2.2.1
  have hApos : 0 < T'.Agrad k (T'.manStart (k + 1)) := by
    rw [hAflat', le_div_iff₀ (hSR.Aflat_pos k le_rfl)] at hAw
    exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hSR.Aflat_pos k le_rfl)) hAw
  have hϖ : 0 < T'.varpiS k := by
    unfold TowerData.varpiS; exact mul_pos hψpos (Real.sqrt_pos.2 (mul_pos hκ hApos))
  have hslow : T'.slow k (T'.ofSlow k sv) = sv := by
    change T'.varpiS k * (T'.manStart (k + 1) + sv / T'.varpiS k - T'.manStart (k + 1)) = sv
    field_simp; ring
  have hu : T'.ofSlow k sv ∈ Icc (T.t k) t₁ := ⟨htkm.le.trans hofs, hsvt⟩
  obtain ⟨-, hdrive, -⟩ := hrec _ hu
  have hcoast := hdrive.2.2.2.2.2.2.2.1 (T'.ofSlow k sv) ⟨hu.1, le_rfl⟩ hofs
      (by rw [hslow]; exact hlt.le)
  have hcross := hsv.2.2
  unfold overTilt at hcross
  have hp := ReducedSystem.flatRealizedControl_smooth_step_aux sv
  have hψ := hψsmall hman1
  have hψpi : T'.psi0 (k + 1) < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have htanψ : Real.tan (T'.psi0 (k + 1)) ≤ 4 / 3 * T'.psi0 (k + 1) := by
    have h := stepFacts_suppliers_aux_tan _ hψpos hψ
    have htpos : 0 < Real.tan (T'.psi0 (k + 1)) := Real.tan_pos_of_pos_of_lt_pi_div_two hψpos hψpi
    rw [le_div_iff₀ htpos] at h; linarith
  have htan_le : Real.tan (T'.psi0 (k + 1) * flatControl sv) ≤ Real.tan (T'.psi0 (k + 1)) := by
    unfold flatControl
    have h0 : 0 ≤ T'.psi0 (k + 1) * flatStep sv := mul_nonneg hψpos.le hp.1
    have h1 : T'.psi0 (k + 1) * flatStep sv ≤ T'.psi0 (k + 1) := by nlinarith [hp.2]
    rcases eq_or_lt_of_le h1 with he | hl
    · rw [he]
    · exact (Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], hψpi⟩ hl).le
  have htan0 : 0 ≤ Real.tan (T'.psi0 (k + 1) * flatControl sv) := by
    unfold flatControl
    apply Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg hψpos.le hp.1)
    nlinarith [hp.2, hψpi.le]
  have hval : T'.childC k (T'.ofSlow k sv) * Real.tan (T'.psi0 (k + 1) * flatControl sv) /
      T'.psi0 (k + 1) ≤ 4 / 5 := by
    rw [div_le_iff₀ hψpos]
    rcases le_or_gt 0 (T'.childC k (T'.ofSlow k sv)) with _ | hC0
    · calc T'.childC k (T'.ofSlow k sv) * Real.tan (T'.psi0 (k + 1) * flatControl sv)
          ≤ 3 / 5 * Real.tan (T'.psi0 (k + 1)) := mul_le_mul hcoast htan_le htan0 (by norm_num)
        _ ≤ 4 / 5 * T'.psi0 (k + 1) := by nlinarith
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg hC0.le htan0]
  linarith

/-- Along a partial run the parent's wave vector and gradient size stay in their windows. -/
private theorem stepFacts_suppliers_aux_lever_path {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) :
    ∀ s ∈ Icc (T.t k) t₁,
      T'.ramp k s = 1 ∧ 0 ≤ T'.growth k s ∧
      T'.growth k s ≤ 2 * (T.P k).thetaPark / (T.P k).thetaSeed ∧
      ‖T'.xiN k s‖ ≤ (T.P k).gammaStar ∧
      Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k) ≤ ‖T'.xiN k s‖ ∧
      κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ≤ κ * T'.Agrad k s ∧
      κ * T'.Agrad k s ≤ κ * (Real.exp 0.123 * T.Aflat k) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro s hs
  have hk0 : k ≠ 0 := by omega
  obtain ⟨hA, -⟩ := id hrun
  obtain ⟨_, hP', hN', htIn', hAflat', _⟩ := stepFacts_suppliers_aux_agree T T' k hk hA hSR
  obtain ⟨hcond, -, hpde, -⟩ := hrec s hs
  have htIn_le : T.tIn k ≤ T.t k := (hSR.t_mono.le_iff_le (by simp) (by simp)).2 (Nat.sub_le k 1)
  have htIn : T'.tIn k ≤ s := by rw [htIn']; exact htIn_le.trans hs.1
  have hflat : 0 < T.Aflat k := hSR.Aflat_pos k le_rfl
  have hseed : 0 < (T.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hpark : 0 < (T.P k).thetaPark := by
    unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hNpos : 0 < T.N k := by
    unfold TowerData.N; split
    · exact T.base.N0_pos
    · exact Real.exp_pos _
  have hNp : T'.N (k - 1) = T.N (k - 1) := by
    rcases Nat.eq_zero_or_pos (k - 1) with h0 | hpos
    · simp [TowerData.N, h0, hA.base]
    · simp [TowerData.N, hpos.ne', (hA.params (k - 1) (Nat.sub_le k 1)).1]
  have hNprev : 0 < T.N (k - 1) := by
    unfold TowerData.N; split
    · exact T.base.N0_pos
    · exact Real.exp_pos _
  have hramp : T'.ramp k s = 1 := by
    change Pr.wb (T'.N (k - 1) * (s - T'.tIn k)) = 1
    apply Pr.hw.one
    rw [hNp, htIn']
    have hre := hSR.ramp_end k hk le_rfl
    have h1 : (T.N (k - 1))⁻¹ ≤ s - T.tIn k := by linarith [hs.1]
    calc (1 : ℝ) = T.N (k - 1) * (T.N (k - 1))⁻¹ := by field_simp
      _ ≤ T.N (k - 1) * (s - T.tIn k) := mul_le_mul_of_nonneg_left h1 hNprev.le
  obtain ⟨⟨R, hK, hAmp, -⟩, -⟩ := hpde k hk le_rfl
  have hgrowth : R.growth s = T'.growth k s := by
    change R.Rhat s (T'.tIn k) (e 0) 0 = T'.Rhat k s (T'.tIn k) (e 0) 0
    rw [hK.Rhat_eq (T'.tIn k) ⟨le_rfl, htIn⟩ s ⟨htIn, le_rfl⟩]
  obtain ⟨hg0, hg2⟩ := hAmp s (show s ∈ Icc (T'.bg k s).tIn (T'.bg k s).τ from ⟨htIn, le_rfl⟩)
  rw [hgrowth, hP'] at hg2
  rw [hgrowth] at hg0
  have hgG : T'.growth k s ≤ 2 * (T.P k).thetaPark / (T.P k).thetaSeed := by
    rw [le_div_iff₀ hseed]; linarith
  have hstretch := (hcond.2.2.1 k hk le_rfl).1.stretch s ⟨htIn, le_rfl⟩
  have hxiN : ‖T'.xiN k s‖ ≤ (T.P k).gammaStar := by
    have h : ‖T'.xi k s‖ = T.N k * ‖T'.xiN k s‖ := by
      change ‖T'.N k • T'.xiN k s‖ = _; rw [norm_smul, hN', Real.norm_of_nonneg hNpos.le]
    rw [h, hP', hN'] at hstretch
    nlinarith
  have hAw := hcond.2.2.2.2.1 s ⟨hs.1, le_rfl⟩
  rw [hAflat'] at hAw
  obtain ⟨hlo, hhi⟩ := hAw
  rw [le_div_iff₀ hflat] at hlo
  rw [div_le_iff₀ hflat] at hhi
  have hApath : T'.Agrad k s = (T.P k).thetaSeed * T'.growth k s * (T.N k * ‖T'.xiN k s‖) := by
    change |T'.Theta k s| * ‖T'.N k • T'.xiN k s‖ = _
    have hΘ : T'.Theta k s = TowerData.sgnAmp *
        (T'.ramp k s * (T'.P k).thetaSeed * T'.growth k s) := by
      simp [TowerData.Theta, hk0]
    rw [hΘ, hramp, hP', norm_smul, hN', Real.norm_of_nonneg hNpos.le, TowerData.sgnAmp, one_mul,
        abs_mul, abs_neg,
      abs_one, one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
  have hfloor : Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k) ≤
      ‖T'.xiN k s‖ := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (T.P k).thetaSeed * T'.growth k s ≤ 2 * (T.P k).thetaPark := by nlinarith
    calc Real.exp (-(1e-6 : ℝ)) * T.Aflat k ≤ T'.Agrad k s := hlo
      _ = ((T.P k).thetaSeed * T'.growth k s) * (T.N k * ‖T'.xiN k s‖) := by rw [hApath]
      _ ≤ (2 * (T.P k).thetaPark) * (T.N k * ‖T'.xiN k s‖) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hNpos.le (norm_nonneg _))
      _ = ‖T'.xiN k s‖ * (2 * (T.P k).thetaPark * T.N k) := by ring
  exact ⟨hramp, hg0, hgG, hxiN, hfloor, mul_le_mul_of_nonneg_left hlo hκ.le,
      mul_le_mul_of_nonneg_left hhi hκ.le⟩

/-- A layer built from a recipe with regularity data is smooth at every time of its stage. -/
private theorem stepFacts_suppliers_aux_layer_smooth {κ : ℝ}
    {Pr : Profiles}
    {p : LayerParams} {B : Background}
    (R : RecipeKin κ p.M B) {Rc γ c r₀ : ℝ}
    (hreg : Evolution.RegData Pr p κ B R.kd B.τ Rc γ c r₀) (Nprev : ℝ) :
    ∀ t ∈ Icc B.tIn B.τ, ContDiff ℝ ∞ (Layer.thetaLayer Pr p R Nprev t) ∧
    ContDiff ℝ ∞ (Layer.omegaLayer Pr p R Nprev t) ∧
      ContDiff ℝ ∞ (Layer.uLayer Pr p R Nprev t) := by
  intro t ht
  have hθfam := (Evolution.reg_thetaLayer_pkg hreg Nprev).1
  obtain ⟨C₁, L₁, -, -, hω, -⟩ := Evolution.reg_omegaLayer Pr p κ Nprev (B.τ - B.tIn) Rc γ c r₀ 0
  obtain ⟨hωfam, -⟩ := hω B R.kd B.τ le_rfl hreg
  obtain ⟨C₂, L₂, -, -, hu, -⟩ := Evolution.reg_uLayer Pr p κ Nprev (B.τ - B.tIn) Rc γ c r₀ 0
  have hufam := fun i ↦ (hu B R.kd B.τ le_rfl hreg i).1
  have hθ : ContDiff ℝ ∞ (Layer.thetaLayer Pr p R Nprev t) := by
    have hfun : Layer.thetaLayer Pr p R Nprev t =
        Evolution.Raw.thetaLayer Pr p B κ R.kd Nprev t := by
      funext x; exact Evolution.thetaLayer_kd Pr p R Nprev t x
    rw [hfun]; exact contDiffOn_univ.1 (hθfam.smooth t ht)
  have hωs : ContDiff ℝ ∞ (Layer.omegaLayer Pr p R Nprev t) := by
    have hfun : Layer.omegaLayer Pr p R Nprev t =
        Evolution.Raw.omegaLayer Pr p B κ R.kd Nprev t := by
      funext x; exact Evolution.omegaLayer_kd Pr p R Nprev t x
    rw [hfun]; exact contDiffOn_univ.1 (hωfam.smooth t ht)
  have hus : ContDiff ℝ ∞ (Layer.uLayer Pr p R Nprev t) := by
    rw [Evolution.uLayer_kd Pr p R Nprev t]
    exact contDiff_euclidean.2 fun i ↦ contDiffOn_univ.1 ((hufam i).smooth t ht)
  exact ⟨hθ, hωs, hus⟩

/-- Every layer of a partial run is smooth in space at every time up to `t₁`. -/
private theorem stepFacts_suppliers_aux_hsmRun {κ : ℝ} {Pr : Profiles}
    (Cg : ℝ → ℝ)
    (T' : TowerData κ Pr)
    (k : ℕ) (t₁ : ℝ) (hB' : T'.BaseOK)
    (hkin : ∀ m, 1 ≤ m → m ≤ k + 1 → ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧
      ∀ t' ∈ Icc (T'.tIn m) t₁, ∀ x,
        T'.θL m t' x = Layer.thetaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.omL m t' x = Layer.omegaLayer Pr (T'.P m) R (T'.N (m - 1)) t' x ∧
        T'.uL m t' x = Layer.uLayer Pr (T'.P m) R (T'.N (m - 1)) t' x)
    (hJ1 : ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T'.P m).β (Cg (T'.P m).β) (T'.P m).N) :
    ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) t₁, 0 ≤ s →
      ContDiff ℝ ∞ (T'.uL i s) ∧ ContDiff ℝ ∞ (T'.omL i s) ∧ ContDiff ℝ ∞ (T'.θL i s) := by
  intro i hik s hs hs0
  rcases Nat.eq_zero_or_pos i with h0 | hi
  · subst h0
    obtain ⟨hu, hom⟩ := stepFacts_suppliers_aux_base_smooth T' hB' s hs0
    refine ⟨hu, hom, ?_⟩
    have hfun : T'.θL 0 s = fun x ↦
        T'.base.Theta0 * Real.sin (inner ℝ (T'.xi 0 s) x) * Pr.χ0 (rot (-(T'.ψ s)) x) :=
      funext fun x ↦ hB'.theta0 s hs0 x
    rw [hfun]
    exact (contDiff_const.mul (Real.contDiff_sin.comp (innerSL ℝ (T'.xi 0 s)).contDiff)).mul
      (Pr.hχ.smooth.comp (stepFacts_suppliers_aux_rot_contDiff _))
  · obtain ⟨R, hR, hAmp, K, hS, hG, hGl⟩ := hJ1 i hi hik
    obtain ⟨R₁, hR₁, hreal⟩ := hkin i hi (by omega)
    have hreg := records_layer_regData Pr (T'.P i) R K hS hAmp hG hGl (hthr i hi hik)
    obtain ⟨hθ, hω, huu⟩ := stepFacts_suppliers_aux_layer_smooth R hreg (T'.N (i - 1)) s hs
    have hlc := layer_congr_of_isKinOn T' i t₁ (T'.N (i - 1)) R₁ R hR₁ hR s hs
    have e1 : T'.θL i s = Layer.thetaLayer Pr (T'.P i) R (T'.N (i - 1)) s := by grind
    have e2 : T'.omL i s = Layer.omegaLayer Pr (T'.P i) R (T'.N (i - 1)) s := by grind
    have e3 : T'.uL i s = Layer.uLayer Pr (T'.P i) R (T'.N (i - 1)) s := by grind
    rw [e1, e2, e3]
    exact ⟨huu, hω, hθ⟩

/-- Along a partial run the background gradients are at most `1 + ∑ (3.3 + ε_i) sigmaFlat i` and the
child's background temperature gradient at most `∑ (1 + |ε_i|) e^0.123 Aflat i`. -/
theorem stepFacts_suppliers_aux_KDG {κ : ℝ} {Pr : Profiles} (Cg Cε : ℝ → ℝ)
    (T T' : TowerData κ Pr) (k : ℕ)
    (hk : 1 ≤ k) (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hSR : T.StateRed k)
    (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s) (m : ℕ)
    (hm : m ≤ k + 1) :
    ∀ t ∈ Icc (T.t k) t₁,
      ‖(T'.bg m t₁).D t‖ ≤ 1 + ∑ i ∈ Finset.range m, (3.3 + T.epsJ Cε i) * T.sigmaFlat i ∧
      ‖(T'.bg (k + 1) t₁).G t‖ ≤ ∑ i ∈ Finset.range (k + 1),
        (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i) := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  intro t ht
  obtain ⟨hA, -⟩ := id hrun
  have hag := stepFacts_suppliers_aux_agree_all T T' k hA hSR Cε
  have hmonoT : ∀ a b, a ≤ b → b ≤ k → T.t a ≤ T.t b := fun a b hab hbk ↦
    (hSR.t_mono.le_iff_le (by simpa using hab.trans hbk) (by simpa using hbk)).2 hab
  obtain ⟨hcond, hdrive, -, -, hjets⟩ := hrec t ht
  have hψdot : |deriv T'.ψ t| ≤ 1 := (hdrive.2.2.2.2.2.2.2.2 t ⟨ht.1, le_rfl⟩).trans (by norm_num)
  have hlayer : ∀ i, i ≤ k →
      ‖fderiv ℝ (T'.uL i t) 0‖ ≤ (3.3 + T.epsJ Cε i) * T.sigmaFlat i ∧
      ‖(pd 0 (T'.θL i t) 0) • e 0 + (pd 1 (T'.θL i t) 0) • e 1‖ ≤
        (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i) := by
    intro i hi
    obtain ⟨hti, hPi, hNi, hAi, hσi, hεi⟩ := hag i hi
    have SJ := hjets i hi
    have htIni : T'.tIn i ≤ t := by
      change T'.t (i - 1) ≤ t
      rw [(hag (i - 1) (by omega)).1]
      exact (hmonoT (i - 1) k (by omega) le_rfl).trans ht.1
    have hti_le : T'.t i ≤ t := by rw [hti]; exact (hmonoT i k hi le_rfl).trans ht.1
    have hflat : 0 < T.Aflat i := hSR.Aflat_pos i hi
    have hΩ : |T'.Omega i t| ≤ 3.3 * T.sigmaFlat i := by
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0
        have hclock : T'.clock 0 t ∈ Icc (2.12 : ℝ) 2.467 := by
          have ht1 : T'.t 1 ≤ t := by rw [(hag 1 hk).1]; exact (hmonoT 1 k hk le_rfl).trans ht.1
          rcases Nat.lt_or_ge 1 k with h2 | h1
          · exact (hcond.1 0 (by omega)).clock t ⟨htIni, le_rfl⟩ ht1
          · exact (hcond.2.1 0 (by omega)).clock t ⟨htIni, le_rfl⟩ ht1
        have hA0 : ∀ u, T'.Agrad 0 u = T'.Aflat 0 := fun u ↦ by
          change |T'.Theta 0 u| * ‖T'.N 0 • T'.xiN 0 u‖ =
              |T'.Theta 0 (T'.t 0)| * ‖T'.N 0 • T'.xiN 0 (T'.t 0)‖
          have hn : ∀ v, ‖T'.xiN 0 v‖ = 1 := fun v ↦ by
            have : T'.xiN 0 v = frameE2 (T'.ψ v) := by simp [TowerData.xiN]
            rw [this, EuclideanSpace.norm_eq, Fin.sum_univ_two]
            have hc : frameE2 (T'.ψ v) 0 = -Real.sin (T'.ψ v) ∧ frameE2 (T'.ψ v) 1 =
                Real.cos (T'.ψ v) := by
              constructor <;> simp [frameE2, e]
            rw [hc.1, hc.2, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
                Real.sin_sq_add_cos_sq, Real.sqrt_one]
          simp [TowerData.Theta, norm_smul, hn]
        have hS2 : T'.sigmaS2 0 = T.sigmaFlat 0 := by
          unfold TowerData.sigmaS2; rw [hA0, ← hσi]; rfl
        have hσ0 : 0 ≤ T.sigmaFlat 0 := Real.sqrt_nonneg _
        have hcl : T'.clock 0 t = T'.Omega 0 t / T.sigmaFlat 0 := by
          unfold TowerData.clock; rw [hS2]
        rcases eq_or_lt_of_le hσ0 with hz | hpos'
        · exfalso
          have : 0 < T.sigmaFlat 0 := Real.sqrt_pos.2 (mul_pos hκ hflat)
          linarith
        · rw [hcl] at hclock
          obtain ⟨h1, h2⟩ := hclock
          rw [le_div_iff₀ hpos'] at h1
          rw [div_le_iff₀ hpos'] at h2
          rw [abs_le]; constructor <;> nlinarith
      · have h := (hcond.2.2.1 i hpos hi).1.Omega_le t ⟨htIni, le_rfl⟩ hti_le
        rwa [hσi] at h
    have hvel := SJ.vel
    rw [hσi, hεi] at hvel
    have hu : ‖fderiv ℝ (T'.uL i t) 0‖ ≤ (3.3 + T.epsJ Cε i) * T.sigmaFlat i := by
      have h1 := norm_le_insert' (fderiv ℝ (T'.uL i t) 0)
        ((T'.Omega i t) • ContinuousLinearMap.smulRight (innerSL ℝ (‖T'.xi i t‖⁻¹ • T'.xi i t))
          (perp (‖T'.xi i t‖⁻¹ • T'.xi i t)))
      have h2 := stepFacts_suppliers_aux_rank1 (T'.Omega i t) (T'.xi i t)
      nlinarith [hΩ, Real.sqrt_nonneg (κ * T.Aflat i), show T.sigmaFlat i =
          Real.sqrt (κ * T.Aflat i) from rfl]
    have hθ := SJ.theta
    rw [hεi] at hθ
    have hAgr : T'.Agrad i t ≤ Real.exp 0.123 * T.Aflat i := by
      have hw : T'.Agrad i t / T'.Aflat i ≤ Real.exp 0.123 := by
        rcases Nat.lt_or_ge (i + 1) k with hlt | hge
        · exact ((hcond.1 i (by omega)).grad t ⟨htIni, le_rfl⟩ hti_le).2
        · rcases Nat.lt_or_ge i k with hlt' | hge'
          · exact ((hcond.2.1 i (by omega)).grad t ⟨htIni, le_rfl⟩ hti_le).2
          · have hik : i = k := le_antisymm hi hge'
            subst hik
            exact (hcond.2.2.2.2.1 t ⟨ht.1, le_rfl⟩).2
      rw [hAi, div_le_iff₀ hflat] at hw; exact hw
    have hmain : ‖T'.Theta i t • T'.xi i t‖ = T'.Agrad i t := by
      rw [norm_smul, Real.norm_eq_abs]; rfl
    have hg : ‖(pd 0 (T'.θL i t) 0) • e 0 + (pd 1 (T'.θL i t) 0) • e 1‖ ≤
        (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i) := by
      have h1 := norm_le_insert' ((pd 0 (T'.θL i t) 0) • e 0 + (pd 1 (T'.θL i t) 0) • e 1)
          (T'.Theta i t • T'.xi i t)
      rw [hmain] at h1
      have hApos : 0 ≤ T'.Agrad i t := by
        change 0 ≤ |T'.Theta i t| * ‖T'.xi i t‖; positivity
      have h2 : T.epsJ Cε i * T'.Agrad i t ≤ |T.epsJ Cε i| * T'.Agrad i t :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hApos
      have h3 : |T.epsJ Cε i| * T'.Agrad i t ≤ |T.epsJ Cε i| * (Real.exp 0.123 * T.Aflat i) :=
        mul_le_mul_of_nonneg_left hAgr (abs_nonneg _)
      have h4 : (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i) = Real.exp 0.123 * T.Aflat i +
          |T.epsJ Cε i| * (Real.exp 0.123 * T.Aflat i) := by ring
      linarith [h1, hθ, hAgr, h2, h3, h4]
    exact ⟨hu, hg⟩
  have hmin : min t t₁ = t := min_eq_left ht.2
  have hSJ : ∀ i ∈ Finset.range (k + 1), SiteJetBounds T' (T'.epsJ Cε) i t := fun i hi ↦
    hjets i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hSJm : ∀ i ∈ Finset.range m, SiteJetBounds T' (T'.epsJ Cε) i t := fun i hi ↦
    hjets i (by have := Finset.mem_range.1 hi; omega)
  have hpdH : ∀ j : Fin 2, ContDiff ℝ ∞ (pd j Pr.H) := fun j ↦
    (Pr.hH.smooth.fderiv_right (m := ∞) (by norm_cast)).clm_apply contDiff_const
  have hPG : DifferentiableAt ℝ (perpGrad Pr.H) 0 := by
    have : ContDiff ℝ ∞ (perpGrad Pr.H) := by
      unfold perpGrad; exact ((hpdH 1).neg.smul contDiff_const).add ((hpdH 0).smul contDiff_const)
    exact (this.differentiable (by simp)).differentiableAt
  have hJ : ‖fderiv ℝ (perpGrad Pr.H) 0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [(Evolution.Tower.steeringProfile_core_jets Pr).2.1 v,
        stepFacts_suppliers_aux_perp_facts.2, one_mul]
  constructor
  · have hsum : HasFDerivAt (fun x ↦ ∑ i ∈ Finset.range m, T'.uL i t x)
        (∑ i ∈ Finset.range m, fderiv ℝ (T'.uL i t) 0) 0 :=
by
      have h := HasFDerivAt.sum fun i hi ↦ (hSJm i hi).diffu.hasFDerivAt (x := (0 : R2))
      rwa [Finset.sum_fn] at h
    have hF : HasFDerivAt (fun x ↦
          deriv T'.ψ t • perpGrad Pr.H x + ∑ i ∈ Finset.range m, T'.uL i t x)
        (deriv T'.ψ t • fderiv ℝ (perpGrad Pr.H) 0 + ∑ i ∈ Finset.range m,
          fderiv ℝ (T'.uL i t) 0) 0 :=
      (hPG.hasFDerivAt.const_smul (deriv T'.ψ t)).add hsum
    have hU : (T'.bg m t₁).U t = fun x ↦ deriv T'.ψ t • perpGrad Pr.H x + ∑ i ∈ Finset.range m,
          T'.uL i t x := by
      funext x
      change T'.uSt (min t t₁) x + ∑ i ∈ Finset.range m, T'.uL i (min t t₁) x = _
      rw [hmin]; rfl
    have hD : (T'.bg m t₁).D t = deriv T'.ψ t • fderiv ℝ (perpGrad Pr.H) 0 + ∑ i ∈ Finset.range m,
          fderiv ℝ (T'.uL i t) 0 := by
      unfold Background.D; rw [hU, hF.fderiv]
    rw [hD]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      calc |deriv T'.ψ t| * ‖fderiv ℝ (perpGrad Pr.H) 0‖ ≤
            1 * 1 := mul_le_mul hψdot hJ (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
          (hlayer i (by have := Finset.mem_range.1 hi; omega)).1)
  · have hsum : HasFDerivAt (fun x ↦ ∑ i ∈ Finset.range (k + 1), T'.θL i t x)
        (∑ i ∈ Finset.range (k + 1), fderiv ℝ (T'.θL i t) 0) 0 :=
by
      have h := HasFDerivAt.sum fun i hi ↦ (hSJ i hi).diffθ.hasFDerivAt (x := (0 : R2))
      rwa [Finset.sum_fn] at h
    have hTh : (T'.bg (k + 1) t₁).Th t = fun x ↦ ∑ i ∈ Finset.range (k + 1), T'.θL i t x := by
      funext x
      change ∑ i ∈ Finset.range (k + 1), T'.θL i (min t t₁) x = _
      rw [hmin]
    have hpd : ∀ j : Fin 2, pd j ((T'.bg (k + 1) t₁).Th t) 0 = ∑ i ∈ Finset.range (k + 1),
          pd j (T'.θL i t) 0 := by
      intro j
      unfold pd
      rw [hTh, hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
    have hG : (T'.bg (k + 1) t₁).G t = ∑ i ∈ Finset.range (k + 1),
          ((pd 0 (T'.θL i t) 0) • e 0 + (pd 1 (T'.θL i t) 0) • e 1) := by
      unfold Background.G
      rw [hpd 0, hpd 1, Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_smul]
    rw [hG]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦
          (hlayer i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).2)

/-- The child's recipe data along a partial run: propagators and wave vector within `e^(±KD Tlen)`
of their entry values. -/
private theorem stepFacts_suppliers_aux_child_data {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr)
    (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t₁ : ℝ)
    (hrun : IsPartialRun T T' k c βnext t₁) (hκ : 0 < κ)
    (htk : T.t k < t₁) (hwf : (T'.bg (k + 1) t₁).WellFormed) (hAf1 : 1 ≤ (T'.bg (k + 1) t₁).Aflat)
    {KD KG KU Tlen : ℝ} (hKD0 : 0 ≤ KD) (hKG0 : 0 ≤ KG) (hKU0 : 0 ≤ KU)
    (hKD : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD)
    (hKG : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG)
    (hlen : t₁ - T.t k ≤ Tlen)
    (hKU : ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
      |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU) :
    ∃ Rw : RecipeKin κ (T'.P (k + 1)).M (T'.bg (k + 1) t₁), T'.IsKinOn (k + 1) t₁ Rw ∧
          T'.tIn (k + 1) = T.t k ∧
      ∀ t ∈ Icc (T'.tIn (k + 1)) t₁,
        ‖Rw.Xt t‖ ≤ Real.exp (2 * (((T'.P (k + 1)).M : ℝ) + 1) ^ 2 *
          ((T'.P (k + 1)).M.factorial : ℝ) ^ 2 * KU * Tlen) * Real.sqrt 2 ∧
        (IsUnit (Rw.Phi t (T'.tIn (k + 1))) ∧ ‖Rw.Phi t (T'.tIn (k + 1))‖ ≤ Real.exp (KD * Tlen) ∧
          ‖Ring.inverse (Rw.Phi t (T'.tIn (k + 1)))‖ ≤ Real.exp (KD * Tlen)) ∧
        (IsUnit (Rw.Rhat t (T'.tIn (k + 1))) ∧
          ‖Rw.Rhat t (T'.tIn (k + 1))‖ ≤
            Real.exp (Real.sqrt (κ * KG) * (KG * Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
            Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen) ∧
          ‖Ring.inverse (Rw.Rhat t (T'.tIn (k + 1)))‖ ≤
            Real.exp (Real.sqrt (κ * KG) * (KG * Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
            Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen)) ∧
        Real.exp (-(KD * Tlen)) * Real.sqrt 2 ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ ∧
        ‖Analysis.Poly.linVec (Rw.Xt t)‖ ≤ Real.exp (KD * Tlen) * Real.sqrt 2 ∧
        Analysis.Poly.linVec (Rw.Xt t) = T'.xiN (k + 1) t := by
  obtain ⟨hA, -, -, -, -, -, -, -, -, -, -, -, -, hkin⟩ := id hrun
  obtain ⟨Rw, hRw, -⟩ := hkin (k + 1) (by omega) le_rfl
  have htIn : T'.tIn (k + 1) = T.t k := by
    change T'.t (k + 1 - 1) = T.t k; rw [Nat.add_sub_cancel]; exact (hA.times k le_rfl).1
  have hBt : (T'.bg (k + 1) t₁).tIn = T.t k := htIn
  have hBτ : (T'.bg (k + 1) t₁).τ = t₁ := rfl
  have hera : (T'.bg (k + 1) t₁).tIn ≤ (T'.bg (k + 1) t₁).τ := by rw [hBt, hBτ]; exact htk.le
  have hIcc : Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ = Icc (T.t k) t₁ := by rw [hBt, hBτ]
  have hM : 1 ≤ (T'.P (k + 1)).M := Evolution.reg_solOp_size_aux_M _
  have h0 : ∀ t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ,
      (T'.bg (k + 1) t₁).U t 0 = 0 := by
    intro t ht
    have h := hwf.oddU t ht 0
    rw [neg_zero] at h
    have : (2 : ℝ) • (T'.bg (k + 1) t₁).U t 0 = 0 := by rw [two_smul]; nth_rewrite 1 [h]; simp
    simpa using this
  have hd : ∀ t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ,
      DifferentiableAt ℝ ((T'.bg (k + 1) t₁).U t) 0 := by
    intro t ht
    have hslice : ContDiffOn ℝ ∞ ((T'.bg (k + 1) t₁).U t) univ := by
      have hcomp := hwf.smoothU.comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun x (_ : x ∈ (univ : Set R2)) ↦ show (t, x) ∈ Icc _ _ ×ˢ univ from ⟨ht, mem_univ _⟩)
      exact hcomp
    exact (hslice.differentiableOn (by simp) 0 (mem_univ _)).differentiableAt Filter.univ_mem
  have hD' : ∀ t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ,
      ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD := by
    grind
  have hG' : ∀ t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ,
      ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG := by
    grind
  have hlen' : (T'.bg (k + 1) t₁).τ - (T'.bg (k + 1) t₁).tIn ≤ Tlen := by rw [hBt, hBτ]; exact hlen
  obtain ⟨hPhi, hxi, hRh⟩ := child_kin_bounds Rw hM hera KD Tlen hKD0 hD' hlen' h0 hd
  obtain ⟨hdat, hlinv, hsd⟩ :=
    stepFacts_suppliers_aux_phaseDatum_facts (T'.bg (k + 1) t₁) (T'.P (k + 1)).M hM
  have hX1 : (T'.bg (k + 1) t₁).Xin = 1 := by
    change TowerData.entryXOf (k + 1) = 1; unfold TowerData.entryXOf; rw [ite_eq_right (by omega)]
  have hs2 : Real.sqrt (1 + (T'.bg (k + 1) t₁).Xin ^ 2) = Real.sqrt 2 := by rw [hX1]; norm_num
  rw [hs2] at hdat hsd
  have hxi0 : xiN Rw.Xt (T'.bg (k + 1) t₁).tIn = (T'.bg (k + 1) t₁).seedDir :=
    xiN_tIn_eq_seedDir _ _ hM Rw.Xt Rw.phase
  have hxin : ‖xiN Rw.Xt (T'.bg (k + 1) t₁).tIn‖ = Real.sqrt 2 := by rw [hxi0, hsd]
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have hAle : (T'.bg (k + 1) t₁).Aflat ≤ KG := by
    unfold Background.Aflat; exact hG' _ ⟨le_rfl, hera⟩
  have hKσ : κ * (T'.bg (k + 1) t₁).Aflat ≤ Real.sqrt (κ * KG) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]; exact mul_le_mul_of_nonneg_left hAle hκ.le
  have hRhat := hRh KG (Real.sqrt (κ * KG)) hKG0 (Real.sqrt_nonneg _) hG' hAf1 hKσ
      (by rw [hxin]; exact hs2pos)
  have hXt0 : ‖Rw.Xt (T'.bg (k + 1) t₁).tIn‖ ≤ Real.sqrt 2 := by rw [Rw.phase.datum]; exact hdat
  have hXt := child_Xt_bound Rw KU Tlen hKU0 (by rw [hIcc]; exact hKU) hlen'
  refine ⟨Rw, hRw, htIn, fun t ht ↦ ?_⟩
  have ht' : t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ := by
    rw [hIcc]; rw [htIn] at ht; exact ht
  have htin' : (T'.bg (k + 1) t₁).tIn ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ :=
    ⟨le_rfl, hera⟩
  obtain ⟨hu, hinv, hn⟩ := hPhi t ht' _ htin'
  obtain ⟨hlo, hhi⟩ := hxi t ht'
  rw [hxin] at hlo hhi
  obtain ⟨hRu, _, hRn, hRin⟩ := hRhat t ht'
  rw [hxin] at hRn hRin
  have hlinv' : Analysis.Poly.linVec (Rw.Xt t) = xiN Rw.Xt t := rfl
  have hxeq : Analysis.Poly.linVec (Rw.Xt t) = T'.xiN (k + 1) t := by
    have hX : T'.X (k + 1) t = Analysis.Poly.eval (Rw.Xt t) := by
      funext x; exact (hRw.X_eq t ht' x).symm
    have hj : Analysis.jet (T'.P (k + 1)).M (T'.X (k + 1) t) = Rw.Xt t := by
      rw [hX, Analysis.D3_1_jet_eval]
    rw [← hj, Evolution.Tower.historyOf_reads_aux_linVec_jet hM]
    simp [TowerData.xiN]
  refine ⟨(hXt t ht').trans (mul_le_mul_of_nonneg_left hXt0 (Real.exp_pos _).le), ⟨hu, hn, by
      grind⟩,
    ⟨hRu, hRn, hRin⟩, ?_, ?_, hxeq⟩
  · rw [hlinv']; exact hlo
  · rw [hlinv']; exact hhi

/-- With the radius `kinr0`, `γL` of a built layer is `2 γ⋆`. -/
private theorem stepFacts_suppliers_aux_gammaL_kinr0 (F : Evolution.Tower.Frame)
    (r₀ : Fin (F.k + 1) → ℝ)
    (i : Fin (F.k + 1))
    (p : LayerParams) (hp : F.P (i.val + 1) = p) (hr₀ : r₀ i = kinr0 p) (hψ : 0 < p.psi0) :
    Evolution.Tower.γL F r₀ i = 2 * p.gammaStar := by
  have hγ : 0 ≤ p.gammaStar := by unfold LayerParams.gammaStar; positivity
  have hell : 0 < p.ell := by
    unfold LayerParams.ell
    exact Real.rpow_pos_of_pos (by unfold LayerParams.N; exact Real.exp_pos _) _
  unfold Evolution.Tower.γL
  rw [hp, hr₀, kinr0, show 8 * p.gammaStar ^ 2 * p.ell / (2 * p.ell) = (2 * p.gammaStar) ^ 2 by
    field_simp; ring]
  exact Real.sqrt_sq (by positivity)

/-- The blocks of a built layer satisfy the half region bounds along the run. -/
private theorem stepFacts_suppliers_aux_parkedKinB {κ : ℝ} {Pr : Profiles}
    (T T' : TowerData κ Pr) (k : ℕ)
    (βnext Te t₁ R c : ℝ)
    (r₀ : Fin (k + 1) → ℝ) (hA : T.AgreesUpTo T' k) (i : Fin (k + 1))
    (hik : i.val + 1 ≤ k) {C Nprev : ℝ}
    (Rw : RecipeKin κ (T'.P (i.val + 1)).M (T'.bg (i.val + 1) t₁))
    (hK : T'.IsKinOn (i.val + 1) t₁ Rw) (K : S4Const)
    (hS : S4Hyp Rw (T'.P (i.val + 1)) K) (hAmp : Layer.AmpBound (T'.P (i.val + 1)) Rw)
    (hG : GaugeHyp κ (T'.P (i.val + 1)) (T'.bg (i.val + 1) t₁) K Nprev C)
    (habs : AbsExplicit (T'.P (i.val + 1)).β C (T'.P (i.val + 1)).N)
    (hR : 2 * kinR (T'.P (i.val + 1)) C ≤ R) (hc : 2 * c ≤ 1 / 8)
    (hr₀ : r₀ i = kinr0 (T'.P (i.val + 1))) :
    ∃ Rw : RecipeKin κ (T'.P (i.val + 1)).M (T'.bg (i.val + 1) t₁), T'.IsKinOn (i.val + 1) t₁ Rw ∧
      ∀ t ∈ Icc (T'.tIn (i.val + 1)) t₁,
        ‖Rw.Xt t‖ ≤ R / 2 ∧
        (IsUnit (Rw.Phi t (T'.tIn (i.val + 1))) ∧
          ‖Rw.Phi t (T'.tIn (i.val + 1))‖ ≤
            Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2 ∧
          ‖Ring.inverse (Rw.Phi t (T'.tIn (i.val + 1)))‖ ≤
            Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i / 2) ∧
        (IsUnit (Rw.Rhat t (T'.tIn (i.val + 1))) ∧ ‖Rw.Rhat t (T'.tIn (i.val + 1))‖ ≤ R / 2 ∧
          ‖Ring.inverse (Rw.Rhat t (T'.tIn (i.val + 1)))‖ ≤ R / 2) ∧
        (i.val + 1 ≤ k → ∀ x ∈ ball (0 : R2) (r₀ i), 2 * c ≤ gradSq (Rw.X t) x) ∧
        2 * c ≤ ‖Analysis.Poly.linVec (Rw.Xt t)‖ := by
  have hPeq : (Evolution.Tower.frameOf T k βnext Te).P (i.val + 1) = T'.P (i.val + 1) := by
    change Evolution.Tower.Pnorm T k βnext (i.val + 1) = T'.P (i.val + 1)
    unfold Evolution.Tower.Pnorm; rw [ite_eq_left hik, (hA.params _ hik).1]
  have hγL : Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i =
      2 * (T'.P (i.val + 1)).gammaStar :=
    stepFacts_suppliers_aux_gammaL_kinr0 (Evolution.Tower.frameOf T k βnext Te) r₀ i _ hPeq
      hr₀ hG.psi0_pos
  have hkin := records_layer_kin (T'.P (i.val + 1)) Rw K hS hAmp hG habs
  have htin : (T'.bg (i.val + 1) t₁).tIn ∈
      Icc (T'.bg (i.val + 1) t₁).tIn (T'.bg (i.val + 1) t₁).τ :=
    ⟨le_rfl, hS.wf.tIn_lt.le⟩
  have hrt : (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by cega
  refine ⟨Rw, hK, fun t ht ↦ ?_⟩
  obtain ⟨hX, hΦ, ⟨hRu, -, hRf, hRb⟩, hnd, hξ⟩ := hkin t ht
  obtain ⟨hΦu, -, hΦf, hΦb⟩ := hΦ _ htin
  have hkR : kinR (T'.P (i.val + 1)) C ≤ R / 2 := by linarith
  refine ⟨hX.trans hkR, ⟨hΦu, ?_, ?_⟩, ⟨hRu, hRf.trans hkR, hRb.trans hkR⟩, fun _ x hx ↦ ?_, ?_⟩
  · rw [hγL]; exact hΦf.trans (by linarith)
  · rw [hγL]; exact hΦb.trans (by linarith)
  · rw [hr₀] at hx
    exact hc.trans (hnd x hx)
  · exact hc.trans (hrt.trans hξ)

/-- On the history before `t k` the states lie in the half region. -/
private theorem stepFacts_suppliers_aux_halfRegion_b {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k))
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N)
    (Te R cc : ℝ) (r₀ : Fin (k + 1) → ℝ) (Bψ : ℝ)
    (hBψ : ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ)
    (hRg : ∀ m, 1 ≤ m → m ≤ k → 2 * kinR (T.P m) (Cg (T.P m).β) ≤ R) (hRψ : 2 * Bψ ≤ R)
    (hR3 : 2 * Real.sqrt 2 ≤ R) (hc : 2 * cc ≤ 1 / 8)
    (hr₀ : ∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1)))
    (hγch : ∀ i : Fin (k + 1), i.val = k →
      2 ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i) :
    ∀ s ∈ Icc 0 (T.t k), Evolution.Tower.historyOf T T' k βnext Te s ∈
      RegionHalf (Evolution.Tower.frameOf T k βnext Te) R cc r₀ := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hP' : ∀ n, n ≤ k → T'.P n = T.P n := fun n hn ↦ (hag.params n hn).1
  have hins : ∀ m, m ≤ k + 1 → T.tIn m ≤ T.t k := fun m hm ↦ by
    unfold TowerData.tIn; exact stepFacts_suppliers_aux_t_mono hSR _ _ (by omega) le_rfl
  have hψΩ : ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ R / 2 ∧ |T'.Om0 s| ≤ R / 2 := fun s hs ↦
    ⟨(hBψ s hs).1.trans (by linarith), (hBψ s hs).2.trans (by linarith)⟩
  have hJ := stepFacts_suppliers_aux_b_records hSR hSP hrun
  refine stepFacts_suppliers_aux_halfRegion_of_data T T' k βnext Te (T.t k) R cc r₀ hag hrun.2.1
      hins hψΩ fun i ↦ ?_
  by_cases hik : i.val + 1 ≤ k
  · obtain ⟨Rw, hK, hAmp, K, hS, hG, -⟩ := hJ (i.val + 1) (by omega) hik
    have hP := hP' (i.val + 1) hik
    have habs' := hthr (i.val + 1) (by omega) hik
    have hR' := hRg (i.val + 1) (by omega) hik
    have hr₀' := hr₀ i hik
    rw [← hP] at habs' hR' hr₀'
    exact stepFacts_suppliers_aux_parkedKinB T T' k βnext Te (T.t k) R cc r₀ hag i hik Rw hK K hS
        hAmp hG habs' hR' hc hr₀'
  · obtain ⟨iv, hlt⟩ := i
    have hiv : iv = k := by simp only at hik; omega
    subst hiv
    obtain ⟨Rw, hK, -⟩ := stepFacts_suppliers_aux_pr_kin hrun (iv + 1) (by omega) le_rfl
    have htin : T'.tIn (iv + 1) = T.t iv := stepFacts_suppliers_aux_tIn_child hrun
    have hBt : (T'.bg (iv + 1) (T.t iv)).tIn = T'.tIn (iv + 1) := rfl
    have hmemB : (T'.bg (iv + 1) (T.t iv)).tIn ∈
        Icc (T'.bg (iv + 1) (T.t iv)).tIn (T'.bg (iv + 1) (T.t iv)).τ :=
      ⟨le_rfl, by rw [hBt, htin]; exact le_rfl⟩
    have hM : 1 ≤ (T'.P (iv + 1)).M := by
      unfold LayerParams.M
      exact Nat.one_le_ceil_iff.2 (by have := (T'.P (iv + 1)).β_pos; positivity)
    obtain ⟨hpd, hlin, hsd⟩ :=
      stepFacts_suppliers_aux_phaseDatum_facts (T'.bg (iv + 1) (T.t iv)) (T'.P (iv + 1)).M hM
    have hX2 : Real.sqrt (1 + (T'.bg (iv + 1) (T.t iv)).Xin ^ 2) ≤ Real.sqrt 2 := by
      refine Real.sqrt_le_sqrt ?_
      rcases (T'.bg (iv + 1) (T.t iv)).hXin with h | h <;> rw [h] <;> norm_num
    have hX1 : 1 ≤ Real.sqrt (1 + (T'.bg (iv + 1) (T.t iv)).Xin ^ 2) :=
      Real.one_le_sqrt.2 (by nlinarith [sq_nonneg (T'.bg (iv + 1) (T.t iv)).Xin])
    refine ⟨Rw, hK, fun t ht ↦ ?_⟩
    have hteq : t = (T'.bg (iv + 1) (T.t iv)).tIn := by
      rw [hBt]; rw [htin] at ht ⊢; exact le_antisymm ht.2 ht.1
    rw [hteq]
    have hΦ : Rw.Phi (T'.bg (iv + 1) (T.t iv)).tIn (T'.bg (iv + 1) (T.t iv)).tIn =
        ContinuousLinearMap.id ℝ R2 := Rw.flow.init _ hmemB
    have hRh : Rw.Rhat (T'.bg (iv + 1) (T.t iv)).tIn (T'.bg (iv + 1) (T.t iv)).tIn =
        ContinuousLinearMap.id ℝ R2 := Rw.prop.init _ hmemB
    have hXt : Rw.Xt (T'.bg (iv + 1) (T.t iv)).tIn =
        Layer.phaseDatum (T'.bg (iv + 1) (T.t iv)) (T'.P (iv + 1)).M := Rw.phase.datum
    have hid1 : (ContinuousLinearMap.id ℝ R2) = (1 : R2 →L[ℝ] R2) := rfl
    have hn1 : ‖(1 : R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hγ2 := hγch ⟨iv, hlt⟩ rfl
    change ‖Rw.Xt (T'.bg (iv + 1) (T.t iv)).tIn‖ ≤ R / 2 ∧
      (IsUnit (Rw.Phi (T'.bg (iv + 1) (T.t iv)).tIn (T'.tIn (iv + 1))) ∧ _ ∧ _) ∧
        (IsUnit (Rw.Rhat (T'.bg (iv + 1) (T.t iv)).tIn (T'.tIn (iv + 1))) ∧ _ ∧ _) ∧ _ ∧ _
    rw [← hBt, hΦ, hRh, hid1, Ring.inverse_one, hXt]
    refine ⟨hpd.trans (hX2.trans (by linarith)),
        ⟨isUnit_one, hn1.trans (by linarith), hn1.trans (by linarith)⟩,
      ⟨isUnit_one, hn1.trans (by linarith), hn1.trans (by linarith)⟩, fun h ↦
        absurd h (by omega), ?_⟩
    rw [hlin, hsd]
    linarith

/-- Small balls around the history before `t k` lie in the region of the tower equation. -/
theorem stepFacts_suppliers_aux_hmem_b {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k)
    {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k) {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k))
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N)
    (Te R cc : ℝ) (r₀ : Fin (k + 1) → ℝ) (Bψ ρ γ : ℝ)
    (hρ : ∀ γ' : ℝ, (∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T k βnext Te) R cc r₀, ∀ r, 0 < r → r ≤ ρ →
        closedBall z₀ r ⊆ Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ' cc r₀)
    (hγ : ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ)
    (hBψ : ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ)
    (hRg : ∀ m, 1 ≤ m → m ≤ k → 2 * kinR (T.P m) (Cg (T.P m).β) ≤ R) (hRψ : 2 * Bψ ≤ R)
    (hR3 : 2 * Real.sqrt 2 ≤ R) (hc : 2 * cc ≤ 1 / 8)
    (hr₀ : ∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1)))
    (hγch : ∀ i : Fin (k + 1), i.val = k →
      2 ≤ Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i) :
    ∀ r, 0 < r → r ≤ ρ → ∀ s ∈ Icc 0 (T.t k),
      closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r ⊆
      Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ cc r₀ := by
  have hhalf := stepFacts_suppliers_aux_halfRegion_b hSR hSP hrun hthr Te R cc r₀ Bψ hBψ hRg hRψ
      hR3 hc hr₀ hγch
  exact fun r hr hrρ s hs ↦ hρ γ hγ _ (hhalf s hs) r hr hrρ

/-- The layers of a partial run that stops at `t k` are smooth in space. -/
theorem stepFacts_suppliers_aux_hsm_b {κ : ℝ} {Pr : Profiles}
    {T T' : TowerData κ Pr} {k : ℕ}
    (hSR : T.StateRed k) {Cg : ℝ → ℝ} (hSP : T.StatePDE Cg k)
    {c : ControlMember flatScheme} {βnext : ℝ}
    (hrun : IsPartialRun T T' k c βnext (T.t k)) (hB' : T'.BaseOK)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N) :
    ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) (T.t k), 0 ≤ s → ContDiff ℝ ∞ (T'.uL i s) ∧
    ContDiff ℝ ∞ (T'.omL i s) := by
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hthr' : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T'.P m).β (Cg (T'.P m).β) (T'.P m).N :=
    fun m hm1 hmk ↦ by
    rw [(hag.params m hmk).1]; exact hthr m hm1 hmk
  intro i hik s hs hs0
  obtain ⟨hu, hom, -⟩ := stepFacts_suppliers_aux_hsmRun Cg T' k (T.t k) hB'
      (stepFacts_suppliers_aux_pr_kin hrun)
    (stepFacts_suppliers_aux_b_records hSR hSP hrun) hthr' i hik s hs hs0
  exact ⟨hu, hom⟩

/-- On the history up to `t₁ > t k` the states lie in the half region. -/
private theorem stepFacts_suppliers_aux_halfRegion_a {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr}
    {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed k) {Cg : ℝ → ℝ} {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (hrun : IsPartialRun T T' k c βnext t₁) (htk : T.t k < t₁)
    (hJ : ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N)
    (hwf : (T'.bg (k + 1) t₁).WellFormed) (hAf1 : 1 ≤ (T'.bg (k + 1) t₁).Aflat)
    {KD KG KU Tlen : ℝ} (hKD0 : 0 ≤ KD) (hKG0 : 0 ≤ KG) (hKU0 : 0 ≤ KU)
    (hKD : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD)
    (hKG : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG)
    (hlen : t₁ - T.t k ≤ Tlen)
    (hKU : ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
      |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU)
    (Te R cc : ℝ) (r₀ : Fin (k + 1) → ℝ) (Bψ : ℝ)
    (hBψ : ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ)
    (hψΩa : ∀ u ∈ Icc (T.t k) t₁, |T'.ψ u| ≤ R / 2 ∧ |T'.Om0 u| ≤ R / 2)
    (hRg : ∀ m, 1 ≤ m → m ≤ k → 2 * kinR (T.P m) (Cg (T.P m).β) ≤ R) (hRψ : 2 * Bψ ≤ R)
          (hc : 2 * cc ≤ 1 / 8)
    (hr₀ : ∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1)))
    (hRX : 2 *
          (Real.exp (2 * (((Evolution.Tower.pNorm βnext).M : ℝ) + 1) ^ 2 *
            ((Evolution.Tower.pNorm βnext).M.factorial : ℝ) ^ 2 *
      KU * Tlen) * Real.sqrt 2) ≤ R)
    (hRR : 2 * Real.exp (Real.sqrt (κ * KG) * (KG * Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
      Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen) ≤ R)
    (hγch : ∀ i : Fin (k + 1), i.val = k → 2 * Real.exp (KD * Tlen) ≤
          Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i)
    (hcch : 2 * cc ≤ Real.exp (-(KD * Tlen)) * Real.sqrt 2) :
    ∀ s ∈ Icc 0 t₁, Evolution.Tower.historyOf T T' k βnext Te s ∈
          RegionHalf (Evolution.Tower.frameOf T k βnext Te) R cc r₀ := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hβ : (T'.P (k + 1)).β = βnext := hrun.2.1
  have hP' : ∀ n, n ≤ k → T'.P n = T.P n := fun n hn ↦ (hag.params n hn).1
  have hins : ∀ m, m ≤ k + 1 → T.tIn m ≤ t₁ := fun m hm ↦ by
    unfold TowerData.tIn
    exact (stepFacts_suppliers_aux_t_mono hSR _ _ (by omega) le_rfl).trans htk.le
  have htk0 : 0 ≤ T.t k := stepFacts_suppliers_aux_t_nonneg hSR k le_rfl
  have hψΩ : ∀ s ∈ Icc 0 t₁, |T'.ψ s| ≤ R / 2 ∧ |T'.Om0 s| ≤ R / 2 := by grind
  have hM : (T'.P (k + 1)).M = (Evolution.Tower.pNorm βnext).M := by
    have hb : 0 < βnext ∧ βnext ≤ 1 / 80 := by
      rw [← hβ]; exact ⟨(T'.P (k + 1)).β_pos, (T'.P (k + 1)).β_le⟩
    have hpb : (Evolution.Tower.pNorm βnext).β = (T'.P (k + 1)).β := by
      unfold Evolution.Tower.pNorm; rw [dite_eq_left hb, hβ]
    unfold LayerParams.M; rw [hpb]
  rw [← hM] at hRX
  refine stepFacts_suppliers_aux_halfRegion_of_data T T' k βnext Te t₁ R cc r₀ hag hβ
      hins hψΩ fun i ↦ ?_
  by_cases hik : i.val + 1 ≤ k
  · obtain ⟨Rw, hK, hAmp, K, hS, hG, -⟩ := hJ (i.val + 1) (by omega) hik
    have hP := hP' (i.val + 1) hik
    have habs' := hthr (i.val + 1) (by omega) hik
    have hR' := hRg (i.val + 1) (by omega) hik
    have hr₀' := hr₀ i hik
    rw [← hP] at habs' hR' hr₀'
    exact stepFacts_suppliers_aux_parkedKinB T T' k βnext Te t₁ R cc r₀ hag i hik Rw hK K hS hAmp hG
        habs' hR' hc hr₀'
  · obtain ⟨iv, hlt⟩ := i
    have hiv : iv = k := by simp only at hik; omega
    subst hiv
    obtain ⟨Rw, hK, -, hB⟩ :=
      stepFacts_suppliers_aux_child_data T T' iv hk c βnext t₁ hrun hκ htk hwf hAf1
      hKD0 hKG0 hKU0 hKD hKG hlen hKU
    have hγ2 := hγch ⟨iv, hlt⟩ rfl
    refine ⟨Rw, hK, fun t ht ↦ ?_⟩
    obtain ⟨hXt, ⟨hΦu, hΦf, hΦb⟩, ⟨hRu, hRf, hRb⟩, hlo, -, -⟩ := hB t ht
    refine ⟨hXt.trans (by linarith), ⟨hΦu, hΦf.trans (by linarith), hΦb.trans (by linarith)⟩,
      ⟨hRu, hRf.trans (by linarith), hRb.trans (by linarith)⟩, fun h ↦ absurd h (by omega),
        hcch.trans hlo⟩

/-- Small balls around the history up to `t₁` lie in the region of the tower equation. -/
theorem stepFacts_suppliers_aux_hmem_a {κ : ℝ} {Pr : Profiles} {T T' : TowerData κ Pr}
    {k : ℕ} (hk : 1 ≤ k)
    (hSR : T.StateRed k) {Cg : ℝ → ℝ} {c : ControlMember flatScheme} {βnext t₁ : ℝ}
    (hrun : IsPartialRun T T' k c βnext t₁) (htk : T.t k < t₁)
    (hJ : ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N)
    (hwf : (T'.bg (k + 1) t₁).WellFormed) (hAf1 : 1 ≤ (T'.bg (k + 1) t₁).Aflat)
    {KD KG KU Tlen : ℝ} (hKD0 : 0 ≤ KD) (hKG0 : 0 ≤ KG) (hKU0 : 0 ≤ KU)
    (hKD : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).D t‖ ≤ KD)
    (hKG : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG)
    (hlen : t₁ - T.t k ≤ Tlen)
    (hKU : ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
      |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU)
    (Te R cc : ℝ) (r₀ : Fin (k + 1) → ℝ) (Bψ ρ γ : ℝ)
    (hρ : ∀ γ' : ℝ, (∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ') →
      ∀ z₀ ∈ RegionHalf (Evolution.Tower.frameOf T k βnext Te) R cc r₀, ∀ r, 0 < r → r ≤ ρ →
        closedBall z₀ r ⊆ Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ' cc r₀)
    (hγ : ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i ≤ γ)
    (hBψ : ∀ s ∈ Icc 0 (T.t k), |T'.ψ s| ≤ Bψ ∧ |T'.Om0 s| ≤ Bψ)
    (hψΩa : ∀ u ∈ Icc (T.t k) t₁, |T'.ψ u| ≤ R / 2 ∧ |T'.Om0 u| ≤ R / 2)
    (hRg : ∀ m, 1 ≤ m → m ≤ k → 2 * kinR (T.P m) (Cg (T.P m).β) ≤ R) (hRψ : 2 * Bψ ≤ R)
          (hc : 2 * cc ≤ 1 / 8)
    (hr₀ : ∀ i : Fin (k + 1), i.val + 1 ≤ k → r₀ i = kinr0 (T.P (i.val + 1)))
    (hRX : 2 *
          (Real.exp (2 * (((Evolution.Tower.pNorm βnext).M : ℝ) + 1) ^ 2 *
            ((Evolution.Tower.pNorm βnext).M.factorial : ℝ) ^ 2 *
      KU * Tlen) * Real.sqrt 2) ≤ R)
    (hRR : 2 * Real.exp (Real.sqrt (κ * KG) * (KG * Real.exp (2 * (KD * Tlen)) / Real.sqrt 2 +
      Real.exp (KD * Tlen) * Real.sqrt 2) * Tlen) ≤ R)
    (hγch : ∀ i : Fin (k + 1), i.val = k → 2 * Real.exp (KD * Tlen) ≤
          Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Te) r₀ i)
    (hcch : 2 * cc ≤ Real.exp (-(KD * Tlen)) * Real.sqrt 2) :
    ∀ r, 0 < r → r ≤ ρ → ∀ s ∈ Icc 0 t₁,
          closedBall (Evolution.Tower.historyOf T T' k βnext Te s) r ⊆
      Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Te) R γ cc r₀ := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  have hhalf := stepFacts_suppliers_aux_halfRegion_a hk hSR hrun htk hJ hthr hwf hAf1 hKD0 hKG0
      hKU0 hKD hKG hlen hKU
    Te R cc r₀ Bψ hBψ hψΩa hRg hRψ hc hr₀ hRX hRR hγch hcch
  exact fun r hr hrρ s hs ↦ hρ γ hγ _ (hhalf s hs) r hr hrρ

/-- The step facts for a partial run that stops at `t k`. -/
theorem stepFacts_suppliers_aux_branch_b {κ : ℝ} {Pr : Profiles} {Cg : ℝ → ℝ} {T : TowerData κ Pr}
    {k : ℕ} (hk : 1 ≤ k)
    {βnext : ℝ} (hS : T.State Cg k) {c : ControlMember flatScheme}
    {T' : TowerData κ Pr}
    (hrun : IsPartialRun T T' k c βnext (T.t k)) (hB' : T'.BaseOK)
    (hAf1 : 1 ≤ (T'.bg (k + 1) (T.t k)).Aflat)
    (Γ : Evolution.Tower.StepConsts k)
    (hbox : Γ.box.Valid) (hr : 0 < Γ.r) (hr1 : Γ.r ≤ 1) (hR0 : 0 ≤ Γ.R)
    (hγ1 : 1 ≤ Γ.γ) (hc : 0 < Γ.c)
    (hr₀ : ∀ i, 0 < Γ.r₀ i) (hγL1 : ∀ i, 1 ≤
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.r₀ i)
    (hγLle : ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.r₀ i ≤ Γ.γ)
    (hroom : T.t k + Γ.r ≤ Γ.box.Tera) (hD : Γ.box.Dlo ≤ c.D ∧ c.D ≤ Γ.box.Dhi)
    (hRg : ∀ n, 1 ≤ n → n ≤ k → (T.P n).gauge (Cg (T.P n).β) ≤ Γ.R)
    (hRch : (T.bg (k + 1) (T.t k)).Aflat ≤ Γ.R)
    (hlev : Γ.box.levFloor < Real.sqrt 2 * (3.2 / T.psi0 k) / Real.sqrt (1 + 1 ^ 2) / 2)
    (hrlev : Γ.r ≤ Real.sqrt 2 * (3.2 / T.psi0 k) / Real.sqrt (1 + 1 ^ 2) /
      (8 * (Real.sqrt 2 + 5.7 / T.psi0 k + 2)))
    (hrg : Γ.r ≤ Real.exp (T.P k).Λ / 2)
    (hpsiLo : Γ.box.psiLo ≤ T.steerSched (k + 1) *
      (2 * (κ * (Real.exp 0.123 * T.Aflat k))) ^ (-(1 / 3 : ℝ)))
    (hpsiHi : T.steerSched (k + 1) * (0.9 * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) ^
      (-(1 / 3 : ℝ)) ≤ Γ.box.psiHi)
    (hsmall : κ * ((T.P k).thetaSeed * T.N k *
      (Γ.r * (5.7 / T.psi0 k + 2) + Real.exp (T.P k).Λ * (2 * Γ.r))) ≤
      κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) / 10)
    (hmem : ∀ s ∈ Icc 0 (T.t k),
      closedBall (Evolution.Tower.historyOf T T' k βnext Γ.box.Tera s) Γ.r ⊆
      Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
    (hsm : ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) (T.t k), 0 ≤ s → ContDiff ℝ ∞ (T'.uL i s) ∧
      ContDiff ℝ ∞ (T'.omL i s)) :
    Evolution.Tower.StepFacts T T' k βnext c (T.t k) Γ := by
  have hκ : 0 < κ := hS.1.toStateCore.kappa_pos
  have hSR := hS.1
  have hSP := hS.2
  have hag := stepFacts_suppliers_aux_pr_agrees hrun
  have hms : T.t k < T'.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt hrun
  have hTe : T.t k ≤ Γ.box.Tera := by linarith
  obtain ⟨_, hϖ⟩ := stepFacts_suppliers_aux_psi0_pos hSR hk hrun
  have hψk : 0 < T.psi0 k := stepFacts_suppliers_aux_psi0_prefix_pos hSR k hk le_rfl
  obtain ⟨hplev, hprel, hpnC, hpnP, hpg⟩ := stepFacts_suppliers_aux_b_pointdata hSR hSP hk hrun
  have hvac : ∀ sv : ℝ, Evolution.Tower.Crossed T' k sv → ¬ T'.ofSlow k sv ≤ T.t k := fun sv hsv ↦
    not_le.2 (stepFacts_suppliers_aux_ofSlow_gt hϖ hms hsv.1)
  have hJ := stepFacts_suppliers_aux_b_records hSR hSP hrun
  have hP' : ∀ n, n ≤ k → T'.P n = T.P n := fun n hn ↦ (hag.params n hn).1
  have htIn' : ∀ n, 1 ≤ n → n ≤ k + 1 → T'.tIn n = T.tIn n := fun n hn1 hn ↦ by
    unfold TowerData.tIn; exact (hag.times (n - 1) (by omega)).1
  have hsteer : (T'.P (k + 1)).steer = T.steerSched (k + 1) := hrun.2.2.1
  exact
    { boxOK := hbox
      r_pos := hr
      frameOK := stepFacts_suppliers_aux_frameOK hSR βnext Γ.box.Tera hTe hR0 hγ1
          hc hr₀ hγL1 hγLle
      tk_nonneg := stepFacts_suppliers_aux_t_nonneg hSR k le_rfl
      room := hroom
      cont := stepFacts_suppliers_aux_cont_of_times T T' k c βnext (T.t k) Γ.box.Tera
          hrun hSR.t_zero
        (stepFacts_suppliers_aux_t_mono hSR)
      mem := hmem
      histOK := by
        refine stepFacts_suppliers_aux_histOK_of_data_of_times T T' k c βnext (T.t k)
            Γ.box.Tera hrun hB'
          hSR.t_zero (stepFacts_suppliers_aux_t_mono hSR) le_rfl hsm ?_
        intro n hn1 hn
        rcases Nat.lt_or_ge k n with hlt | hle
        · have hnk : n = k + 1 := by omega
          subst hnk
          have hbg : T'.bg (k + 1) (T.t k) = T.bg (k + 1) (T.t k) :=
            bg_eq_of_agrees T T' k hag (k + 1) le_rfl
              (by unfold TowerData.tIn; rw [Nat.add_sub_cancel]) (T.t k) le_rfl
          exact ⟨hAf1, by rw [hbg]; exact hRch⟩
        · obtain ⟨R, -, -, K, -, hG, -⟩ := hJ n hn1 hle
          refine ⟨hG.Aflat.1, hG.Aflat.2.trans ?_⟩
          rw [hP' n hle]
          exact hRg n hn1 hle
      psi0 := fun h ↦ absurd h (not_le.2 hms)
      varpi := fun h ↦ absurd h (not_le.2 hms)
      manStart := fun h ↦ absurd h (not_le.2 hms)
      D := hD
      level := by
        intro s hs z hz
        have hcP : 0 < 3.2 / T.psi0 k := by positivity
        have h := stepFacts_suppliers_aux_level_of_data_of_times T T' k βnext (T.t k)
          (stepFacts_suppliers_aux_t_mono hSR) (K := 1) (cC := Real.sqrt 2)
          (cP := 3.2 / T.psi0 k) (BC := Real.sqrt 2) (BP := 5.7 / T.psi0 k) hcP
          (Real.sqrt_nonneg _) (by positivity) hplev hprel hpnC hpnP
          (Real.sqrt 2 * (3.2 / T.psi0 k) / Real.sqrt (1 + 1 ^ 2) / 2) (by positivity) le_rfl
            Γ.r hr hr1 hrlev
          Γ.box.Tera s hs z hz
        exact lt_of_lt_of_le hlev h
      growth := by
        intro s hs z hz
        exact stepFacts_suppliers_aux_growth_of_data T T' k βnext (T.t k) hag hSR hpg Γ.r hr hrg
          Γ.box.Tera s hs z hz
      rampEnded := stepFacts_suppliers_aux_rampEnded hSR hk
      manStart1 := stepFacts_suppliers_aux_manStart1 hSR hk
      hk := hk
      histOdd := by
        refine stepFacts_suppliers_aux_histOdd_of_data_of_times
            (stepFacts_suppliers_aux_t_mono hSR) βnext
          Γ.box.Tera (T.t k) le_rfl fun i t ht ↦ ?_
        rcases Nat.lt_or_ge i.val k with hlt | hge
        · have hodd := stepFacts_suppliers_aux_odd_of_J1 hJ (i.val + 1) (by omega) (by omega)
          exact hodd t (by rw [htIn' (i.val + 1) (by omega) (by omega)]; exact ht)
        · have hi : i.val = k := by have := i.2; omega
          have hodd := stepFacts_suppliers_aux_odd_child_rest hrun
          rw [hi] at ht ⊢
          exact hodd t ht
      steer_pos := by
        rw [hsteer]; exact stepFacts_suppliers_aux_steerSched_pos hSR (k + 1) (by omega) le_rfl
      tmono := stepFacts_suppliers_aux_t_mono hSR _ _ (Nat.sub_le k 1) le_rfl
      svCoast := fun sv hsv hle ↦ absurd hle (hvac sv hsv)
      psiAtSwitch := by
        intro s hs z hz
        have hpath := stepFacts_suppliers_aux_b_psipath hSR hSP hk hrun
        have hA : 0 < T.Aflat k := stepFacts_suppliers_aux_Aflat_pos hSR k le_rfl
        have haLo : 0 < κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) := by positivity
        have haLH : κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) ≤
            κ * (Real.exp 0.123 * T.Aflat k) := by
          grind
        have hθ : 0 ≤ (T'.P (k + 1)).steer := by
          rw [hsteer]
          exact (stepFacts_suppliers_aux_steerSched_pos hSR (k + 1) (by omega) le_rfl).le
        have h := stepFacts_suppliers_aux_psiAtSwitch_of_data T T' k hk βnext (T.t k) hag hSR hθ
          haLo haLH
          (Real.exp_pos _).le hpath Γ.r hr hr1 hsmall Γ.box.Tera s hs z hz
        rw [hsteer] at h ⊢
        exact ⟨hpsiLo.trans h.1, h.2.trans hpsiHi⟩
      reads := fun sv hsv hle ↦ absurd hle (hvac sv hsv)
      slope := fun sv σv hsv hle ↦ absurd hle (hvac sv hsv) }

/-- The step facts for a partial run that has gone past `t k` with its records. -/
theorem stepFacts_suppliers_aux_branch_a {κ : ℝ} {Pr : Profiles} {Cg Cε : ℝ → ℝ}
    {T : TowerData κ Pr} {k : ℕ} (hk : 1 ≤ k)
    {βnext : ℝ} (hSR : T.StateRed k)
    (hthr : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T.P m).β (Cg (T.P m).β) (T.P m).N)
    {c : ControlMember flatScheme} {T' : TowerData κ Pr} {t₁ : ℝ} (htk : T.t k < t₁)
    (hrun : IsPartialRun T T' k c βnext t₁) (hB' : T'.BaseOK) (hwf : (T'.bg (k + 1) t₁).WellFormed)
    (hAf1 : 1 ≤ (T'.bg (k + 1) t₁).Aflat) (hrec : ∀ s ∈ Icc (T.t k) t₁, StageRecords Cg Cε T T' k s)
    (Γ : Evolution.Tower.StepConsts k)
    (hbox : Γ.box.Valid) (hr : 0 < Γ.r) (hr1 : Γ.r ≤ 1) (hR0 : 0 ≤ Γ.R)
    (hγ1 : 1 ≤ Γ.γ) (hc : 0 < Γ.c)
    (hr₀ : ∀ i, 0 < Γ.r₀ i) (hγL1 : ∀ i, 1 ≤
      Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.r₀ i)
    (hγLle : ∀ i, Evolution.Tower.γL (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.r₀ i ≤ Γ.γ)
    (hroom : t₁ + Γ.r ≤ Γ.box.Tera) (hD : Γ.box.Dlo ≤ c.D ∧ c.D ≤ Γ.box.Dhi)
    {Tlen KD KG : ℝ} (hlen : t₁ - T.t k ≤ Tlen)
    (hKDdef : KD = 1 + ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i)
    (hKGdef : KG = ∑ i ∈ Finset.range (k + 1), (1 + |T.epsJ Cε i|) * (Real.exp 0.123 * T.Aflat i))
    (hmem : ∀ s ∈ Icc 0 t₁, closedBall (Evolution.Tower.historyOf T T' k βnext Γ.box.Tera s) Γ.r ⊆
      Evolution.Tower.Region (Evolution.Tower.frameOf T k βnext Γ.box.Tera) Γ.R Γ.γ Γ.c Γ.r₀)
    (hRg : ∀ n, 1 ≤ n → n ≤ k → (T.P n).gauge (Cg (T.P n).β) ≤ Γ.R) (hRch : KG ≤ Γ.R)
    (hlevFloor : Γ.box.levFloor <
      Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
        (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
        Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) *
                (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^ 2) / 2)
    (hrlev : Γ.r ≤ Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
      (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
        Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) *
                (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^ 2) /
        (8 * (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2)))
    (hrg : Γ.r ≤ Real.exp (-(1e-6 : ℝ)) * T.Aflat k /
      ((T.P k).gammaStar * T.N k * (T.P k).thetaSeed) / 2)
    (hpsiLo : Γ.box.psiLo ≤ T.steerSched (k + 1) *
      (2 * (κ * (Real.exp 0.123 * T.Aflat k))) ^ (-(1 / 3 : ℝ)))
    (hpsiHi : T.steerSched (k + 1) * (0.9 * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) ^
      (-(1 / 3 : ℝ)) ≤ Γ.box.psiHi)
    (hvarpiLo : Γ.box.varpiLo ≤ T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^
      (-(1 / 3 : ℝ)) *
      Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)))
    (hvarpiHi : T.steerSched (k + 1) * (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
      Real.sqrt (κ * (Real.exp 0.123 * T.Aflat k)) ≤ Γ.box.varpiHi)
    (hsmall : κ * ((T.P k).thetaSeed * T.N k * (Γ.r * ((T.P k).gammaStar + 2) +
      2 * (T.P k).thetaPark / (T.P k).thetaSeed * (2 * Γ.r))) ≤
        κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) / 10)
    (hCfloor : Γ.box.Cfloor < 1 / 2) (hChi : 8 < Γ.box.Chi)
    (hδ1 : 2 * Γ.r * (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2) ≤
      Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
        (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
        Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
            2) / 2 / 8)
    (hδ2 : Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar *
        (2 * Γ.r * (Real.exp (KD * Tlen) * Real.sqrt 2 + (T.P k).gammaStar + 2)) ≤
      (Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
        (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
        Real.sqrt
          (1 +
            (max 1
              (7 / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^
            2) / 2) ^ 2 / 8)
    (hsig : ∀ σH : ℝ, σH = (2 * KD * ((Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) /
          (Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
            (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
            Real.sqrt
              (1 +
                (max 1
                  (7 / (T.steerSched (k + 1) *
                    (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^ 2) / 2)) *
          (1 + (Real.exp (KD * Tlen) * Real.sqrt 2 * (T.P k).gammaStar) /
          (Real.exp (-(KD * Tlen)) * Real.sqrt 2 *
            (Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k)) /
            Real.sqrt
              (1 +
                (max 1
                  (7 / (T.steerSched (k + 1) *
                    (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ))))) ^ 2) / 2)))
          / (T.steerSched (k + 1) * (κ * (Real.exp 0.123 * T.Aflat k)) ^ (-(1 / 3 : ℝ)) *
              Real.sqrt (κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k))) * (4 / 3) +
                7 * (Real.exp (-4) / flatZ) * 2 →
      Γ.box.sigLo ≤ -σH ∧ σH ≤ Γ.box.sigHi)
    {KU : ℝ} (hKU0 : 0 ≤ KU)
    (hKU : ∀ t ∈ Icc (T.t k) t₁, ∀ (q : Fin 2) (a b : ℕ), a + b ≤ (T'.P (k + 1)).M →
      |Analysis.mixedPartial a b (fun x ↦ (T'.bg (k + 1) t₁).U t x q) 0| ≤ KU) :
    Evolution.Tower.StepFacts T T' k βnext c t₁ Γ := by
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  set θ : ℝ := T.steerSched (k + 1)
  set aLo : ℝ := κ * (Real.exp (-(1e-6 : ℝ)) * T.Aflat k) with haLo
  set aHi : ℝ := κ * (Real.exp 0.123 * T.Aflat k) with haHi
  set pLo : ℝ := θ * aHi ^ (-(1 / 3 : ℝ))
  set pHi : ℝ := θ * aLo ^ (-(1 / 3 : ℝ))
  set cP : ℝ := Real.exp (-(1e-6 : ℝ)) * T.Aflat k / (2 * (T.P k).thetaPark * T.N k) with hcP
  set BP : ℝ := (T.P k).gammaStar with hBP
  set cC : ℝ := Real.exp (-(KD * Tlen)) * Real.sqrt 2
  set BC : ℝ := Real.exp (KD * Tlen) * Real.sqrt 2
  set Kr : ℝ := max 1 (7 / pLo)
  set m₀ : ℝ := cC * cP / Real.sqrt (1 + Kr ^ 2)
  set ℓ : ℝ := m₀ / 2 with hℓ
  have hA := stepFacts_suppliers_aux_pr_agrees hrun
  have hms : T.t k < T'.manStart (k + 1) := stepFacts_suppliers_aux_pr_lt hrun
  have hTe : T.t k ≤ Γ.box.Tera := by linarith
  have ht1mem : t₁ ∈ Icc (T.t k) t₁ := ⟨htk.le, le_rfl⟩
  obtain ⟨_, _, _, htIn', _, htall⟩ := stepFacts_suppliers_aux_agree T T' k hk hA hSR
  have hP'' : ∀ n, n ≤ k → T'.P n = T.P n := fun n hn ↦ (hA.params n hn).1
  have hflat : 0 < T.Aflat k := hSR.Aflat_pos k le_rfl
  have hθpos : 0 < θ := stepFacts_suppliers_aux_steerSched_pos hSR (k + 1) (by omega) le_rfl
  have hsteer : (T'.P (k + 1)).steer = θ := hrun.2.2.1
  obtain ⟨hψpos, hϖ0⟩ := stepFacts_suppliers_aux_psi0_pos hSR hk hrun
  have haLo0 : 0 < aLo := by positivity
  have haHi0 : 0 < aHi := by positivity
  have haLH : aLo ≤ aHi := by
    rw [haLo, haHi]
    exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num)) hflat.le) hκ.le
  have hpLo0 : 0 < pLo := by positivity
  have hpHi1 : pHi ≤ 1 / 100 := stepFacts_suppliers_aux_psiHi_exp T k hk hSR
  have hanti : ∀ {a b : ℝ}, 0 < a → a ≤ b → b ^ (-(1 / 3 : ℝ)) ≤ a ^ (-(1 / 3 : ℝ)) := fun ha hab ↦
    Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)
  have hψbox : T'.manStart (k + 1) ≤ t₁ → (pLo ≤ T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ pHi) ∧
      (pLo * Real.sqrt aLo ≤ T'.varpiS k ∧ T'.varpiS k ≤ pHi * Real.sqrt aHi) := fun hman ↦
    stepFacts_suppliers_aux_psi0 Cg Cε T T' k hk c βnext t₁ hrun hSR hθpos hrec hman
  have hψsmall : T'.manStart (k + 1) ≤ t₁ → T'.psi0 (k + 1) ≤ 1 / 100 :=
    fun h ↦ ((hψbox h).1.2).trans hpHi1
  have hKD0 : 0 ≤ KD := by
    rw [hKDdef]
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), (3.3 + |T.epsJ Cε i|) * T.sigmaFlat i :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  have hKG0 : 0 ≤ KG := by
    rw [hKGdef]
    exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (hSR.Aflat_pos i
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 ‹_›))).le)
  have hKDb : ∀ m, m ≤ k + 1 → ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg m t₁).D t‖ ≤ KD := fun m hm t ht ↦ by
    rw [hKDdef]
    exact ((stepFacts_suppliers_aux_KDG Cg Cε T T' k hk c βnext t₁ hrun
        hSR hrec m hm t ht).1).trans
      (stepFacts_suppliers_aux_KD_dom Cε T k m hm)
  have hKGb : ∀ t ∈ Icc (T.t k) t₁, ‖(T'.bg (k + 1) t₁).G t‖ ≤ KG := fun t ht ↦ by
    rw [hKGdef]
    exact (stepFacts_suppliers_aux_KDG Cg Cε T T' k hk c βnext t₁ hrun hSR
      hrec (k + 1) le_rfl t ht).2
  have hlever := stepFacts_suppliers_aux_lever_path Cg Cε T T' k hk c βnext t₁ hrun hSR hrec
  obtain ⟨Rw, hRw, htInc, hchild⟩ :=
    stepFacts_suppliers_aux_child_data T T' k hk c βnext t₁ hrun hκ htk hwf hAf1
    hKD0 hKG0 hKU0 (hKDb (k + 1) le_rfl) hKGb hlen hKU
  obtain ⟨hCrel, hCpost⟩ :=
    stepFacts_suppliers_aux_childC Cg Cε T T' k hk c βnext t₁ hrun hSR hrec hpLo0 hpHi1 hψpos
    (fun h ↦ (hψbox h).1)
  have hnC : ∀ s ∈ Icc (T.t k) t₁, cC ≤ ‖T'.xiN (k + 1) s‖ ∧ ‖T'.xiN (k + 1) s‖ ≤ BC := by
    intro s hs
    have hs' : s ∈ Icc (T'.tIn (k + 1)) t₁ := by rw [htInc]; exact hs
    obtain ⟨-, -, -, hlo, hhi, heq⟩ := hchild s hs'
    rw [heq] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hnP : ∀ s ∈ Icc (T.t k) t₁, cP ≤ ‖T'.xiN k s‖ ∧ ‖T'.xiN k s‖ ≤ BP := fun s hs ↦
    ⟨(hlever s hs).2.2.2.2.1, (hlever s hs).2.2.2.1⟩
  have hcP0 : 0 < cP := by
    rw [hcP]
    have := (T.P k).thetaPark
    have hpark : 0 < (T.P k).thetaPark := by
      unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
    have hN : 0 < T.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T k
    positivity
  have hBC0 : 0 ≤ BC := by positivity
  have hψk : 0 < T.psi0 k := stepFacts_suppliers_aux_psi0_prefix_pos hSR k hk le_rfl
  have hγs : 0 < (T.P k).gammaStar := by
    unfold LayerParams.gammaStar
    have : (T.P k).psi0 = T.psi0 k := by simp [TowerData.psi0]
    rw [this]; positivity
  have hBP0 : 0 ≤ BP := by rw [hBP]; exact hγs.le
  have hseed : 0 < (T.P k).thetaSeed := by
    unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hℓ0 : 0 < ℓ := by positivity
  have hlevBall : ∀ s ∈ Icc (T.t k) t₁,
      ∀ z ∈ closedBall (Evolution.Tower.historyOf T T' k βnext Γ.box.Tera s) Γ.r,
      ℓ ≤ Evolution.Tower.level (Evolution.Tower.frameOf T k βnext Γ.box.Tera) z :=
    stepFacts_suppliers_aux_level_of_data_of_times T T' k βnext t₁
      (stepFacts_suppliers_aux_t_mono hSR)
      hcP0 hBC0 hBP0
      (fun s hs ↦ (hCrel s hs).1) (fun s hs ↦ (hCrel s hs).2) hnC hnP ℓ hℓ0 (by rw [hℓ]) Γ.r hr hr1
      hrlev Γ.box.Tera
  have hJ1 : ∀ m, 1 ≤ m → m ≤ k →
      ∃ R : RecipeKin κ (T'.P m).M (T'.bg m t₁), T'.IsKinOn m t₁ R ∧ Layer.AmpBound (T'.P m) R ∧
        ∃ K : S4Const, S4Hyp R (T'.P m) K ∧
        GaugeHyp κ (T'.P m) (T'.bg m t₁) K (T'.N (m - 1)) (Cg (T'.P m).β) ∧
          Layer.S4GlobalHyp (T'.bg m t₁) (T'.P m) K :=
            fun m hm1 hm ↦ ((hrec t₁ ht1mem).2.2.1 m hm1 hm).1
  have hthr' : ∀ m, 1 ≤ m → m ≤ k → AbsExplicit (T'.P m).β (Cg (T'.P m).β) (T'.P m).N :=
    fun m hm1 hm ↦ by
    rw [hP'' m hm]; exact hthr m hm1 hm
  have hsm := stepFacts_suppliers_aux_hsmRun Cg T' k t₁ hB'
      (stepFacts_suppliers_aux_pr_kin hrun) hJ1 hthr'
  have hsm' : ∀ i, i ≤ k → ∀ s ∈ Icc (T'.tIn i) t₁, 0 ≤ s → ContDiff ℝ ∞ (T'.uL i s) ∧
      ContDiff ℝ ∞ (T'.omL i s) :=
    fun i hi s hs hs0 ↦ ⟨(hsm i hi s hs hs0).1, (hsm i hi s hs hs0).2.1⟩
  have hvLo0 : 0 < pLo * Real.sqrt aLo := by positivity
  exact
    { boxOK := hbox
      r_pos := hr
      frameOK := stepFacts_suppliers_aux_frameOK hSR βnext Γ.box.Tera hTe hR0 hγ1
          hc hr₀ hγL1 hγLle
      tk_nonneg := stepFacts_suppliers_aux_t_nonneg hSR k le_rfl
      room := hroom
      cont := stepFacts_suppliers_aux_cont_of_times T T' k c βnext t₁ Γ.box.Tera hrun hSR.t_zero
        (stepFacts_suppliers_aux_t_mono hSR)
      mem := hmem
      histOK := by
        refine stepFacts_suppliers_aux_histOK_of_data_of_times T T' k c βnext t₁ Γ.box.Tera hrun hB'
          hSR.t_zero (stepFacts_suppliers_aux_t_mono hSR) htk.le hsm' ?_
        intro n hn1 hn
        rcases Nat.lt_or_ge k n with hlt | hle
        · have hnk : n = k + 1 := by omega
          subst hnk
          refine ⟨hAf1, le_trans ?_ hRch⟩
          unfold Background.Aflat
          exact hKGb _
              (by change T'.tIn (k + 1) ∈ Icc (T.t k) t₁; rw [htInc]; exact ⟨le_rfl, htk.le⟩)
        · obtain ⟨R, -, -, K, -, hG, -⟩ := hJ1 n hn1 hle
          refine ⟨hG.Aflat.1, hG.Aflat.2.trans ?_⟩
          rw [hP'' n hle]
          exact hRg n hn1 hle
      psi0 := fun hman ↦ by
        obtain ⟨⟨h1, h2⟩, -⟩ := hψbox hman
        refine ⟨hpsiLo.trans (le_trans ?_ h1), h2.trans (le_trans ?_ hpsiHi)⟩
        · exact mul_le_mul_of_nonneg_left (hanti haHi0 (by linarith)) hθpos.le
        · exact mul_le_mul_of_nonneg_left (hanti (by positivity) (by linarith)) hθpos.le
      varpi := fun hman ↦ by
        obtain ⟨-, h1, h2⟩ := hψbox hman
        exact ⟨hvarpiLo.trans h1, h2.trans hvarpiHi⟩
      manStart := fun _ ↦ stepFacts_suppliers_aux_manStart T T' k c βnext t₁ hrun hSR
      D := hD
      level := fun s hs z hz ↦ lt_of_lt_of_le hlevFloor (hlevBall s hs z hz)
      growth := fun s hs z hz ↦
        stepFacts_suppliers_aux_growth_of_data T T' k βnext t₁ hA hSR
          (stepFacts_suppliers_aux_growth_path Cg Cε T T' k hk c βnext t₁ hrun hSR hrec) Γ.r hr hrg
            Γ.box.Tera s hs z hz
      rampEnded := stepFacts_suppliers_aux_rampEnded hSR hk
      manStart1 := stepFacts_suppliers_aux_manStart1 hSR hk
      hk := hk
      histOdd := by
        refine stepFacts_suppliers_aux_histOdd_of_data_of_times
            (stepFacts_suppliers_aux_t_mono hSR) βnext
          Γ.box.Tera t₁ htk.le fun i t ht ↦ ?_
        by_cases hik : i.val + 1 ≤ k
        · have ht' : t ∈ Icc (T'.tIn (i.val + 1)) t₁ := by
            rw [show T'.tIn (i.val + 1) = T.tIn (i.val + 1) from htall _ (by omega)]; exact ht
          exact stepFacts_suppliers_aux_odd_of_J1 hJ1 (i.val + 1) (by omega) hik t ht'
        · have hi : i.val = k := by have := i.isLt; omega
          have ht' : t ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ := by
            change t ∈ Icc (T'.tIn (k + 1)) t₁
            rw [htInc]
            rw [hi] at ht
            simpa [TowerData.tIn] using ht
          have hX : T'.X (i.val + 1) t = Analysis.Poly.eval (Rw.Xt t) := by
            rw [hi]; funext x; exact (hRw.X_eq t ht' x).symm
          rw [hX]
          exact ⟨fun x ↦ X_neg Rw hwf t ht' x,
            fun n ↦ (Analysis.D3_2_equiv_aux2 (Rw.Xt t)).of_le (by norm_cast; exact le_top)⟩
      steer_pos := by rw [hsteer]; exact hθpos
      tmono := stepFacts_suppliers_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
      svCoast := stepFacts_suppliers_aux_svCoast Cg Cε T T' k hk c βnext t₁ hrun hSR
          hrec hψpos hψsmall
      psiAtSwitch := by
        intro s hs z hz
        have hpath : ∀ s ∈ Icc (T.t k) t₁, T'.ramp k s = 1 ∧ 0 ≤ T'.growth k s ∧
            T'.growth k s ≤ 2 * (T.P k).thetaPark / (T.P k).thetaSeed ∧ ‖T'.xiN k s‖ ≤ BP ∧
            aLo ≤ κ * T'.Agrad k s ∧ κ * T'.Agrad k s ≤ aHi := fun s hs ↦
          ⟨(hlever s hs).1, (hlever s hs).2.1, (hlever s hs).2.2.1, (hlever s hs).2.2.2.1,
            (hlever s hs).2.2.2.2.2.1,
            (hlever s hs).2.2.2.2.2.2⟩
        have hG0 : 0 ≤ 2 * (T.P k).thetaPark / (T.P k).thetaSeed := by
          have h1 : 0 < (T.P k).thetaPark := by
            unfold LayerParams.thetaPark; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
          have h2 : 0 < (T.P k).thetaSeed := by
            unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
          positivity
        have h := stepFacts_suppliers_aux_psiAtSwitch_of_data T T' k hk βnext t₁ hA hSR
              (θ := (T'.P (k + 1)).steer)
          (by rw [hsteer]; exact hθpos.le) haLo0 haLH hG0 hpath Γ.r hr hr1 hsmall
              Γ.box.Tera s hs z hz
        rw [hsteer] at h ⊢
        exact ⟨hpsiLo.trans h.1, h.2.trans hpsiHi⟩
      reads := by
        intro sv hsv hsvt s hs z hz
        have hofs : T.t k < T'.ofSlow k sv := stepFacts_suppliers_aux_ofSlow_gt hϖ0 hms hsv.1
        have hman : T'.manStart (k + 1) ≤ t₁ := by
          have : T'.manStart (k + 1) ≤ T'.ofSlow k sv := by
            unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
          exact this.trans hsvt
        have hS : Icc (T'.ofSlow k sv) t₁ ⊆ Ici (T.t k) := fun u hu ↦ hofs.le.trans hu.1
        have hψ1 : 0 < T'.psi0 (k + 1) ∧ T'.psi0 (k + 1) ≤ 1 :=
          ⟨hψpos, (hψsmall hman).trans (by norm_num)⟩
        have h := stepFacts_suppliers_aux_reads_of_data_of_times T T' k βnext
            (stepFacts_suppliers_aux_t_mono hSR)
           (Icc (T'.ofSlow k sv) t₁) hS hℓ0 hr hr1 hBC0 hBP0
          hψ1 (fun u hu ↦ (hnC u ⟨hofs.le.trans hu.1, hu.2⟩).2) (fun u hu ↦
            (hnP u ⟨hofs.le.trans hu.1, hu.2⟩).2)
          (hCpost sv hsv hsvt) Γ.box.Tera (fun u hu z hz ↦
            hlevBall u ⟨hofs.le.trans hu.1, hu.2⟩ z hz)
          hδ1 hδ2 s hs z hz
        exact ⟨lt_of_lt_of_le hCfloor h.1, lt_of_le_of_lt h.2 hChi⟩
      slope := by
        intro sv σv hsv hsvt hβ
        have hofs : T.t k < T'.ofSlow k sv := stepFacts_suppliers_aux_ofSlow_gt hϖ0 hms hsv.1
        have hman : T'.manStart (k + 1) ≤ t₁ := by
          have : T'.manStart (k + 1) ≤ T'.ofSlow k sv := by
            unfold TowerData.ofSlow; exact le_add_of_nonneg_right (div_nonneg hsv.1.le hϖ0)
          exact this.trans hsvt
        obtain ⟨⟨_, hph⟩, hvl, -⟩ := hψbox hman
        have hϖ : 0 < T'.varpiS k := hvLo0.trans_le hvl
        have htmem : T'.ofSlow k sv ∈ Icc (T.t k) t₁ := ⟨hofs.le, hsvt⟩
        obtain ⟨Rp, hRp, -⟩ := stepFacts_suppliers_aux_pr_kin hrun k hk (by omega)
        obtain ⟨R0, -, -, K0, hS0, -, -⟩ := hJ1 k hk le_rfl
        have hwf' : (T'.bg k t₁).WellFormed := hS0.wf
        have heraC : Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ =
            Icc (T'.tIn (k + 1)) t₁ := rfl
        have heraP : Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ = Icc (T'.tIn k) t₁ := rfl
        have htInk : T'.tIn k ≤ T.t k := by
          rw [htIn']; exact stepFacts_suppliers_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
        have htC : T'.ofSlow k sv ∈ Icc (T'.bg (k + 1) t₁).tIn (T'.bg (k + 1) t₁).τ := by
          rw [heraC, htInc]; exact htmem
        have htP : T'.ofSlow k sv ∈ Icc (T'.bg k t₁).tIn (T'.bg k t₁).τ := by
          rw [heraP]; exact ⟨htInk.trans hofs.le, hsvt⟩
        have hlevt : ℓ ≤ inner ℝ (perp (T'.xiN (k + 1) (T'.ofSlow k sv)))
            (T'.xiN k (T'.ofSlow k sv)) := by
          have h := hlevBall _ htmem _ (mem_closedBall_self hr.le)
          obtain ⟨-, -, hl, -⟩ := Evolution.Tower.historyOf_reads T T' k βnext Γ.box.Tera
              (T'.ofSlow k sv)
            (by simpa [TowerData.tIn] using hofs.le)
            ((stepFacts_suppliers_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl).trans hofs.le)
          rwa [hl] at h
        obtain ⟨C', hC, hC'⟩ := stepFacts_suppliers_aux_childC_deriv T' k hk t₁
            (T'.ofSlow k sv) Rw hRw Rp hRp
          (Evolution.reg_solOp_size_aux_M _) (Evolution.reg_solOp_size_aux_M _)
            (by rw [htInc]; exact htInk)
            (by rw [htInc]; exact hofs) hsvt
          (by rw [← heraC]; exact U_apply_zero _ hwf)
            (by rw [← heraP]; exact U_apply_zero _ hwf')
          (stepFacts_suppliers_aux_WF_Udiff _ hwf _ htC)
            (stepFacts_suppliers_aux_WF_Udiff _ hwf' _ htP)
          KD (hKDb (k + 1) le_rfl _ htmem) (hKDb k (by omega) _ htmem) ℓ BC BP hℓ0 hlevt
            (hnC _ htmem).2 (hnP _ htmem).2 hψpos.le
        set KC : ℝ := 2 * KD * (BC * BP / ℓ) * (1 + BC * BP / ℓ) with hKC
        have hKC0 : 0 ≤ KC := by positivity
        have hC'' : |C'| ≤ KC := by
          refine hC'.trans ?_
          have hψ1 : T'.psi0 (k + 1) ≤ 1 := (hψsmall hman).trans (by norm_num)
          have : T'.psi0 (k + 1) * (KD + KD) * (BC * BP / ℓ) * (1 + BC * BP / ℓ) ≤
              1 * (KD + KD) * (BC * BP / ℓ) * (1 + BC * BP / ℓ) := by
            gcongr
          rw [hKC]; linarith
        have hCval : |T'.childC k (T'.ofSlow k sv)| ≤ 7 := by
          obtain ⟨h1, h2⟩ := hCpost sv hsv hsvt _ ⟨le_rfl, hsvt⟩
          rw [abs_le]; constructor <;> linarith
        have hσ := stepFacts_suppliers_aux_slope_core (C := T'.childC k) (t₀ := T'.manStart (k + 1))
            (ϖ := T'.varpiS k)
          hϖ hψpos (hψsmall hman) hKC0 (by norm_num : (0 : ℝ) ≤ 7) hC hC'' hCval hβ
        have hσH := hsig _ rfl
        have hmono : KC / T'.varpiS k * (4 / 3) ≤ KC / (pLo * Real.sqrt aLo) * (4 / 3) := by
          gcongr
        have hfin : |σv| ≤ KC / (pLo * Real.sqrt aLo) * (4 / 3) + 7 * (Real.exp (-4) / flatZ) * 2 :=
          hσ.trans (add_le_add hmono le_rfl)
        obtain ⟨hle1, hle2⟩ := abs_le.1 hfin
        exact ⟨hσH.1.trans hle1, hle2.trans hσH.2⟩ }

end Tower
end BoussinesqBlowup
