/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.NextStage.Burnin
import EulerBlowup.Tower.BaseRun.Drive.BaseDrive
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.AlongRun
import EulerBlowup.Tower.BaseRun.Growing
public import EulerBlowup.Tower.BaseRun.HabState
import CAS.CEGA
public import EulerBlowup.Tower.BaseRun.Prefix.Tower

/-!
# The cell conditions of the base run

The last cell conditions of the base run of the ring tower: the steering rate
(`base_exists_cell_dpsi`), the crossing at slow time at least 1 (`base_exists_cell_svc`) and no
crossing before slow time 8/5 (`base_exists_cell_noX`), the seed (`base_exists_cell_wseed`), the
monotone growth of layer 1 (`base_exists_cell_monoRef`), the slope after the crossing
(`base_exists_cell_cPost`) and the amplitude windows (`base_exists_cell_ampwinRef`,
`base_exists_cell_ampwinReal`). The slope of the flat control has a uniform bound
(`base_exists_cell_Bd`), and prefix towers with different gains agree as runs
(`base_exists_cell_familyAgree`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Steering rate cell of the base run: on a run with the run facts and the base budgets inside the
additive box, the steering rate stays below `10⁶ (1 + ϖ₀)/ψ₀²`. -/
theorem base_exists_cell_dpsi (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ → t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (μbar κbar εD : ℝ), (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
        |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) →
      (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar) →
      ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      ∀ (Bξ εL : ℝ), 1 ≤ Bξ → 0 ≤ εL → εL ≤ 1 / 2 →
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ) →
      (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL) →
      ∀ (κδ' : ℝ), 0 ≤ κδ' → κδ' ≤ 1 →
      (∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ' ∧ (T'.nbg 1 t₁).G s =
        (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s) →
      (0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ' ≤ 0.0008 ∧
        24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
        εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3) →
      ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ 10 ^ 6 * (1 + T₀.pl.varpiS 0) / T₀.pl.psi0 1 ^ 2 := by
  intro T' c t₁ hrun hB' hreg hhor hag μbar κbar εD hμ hκr hκC1 hE Bξ εL hBξ hεL hεL2 hξ hlev κδ'
      hκδ hκδ1 hGnode hsmall u hu
  obtain ⟨hψT, hϖT, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  obtain ⟨hψ0, hϖ0, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T₀ hT₀.baseOK
  have h := base_dpsi_of_small_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hT₀.baseOK hrun hB'
    hreg hhor (fun hm ↦ by rw [min_eq_right hm] at hag; exact hag) μbar κbar εD hμ hκr hκC1 hE Bξ εL
      hBξ hεL hεL2 hξ hlev κδ' hκδ
    hGnode hsmall u hu
  have e1 : T₀.pl.psi0 1 = T'.pl.psi0 1 := by rw [hψ0, hψT]
  have e2 : T₀.pl.varpiS 0 = T'.pl.varpiS 0 := by rw [hϖ0, hϖT]
  rw [e1, e2]
  exact h

/-- Base node cell from the speed row: with the centre speed bound and node 1 close to the centre,
the base node satisfies `Lnode0` on `[0, s]`. -/
theorem base_exists_cell_Lnode0 (g : RingGeom) (Pr : Profiles)
    (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η) (b : RingBaseParams g)
    (Cv Cd : ℝ → ℝ)
    (hfloor : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 4 * Cv β + 3 * |Cv β| + 8 ≤ Cd β) :
    ∃ thrL : ℝ,
    ∀ (T' : TowerData g b.kapC Pr) (s : ℝ), 0 ≤ s → thrL ≤ T'.pl.N 1 → s ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL Cd 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.BaseOKRing Cd b →
      T'.SteerAlongRun η s → T'.NodeKinematics 0 s →
      (∀ u ∈ Icc 0 s, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 s) u ∧
        |deriv T'.pl.ψ u| ≤ 1) →
      (∀ u ∈ Icc 0 s, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0)) →
      IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 s →
      T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ j, 1 ≤ j → j ≤ 0 → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
      (∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cv 1 ^ 2) →
      (∀ u ∈ Icc (T'.pl.tIn 1) s, ‖T'.nodeRel 1 u‖ ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1) →
      T'.Lnode0 Cd 0 s := by
  obtain ⟨thr, hthr⟩ := row11_Lnode0_speed_ring g b.kapC Pr b η hη (1 / 2) (by norm_num)
      (fun y hy ↦ Pr.hf.eq_one y hy) Cv Cd hfloor
  refine ⟨max thr (Real.exp 1), ?_⟩
  intro T' s hs hthrL hsL hSL hB hsteer hkin hψ hOm hint hN01 hgrow hspeed hrel1
  have hthr' : thr ≤ T'.pl.N 1 := (le_max_left _ _).trans hthrL
  have hNe : Real.exp 1 ≤ T'.pl.N 1 := (le_max_right _ _).trans hthrL
  have hβ1 : (T'.pl.P 1).β = 1 / 80 := hB.beta1
  have hCvCd : Cv (1 / 80) ≤ Cd (1 / 80) := by grind
  have hNpos : 0 < T'.pl.N 1 := (Real.exp_pos 1).trans_le hNe
  have hlog1 : 1 ≤ Real.log (T'.pl.N 1) := by
    have h := Real.log_le_log (Real.exp_pos 1) hNe
    rwa [Real.log_exp] at h
  have hGv : T'.gaugeL Cv 1 = Real.log (T'.pl.N 1) ^ Cv (1 / 80) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    rw [hβ1]; congr 1
  have hGd : T'.gaugeL Cd 1 = Real.log (T'.pl.N 1) ^ Cd (1 / 80) := by
    unfold TowerData.gaugeL Layer.LayerParams.gauge
    rw [hβ1]; congr 1
  have hSLv : T'.gaugeL Cv 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) := by
    refine le_trans ?_ hSL
    rw [hGv, hGd]
    exact Real.rpow_le_rpow_of_exponent_le hlog1 hCvCd
  have hBv : T'.BaseOKRing Cv b := baseOKRing_exponent_irrel T' Cd Cv b hB
  have hunit0 : 0 ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1 := by cas
  exact hthr T' Cv 0 s hs hthr' (by linarith [hsL, hlog1]) (fun β ↦ le_rfl) hSLv hBv hsteer hkin hψ
      hOm hint hN01 hgrow hspeed
    (fun u hu ↦ le_trans (hrel1 u hu) (by linarith [hunit0]))

/-- Crossing cell of the base run: every crossing before `t₁` of a run with the run facts happens at
slow time at least 1. -/
theorem base_exists_cell_svc (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (hW : LandingWindowsW)
    (T₀ : TowerData g b.kapC Pr) (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
        overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
        T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
  intro T' c t₁ hF sv hsv0 hbefore hcross hsvt
  have hcr : Evolution.Crossed T' 0 sv := ⟨hsv0, hbefore, hcross⟩
  obtain ⟨dR, εR, ηR, hdR, -, hbox, hεR, hηR, hsol, hinit⟩ := hF.dressed
  have hwin := (base_sv_window_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁
    hF.pre.run hF.pre.baseOK hF.pre.manStart_le hF.pre.agree
    hF.pre.varpi_pos hF.pre.psi0_pos hF.pre.psi0_le dR hdR εR ηR hbox hεR hηR hsol hinit
      sv hcr hsvt).1.1
  linarith

/-- A run that agrees with the prefix and has the base conditions has level scale 1 in stage 0. -/
private theorem base_exists_cell_wseed_s_ar_1_aux_levelScale (g : RingGeom)
    (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1)) :
    T'.pl.levelScale 0 = 1 := by
  have htIn : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact hT₀.t_zero
  have hms0T : 0 ≤ T₀.pl.manStart 1 := hT₀.manStart_pos.le
  obtain ⟨hagψ, -, hagK, hagms⟩ := hag.1
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hagms (Or.inl le_rfl)
  have hX : ∀ x, T₀.pl.X 1 (T₀.pl.manStart 1) x = T'.pl.X 1 (T₀.pl.manStart 1) x :=
    (hagK 1 le_rfl le_rfl (T₀.pl.manStart 1) ⟨by rw [htIn]; exact hms0T, le_rfl⟩).1
  have hXf : T'.pl.X 1 (T₀.pl.manStart 1) = T₀.pl.X 1 (T₀.pl.manStart 1) :=
    funext fun x ↦ (hX x).symm
  have hψ : T₀.pl.ψ (T₀.pl.manStart 1) = T'.pl.ψ (T₀.pl.manStart 1) := hagψ _ le_rfl
  have hxi1 : T'.pl.xiN 1 (T'.pl.manStart 1) = T₀.pl.xiN 1 (T₀.pl.manStart 1) := by
    rw [← hmsEq]; simp [Tower.TowerData.xiN, hXf]
  have hxi0' : T'.pl.xiN 0 (T'.pl.manStart 1) = frameE2 (T'.pl.ψ (T'.pl.manStart 1)) := by
    simp [Tower.TowerData.xiN]
  have hxi0 : T'.pl.xiN 0 (T'.pl.manStart 1) = T₀.pl.xiN 0 (T₀.pl.manStart 1) := by
    have h0 : T₀.pl.xiN 0 (T₀.pl.manStart 1) = frameE2 (T₀.pl.ψ (T₀.pl.manStart 1)) := by
      simp [Tower.TowerData.xiN]
    rw [hxi0', h0, ← hmsEq, hψ]
  have hlevel : inner ℝ (perp (T'.pl.xiN 1 (T'.pl.manStart 1)))
      (T'.pl.xiN 0 (T'.pl.manStart 1)) = 1 := by
    rw [hxi1, hxi0]; exact (hT₀.frozen _ ⟨hms0T, le_rfl⟩).1
  have hn0 : ‖T'.pl.xiN 0 (T'.pl.manStart 1)‖ = 1 := by
    rw [hxi0']; exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hAg : T'.pl.Agrad 0 (T'.pl.manStart 1) = T'.pl.base.A0 :=
    chain_drive_man_budget_aux_Agrad0 T'.pl _
  have hAf : T'.pl.Aflat4 1 = T'.pl.base.A0 := chainR_burnin_aux_A1 b T' hB'.t_zero hB'.gam0_init
  have hσ0 : 0 < Real.sqrt (b.kapC * T'.pl.base.A0) :=
    Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num)
  change Real.sqrt (b.kapC * T'.pl.Agrad 0 (T'.pl.manStart 1)) /
      (Real.sqrt (b.kapC * T'.pl.Aflat4 1) *
        inner ℝ (perp (T'.pl.xiN 1 (T'.pl.manStart 1)))
          ((‖T'.pl.xiN 0 (T'.pl.manStart 1)‖)⁻¹ • T'.pl.xiN 0 (T'.pl.manStart 1))) = 1
  rw [hAg, hAf, hn0, inv_one, one_smul, hlevel, mul_one, div_self hσ0.ne']

/-- Seed cell of the base run: the drive ratio at the manoeuvre start, scaled by the level, is at
most `3/2`, and every partial run has seed `θ_park e^(-Λ₁)` with gain `Λ₁`. -/
theorem base_exists_cell_wseed (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁) :
    (∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
      Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1) →
      0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1) ≤
        3 / 2) ∧
    (∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ → T'.BaseOKRing Cg b →
      (T'.pl.P 1).thetaSeed = (T'.pl.P 1).thetaPark * Real.exp (-(T'.pl.P 1).Λ) ∧
      0 ≤ (T'.pl.P 1).thetaPark ∧ (T'.pl.P 1).Λ = Λ₁) := by
  have hsq : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 (by rw [hnorm]; norm_num)
  refine ⟨fun T' c t₁ hrun hB' hag ↦ ?_, fun T' c t₁ hrun _ ↦ ?_⟩
  · have hls1 := base_exists_cell_wseed_s_ar_1_aux_levelScale g Pr Kop hK χ₀ hχ η Cg b p T₀
        Λ₁ hT₀ T' hB' hag
    have hbase : T'.pl.base = p := hrun.1.pl.base.trans hT₀.base
    have hms0 : 0 ≤ T'.pl.manStart 1 := by
      rw [hB'.manStart1, hbase]; exact div_nonneg (by linarith) hsq.le
    obtain ⟨hGms, hWms⟩ := hB'.free_growth (T'.pl.manStart 1) ⟨hms0, le_rfl⟩
    have hLeq : Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1 =
        T'.pl.base.firstFreeLength := by
      rw [hB'.manStart1, hbase]; field_simp
    have hL2 : 2 ≤ T'.pl.base.firstFreeLength := by rw [hbase]; exact hL
    have hwdef : T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) =
        Real.tanh T'.pl.base.firstFreeLength := by
      rw [hls1, one_mul, hGms, hWms, hLeq, Real.tanh_eq_sinh_div_cosh]
    have hw96 : 0.96 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) := by
      rw [hwdef]; exact Tower.base_hab_aux_tanh_two _ hL2
    have hw1 : T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 1 := by
      rw [hwdef]; exact (Real.tanh_lt_one _).le
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨hseed, hθp⟩ := Layer.thetaSeed_eq_exp (T'.pl.P 1)
    exact ⟨hseed, hθp, hrun.2.2.2.2.2.2.1.trans hT₀.lam1⟩

/-- Monotonicity cell of the base run: the growth of layer 1 increases up to slow time `8/5` and is
at least `cosh(L1free)` at the manoeuvre start. -/
theorem base_exists_cell_monoRef (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ : ℝ)
    (hAR : T₀.BaseAlongRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b μδ ρ κδ)
    (μ' ρ' κ' Kφ' : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c
        t₁ μ' ρ' κ' Kφ' →
      MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.ofSlow 0 (8 / 5)))) ∧
        Real.cosh p.firstFreeLength ≤ T'.pl.growth 1 (T'.pl.manStart 1) := by
  intro T' c t₁ hF
  have P := hF.pre
  have hrun := P.run
  have hB' := P.baseOK
  refine ⟨(hAR.along T' c t₁ hrun hB' P.D_le P.horizon P.regular
    (by rw [min_eq_right P.manStart_le]; exact P.agree) P.le_t1 P.manStart_le hF.crossMargin
      hF.slowLand).2.1, ?_⟩
  have hbase : T'.pl.base = p := hrun.1.pl.base.trans hT₀.base
  have hsq : 0 < Real.sqrt (b.kapC * p.A0) := Real.sqrt_pos.2 (by rw [hnorm]; norm_num)
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hB'.manStart1, hbase]; exact div_nonneg (by linarith) hsq.le
  obtain ⟨hg, -⟩ := hB'.free_growth (T'.pl.manStart 1) ⟨hms0, le_rfl⟩
  have harg : Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1 = p.firstFreeLength := by
    rw [hB'.manStart1, hbase]; field_simp
  rw [hg, harg]

/-- Slope cell of the base run: after the crossing the child slope stays at least `ψ₀/tan ψ₀`. -/
theorem base_exists_cell_cPost (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (T₀ : TowerData g b.kapC Pr)
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
        (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
          overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u := by
  intro T' c t₁ hF u hu hcr
  obtain ⟨s', hs', hov1⟩ := hcr
  have hP := hF.pre
  have hrun := hP.run
  have hB' := hP.baseOK
  have hms := hP.manStart_le
  have hag := hP.agree
  have hψ₀pos : 0 < T'.pl.psi0 1 := hP.psi0_pos
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := hP.psi0_le
  have hϖ : 0 < T'.pl.varpiS 0 := hP.varpi_pos
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  have hofs : ∀ t, T'.pl.ofSlow 0 (T'.pl.slow 0 t) = t := fun t ↦ by grind
  set S : ℝ := T'.pl.slow 0 t₁ with hSdef
  set σ : ℝ := T'.pl.slow 0 u with hσdef
  have hσ0 : 0 ≤ σ := by rw [hσdef, hslow]; exact mul_nonneg hϖ.le (by linarith [hu.1])
  have hσS : σ ≤ S := by
    rw [hσdef, hSdef, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) hϖ.le
  have hCu : T'.pl.childC 0 u = (T'.pl.zOf 0 σ).C := by
    change T'.pl.childC 0 u = T'.pl.childC 0 (T'.pl.ofSlow 0 σ); rw [hσdef, hofs]
  obtain ⟨dR, εR, ηR, hdR, -, hbox, hεR, hηR, hsol, hinit⟩ := hF.dressed
  have heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015 := fun r ↦
    ⟨(hbox.eps1 r).trans (by linarith), (hbox.eps2 r).trans (by linarith),
      (hbox.eps3 r).trans (by linarith)⟩
  have hΛ : ∀ r, |dR.Λ r| ≤ 0.00032 := fun r ↦ by rw [hbox.lam r, abs_zero]; norm_num
  have hηd : ∀ r, |dR.ηadd r| ≤ 0.002 := fun r ↦ (hbox.eta r).trans (by linarith)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := hF.growth_manStart
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
    intro sv hsv hbef hat hle
    have hw := base_sv_window_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hϖ hψ₀pos
        hψ₀le dR hdR εR ηR hbox
      hεR hηR hsol hinit sv ⟨hsv, hbef, hat⟩ hle
    linarith [hw.1.1]
  obtain ⟨sv, σv, hsv, hctl, -, -, -, hpre, hpost⟩ :=
    base_prefix_is_preCrossing_ring Cg b Kop hK χ₀ hχ η T₀ T' c (1 / 80) t₁
    hrun hB' hϖ hψ₀pos hΘ₀ hsvc (by linarith) t₁ ⟨hms', le_rfl⟩ dR hdR hsol
  have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
    Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
  have hCv0 : 0 < T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) := div_pos hψ₀pos htanpos
  have hCv1 : T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ 1 := by
    rw [div_le_one htanpos]
    have := Real.lt_tan (x := T'.pl.psi0 1) hψ₀pos (by linarith [Real.pi_gt_three]); linarith
  by_cases hcase : sv ≤ σ
  · have hsvS : sv ≤ S := hcase.trans hσS
    obtain ⟨hbef, hat, -, -, -, -, -, -⟩ := hpost hsvS
    have hsvt : T'.pl.ofSlow 0 sv ≤ t₁ := by
      have : sv / T'.pl.varpiS 0 ≤ t₁ - T'.pl.manStart 1 := by
        rw [div_le_iff₀ hϖ]; have := hsvS; rw [hSdef, hslow] at this; linarith
      rw [hofSlow]; linarith
    obtain ⟨-, hσvI, _, -, -, hCsv, -, -, hΦsv⟩ :=
      base_sv_window_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag
      hϖ hψ₀pos hψ₀le dR hdR εR ηR hbox hεR hηR hsol hinit sv ⟨hsv, hbef, hat⟩ hsvt
    obtain ⟨-, -, _, -, hσveq, -, -, -⟩ := hpost hsvS
    have hσv : 0 ≤ σv := by rw [hσveq]; linarith [hσvI.1]
    have hCfun : ∀ r ∈ Icc sv S, (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r =
        (T'.pl.zOf 0 r).C := fun r _ ↦ rfl
    have hyd : ∀ r ∈ Ioo sv S, HasDerivAt (T'.pl.zOf 0)
        (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR r
          (ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
            T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r) (T'.pl.zOf 0 r)) r := by
      intro r hr
      have h := hsol.2 r ⟨hsv.trans hr.1, hr.2⟩
      simp only [hctl r ⟨(hsv.trans hr.1).le, hr.2.le⟩] at h
      exact h
    have hmono : (T'.pl.zOf 0 sv).C ≤ (T'.pl.zOf 0 σ).C := by
      rcases eq_or_lt_of_le hsvS with hEq | _
      · have : σ = sv := le_antisymm (hEq ▸ hσS) hcase; rw [this]
      · exact (Tower.dressed_post_monotone (T'.pl.psi0 1) σv c.D sv S hψ₀pos
            (by linarith) hσv dR heps
            hΛ hηd (T'.pl.zOf 0 sv)
          (by rw [hCsv]; exact hCv0) (by rw [hCsv]; exact hCv1) hΦsv (T'.pl.zOf 0) rfl
            (hsol.1.mono (Icc_subset_Icc hsv.le le_rfl))
          (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) hCfun hyd σ ⟨hcase, hσS⟩).1
    rw [hCu, ← hCsv]; exact hmono
  · push Not at hcase
    have hs'σ : s' = σ := by
      by_contra hne
      have hlt : s' < σ := lt_of_le_of_ne hs'.2 hne
      have h := hpre s' ⟨hs'.1, lt_min (hlt.trans_le hσS) (hlt.trans hcase)⟩
      exact absurd hov1 (ne_of_lt h)
    have hs'S : s' = S := by grind
    rw [hs'σ, hofs] at hov1
    obtain ⟨hp0, hp1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux σ
    have hpψ : 0 ≤ T'.pl.psi0 1 * flatControl σ ∧ T'.pl.psi0 1 * flatControl σ ≤ T'.pl.psi0 1 := by
      unfold flatControl; exact ⟨mul_nonneg hψ₀pos.le hp0, by nlinarith⟩
    have hpi : T'.pl.psi0 1 < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have htp0 : 0 ≤ Real.tan (T'.pl.psi0 1 * flatControl σ) :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hpψ.1 (by linarith)
    have htp1 : Real.tan (T'.pl.psi0 1 * flatControl σ) ≤ Real.tan (T'.pl.psi0 1) :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_gt_three], by linarith⟩
        ⟨by linarith [Real.pi_gt_three], hpi⟩ hpψ.2
    have heq : T'.pl.childC 0 u * Real.tan (T'.pl.psi0 1 * flatControl σ) = T'.pl.psi0 1 := by
      unfold overTilt at hov1; field_simp at hov1; linarith
    have hCpos : 0 < T'.pl.childC 0 u := by
      by_contra hle; push Not at hle
      nlinarith [mul_nonneg (neg_nonneg.2 hle) htp0]
    rw [div_le_iff₀ htanpos]
    nlinarith [mul_le_mul_of_nonneg_left htp1 hCpos.le]

/-- Amplitude window cell for the reference run: the growth of layer 1 stays nonnegative with
`growth θ_seed ≤ 32 θ_park`, and every recipe realising layer 1 has positive growth. -/
theorem base_exists_cell_ampwinRef (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (hΛ₀ : Λ₁ = LamHi0 p) (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        32 * (T'.pl.P 1).thetaPark) ∧
        (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
        (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
          ∀ u ∈ Icc 0 s, 0 < R.growth u) := by
  intro T' c t₁ hF
  have hP := hF.pre
  have hρcore : ρ ≤ min (b.ell0 / 4) (g.R₀ / 2) := hP.core
  have hρℓ : 4 * ρ ≤ b.ell0 := by linarith [hρcore.trans (min_le_left _ _)]
  have hconf : ∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧
      ‖T'.nodeRel 1 u‖ ≤ ρ ∧
      |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ := fun u hu ↦ by
    obtain ⟨-, h1, h2, h3, h4, -, -, -, -, h5⟩ := hP.conf u hu
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨dR, εR, ηR, hdR, hRB, -, -, -, hsol, -⟩ := hF.dressed
  obtain ⟨hseed, hθp, hPΛ⟩ :=
    (base_exists_cell_wseed g Pr Kop hK χ₀ hχ η Cg b p hnorm hL T₀ Λ₁ hT₀).2
    T' c t₁ hP.run hP.baseOK
  have hw := (base_exists_cell_wseed g Pr Kop hK χ₀ hχ η Cg b p hnorm hL T₀ Λ₁ hT₀).1 T' c t₁ hP.run
      hP.baseOK hP.agree
  have hsvc := base_exists_cell_svc g Pr Kop hK χ₀ hχ η Cg b hW T₀ μδ ρ κδ Kφ T' c t₁ hF
  have hCpost := base_exists_cell_cPost g Pr Kop hK χ₀ hχ η Cg b hW T₀ μδ ρ κδ Kφ T' c t₁ hF
  have hΛall : ∀ u ∈ Icc 0 t₁, T'.pl.growth 1 u ≤ Real.exp Λ₁ := by
    rw [hΛ₀]
    exact base_gain_le_LamHi0 g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' c t₁ hP.run hP.baseOK
        hP.regular hP.horizon ρ hconf
      hP.psi0_pos hρℓ hF.stretch hP.close
  have hwin : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.manStart 1 → 0 < T'.pl.growth 1 u := fun u hu hum ↦ by
    rw [(hP.baseOK.free_growth u ⟨hu.1, hum⟩).1]; exact Real.cosh_pos _
  exact base_ampwin_capAll_ring g Pr Kop hK χ₀ hχ η Cg b T₀ Λ₁ T' c t₁ hP.run hP.baseOK
    hP.psi0_pos hP.psi0_le hP.varpi_pos hF.growth_manStart dR hdR hRB (fun _ ↦ hsol)
    hwin hW hP.D_le hPΛ hΛall hsvc hw (fun sv h0 hb hc ↦ hF.slowLand sv ⟨h0, hb, hc⟩)
      hCpost hseed hθp

/-- Amplitude window cell with the factor 31 for a real base run. -/
theorem base_exists_cell_ampwin31Real (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ Kφ : ℝ)
    (hgain : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ Real.exp Λ₁) ∧
      (T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → Real.exp Λ₁ = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5)))) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        31 * (T'.pl.P 1).thetaPark) ∧
        (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
        (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
          ∀ u ∈ Icc 0 s, 0 < R.growth u) := by
  intro T' c t₁ hF
  have P := hF.pre
  obtain ⟨dR, εR, ηR, hC1, hRB, -, -, -, hsol, -⟩ := hF.dressed
  have hwin : ∀ u ∈ Icc 0 t₁, u ≤ T'.pl.manStart 1 → 0 < T'.pl.growth 1 u := fun u hu hum ↦ by
    rw [(P.baseOK.free_growth u ⟨hu.1, hum⟩).1]; exact Real.cosh_pos _
  obtain ⟨hw', hseed'⟩ := base_exists_cell_wseed g Pr Kop hK χ₀ hχ η Cg b p hnorm hL T₀ Λ₁ hT₀
  obtain ⟨hseed, hθp, hPΛ⟩ := hseed' T' c t₁ P.run P.baseOK
  have hw := hw' T' c t₁ P.run P.baseOK P.agree
  obtain ⟨hΛ, hΛeq⟩ := hgain T' c t₁ hF
  exact base_ampwin31_ring g Pr Kop hK χ₀ hχ η Cg b T₀ Λ₁ T' c t₁ P.run P.baseOK
    P.psi0_pos P.psi0_le P.varpi_pos hF.growth_manStart dR hC1 hRB
    (fun _ ↦ hsol) hwin hW P.D_le hPΛ hΛ hΛeq
    (base_exists_cell_svc g Pr Kop hK χ₀ hχ η Cg b hW T₀ μδ ρ κδ Kφ T' c t₁ hF)
    hw (fun sv h0 hb ha ↦ hF.slowLand sv ⟨h0, hb, ha⟩)
    (base_exists_cell_cPost g Pr Kop hK χ₀ hχ η Cg b hW T₀ μδ ρ κδ Kφ T' c t₁ hF) hseed hθp

/-- Amplitude window cell with the factor 32 for a real base run. -/
theorem base_exists_cell_ampwinReal (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5)
    (hL : 2 ≤ p.firstFreeLength) (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (μδ ρ κδ Kφ : ℝ)
    (hgain : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, u ≤ T'.pl.ofSlow 0 (8 / 5) → T'.pl.growth 1 u ≤ Real.exp Λ₁) ∧
      (T'.pl.ofSlow 0 (8 / 5) ≤ t₁ → Real.exp Λ₁ = T'.pl.growth 1 (T'.pl.ofSlow 0 (8 / 5)))) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
        32 * (T'.pl.P 1).thetaPark) ∧
        (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
          T'.IsKinOnRing 1 s R →
        (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
          Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
          ∀ u ∈ Icc 0 s, 0 < R.growth u) := by
  intro T' c t₁ hF
  obtain ⟨h1, h2⟩ := base_exists_cell_ampwin31Real g Pr Kop hK χ₀ hχ η Cg b hW p hnorm hL T₀
      Λ₁ hT₀ μδ ρ κδ Kφ
    hgain T' c t₁ hF
  have hpark : 0 < (T'.pl.P 1).thetaPark := (T'.pl.P 1).thetaPark_pos
  exact ⟨fun u hu ↦ ⟨(h1 u hu).1, by linarith [(h1 u hu).2]⟩, h2⟩

/-- There is a uniform bound `B_d` on the slope `∂_C Ψ` of the flat control over all admissible
phase boxes with slope floor at least `1/4`. -/
theorem base_exists_cell_Bd : ∃ Bd : ℝ, ∀ box : Evolution.Tower.PhaseBox, box.Valid →
    1 / 4 ≤ box.Cfloor →
    ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ u : ℝ, ∀ C ∈ Icc box.Cfloor box.Chi, |Evolution.Tower.dPsiC pd u C| ≤ Bd := by
  have hpt : ∀ box : Evolution.Tower.PhaseBox, box.Valid →
      ∀ pd : Evolution.Tower.PhaseData, pd.InBox box →
      ∀ s C : ℝ, 0 < C → |Evolution.Tower.dPsiC pd s C| ≤ 3 / C := by
    intro box hbox pd hpd s C hCpos
    have hψ0 : 0 < pd.psi0 := hbox.psi.trans_le hpd.psi.1
    have hψ1 : pd.psi0 ≤ 1 := hpd.psi.2.trans hbox.psiHi
    unfold Evolution.Tower.dPsiC Evolution.Tower.PsiProf
    by_cases hs : s ≤ Evolution.Tower.svOf pd
    · simp only [ite_eq_left hs, deriv_const, abs_zero]
      exact div_nonneg (by norm_num) hCpos.le
    · simp only [ite_eq_right hs]
      set u := s - Evolution.Tower.svOf pd with hu
      set a : ℝ := Real.tan pd.psi0 / pd.psi0 * (1 - flatStep (u / ReducedSystem.u0)) with ha
      set P : ℝ := (1 + ReducedSystem.flatHump pd.sigv pd.D u) *
          flatStep (u / ReducedSystem.u0) with hP
      have hβ : ∀ C', ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C' = a * C' + P := fun C' ↦ by
        simp only [ReducedSystem.flatBeta, ha, hP]; ring
      have hg : HasDerivAt (fun C' ↦
          pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C' / C')
          (-(pd.psi0 * P) / C ^ 2) C := by
        have h1 : HasDerivAt (fun C' ↦ pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C')
            (pd.psi0 * a) C := by
          have : (fun C' ↦ pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C') = fun C' ↦
              pd.psi0 * a * C' + pd.psi0 * P := by
            grind
          rw [this]
          simpa using ((hasDerivAt_id C).const_mul (pd.psi0 * a)).add_const (pd.psi0 * P)
        have h2 := h1.div (hasDerivAt_id C) hCpos.ne'
        refine h2.congr_deriv ?_
        simp only [id, hβ]; field_simp; ring
      have hF : HasDerivAt (fun C' ↦
          pd.psi0 * ReducedSystem.flatOverTiltControl pd.psi0 pd.sigv pd.D u C')
          (pd.psi0 *
            (1 / (1 + (pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) *
            (-(pd.psi0 * P) / C ^ 2) / pd.psi0)) C := by
        unfold ReducedSystem.flatOverTiltControl
        exact (hg.arctan.div_const pd.psi0).const_mul pd.psi0
      rw [hF.deriv]
      have hq : 0 < 1 + (pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2 := by
        positivity
      rw [show pd.psi0 *
          (1 / (1 + (pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) *
          (-(pd.psi0 * P) / C ^ 2) / pd.psi0)
          = -(pd.psi0 * P / C ^ 2) /
            (1 + (pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C / C) ^ 2) by field_simp]
      rw [abs_div, abs_neg, abs_of_pos hq, div_le_div_iff₀ hq hCpos]
      set y : ℝ := pd.psi0 * ReducedSystem.flatBeta pd.psi0 pd.sigv pd.D u C / C with hy
      have hyrel : pd.psi0 * P / C = y - pd.psi0 * a := by grind
      have h1 : |pd.psi0 * P / C ^ 2| * C = |y - pd.psi0 * a| := by
        rw [← hyrel, abs_div, abs_div, abs_of_pos hCpos, abs_of_pos (pow_pos hCpos 2),
            div_mul_eq_mul_div, pow_two,
          mul_div_mul_right _ _ hCpos.ne']
      have hH := ReducedSystem.flatRealizedControl_smooth_step_aux (u / ReducedSystem.u0)
      have hψa : pd.psi0 * a = Real.tan pd.psi0 * (1 - flatStep (u / ReducedSystem.u0)) := by
        rw [ha, ← mul_assoc, mul_div_cancel₀ _ hψ0.ne']
      have hcos : 1 / 2 ≤ Real.cos pd.psi0 := by cas
      have htan0 : 0 ≤ Real.tan pd.psi0 :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hψ0.le (by linarith [Real.pi_gt_three])
      have htan2 : Real.tan pd.psi0 ≤ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]; linarith [Real.sin_le_one pd.psi0]
      have hA0 : 0 ≤ pd.psi0 * a := by rw [hψa]; exact mul_nonneg htan0 (by linarith [hH.2])
      have hA2 : pd.psi0 * a ≤ 2 := by rw [hψa]; nlinarith [hH.1, hH.2]
      have hyb : |y| ≤ 1 + y ^ 2 := by nlinarith [sq_nonneg (|y| - 1), sq_abs y, abs_nonneg y]
      rw [h1, abs_le]
      constructor <;> linarith [neg_abs_le y, le_abs_self y, sq_nonneg y]
  refine ⟨12, fun box hbox hCf pd hpd u C hC ↦ ?_⟩
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (hCf.trans hC.1)
  have h3 : 3 / C ≤ 12 := by rw [div_le_iff₀ hCpos]; linarith [hCf.trans hC.1]
  exact (hpt box hbox pd hpd u C hCpos).trans h3

/-- The prefix tower has zero steering angle. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_psi (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.ψ = fun _ ↦ 0 := rfl

/-- The stage times of the prefix tower: `t₀ = 0` and `t_m = L1free/√(κ_c A₀) + 1` for `m ≥ 1`. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_t (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.t =
      fun m ↦ if m = 0 then 0 else p.firstFreeLength / Real.sqrt (b.kapC * p.A0) + 1 := rfl

/-- All manoeuvre starts of the prefix tower are `L1free/√(κ_c A₀)`. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_manStart (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.manStart =
      fun _ ↦ p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := rfl

/-- All phases of the prefix tower are `x₀`. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_X (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.X = fun _ _ x ↦ x 0 := rfl

/-- All kinematic propagators of the prefix tower are the identity. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_Phi (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.Phi = fun _ _ _ ↦
      ContinuousLinearMap.id ℝ R2 := rfl

/-- All amplitude propagators of the prefix tower are `hypRot(√(κ_c A₀)(t - s))`. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_Rhat (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).pl.Rhat =
      fun _ t s ↦ Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s)) := rfl

/-- The ring data of the prefix tower: background swirl `GamBar`, centre `xc`, no steering, nodes at
the origin. -/
private theorem base_exists_cell_familyAgree_s_pr_2_aux_ring (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ)
    (xc : ℝ → R2) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).GamBar = b.GamBar ∧
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).xc = xc ∧
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).vSt = (fun _ _ ↦ 0) ∧
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).omSt = (fun _ _ ↦ 0) ∧
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ xc).node = (fun _ _ ↦ 0) :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Prefix towers with different gains `Λ₁`, `Λ₂` agree as runs at every horizon and have the same
insertion times. -/
theorem base_exists_cell_familyAgree (g : RingGeom) (Pr : Profiles) (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ Λ₂ τ : ℝ) :
    Evolution.RunsAgreeUpTo (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0))
      (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)) 0 τ ∧
    (∀ m, m ≤ 1 → (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).pl.tIn m =
      (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)).pl.tIn m) := by
  have hψ := base_exists_cell_familyAgree_s_pr_2_aux_psi g Pr Kop χ₀ b p hnorm
  have ht := base_exists_cell_familyAgree_s_pr_2_aux_t g Pr Kop χ₀ b p hnorm
  have hms := base_exists_cell_familyAgree_s_pr_2_aux_manStart g Pr Kop χ₀ b p hnorm
  have hX := base_exists_cell_familyAgree_s_pr_2_aux_X g Pr Kop χ₀ b p hnorm
  have hΦ := base_exists_cell_familyAgree_s_pr_2_aux_Phi g Pr Kop χ₀ b p hnorm
  have hR := base_exists_cell_familyAgree_s_pr_2_aux_Rhat g Pr Kop χ₀ b p hnorm
  obtain ⟨hG₁, hxc₁, hv₁, ho₁, hn₁⟩ :=
    base_exists_cell_familyAgree_s_pr_2_aux_ring g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)
  obtain ⟨hG₂, hxc₂, hv₂, ho₂, hn₂⟩ :=
    base_exists_cell_familyAgree_s_pr_2_aux_ring g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro t' _; rw [hψ Λ₁, hψ Λ₂]
  · intro m hm t' _ x
    obtain rfl : m = 0 := Nat.le_zero.mp hm
    obtain ⟨h1, h2, h3, -⟩ :=
      base_prefix_family_ring_aux_fields0 g Pr Kop χ₀ b p hnorm Λ₂ Λ₁ (fun _ ↦ 0) t'
    exact ⟨congrFun h1 x, congrFun h2 x, congrFun h3 x⟩
  · intro m _ _ t' _
    refine ⟨fun x ↦ by rw [hX Λ₁, hX Λ₂], fun s _ ↦ ⟨by rw [hΦ Λ₁, hΦ Λ₂], by rw [hR Λ₁, hR Λ₂]⟩⟩
  · intro _; rw [hms Λ₁, hms Λ₂]
  · rw [hG₁, hG₂]
  · intro t _
    refine ⟨by rw [hxc₁, hxc₂], by rw [hv₁, hv₂], by rw [ho₁, ho₂], fun j _ _ ↦ by rw [hn₁, hn₂]⟩
  · intro m _
    unfold Tower.TowerData.tIn
    rw [ht Λ₁, ht Λ₂]

/-- No crossing before slow time `8/5` on a base run with the run facts. -/
theorem base_exists_cell_noX (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (hW : LandingWindowsW)
    (T₀ : TowerData g b.kapC Pr)
    (μδ ρ κδ Kφ : ℝ) :
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.BaseRunFactsAt (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b T' c t₁ μδ ρ κδ Kφ →
      ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.ofSlow 0 sv ≤ t₁ → 8 / 5 ≤ sv := by
  intro T' c t₁ hF sv hcr hsvt
  obtain ⟨dR, εR, ηR, hdR, -, hbox, hεR, hηR, hsol, hinit⟩ := hF.dressed
  have hwin := (base_sv_window_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁
    hF.pre.run hF.pre.baseOK hF.pre.manStart_le hF.pre.agree
    hF.pre.varpi_pos hF.pre.psi0_pos hF.pre.psi0_le dR hdR εR ηR hbox hεR hηR hsol hinit
      sv hcr hsvt).1.1
  norm_num at hwin ⊢
  linarith

/-- With `L1free ≥ 2`: `L1free ≤ LamHi0` and `0 < basePsi0 ≤ 1`. -/
theorem base_exists_ring_aux_LamHi0 (p : Tower.BaseParams) (hL : 2 ≤ p.firstFreeLength) :
    p.firstFreeLength ≤ LamHi0 p ∧ 0 < basePsi0 ∧ basePsi0 ≤ 1 := by
  have hψ : 0 < basePsi0 ∧ basePsi0 ≤ 1 := by
    unfold basePsi0
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
    have h5 : (0 : ℝ) < (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have h5' : (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have hq : 0.45 / Real.sqrt 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    exact ⟨by positivity, by nlinarith⟩
  refine ⟨?_, hψ.1, hψ.2⟩
  unfold LamHi0
  rw [le_div_iff₀ hψ.1]
  have h4 : 0 ≤ 4 / basePsi0 := by have := hψ.1; positivity
  nlinarith [hψ.1, hψ.2]

/-- The prefix tower with centre at the origin is a base prefix, given the smoothness facts of the
prefix layer. -/
theorem base_exists_ring_aux_famPre (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (hη : ReducedSystem.SteerCutoff η)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (hN0 : Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0)
    (hN0r : 3e4 ≤ p.N0 * g.r₀)
    (hL : 2 ≤ p.firstFreeLength) (ρ : ℝ) (hρ : 0 < ρ ∧ ρ ≤ min (b.ell0 / 4) (g.R₀ / 2)) (Λ₁ : ℝ)
    (hS : PrefixSmoothFacts Kop Pr χ₀ b p Λ₁ hnorm) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).IsBasePrefixRing
      (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ := by
  refine base_prefix_data_ring_aux_isPrefix g Pr Kop hK χ₀ hχ η hη Cg b p hnorm hN0 hN0r hL Λ₁ ρ hS
    (fun _ ↦ 0) (fun _ _ ↦ rfl) (fun _ _ ↦ differentiableWithinAt_const _) ?_ ?_
  · have h0 : (fun t ↦ derivWithin (fun _ : ℝ ↦ (0 : R2)) (Ici 0) t) = fun _ ↦ 0 := by norm_num
    rw [h0]; exact continuousOn_const
  · intro t _
    refine ⟨?_, ?_⟩
    · exact hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : R2)
    · simp only [Metric.mem_closedBall, dist_zero_right, norm_zero]; exact hρ.1.le

/-- Prefix towers with different gains share the base layer, exponent, steering and units of layer
1. -/
theorem base_exists_ring_aux_famAgree0 (g : RingGeom) (Pr : Profiles)
    (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ₁ Λ₂ : ℝ) :
    (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).AgreesUpTo
        (basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)) 0 ∧
      ((basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)).pl.P 1).steer =
        ((basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).pl.P 1).steer ∧
      ((basePrefixTower g Pr Kop χ₀ b p hnorm Λ₂ (fun _ ↦ 0)).pl.P 1).aPrev =
        ((basePrefixTower g Pr Kop χ₀ b p hnorm Λ₁ (fun _ ↦ 0)).pl.P 1).aPrev := by
  refine ⟨⟨⟨rfl, ?_, fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦
      rfl, rfl, ?_, fun _ _ _ _ _ _ ↦ ⟨rfl, rfl⟩⟩, rfl,
    fun _ _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ rfl, rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, rfl⟩, rfl, rfl⟩
  · intro m hm
    obtain rfl := Nat.le_zero.mp hm
    exact ⟨rfl, fun h ↦ absurd h (lt_irrefl 0)⟩
  · intro m hm t' _
    obtain rfl := Nat.le_zero.mp hm
    exact base_prefix_family_ring_aux_fields0 g Pr Kop χ₀ b p hnorm Λ₁ Λ₂ (fun _ ↦ 0) t'

/-- The frequency of the first prefix layer is `exp(80 Λ)`. -/
theorem base_exists_ring_aux_Npre {g : RingGeom} (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ) :
    (prefixP1 b p Λ hnorm).N = Real.exp (80 * Λ) := by
  have hm : (prefixP1 b p Λ hnorm).m0 = 0 := by unfold LayerParams.m0 prefixP1; norm_num
  unfold LayerParams.N; rw [hm]; unfold prefixP1; push_cast; congr 1; ring

/-- For `β = 1/80`, large frequencies make the support scale `ℓ` as small as wanted. -/
theorem base_exists_ring_aux_ell (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ q : LayerParams, q.β = 1 / 80 → N₀ ≤ q.N → q.ell ≤ ε := by
  refine ⟨max (ε ^ (-(40 : ℝ))) 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun q hβ hN ↦ ?_⟩
  unfold LayerParams.ell; rw [hβ]
  have hε40 : 0 < ε ^ (-(40 : ℝ)) := Real.rpow_pos_of_pos hε _
  have h3 : ε ^ (-(40 : ℝ)) ≤ q.N := le_trans (le_max_left _ _) hN
  calc q.N ^ (-(2 * (1 / 80 : ℝ))) ≤ (ε ^ (-(40 : ℝ))) ^ (-(2 * (1 / 80 : ℝ))) :=
        Real.rpow_le_rpow_of_nonpos hε40 h3 (by norm_num)
    _ = ε := by rw [← Real.rpow_mul hε.le]; norm_num

/-- The prefix tower has nonnegative slow rate in stage 0. -/
theorem base_exists_ring_aux_varpi (g : RingGeom) (Pr : Profiles) (Kop : KOp) (χ₀ : R2 → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams) (hnorm : b.kapC * p.A0 = 1e5) (Λ : ℝ) :
    0 ≤ (basePrefixTower g Pr Kop χ₀ b p hnorm Λ (fun _ ↦ 0)).pl.varpiS 0 := by
  unfold Tower.TowerData.varpiS
  refine mul_nonneg ?_ (Real.sqrt_nonneg _)
  change 0 ≤ (prefixP1 b p Λ hnorm).psi0
  unfold LayerParams.psi0 prefixP1
  dsimp only
  rw [hnorm]
  positivity

/-- Numerical bound `N^(-2+2/80) (log N)^a ≤ K e^(-8L)` under two largeness conditions. -/
theorem base_exists_ring_aux_rhoSmall (N a K L : ℝ) (hN : Real.exp 1 ≤ N) (hK : 0 < K)
    (h1 : Real.exp 8 / K * Real.log N ^ a ≤ N ^ ((75 : ℝ) / 40)) (h2 : 80 * (L - 1) ≤ Real.log N) :
    N ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log N ^ a ≤ K * Real.exp (-8 * L) := by
  have hN0 : 0 < N := (Real.exp_pos 1).trans_le hN
  have hc : 0 < Real.exp 8 / K := by positivity
  have hX : Real.log N ^ a ≤ N ^ ((75 : ℝ) / 40) / (Real.exp 8 / K) := (le_div_iff₀' hc).2 h1
  have hX' : Real.log N ^ a ≤ N ^ ((75 : ℝ) / 40) * (K * Real.exp (-8)) := by
    rw [div_div_eq_mul_div, Real.exp_neg] at *; rw [div_eq_mul_inv] at hX
    calc Real.log N ^ a ≤ N ^ ((75 : ℝ) / 40) * K * (Real.exp 8)⁻¹ := hX
      _ = N ^ ((75 : ℝ) / 40) * (K * (Real.exp 8)⁻¹) := by ring
  have h10 : N ^ (-(1 / 10 : ℝ)) ≤ Real.exp (-8 * (L - 1)) := by
    rw [Real.rpow_def_of_pos hN0]
    exact Real.exp_le_exp.2 (by nlinarith only [h2])
  have he : (-2 + 2 * (1 / 80 : ℝ)) = -(1 / 10 : ℝ) + -((75 : ℝ) / 40) := by norm_num
  rw [he, Real.rpow_add hN0]
  have hpos1 : 0 ≤ N ^ (-(1 / 10 : ℝ)) := Real.rpow_nonneg hN0.le _
  have hpos2 : 0 < N ^ (-((75 : ℝ) / 40)) := Real.rpow_pos_of_pos hN0 _
  calc N ^ (-(1 / 10 : ℝ)) * N ^ (-((75 : ℝ) / 40)) * Real.log N ^ a
      ≤ N ^ (-(1 / 10 : ℝ)) * N ^ (-((75 : ℝ) / 40)) *
        (N ^ ((75 : ℝ) / 40) * (K * Real.exp (-8))) := by
        exact mul_le_mul_of_nonneg_left hX' (mul_nonneg hpos1 hpos2.le)
    _ = N ^ (-(1 / 10 : ℝ)) * (K * Real.exp (-8)) := by
        rw [mul_assoc, ← mul_assoc (N ^ (-((75 : ℝ) / 40))), ← Real.rpow_add hN0]; norm_num
    _ ≤ Real.exp (-8 * (L - 1)) * (K * Real.exp (-8)) := by
        exact mul_le_mul_of_nonneg_right h10 (by positivity)
    _ = K * Real.exp (-8 * L) := by cas

/-- `N^(-2+2/80) (log N)^a ≤ 1/c` from `c (log N)^a ≤ N^(79/40)`. -/
theorem base_exists_ring_aux_evtUse (N a c : ℝ) (hN : 0 < N) (hc : 0 < c)
    (h : c * Real.log N ^ a ≤ N ^ ((79 : ℝ) / 40)) :
    N ^ (-2 + 2 * (1 / 80 : ℝ)) * Real.log N ^ a ≤ c⁻¹ := by
  have he : (-2 + 2 * (1 / 80 : ℝ)) = -((79 : ℝ) / 40) := by norm_num
  have hp : 0 < N ^ ((79 : ℝ) / 40) := Real.rpow_pos_of_pos hN _
  have h1 : Real.log N ^ a ≤ N ^ ((79 : ℝ) / 40) * c⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hc, mul_comm]; exact h
  rw [he, Real.rpow_neg hN.le]
  calc (N ^ ((79 : ℝ) / 40))⁻¹ * Real.log N ^ a ≤
        (N ^ ((79 : ℝ) / 40))⁻¹ * (N ^ ((79 : ℝ) / 40) * c⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
    _ = c⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul]

/-- `rowShareExp Cr (1/80) ≥ 3` when `Cr(1/80) ≥ 644`. -/
theorem base_exists_ring_aux_rowShare (Cr : ℝ → ℝ) (hCr : 644 ≤ Cr (1 / 80)) :
    (3 : ℝ) ≤ rowShareExp Cr (1 / 80) := by
  unfold rowShareExp
  (generalize hx : curvConstX2 (1 / 80) = x
   generalize hc : ((⌈1 / (1 / 80 : ℝ) ^ 2⌉₊ : ℕ) : ℝ) = c
   have hc0 : 0 ≤ c := by rw [← hc]; exact Nat.cast_nonneg _
   have h1 : (1 : ℝ) ≤ (c + 1) ^ 4 := one_le_pow₀ (by linarith only [hc0])
   have h2 : (1 : ℝ) ≤ max 1 x := le_max_left _ _
   have h3 : (1 : ℝ) ≤ 16 * (c + 1) ^ 4 * max 1 x := by nlinarith only [h1, h2]
   have hlogb : 0 ≤ Real.logb 4 (16 * (c + 1) ^ 4 * max 1 x) := Real.logb_nonneg (by norm_num) h3
   nlinarith only [hCr, hc0, hlogb])

/-- The growing facts of the base family, assembled from the cells: `H1` bound, phase regime,
`‖Φ‖ ≤ γ*` and the stretch of the normalised wave vector for every recipe of layer 1 along every
base run. -/
theorem base_exists_ring_aux_growingFacts (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW) (N₀ A₀ KX : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ CX : ℝ, 0 < CX ∧
    ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 → 3e4 ≤ p.N0 * g.r₀ →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (Kc : Layer.S4Const), Kc.CR' = C → Kc.CX = CX →
    (∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
        ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, s' ≤ u → ‖R.Rhat u s'‖ * R.growth s' ≤ Kc.CR' * R.growth u) ∧
    (∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, Layer.PhaseRegimeRing g (R.X u) (T'.pl.P 1).M (T'.pl.P 1).gammaStar Kc.CX
            ((T'.pl.P 1).gammaStar * (T'.pl.P 1).ell)) ∧
    (∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
            (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ →
      (T'.pl.P 1).gammaStar * (T'.pl.P 1).ell ≤ Layer.ell0Ring g (T'.pl.P 1).gammaStar Kc.CX →
      t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ' : ℝ), 0 ≤ ρ' → 4 * ρ' ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ' ∧ T'.dTot 0 u ≤ ρ' ∧ ‖T'.node 1 u‖ ≤ ρ' ∧
            ‖T'.nodeRel 1 u‖ ≤ ρ' ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ') →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (εD : ℝ), 0 ≤ εD →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) →
      (∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R → ∀ u ∈ Icc 0 s, ‖R.Xt u‖ ≤ KX) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ s ∈ Ioc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        (∀ s' ∈ Icc 0 s, ∀ u ∈ Icc 0 s, ‖R.Phi u s'‖ ≤ (T'.pl.P 1).gammaStar) ∧
          (∀ u ∈ Icc 0 s, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ ∧
            ‖R.xiN u‖ ≤ 6.5 / (T'.pl.P 1).psi0)) := by
  obtain ⟨C, hC1, CX, hCX0, hGF⟩ :=
    base_growingFacts_along_ring g Pr Kop hK χ₀ hχ η Cg b hW N₀ A₀ KX
  refine ⟨C, hC1, CX, hCX0, ?_⟩
  intro p hpN hpA hnorm hN0 hN0r T₀ Λ₁ hT₀ Kc hCR hCX
  subst hCR; subst hCX
  have h := hGF p hpN hpA hnorm hN0 hN0r T₀ Λ₁ hT₀
  exact ⟨fun T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16
      a17 a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31 ↦
      (h T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16 a17
        a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31).1,
      fun T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16
      a17 a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31 ↦
      (h T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16 a17
        a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31).2.1,
      fun T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16
      a17 a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31 ↦
      (h T' c t₁ a1 a2 a3 a4 a5 a6 ρ' a7 a8 a9 a10 a11 a12 εD hεD hE hsD hexc a13 dR a14 a15 a16 a17
        a18 a19 a20 μbar a21 a22 a23 a24 a25 a26 a27 a28 s hs R a29 a30 a31).2.2⟩

end EulerBlowup.Ring.Tower
