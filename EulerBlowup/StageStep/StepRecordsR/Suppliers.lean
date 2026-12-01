/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Lit.FlatConstants.Checker
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.NodeRows
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.StepRecordsR.Suppliers.Scales

/-!
# The step facts of a ring stage

We prove `stepFactsR_suppliers`: under the stage hypotheses every partial run of the stage has the
step facts that the local step needs, with the scales, thresholds and budgets checked from the
construction (`stepFactsR_suppliers_aux_core`). The last checks are the bounds on the centre and
the nodes (`stepFactsR_suppliers_aux_carriers0`, `stepFactsR_suppliers_aux_nodes_all`), the support
scales and nondegeneracy of all layers of the frame (`stepFactsR_suppliers_aux_T2P`,
`stepFactsR_suppliers_aux_T1P`) and the threshold facts (`stepFactsR_suppliers_aux_hthr`). The
amplitude and angle floors and the scales and margins are in
`EulerBlowup.StageStep.StepRecordsR.Suppliers.AngleFloors` and
`EulerBlowup.StageStep.StepRecordsR.Suppliers.Scales`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal
namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower
open BoussinesqBlowup.Layer
open EulerBlowup.Ring.Evolution
section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- Along the stage the centre stays within `1/50`, and the centre and node 0 within `R₀/4`, with
base phase offset at most 1. -/
private theorem stepFactsR_suppliers_aux_carriers0 {T T' : TowerData g κc Pr} {Cn : ℝ → ℝ}
    {k : ℕ} {t₁ : ℝ}
    (hreg : T'.RunRegular k t₁) (hNK : T'.NodeKinematics k t₁) (hx0 : T'.xc 0 = 0)
    (hcar : StageCarried Cn T T' k t₁)
    (hN1 : T'.pl.N 1 = T.pl.N 1) (hβ1 : T'.betaL 1 = (T.pl.P 1).β)
    (hP1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1)
    (hlog : 4 ≤ Real.log (T.pl.N 1)) (hβ' : (T.pl.P 1).β ≤ 1 / 80)
    (habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
      T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4)) :
    ∀ s ∈ Icc 0 t₁, (‖T'.xc s‖ ≤ g.R₀ / 4 ∧ |T'.basePhaseOff s| ≤ 1 ∧ ‖T'.node 0 s‖ ≤ g.R₀ / 4) ∧
    ‖T'.xc s‖ ≤ 1 / 50 := by
  intro s hs
  have hR : 1 ≤ g.R₀ := g.one_le_R₀
  obtain ⟨-, -, -, -, hL0, -, hdtot, -⟩ := hcar
  rw [hN1, hβ1, hP1] at hdtot
  have hNpos := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
  have hNe : Real.exp 4 ≤ T.pl.N 1 := by
    calc Real.exp 4 ≤ Real.exp (Real.log (T.pl.N 1)) := Real.exp_le_exp.2 hlog
      _ = T.pl.N 1 := Real.exp_log hNpos
  have h50 : (50 : ℝ) ≤ Real.exp 4 := by cega
  have hN1' : 1 < T.pl.N 1 := by linarith
  have hsmall : T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) ≤ 1 / 50 := by
    calc T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) ≤
          T.pl.N 1 ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1'.le (by linarith)
      _ = (T.pl.N 1)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨hxs, hmono⟩ := chainR_burnin_aux_site T' k t₁ hNK hx0 s hs
  have hsm : ContDiffOn ℝ 1 T'.xc (Icc 0 s) :=
    (hreg.site.of_le (by norm_cast)).mono (Icc_subset_Icc_right hs.2)
  have hbp := stepFactsR_suppliers_aux_basePhaseOff T' s hs.1 hsm
  have h0 := hL0.dist s hs
  rw [hN1, hβ1, hP1] at h0
  have hnode : T'.node 0 s = T'.xc s + T'.nodeRel 0 s := by unfold TowerData.nodeRel; abel
  refine ⟨⟨by linarith, by linarith, ?_⟩, by linarith⟩
  rw [hnode]
  calc ‖T'.xc s + T'.nodeRel 0 s‖ ≤ ‖T'.xc s‖ + ‖T'.nodeRel 0 s‖ := norm_add_le _ _
    _ ≤ 1 / 50 + 2 * (1 / 50) := by linarith [habs1.trans hsmall]
    _ ≤ g.R₀ / 4 := by linarith

/-- Arithmetic `16 P_r³ P_n N^(-2+9β/4) ≤ 1` from `N^(-β) P_n ≤ 10⁻⁶` and `1 ≤ P_r ≤ P_n`. -/
private theorem stepFactsR_suppliers_aux_thr_engine {N β Pr' Pn : ℝ} (hN : 1 < N) (hβ : 0 < β)
    (hβ' : β ≤ 1 / 80) (hPr1 : 1 ≤ Pr') (hPrn : Pr' ≤ Pn)
    (habs : N ^ (-β) * Pn ≤ 1e-6) : 16 * Pr' ^ 3 * Pn * N ^ (-2 + 9 / 4 * β) ≤ 1 := by
  have hN0 : 0 < N := by linarith
  have hNβ : 0 < N ^ β := Real.rpow_pos_of_pos hN0 _
  have hPn : Pn ≤ 1e-6 * N ^ β := by
    have e : N ^ (-β) = (N ^ β)⁻¹ := Real.rpow_neg hN0.le β
    rw [e, inv_mul_le_iff₀ hNβ] at habs; linarith
  have hPr0 : 0 ≤ Pr' := by linarith
  have hP4 : Pr' ^ 3 * Pn ≤ (1e-6 * N ^ β) ^ 4 := by
    have h1 : Pr' ^ 3 ≤ (1e-6 * N ^ β) ^ 3 := pow_le_pow_left₀ hPr0 (hPrn.trans hPn) 3
    calc Pr' ^ 3 * Pn ≤ (1e-6 * N ^ β) ^ 3 * (1e-6 * N ^ β) := mul_le_mul h1 hPn (by linarith)
          (by positivity)
      _ = _ := by ring
  have e4 : (1e-6 * N ^ β) ^ 4 = 1e-24 * N ^ (4 * β) := by
    rw [mul_pow, ← Real.rpow_natCast (N ^ β), ← Real.rpow_mul hN0.le]; norm_num; rw [mul_comm]
  have hexp : N ^ (4 * β) * N ^ (-2 + 9 / 4 * β) ≤ 1 := by
    rw [← Real.rpow_add hN0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hN.le (by nlinarith)
  calc 16 * Pr' ^ 3 * Pn * N ^ (-2 + 9 / 4 * β) =
        16 * (Pr' ^ 3 * Pn) * N ^ (-2 + 9 / 4 * β) := by ring
    _ ≤ 16 * (1e-24 * N ^ (4 * β)) * N ^ (-2 + 9 / 4 * β) := by rw [← e4]; gcongr
    _ = 16 * 1e-24 * (N ^ (4 * β) * N ^ (-2 + 9 / 4 * β)) := by ring
    _ ≤ 16 * 1e-24 * 1 := by gcongr
    _ ≤ 1 := by norm_num

/-- The child angle satisfies `N_{k+1}^(-β/2) ≤ ψ₀(k + 1)` when `σ_k ≤ N_{k+1}^(β/4)` and
`N_{k+1}^β ≥ 40`. -/
private theorem stepFactsR_suppliers_aux_psi0thr_nextP (pde : PDEIface g κc Pr) {Cn : ℝ → ℝ}
    {b : RingBaseParams g}
    {T : TowerData g κc Pr} {k : ℕ} (hS : T.State pde Cn k) (hB : T.BaseOKRing Cn b) (hκ : 0 < κc)
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam3 : T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4)) (hNβ40 : (40 : ℝ) ≤ pn.N ^ pn.β)
    (hpnβ : 0 < pn.β) :
    pn.N ^ (-(pn.β / 2)) ≤ T'.pl.psi0 (k + 1) := by
  have hSR := hS.1
  have hk : 1 ≤ k := hSR.hk
  have hpn : 0 < pn.N := pn.N_pos
  have hfrak : 0 < T.pl.frakA k := by
    unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hσ : T.pl.frakA k = T.pl.sigmaFlat k ^ 2 := by
    unfold Tower.TowerData.sigmaFlat Tower.TowerData.frakA
    rw [Real.sq_sqrt (show 0 ≤ κc * T.pl.Aflat k from hfrak.le)]
  have hfrakle : T.pl.frakA k ≤ pn.N ^ (pn.β / 2) := by
    rw [hσ]
    have h0 : 0 ≤ T.pl.sigmaFlat k := Real.sqrt_nonneg _
    calc T.pl.sigmaFlat k ^ 2 ≤
          (pn.N ^ (pn.β / 4)) ^ 2 := by nlinarith [Real.rpow_nonneg hpn.le (pn.β / 4)]
      _ = pn.N ^ (pn.β / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpn.le]; congr 1; push_cast; ring
  have hψ : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hP, hpns]
  have ha0 : 0 < pn.aPrev := pn.aPrev_pos
  have hahi : pn.aPrev ≤ Real.exp 0.123 * T.pl.frakA k := by
    unfold Tower.TowerData.frakA; nlinarith [hpa.2]
  have h1 : (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) ≤ pn.aPrev ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha0 hahi (by norm_num)
  have hexp : Real.exp (0.123 : ℝ) ≤ 1.14 := by cega
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk' : k = 1 := by omega
    subst hk'
    have hθ : T.pl.steerSched 2 = 0.45 / Real.sqrt 2 := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR; simp
    have hs : Real.sqrt 2 ≤ 1.415 := by cega
    have hθlo : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h2 : (1.14 * pn.N ^ (pn.β / 2)) ^ (-(1 / 3 : ℝ)) ≤
        (Real.exp 0.123 * T.pl.frakA 1) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul hexp hfrakle hfrak.le (by norm_num)) (by norm_num)
    have hNb2 : 0 < pn.N ^ (pn.β / 2) := Real.rpow_pos_of_pos hpn _
    have h3 : (1.14 * pn.N ^ (pn.β / 2)) ^ (-(1 / 3 : ℝ)) =
        (1.14 : ℝ) ^ (-(1 / 3 : ℝ)) * pn.N ^ (-(pn.β / 6)) := by
      rw [Real.mul_rpow (by norm_num) hNb2.le, ← Real.rpow_mul hpn.le]; congr 2; ring
    have h114 : (0.95 : ℝ) ≤ (1.14 : ℝ) ^ (-(1 / 3 : ℝ)) := by cega
    have hN3 : (3.4 : ℝ) ≤ pn.N ^ (pn.β / 3) := by
      have e : pn.N ^ pn.β = (pn.N ^ (pn.β / 3)) ^ (3 : ℕ) := by cas
      rw [e] at hNβ40
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hpn.le _) (by norm_num : (3 : ℕ) ≠ 0)
      norm_num at this; linarith
    have hsplit : pn.N ^ (-(pn.β / 2)) = pn.N ^ (-(pn.β / 6)) * (pn.N ^ (pn.β / 3))⁻¹ := by
      rw [← Real.rpow_neg hpn.le, ← Real.rpow_add hpn]; congr 1; ring
    have hN6 : 0 < pn.N ^ (-(pn.β / 6)) := Real.rpow_pos_of_pos hpn _
    rw [hsplit, hψ, hθ]
    calc pn.N ^ (-(pn.β / 6)) * (pn.N ^ (pn.β / 3))⁻¹ ≤ pn.N ^ (-(pn.β / 6)) * (3.4 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hN3) hN6.le
      _ ≤ 0.318 * ((0.95 : ℝ) * pn.N ^ (-(pn.β / 6))) := by nlinarith
      _ ≤ 0.45 / Real.sqrt 2 * ((1.14 : ℝ) ^ (-(1 / 3 : ℝ)) * pn.N ^ (-(pn.β / 6))) :=
          mul_le_mul hθlo (mul_le_mul_of_nonneg_right h114 hN6.le) (by positivity) (by positivity)
      _ ≤ 0.45 / Real.sqrt 2 * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
        rw [← h3]; exact mul_le_mul_of_nonneg_left (h2.trans h1) (by positivity)
  · have hθ : T.pl.steerSched (k + 1) = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^
        (-(1 / 2 : ℝ)) := by
      unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
          rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    have hcomb : T.pl.steerSched (k + 1) * (Real.exp 0.123 * T.pl.frakA k) ^ (-(1 / 3 : ℝ)) =
        55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) := by
      rw [hθ, Real.mul_rpow (Real.exp_pos _).le hfrak.le, ← Real.exp_mul]
      have e1 : T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ)) = 1 := by
        rw [← Real.rpow_add hfrak]; norm_num
      rw [show (0.123 : ℝ) * -(1 / 3) = -0.041 by norm_num]
      calc 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^ (-(1 / 2 : ℝ)) * (Real.exp (-0.041) *
          T.pl.frakA k ^ (-(1 / 3 : ℝ)))
          = 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) *
            (T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.frakA k ^ (-(1 / 3 : ℝ))) := by ring
        _ = _ := by rw [e1, mul_one]
    have hθpos : 0 < T.pl.steerSched (k + 1) := by
      rw [hθ]; have := hSR.S7_rho k hk le_rfl; have : 0 < T.pl.rho k := by linarith
      positivity
    have hlow : 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) ≤ T'.pl.psi0 (k + 1) := by
      rw [hψ, ← hcomb]; exact mul_le_mul_of_nonneg_left h1 hθpos.le
    have hfp : (1e5 : ℝ) ≤ T.pl.frakA (k - 1) := sfR_adapt_aux_frakA_ge hSR hB hκ (k - 1) (by omega)
    have hρ : T.pl.rho k = T.pl.frakA k / T.pl.frakA (k - 1) := by
      unfold Tower.TowerData.rho Tower.TowerData.frakA
      have := hSR.Aflat_pos (k - 1) (by omega)
      field_simp
    have hρle : T.pl.rho k ≤ pn.N ^ (pn.β / 2) / 1e5 := by
      rw [hρ, div_le_div_iff₀ (by linarith) (by norm_num)]
      have := Real.rpow_nonneg hpn.le (pn.β / 2)
      nlinarith
    have hρpos : 0 < T.pl.rho k := by have := hSR.S7_rho k hk le_rfl; linarith
    have hNb2 : 0 < pn.N ^ (pn.β / 2) := Real.rpow_pos_of_pos hpn _
    have hinv : (pn.N ^ (pn.β / 2) / 1e5) ^ (-(1 / 2 : ℝ)) ≤ T.pl.rho k ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hρpos hρle (by norm_num)
    have hcalc : (pn.N ^ (pn.β / 2) / 1e5) ^ (-(1 / 2 : ℝ)) =
        (1e5 : ℝ) ^ (1 / 2 : ℝ) * pn.N ^ (-(pn.β / 4)) := by
      rw [Real.div_rpow hNb2.le (by norm_num), ← Real.rpow_mul hpn.le,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1e5), div_inv_eq_mul]
      rw [show pn.β / 2 * -(1 / 2 : ℝ) = -(pn.β / 4) by ring]; ring
    have h316 : (316 : ℝ) ≤ (1e5 : ℝ) ^ (1 / 2 : ℝ) := by cega
    have hexp2 : (52 : ℝ) ≤ 55.2 * Real.exp (-0.041) := by
      have := Real.add_one_le_exp (-0.041 : ℝ); nlinarith
    have hN4 : 0 < pn.N ^ (-(pn.β / 4)) := Real.rpow_pos_of_pos hpn _
    have hpn1 : 1 ≤ pn.N := by
      by_contra h; push Not at h
      have : pn.N ^ pn.β < 1 := Real.rpow_lt_one hpn.le h hpnβ
      linarith
    have hmono : pn.N ^ (-(pn.β / 2)) ≤ pn.N ^ (-(pn.β / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hpn1 (by linarith)
    calc pn.N ^ (-(pn.β / 2)) ≤ pn.N ^ (-(pn.β / 4)) := hmono
      _ ≤ 52 * (316 * pn.N ^ (-(pn.β / 4))) := by nlinarith
      _ ≤ 55.2 * Real.exp (-0.041) * ((1e5 : ℝ) ^ (1 / 2 : ℝ) * pn.N ^ (-(pn.β / 4))) := by
          have := mul_le_mul hexp2 (mul_le_mul_of_nonneg_right h316 hN4.le) (by positivity)
              (by positivity); linarith
      _ ≤ 55.2 * Real.exp (-0.041) * T.pl.rho k ^ (-(1 / 2 : ℝ)) := by
          rw [← hcalc]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      _ ≤ T'.pl.psi0 (k + 1) := hlow

/-- Support scale of the second layer: `2 γ* ℓ ≤ R₀/2`. -/
private theorem stepFactsR_suppliers_aux_T2_next_oneP (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T 1 βnext)
    (hlogN4 : 4 ≤ Real.log (T.pl.N 1))
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P 2 = pn) (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched 2)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat 1) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat 1))
    (hlam2 : 2 * Real.log (T.pl.N 1) ≤ Real.log pn.N) :
    2 * pn.gammaStar * pn.ell ≤ g.R₀ / 2 := by
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hN1 : 1 < T.pl.N 1 := by
    by_contra h; push Not at h
    have : Real.log (T.pl.N 1) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1).le h
    linarith
  have hN0 : 0 < T.pl.N 1 := by linarith
  have hβ1 : 0 < (T.pl.P 1).β := (T.pl.P 1).β_pos
  have hlog1 : 1 ≤ Real.log (T.pl.N 1) := by linarith
  obtain ⟨-, -, hAhi⟩ := sfR_adapt_aux_Aflat_k pde hD.state
  have hψ1 := sfR_adapt_aux_psi01 hD.base
  have hNβ : (T.pl.P 1).thetaPark * T.pl.N 1 = T.pl.N 1 ^ (T.pl.P 1).β := by
    have hN : T.pl.N 1 = (T.pl.P 1).N := by unfold Tower.TowerData.N; simp
    have hNp : 0 < (T.pl.P 1).N := (T.pl.P 1).N_pos
    rw [hN]; unfold LayerParams.thetaPark
    rw [show (T.pl.P 1).N ^ (-1 + (T.pl.P 1).β) * (T.pl.P 1).N =
        (T.pl.P 1).N ^ (-1 + (T.pl.P 1).β) * (T.pl.P 1).N ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hNp]; congr 1; ring
  have hNβpos : 0 < T.pl.N 1 ^ (T.pl.P 1).β := Real.rpow_pos_of_pos hN0 _
  have hA : T.pl.Aflat 1 ≤ 30400 * T.pl.N 1 ^ (T.pl.P 1).β := by nlinarith
  have hκle : κc ≤ 1e5 := by
    have hn := hD.base.normalisation
    have hA0 := T.pl.base.A0_ge
    nlinarith
  have hexp : Real.exp (0.123 : ℝ) ≤ 1.14 := by cega
  have ha : pn.aPrev ≤ 3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β := by
    calc pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat 1) := hpa.2
      _ ≤ 1e5 * (1.14 * (30400 * T.pl.N 1 ^ (T.pl.P 1).β)) := by
          have := hSR.Aflat_pos 1 le_rfl
          exact mul_le_mul hκle (mul_le_mul hexp hA this.le (by norm_num))
              (by positivity) (by norm_num)
      _ ≤ 3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β := by nlinarith
  have ha0 : 0 < pn.aPrev := pn.aPrev_pos
  have hθ : T.pl.steerSched 2 = 0.45 / Real.sqrt 2 := by
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR; simp
  have hψ : T'.pl.psi0 2 = 0.45 / Real.sqrt 2 * pn.aPrev ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hP, hpns, hθ]
  have hs : Real.sqrt 2 ≤ 1.415 := by cega
  have hθlo : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
  have hcub : (3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β) ^ (-(1 / 3 : ℝ)) ≤ pn.aPrev ^ (-(1 / 3 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos ha0 ha (by norm_num)
  have hcub2 : (1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3)) ≤
      (3.5e9 * T.pl.N 1 ^ (T.pl.P 1).β) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) hNβpos.le, ← Real.rpow_mul hN0.le]
    have e : (T.pl.P 1).β * -(1 / 3 : ℝ) = -((T.pl.P 1).β / 3) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN0.le _)
    rw [Real.rpow_neg (by norm_num), one_div]
    have hp : 0 < (3.5e9 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have hle : (3.5e9 : ℝ) ^ (1 / 3 : ℝ) ≤ 1520 := by cega
    exact inv_anti₀ hp hle
  have hψlo : 0.318 * ((1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3))) ≤ T'.pl.psi0 2 := by
    rw [hψ]; exact mul_le_mul hθlo (hcub2.trans hcub) (by positivity) (by positivity)
  have hβ : pn.β = (T.pl.P 1).β ∨ pn.β = (T.pl.P 1).β / 2 := by rw [hpnβ]; exact hD.beta
  have hell := sfR_adapt_aux_ell_next (k := 1) pn hlog1 hlam2 hβ
  have hell0 : 0 ≤ pn.ell := by
    unfold LayerParams.ell; exact Real.rpow_nonneg
        (by unfold LayerParams.N; exact (Real.exp_pos _).le) _
  have hP1 : 1 ≤ T.pl.gaugeJ Cr 1 := by
    unfold Tower.TowerData.gaugeJ; refine Real.one_le_rpow hlog1 ?_
    have := hD.cg _ hβ1 (hSR.beta_dyadic 1 1 le_rfl le_rfl le_rfl).2.1
    have : (0 : ℝ) < 8 / (T.pl.P 1).β := by positivity
    linarith
  have habs : T.pl.N 1 ^ (-(T.pl.P 1).β) * T.pl.gaugeJ Cr 1 ≤ 1e-6 :=
    ((hD.absRing 1 le_rfl le_rfl).1).abs5R_drift.2.2.2
  have hNβinv : T.pl.N 1 ^ (-(T.pl.P 1).β) ≤ 1e-6 :=
    (le_mul_of_one_le_right (Real.rpow_nonneg hN0.le _) hP1).trans habs
  have hγ : pn.gammaStar = 10 / T'.pl.psi0 2 := by
    unfold LayerParams.gammaStar Tower.TowerData.psi0; rw [hP]
  rw [hγ]
  have hinvψ : 10 / T'.pl.psi0 2 ≤ 10 / (0.318 * ((1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3)))) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hψlo
  have hprod : T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) / T.pl.N 1 ^ (-((T.pl.P 1).β / 3)) ≤
      T.pl.N 1 ^ (-(T.pl.P 1).β) := by
    rw [← Real.rpow_sub hN0]; exact Real.rpow_le_rpow_of_exponent_le hN1.le (by linarith)
  calc 2 * (10 / T'.pl.psi0 2) * pn.ell
      ≤ 2 * (10 / (0.318 * ((1 / 1520) * T.pl.N 1 ^ (-((T.pl.P 1).β / 3))))) * T.pl.N 1 ^
        (-(2 * (T.pl.P 1).β)) :=
        mul_le_mul (by nlinarith) hell hell0 (by positivity)
    _ = 2 * 10 * 1520 / 0.318 *
        (T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) / T.pl.N 1 ^ (-((T.pl.P 1).β / 3))) := by
        ring
    _ ≤ 2 * 10 * 1520 / 0.318 * 1e-6 := by linarith
    _ ≤ g.R₀ / 2 := by norm_num; linarith [g.one_le_R₀]

/-- Support scale of the child layer: `2 γ* ℓ ≤ R₀/2`. -/
private theorem stepFactsR_suppliers_aux_T2_nextP (K : KOp) {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ}
    {thr4 : ℝ → ℝ} {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) (hk2 : 2 ≤ k)
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn) (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam2 : 2 * Real.log (T.pl.N k) ≤ Real.log pn.N) :
    2 * pn.gammaStar * pn.ell ≤ g.R₀ / 2 := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hN1 : ∀ j, 1 ≤ j → j ≤ k → 1 < T.pl.N j := fun j hj1 hjk ↦ by
    have h4 := hlogN4 j hj1 hjk
    by_contra h; push Not at h
    have : Real.log (T.pl.N j) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j).le h
    linarith
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβk' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
  have hβp : 0 < (T.pl.P (k - 1)).β := (T.pl.P (k - 1)).β_pos
  have habsp : T.pl.N (k - 1) ^ (-(T.pl.P (k - 1)).β) * T.pl.gaugeJ Cn (k - 1) ≤ 1e-6 :=
    ((hD.absRing (k - 1) (by omega) (by omega)).2.1).abs5R_drift.2.2.2
  have hfloor := hD.psi0Floor (k - 1) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at hfloor
  have hψk := sfR_adapt_aux_psi0k_floor (Cn := Cn) hk2 hlogN4 hfloor habsp
  have hFk : 0 < 1e6 * T.pl.N (k - 1) ^ (-(3 * (T.pl.P (k - 1)).β / 2)) := by
    have := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl (k - 1); positivity
  have hψ' := stepFactsR_suppliers_aux_psi0next_floorP pde hD.state hD.kpos hk2 T' pn hP
      hpns hpa hFk hψk
  have hψpos : 0 < T'.pl.psi0 (k + 1) := lt_of_lt_of_le (by
    have := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k; positivity) hψ'
  have hCr12 : (12 : ℝ) ≤ Cr (T.pl.P k).β := by
    have h := hD.cg _ hβk hβk'
    have : (8 : ℝ) / (T.pl.P k).β ≥ 8 / (1 / 80) := div_le_div_of_nonneg_left (by norm_num) hβk hβk'
    linarith
  have hlog1 : 1 ≤ Real.log (T.pl.N k) := by linarith [hlogN4 k hk le_rfl]
  have hPk1 : 1 ≤ T.pl.gaugeJ Cr k := by
    unfold Tower.TowerData.gaugeJ; exact Real.one_le_rpow hlog1 (by linarith)
  have hPk12 : Real.log (T.pl.N k) ^ (12 : ℝ) ≤ T.pl.gaugeJ Cr k := by
    unfold Tower.TowerData.gaugeJ; exact Real.rpow_le_rpow_of_exponent_le hlog1 hCr12
  have habsk : T.pl.N k ^ (-(T.pl.P k).β) * T.pl.gaugeJ Cr k ≤ 1e-6 :=
    ((hD.absRing k hk le_rfl).1).abs5R_drift.2.2.2
  have hgauge := (hSR.S7_gauge (k - 1) (by omega) (by omega)).2.1
  rw [show k - 1 + 1 = k by omega] at hgauge
  have hβ : pn.β = (T.pl.P k).β ∨ pn.β = (T.pl.P k).β / 2 := by rw [hpnβ]; exact hD.beta
  have hell := sfR_adapt_aux_ell_next pn hlog1 hlam2 hβ
  have hell0 : 0 ≤ pn.ell := by
    unfold LayerParams.ell; exact Real.rpow_nonneg
        (by unfold LayerParams.N; exact (Real.exp_pos _).le) _
  have hγ : pn.gammaStar = 10 / T'.pl.psi0 (k + 1) := by
    unfold LayerParams.gammaStar Tower.TowerData.psi0; rw [hP]
  rw [hγ, show 2 * (10 / T'.pl.psi0 (k + 1)) * pn.ell =
      2 * (10 / T'.pl.psi0 (k + 1)) * pn.ell by rfl]
  have hFkfl : 1e6 * T.pl.N (k - 1) ^ (-(3 * (T.pl.P (k - 1)).β / 2)) ≤
      1e6 * T.pl.N (k - 1) ^ (-(3 * (T.pl.P (k - 1)).β / 2)) := le_rfl
  exact sfR_adapt_aux_T2_child (hN1 k hk le_rfl) (hN1 (k - 1) (by omega) (by omega)) hβk hβp hPk1
      g.one_le_R₀ hψpos hFk hell0
    hψ' hFkfl hgauge hell habsk hPk12

/-- Support scales of all landed layers and of the child are at most `R₀/2`. -/
private theorem stepFactsR_suppliers_aux_T2P (K : KOp)
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {thr4 : ℝ → ℝ}
    {Kc : ThrConsts}
    {b : RingBaseParams g} {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ} {pde : PDEIface g κc Pr}
    (hD : HStageHyps pde K NStar Cr Cd Cn Cε En Nrow thr4 Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn) (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam2 : 2 * Real.log (T.pl.N k) ≤ Real.log pn.N) :
    (∀ m, 1 ≤ m → m ≤ k → 2 * (T.pl.P m).gammaStar * (T.pl.P m).ell ≤ g.R₀ / 2) ∧
    2 * pn.gammaStar * pn.ell ≤ g.R₀ / 2 := by
  refine ⟨sfR_adapt_aux_T2_prefix pde K hD hlogN4, ?_⟩
  have hk : 1 ≤ k := hD.hk
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have hk' : k = 1 := by omega
    subst hk'
    exact stepFactsR_suppliers_aux_T2_next_oneP K hD (hlogN4 1 le_rfl le_rfl) T' pn hP
        hpnβ hpns hpa hlam2
  · exact stepFactsR_suppliers_aux_T2_nextP K hD hlogN4 hk2 T' pn hP hpnβ hpns hpa hlam2

/-- Nondegeneracy of all layers of the frame: every landed layer and the child have `M ≥ 1`,
`8 γ*² ℓ ≤ 1` and `P² · 2 C_M P² · 8 γ*² ℓ ≤ 1/32`. -/
private theorem stepFactsR_suppliers_aux_T1P (K : KOp) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    {NStar Cr Cd Cn Cε En Nrow : ℝ → ℝ} {Kc : ThrConsts} {b : RingBaseParams g}
    {T : TowerData g κc Pr} {k : ℕ} {βnext : ℝ}
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (CM : ℕ → ℝ)
    (hnondeg : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m →
      1 ≤ (T'.pl.P m).M ∧ 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
      (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
          (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32)
    (habs14 : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m))
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (T' : TowerData g κc Pr) (pn : LayerParams) (hP : T'.pl.P (k + 1) = pn) (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
      pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N) :
    (∀ m, 1 ≤ m → m ≤ k → 1 ≤ (T.pl.P m).M ∧ 8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell ≤ 1 ∧
      (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
        (2 * CM (T.pl.P m).M * (T.pl.P m).gauge (Cr (T.pl.P m).β) ^ 2 *
          (8 * (T.pl.P m).gammaStar ^ 2 * (T.pl.P m).ell)) ≤ 1 / 32) ∧
    (1 ≤ pn.M ∧ 8 * pn.gammaStar ^ 2 * pn.ell ≤ 1 ∧
      pn.gauge (Cr pn.β) ^ 2 * (2 * CM pn.M * pn.gauge (Cr pn.β) ^ 2 *
        (8 * pn.gammaStar ^ 2 * pn.ell)) ≤ 1 / 32) := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have h14T : ∀ m, 1 ≤ m → m ≤ k → 32 * Real.log (1 / (T.pl.P m).β) + 80 ≤
      (T.pl.P m).β * Real.log (T.pl.N m) :=
    fun m hm1 hmk ↦ habs14 T m hm1 (hD.thr m hm1 hmk)
  have hfl := sfR_adapt_aux_psi0thr_prefix _ K hD hlogN4 h14T
  refine ⟨fun m hm1 hmk ↦ hnondeg T m hm1 (hD.thr m hm1 hmk) (hfl m hm1 hmk), ?_⟩
  have hN : T'.pl.N (k + 1) = pn.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hpnβ0 : 0 < pn.β := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> positivity
  have hN1k : 1 < T.pl.N k := by
    by_contra h; push Not at h
    have : Real.log (T.pl.N k) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
    linarith [hlogN4 k hk le_rfl]
  have hNk0 : 0 < T.pl.N k := by linarith
  have hPk1 : 1 ≤ T.pl.gaugeJ Cr k := by
    unfold Tower.TowerData.gaugeJ; refine Real.one_le_rpow (by linarith [hlogN4 k hk le_rfl]) ?_
    have := hD.cg _ hβk (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1; have :
        (0 : ℝ) < 8 / (T.pl.P k).β := by positivity
    linarith
  have habsk : T.pl.N k ^ (-(T.pl.P k).β) * T.pl.gaugeJ Cr k ≤ 1e-6 :=
    ((hD.absRing k hk le_rfl).1).abs5R_drift.2.2.2
  obtain ⟨hNβk, -⟩ := chainR_pde_layer_aux_aflat_beta_of_abs hN1k hPk1 habsk
  have hsq : T.pl.N k ^ 2 ≤ pn.N := sfR_adapt_aux_N_sq pn hlam.2.1
  have hβ2 : (T.pl.P k).β ≤ 2 * pn.β := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> linarith
  have hNβ40 : (40 : ℝ) ≤ pn.N ^ pn.β := by
    have h1 : T.pl.N k ^ (T.pl.P k).β ≤ T.pl.N k ^ (2 * pn.β) :=
      Real.rpow_le_rpow_of_exponent_le hN1k.le hβ2
    have h2 : T.pl.N k ^ (2 * pn.β) = (T.pl.N k ^ 2) ^ pn.β := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNk0.le]; push_cast; ring_nf
    have h3 : (T.pl.N k ^ 2) ^ pn.β ≤ pn.N ^ pn.β := Real.rpow_le_rpow (by positivity) hsq hpnβ0.le
    linarith [h2 ▸ h1]
  have hfl' := stepFactsR_suppliers_aux_psi0thr_nextP _ hD.state hD.base hD.kpos T' pn hP hpns hpa
      hlam.2.2.1 hNβ40 hpnβ0
  have hraw := hnondeg T' (k + 1) (by omega) (by rw [hP, hN]; exact hlam.1)
      (by rw [hP, hN]; exact hfl')
  rw [hP] at hraw
  exact hraw

/-- With the centre within `1/50`, every inserted node stays within `R₀/4` of the middle of the
core. -/
private theorem stepFactsR_suppliers_aux_nodes_all
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N)
    (hreg : T'.RunRegular k t₁) (hB' : T'.BaseOKRing Cn b)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T
      T' k s ∧ StageCarried Cn T T' k s)
    (hxc : ∀ s ∈ Icc 0 t₁, ‖T'.xc s‖ ≤ 1 / 50) :
    ∀ j, 1 ≤ j → j ≤ k + 1 → ∀ s ∈ Icc (T'.pl.tIn j) t₁, ‖T'.node j s‖ ≤ g.R₀ / 4 := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hA : T.AgreesUpTo T' k := hrun.1
  have hR : 1 ≤ g.R₀ := g.one_le_R₀
  have hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s := fun s hs ↦ (hrec s hs).2
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hA.pl.params 1 hk).1.symm ▸ rfl
  have hN1 : T'.pl.N 1 = T.pl.N 1 := by unfold Tower.TowerData.N; simp [hP1]
  have hβ1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
  have hG1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1 := by
    unfold TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge; rw [hP1]; congr 1
  have hlog1 : 4 ≤ Real.log (T.pl.N 1) := hlogN4 1 le_rfl hk
  have hβ' : (T.pl.P 1).β ≤ 1 / 80 := (hSR.beta_dyadic 1 1 le_rfl le_rfl hk).2.1
  have habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
      T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) :=
    ((hD.absRing 1 le_rfl hk).2.1).abs5R_drift.1
  have hrelk := sfR_adapt_aux_relSmall K hD hlogN4 pn hrun hpnβ hpns hlam hcar
  have hnc := sfR_adapt_aux_nodes_core (Cn := Cn) hreg hB'.xc_zero hcar hN1 hβ1 hG1 hlog1
      hβ' habs1 hrelk
  have ht0 : 0 ≤ T.pl.t k := (stepFactsR_suppliers_aux_pins hSR).1
  intro j hj1 hjk s hs
  rcases le_or_gt (T.pl.t k) s with hks | hsk
  · exact ((hnc s ⟨hks, hs.2⟩ (ht0.trans hks)).2 j hj1 hjk hs.1)
  · have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
    have hjk' : j ≤ k := by grind
    have htInj : T'.pl.tIn j = T.pl.tIn j := by
      change T'.pl.t (j - 1) = T.pl.t (j - 1); exact (hA.pl.times (j - 1) (by omega)).1
    have hsT : s ∈ Icc (T.pl.tIn j) (T.pl.t k) := ⟨htInj ▸ hs.1, hsk.le⟩
    have hnode : T'.node j s = T.node j s := hA.nodes j hjk' s hsk.le
    have hsite : T'.xc s = T.xc s := hA.site s hsk.le
    have hL := (hD.state.2.Lnode j hj1 hjk').dist s hsT
    have hNj := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl j
    have hNje : Real.exp 4 ≤ T.pl.N j := by
      calc Real.exp 4 ≤ Real.exp (Real.log (T.pl.N j)) := Real.exp_le_exp.2 (hlogN4 j hj1 hjk')
        _ = T.pl.N j := Real.exp_log hNj
    have he8 : (8 : ℝ) < Real.exp 4 := by cega
    have hNj1 : 1 ≤ T.pl.N j := by linarith
    have habsj := ((hD.absRing j hj1 hjk').2.1).abs5R_drift.1
    have e1 : T.pl.N j ^ (-2 + 2 * T.betaL j) * T.gaugeL Cn j =
        T.pl.N j ^ (-2 + 2 * (T.pl.P j).β) * T.pl.gaugeJ Cn j := by
      unfold TowerData.betaL TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge; congr 2;
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
    rw [e1] at hL
    have hsmall : T.pl.N j ^ (-2 + 9 * (T.pl.P j).β / 4) ≤ 1 / 8 := by
      have hβj : (T.pl.P j).β ≤ 1 / 80 := (hSR.beta_dyadic j j hj1 le_rfl hjk').2.1
      calc T.pl.N j ^ (-2 + 9 * (T.pl.P j).β / 4) ≤
            T.pl.N j ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hNj1 (by linarith)
        _ = (T.pl.N j)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    have hgauge : T.pl.gaugeJ Cn j = Tower.gaugeP (Cn (T.pl.P j).β) (T.pl.N j) := rfl
    rw [hgauge] at hL
    have hrel : ‖T.nodeRel j s‖ ≤ 1 / 8 := hL.trans (habsj.trans hsmall)
    have hs0 : 0 ≤ s := by
      have : 0 ≤ T.pl.tIn j := by
        unfold Tower.TowerData.tIn
        rcases Nat.eq_zero_or_pos (j - 1) with h | _
        · rw [h, hSR.t_zero]
        · have := sfR_book_aux_t_mono hSR 0 (j - 1) (Nat.zero_le _) (by omega);
              rwa [hSR.t_zero] at this
      linarith [hsT.1]
    have hx := hxc s ⟨hs0, hs.2⟩
    have hnodeT : T.node j s = T.xc s + T.nodeRel j s := by unfold TowerData.nodeRel; abel
    rw [hnode, hnodeT, ← hsite]
    calc ‖T'.xc s + T.nodeRel j s‖ ≤ ‖T'.xc s‖ + ‖T.nodeRel j s‖ := norm_add_le _ _
      _ ≤ 1 / 50 + 1 / 8 := add_le_add hx hrel
      _ ≤ g.R₀ / 4 := by linarith

/-- Threshold facts for layers `k` and `k + 1`: `16 P_r³ P_n N^(-2+9β/4) ≤ 1`, the node offset scale
of the child is below `N^(-2+9β/4)`, and `N_{k+1} ≥ e`. -/
private theorem stepFactsR_suppliers_aux_hthr
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    {T' : TowerData g κc Pr} {c : Tower.ControlMember Tower.flatScheme} (pn : LayerParams) {t₁ : ℝ}
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁)
    (hpnβ : pn.β = βnext)
    (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N) :
    (∀ m, m = k ∨ m = k + 1 →
      16 * T'.gaugeL Cr m ^ 3 * T'.gaugeL Cn m * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤ 1) ∧
    T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤
      T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β) ∧
    Real.exp 1 ≤ (T'.pl.P (k + 1)).N := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hSR.hk
  have hA := hrun.1
  have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq _ K T T' k c pn t₁ hrun hpns
  have hPk : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1.symm ▸ rfl
  have hNk : T'.pl.N k = T.pl.N k := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega), ite_eq_right (by omega), hPk]
  have hNn : T'.pl.N (k + 1) = pn.N := by unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]
  have hNk1 : 1 < T.pl.N k := by
    by_contra h; push Not at h
    have : Real.log (T.pl.N k) ≤ 0 :=
      Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
    linarith [hlogN4 k hk le_rfl]
  have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
  have hβk' : (T.pl.P k).β ≤ 1 / 80 := (hSR.beta_dyadic k k hk le_rfl le_rfl).2.1
  have hβ0 : 0 < pn.β := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> positivity
  have hβ1 : pn.β ≤ 1 / 80 := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> linarith
  have hNn1 : 1 < pn.N := by
    have := hlam.2.2.2; have h1 : (1 : ℝ) < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith [Real.exp_one_gt_d9]
    linarith
  have hlogk : 1 ≤ Real.log (T.pl.N k) := by linarith [hlogN4 k hk le_rfl]
  have hlogn : 1 ≤ Real.log pn.N := by rw [Real.le_log_iff_exp_le (by linarith)]; exact hlam.2.2.2
  have hCrk : 0 ≤ Cr (T.pl.P k).β := by
    have h1 := hD.cg _ hβk hβk'
    have h2 : (0 : ℝ) < 8 / (T.pl.P k).β := by positivity
    linarith
  have hCrn : 0 ≤ Cr pn.β := by
    have h1 := hD.cg _ hβ0 hβ1
    have h2 : (0 : ℝ) < 8 / pn.β := by positivity
    linarith
  obtain ⟨_, habsCn⟩ := sfR_adapt_aux_absChild K hD pn hpnβ hlam.1
  refine ⟨?_, ?_, by rw [hP]; exact hlam.2.2.2⟩
  · intro m hm
    rcases hm with rfl | rfl
    · have e1 : T'.gaugeL Cr m = Tower.gaugeP (Cr (T.pl.P m).β) (T.pl.N m) := by
        unfold TowerData.gaugeL LayerParams.gauge Tower.gaugeP; rw [hPk]; congr 1;
            unfold Tower.TowerData.N LayerParams.N; rw [ite_eq_right (by omega)]
      have e2 : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
        unfold TowerData.gaugeL LayerParams.gauge Tower.gaugeP; rw [hPk]; congr 1;
            unfold Tower.TowerData.N LayerParams.N; rw [ite_eq_right (by omega)]
      rw [e1, e2, hNk, hPk]
      have hAn := (hD.absRing m hk le_rfl).2.1
      have hPr1 : 1 ≤ Tower.gaugeP (Cr (T.pl.P m).β) (T.pl.N m) := by
        unfold Tower.gaugeP; exact Real.one_le_rpow hlogk hCrk
      have hPrn : Tower.gaugeP (Cr (T.pl.P m).β) (T.pl.N m) ≤
          Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
        unfold Tower.gaugeP; exact Real.rpow_le_rpow_of_exponent_le hlogk (hD.cn _)
      exact stepFactsR_suppliers_aux_thr_engine hNk1 hβk hβk' hPr1 hPrn hAn.abs5R_drift.2.2.2
    · have e1 : T'.gaugeL Cr (k + 1) = Tower.gaugeP (Cr pn.β) pn.N := by
        unfold TowerData.gaugeL LayerParams.gauge Tower.gaugeP; rw [hP]
      have e2 : T'.gaugeL Cn (k + 1) = Tower.gaugeP (Cn pn.β) pn.N := by
        unfold TowerData.gaugeL LayerParams.gauge Tower.gaugeP; rw [hP]
      rw [e1, e2, hNn, hP]
      have hPr1 : 1 ≤ Tower.gaugeP (Cr pn.β) pn.N := by
        unfold Tower.gaugeP; exact Real.one_le_rpow hlogn hCrn
      have hPrn : Tower.gaugeP (Cr pn.β) pn.N ≤ Tower.gaugeP (Cn pn.β) pn.N := by
        unfold Tower.gaugeP; exact Real.rpow_le_rpow_of_exponent_le hlogn (hD.cn _)
      exact stepFactsR_suppliers_aux_thr_engine hNn1 hβ0 hβ1 hPr1 hPrn habsCn.abs5R_drift.2.2.2
  · have e2 : T'.gaugeL Cn (k + 1) = Tower.gaugeP (Cn pn.β) pn.N := by
      unfold TowerData.gaugeL LayerParams.gauge Tower.gaugeP; rw [hP]
    have eβ : T'.betaL (k + 1) = pn.β := by unfold TowerData.betaL; rw [hP]
    rw [e2, eβ, hNn, hP]
    have := habsCn.abs5R_drift.1
    rw [show 9 / 4 * pn.β = 9 * pn.β / 4 by ring]
    exact this

/-- The gauge of a layer increases with its gain `Λ`. -/
private theorem stepFactsR_suppliers_aux_gauge_mono (pn : LayerParams) (Λhi C : ℝ) (hΛ : pn.Λ ≤ Λhi)
    (hC : 0 ≤ C) (hN : 1 ≤ pn.N) :
    pn.gauge C ≤ ({ pn with Λ := Λhi } : LayerParams).gauge C := by
  have hm : 0 < (pn.m0 : ℝ) + pn.β := by have := pn.β_pos; positivity
  have hlog : Real.log pn.N = pn.Λ / (pn.m0 + pn.β) := by unfold LayerParams.N; rw [Real.log_exp]
  have hlog' : Real.log ({ pn with Λ := Λhi } : LayerParams).N = Λhi / (pn.m0 + pn.β) := by
    unfold LayerParams.N; rw [Real.log_exp]; rfl
  have h0 : 0 ≤ Real.log pn.N := Real.log_nonneg hN
  unfold LayerParams.gauge
  rw [hlog'] ; rw [hlog] at h0 ⊢
  exact Real.rpow_le_rpow h0 (div_le_div_of_nonneg_right hΛ hm.le) hC

set_option maxHeartbeats 1000000 in
-- 698216 heartbeats: 31 `linarith`, 5 `nlinarith`, 11 `omega`; 462-line proof, 90-line statement
/-- Core of the step suppliers: under the stage hypotheses and the row bounds, every partial run of
a control in the range satisfies the local step facts, with the scales, thresholds and margins
checked. -/
private theorem stepFactsR_suppliers_aux_core
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (CM : ℕ → ℝ)
    (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hnondeg : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m →
      1 ≤ (T'.pl.P m).M ∧ 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
      (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
          (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32)
    (habs14 : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m))
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
          (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
          pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
          T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
          5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (Dlo Dhi : ℝ) (hDlo : Tower.flatScheme.u0 ≤ Dlo) (hDhi : Dhi ≤ Tower.flatScheme.Dhi)
    (hDrows : ∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Λ' : ℝ),
          Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
      T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
      (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k
          s ∧ StageCarried Cn T T' k s) →
      (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
      (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ 4 * T.pl.sigmaFlat k) ∧
      (∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg k t₁).D t‖ ≤ 4 * T.pl.sigmaFlat k ∧
          DifferentiableAt ℝ ((T'.nbg k t₁).U t) 0) ∧
      (∀ t ∈ Icc (T'.pl.tIn k) t₁, (T'.nbg k t₁).U t 0 = 0) ∧ 1 ≤ 4 * T.pl.sigmaFlat k)
    (hZ : 0.00702 ≤ flatZ) :
    ∃ ΓOf : ℝ → Evolution.StepConsts k, StepConstsUniformR k ΓOf ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te : ℝ),
          Dlo ≤ c.D →
          c.D ≤ Dhi → T.pl.t k < t₁ →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (Te : ℝ), Dlo ≤
          c.D → c.D ≤ Dhi →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
          (T.pl.t k) → T'.BaseOKRing Cn b →
        T'.RunRegular k (T.pl.t k) →
        (∀ v ∈ Icc 0 (T.pl.t k), |deriv T'.pl.ψ v| ≤ 1) →
        (StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k (T.pl.t k) ∧
          StageCarried Cn T T' k (T.pl.t k)) →
        T.pl.t k + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te)) ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te Λ' : ℝ),
          Dlo ≤ c.D →
          c.D ≤ Dhi → T.pl.t k < t₁ →
        Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ ≤ T'.pl.ofSlow k (8 / 5) → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) := by
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hk : 1 ≤ k := hSR.hk
  have hlam4 : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
      T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N :=
    ⟨hlam.1, hlam.2.1, hlam.2.2.1, hlam.2.2.2.1⟩
  have hθ : 0 < T.pl.steerSched (k + 1) :=
    sfR_book_aux_steerSched_pos hSR hκ (k + 1) (by omega) le_rfl
  have hAf : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  let Td : TowerData g κc Pr :=
    { T with pl := { T.pl with P := Function.update T.pl.P (k + 1) pn } }
  have hPd : Td.pl.P (k + 1) = pn := by simp [Td, Function.update]
  have hT1 := stepFactsR_suppliers_aux_T1P K hK χ₀ hχ η hD CM hnondeg habs14 hlogN4 Td pn hPd
      hpnβ hpns hpa hlam4
  have hT2 := stepFactsR_suppliers_aux_T2P K hD hlogN4 Td pn hPd hpnβ hpns hpa hlam.2.1
  obtain ⟨ht0, htIn, hstair⟩ := stepFactsR_suppliers_aux_pins hSR
  have hϖ0 : 0 < sfRVarpiLo T k pn := by unfold sfRVarpiLo; rw [hpns]; positivity
  have hψk : 0 < (T.pl.P k).psi0 := sfR_book_aux_psi0_prefix_pos hSR hκ k hk le_rfl
  have hψn : 0 < pn.psi0 := by
    change 0 < pn.steer * pn.aPrev ^ (-(1 / 3 : ℝ)); rw [hpns]; exact mul_pos hθ
        (Real.rpow_pos_of_pos pn.aPrev_pos _)
  have hKD1 : 1 ≤ 4 * T.pl.sigmaFlat k := by
    have hfr := sfR_adapt_aux_frakA_ge hSR hD.base hκ k le_rfl
    have hσ : T.pl.sigmaFlat k = Real.sqrt (T.pl.frakA k) := rfl
    have h1 : (1 : ℝ) ≤ Real.sqrt (T.pl.frakA k) := by cas
    rw [hσ]; linarith
  set KJ : ℝ := pn.gauge (Cr pn.β) ^ (pn.M + 1) with hKJdef
  set Tlen : ℝ := 1.09 / T.pl.sigmaFlat (k - 1) + 3.7 / sfRVarpiLo T k pn + 1 with hTlendef
  set Kμ : ℝ := pn.gauge (Cr pn.β) with hKμdef
  set AflatMax : ℝ := 2 * Kμ ^ 2 + 11 / 10 * T.pl.Aflat k + ∑ n ∈ Finset.range (k + 1),
      |T.pl.gaugeJ Cr n| with hAMdef
  have hgauge1 : 1 ≤ pn.gauge (Cr pn.β) := by
    have hβk : 0 < (T.pl.P k).β := (T.pl.P k).β_pos
    have hβ0 : 0 < pn.β := by rcases hD.beta with h | h <;> rw [hpnβ, h] <;> positivity
    have hβ1 : pn.β ≤ 1 / 80 := by
      rcases hD.beta with h | h <;> rw [hpnβ, h] <;>
          linarith [(hSR.beta_dyadic k k hk le_rfl le_rfl).2.1]
    have hCr : 0 ≤ Cr pn.β := by
      have := hD.cg _ hβ0 hβ1; have : (0 : ℝ) < 8 / pn.β := by positivity
      linarith
    have hlog : 1 ≤ Real.log pn.N := by grind
    unfold LayerParams.gauge; exact Real.one_le_rpow hlog hCr
  have hgaugeHi : pn.gauge (Cr pn.β) ≤ Kμ := le_of_eq hKμdef.symm
  have hgauge1' : 1 ≤ Kμ := hgauge1.trans hgaugeHi
  have hKJmono : pn.gauge (Cr pn.β) ^ (pn.M + 1) ≤ KJ := le_of_eq hKJdef.symm
  have hKJ : 0 ≤ KJ := le_trans (by positivity) hKJmono
  have hσp : 0 < T.pl.sigmaFlat (k - 1) := by
    unfold Tower.TowerData.sigmaFlat; exact Real.sqrt_pos.2
        (mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega)))
  have hTlen : 0 ≤ Tlen := by positivity
  have hKμ : 0 ≤ Kμ := le_trans (by linarith [hgauge1]) hgaugeHi
  have hgJ0 : ∀ n ∈ Finset.range (k + 1), 0 ≤ |T.pl.gaugeJ Cr n| := fun n _ ↦ abs_nonneg _
  have hsum0 : 0 ≤ ∑ n ∈ Finset.range (k + 1), |T.pl.gaugeJ Cr n| := Finset.sum_nonneg hgJ0
  have hKμ2 : 1 ≤ Kμ ^ 2 := by have := pow_le_pow_left₀ zero_le_one hgauge1' 2; simpa using this
  have hAmax : 1 ≤ AflatMax := by rw [hAMdef]; nlinarith [hAf.le]
  have hAM1 : 2 * Kμ ^ 2 ≤ AflatMax := by rw [hAMdef]; nlinarith [hAf.le]
  have hAM2 : 11 / 10 * T.pl.Aflat k ≤ AflatMax := by rw [hAMdef]; nlinarith
  have hAM3 : ∀ n ∈ Finset.range (k + 1), |T.pl.gaugeJ Cr n| ≤ AflatMax := fun n hn ↦ by
    have := Finset.single_le_sum hgJ0 hn; rw [hAMdef]; nlinarith [hAf.le]
  have hXfloor : Real.sqrt 2 ≤ Kμ ^ 2 := by
    have hCr1 : 1 ≤ Cr pn.β := by
      have := hD.cg _ pn.β_pos pn.β_le
      have : (0 : ℝ) < 8 / pn.β := by have := pn.β_pos; positivity
      linarith
    have hlog2 : 2 ≤ Real.log pn.N := by linarith [hlam.2.1, hlogN4 k hk le_rfl]
    have hK2 : 2 ≤ Kμ := by
      rw [hKμdef]; unfold LayerParams.gauge
      calc (2 : ℝ) ≤ Real.log pn.N := hlog2
        _ = Real.log pn.N ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ Real.log pn.N ^ Cr pn.β := Real.rpow_le_rpow_of_exponent_le (by linarith) hCr1
    have hs : Real.sqrt 2 ≤ 2 := by norm_num
    nlinarith
  obtain ⟨ρden, hρden, ρσ, hρσ, ΓOf, hU, H⟩ :=
    stepFacts_suppliers_frame_ring Cr Cn Cε En b hD.base.kapC_eq.symm K hK χ₀ hχ η hηb k hk pn
      hT1.2.1 Dlo Dhi hDlo hDhi CM hCM
      KJ Tlen hKJ hTlen Kμ hKμ 1 zero_le_one le_rfl T hD.base hD.state (4 * T.pl.sigmaFlat k) hKD1
        ht0 htIn hϖ0 hψk hψn hpns hpa hstair
      hT1.1 hT1.2.2 hT2.1 hT2.2 (fun m h1 h2 ↦ by
        simpa [Tower.TowerData.psi0] using stepFactsR_suppliers_aux_psi0k_le K hD m h1 h2)
      (Kμ ^ 2) hXfloor (by simpa [hKμdef] using hT1.2.2.2) AflatMax hAmax
  have hPeta : pn = { pn with Λ := pn.Λ } := by cases pn; rfl
  refine ⟨ΓOf, hU, ?_, ?_, ?_⟩
  · intro c T' t₁ Te hcDlo hcDhi hlt hrun hB' hreg hψ1 hrec hκC hnl hroom
    have hA := hrun.1
    have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq _ K T T' k c pn t₁ hrun hpns
    have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
    have hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s := fun s hs ↦ (hrec s hs).2
    have hrecT := (hrec t₁ ⟨hlt.le, le_rfl⟩).1
    have ht1 : t₁ ≤ T.pl.t k + Tlen := by
      have := stepFactsR_suppliers_aux_tlen K hK χ₀ hχ η Cr Cn Cε En b hSR hκ pn hpns hpa c
          hlt hrun hrec hnl
      rw [hTlendef]; linarith
    obtain ⟨hρ1, hρ2⟩ := stepFactsR_suppliers_aux_rho_compare K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow
        Kc b T k βnext hD hlogN4 hKfix hZ pn hrun hpns hpa
    have hρrel : T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ min ρden ρσ :=
      le_min (hρ1.trans hρden) (hρ2.trans hρσ)
    have hψeq : T'.pl.psi0 (k + 1) = pn.psi0 := by unfold Tower.TowerData.psi0; rw [hP]
    have hϖS : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; rw [hψeq]; exact mul_nonneg hψn.le (Real.sqrt_nonneg _)
    have hbudget := sfR_adapt_aux_budget c hϖS hnl
    have hvarpi :=
      (stepFactsR_suppliers_aux_varpi K hK χ₀ hχ η b Cr Cn Cε En hSR hκ pn hrun hpns hpa
          (fun s hs ↦ (hrec s hs).1)).2
    obtain ⟨hDc, hDl, hUl, -⟩ := hDrows c T' t₁ pn.Λ le_rfl hlam hrun hB' hreg hrec hψ1
    have hKJrows : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
        ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ pn.M →
        ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
        |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ := by
      intro htk' t ht
      have hat := (hrecT.2.2.2.2.2.2.1 htk').1
      have h := stepFactsR_suppliers_aux_KJrows T' Cr k t₁ hat t ⟨by rw [htIn1]; exact ht.1, ht.2⟩
      rw [hP] at h
      exact ⟨h.1, fun q a b' hab ↦ ⟨(h.2 q a b' hab).1, (h.2 q a b' hab).2.trans hKJmono⟩⟩
    have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hA.pl.params 1 hk).1.symm ▸ rfl
    have hN1 : T'.pl.N 1 = T.pl.N 1 := by unfold Tower.TowerData.N; simp [hP1]
    have hβ1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
    have hG1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1 := by
      unfold TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge; rw [hP1]; congr 1
    have hlog1 : 4 ≤ Real.log (T.pl.N 1) := hlogN4 1 le_rfl hk
    have hβ1' : (T.pl.P 1).β ≤ 1 / 80 := (hSR.beta_dyadic 1 1 le_rfl le_rfl hk).2.1
    have habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
        T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) :=
      ((hD.absRing 1 le_rfl hk).2.1).abs5R_drift.1
    have hc0 := stepFactsR_suppliers_aux_carriers0 (Cn := Cn) hreg hNK hB'.xc_zero
        (hcar t₁ ⟨hlt.le, le_rfl⟩) hN1 hβ1 hG1 hlog1 hβ1' habs1
    have hnodes := stepFactsR_suppliers_aux_nodes_all K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
        k βnext hD hlogN4 pn hrun hpnβ hpns hlam4 hreg hB' hrec
      (fun s hs ↦ (hc0 s hs).2)
    have hPk : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1.symm ▸ rfl
    have htInk : T'.pl.tIn k ≤ T.pl.t k := by
      change T'.pl.t (k - 1) ≤ T.pl.t k; rw [(hA.pl.times (k - 1) (Nat.sub_le k 1)).1];
          exact sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
    have hNk1 : 1 < T.pl.N k := by
      by_contra h; push Not at h
      have : Real.log (T.pl.N k) ≤ 0 :=
        Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
      linarith [hlogN4 k hk le_rfl]
    have hβpn : pn.β ≤ 1 / 80 := by
      rcases hD.beta with h | h <;> rw [hpnβ, h] <;>
          linarith [(hSR.beta_dyadic k k hk le_rfl le_rfl).2.1, (T.pl.P k).β_pos]
    have habsk := ((hD.absRing k hk le_rfl).2.1).abs5R_drift.1
    have habsn := (sfR_adapt_aux_absChild K hD pn hpnβ hlam.1).2.abs5R_drift.1
    have hdrel := sfR_adapt_aux_drel hk hcar pn hP hPk htInk htIn1 hNk1 hlam.2.1 hβpn habsk habsn
    have hrel : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) s‖ ≤
        T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ∧
        ‖T'.node k s - T'.xc s‖ ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) :=
          fun s hs ↦ ⟨(hdrel s hs).2, (hdrel s hs).1⟩
    have hgk : (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) = pn.gauge (Cr pn.β) := by rw [hP]
    have hmu : T.pl.t k < t₁ → (∀ s ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu s| ≤ Kμ ∧
        |(T'.nbg (k + 1) t₁).imu s| ≤ Kμ * (t₁ - T.pl.t k)) ∧
        ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁) := by
      intro htk'
      obtain ⟨hrows, hcont⟩ := sfR_adapt_aux_childRows K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrecT htk'
      rw [htIn1] at hrows hcont
      refine ⟨fun s hs ↦ ⟨?_, ?_⟩, hcont⟩
      · exact (hgk ▸ (hrows s hs).1).trans hgaugeHi
      · have h3 := (hrows s hs).2.2.1
        rw [hgk] at h3
        have hle : pn.gauge (Cr pn.β) * (s - T.pl.t k) ≤ Kμ * (t₁ - T.pl.t k) :=
          mul_le_mul hgaugeHi (by linarith [hs.2]) (by linarith [hs.1]) hKμ
        exact h3.trans hle
    have hG : T.pl.t k < t₁ → ∀ s ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G s‖ ≤ AflatMax := by
      intro htk' s hs
      obtain ⟨hrows, -⟩ := sfR_adapt_aux_childRows K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrecT htk'
      rw [htIn1] at hrows
      have h4 := (hrows s hs).2.2.2
      rw [hgk] at h4
      have hsq : 2 * pn.gauge (Cr pn.β) ^ 2 ≤ 2 * Kμ ^ 2 := by rfl
      exact h4.trans (hsq.trans hAM1)
    have hAfl : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧
        (T'.nbg n t₁).Aflat ≤ AflatMax := by
      intro n hn1 hnk
      rcases Nat.lt_or_ge k n with hlt' | hle'
      · have hn : n = k + 1 := by omega
        subst hn
        obtain ⟨-, h1, hup, -⟩ :=
          sfR_adapt_p15_aux_Aflat_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext pn.Λ
              pn.aPrev hD c T' t₁ (hpnβ ▸ hrun) hB'
          (hcar t₁ ⟨hlt.le, le_rfl⟩)
        exact ⟨h1, hup.trans (le_trans (by linarith) hAM2)⟩
      · obtain ⟨h1, h2⟩ := sfR_adapt_aux_Aflat_built K hK χ₀ hχ η b Cr Cε En T T' k t₁
            hrecT n hn1 hle'
        refine ⟨h1, h2.trans ?_⟩
        have hPn : T'.pl.P n = T.pl.P n := (hA.pl.params n hle').1.symm ▸ rfl
        have e : (T'.pl.P n).gauge (Cr (T'.pl.P n).β) = T.pl.gaugeJ Cr n := by
          unfold Tower.TowerData.gaugeJ LayerParams.gauge; rw [hPn]; congr 1;
              unfold Tower.TowerData.N
              LayerParams.N; rw [ite_eq_right (by omega)]
        rw [e]
        have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
        exact (le_abs_self _).trans (hAM3 n hmem)
    have hSF :=
      (H c T' t₁ Te (T.pl.N k ^ (-2 + 3 * (T.pl.P k).β)) pn.Λ hρrel hcDlo hcDhi hlt.le ht1 hrun hB'
          hreg (hP.trans hPeta) htIn1 hrec
      hbudget hvarpi hDc hDl hUl hKJrows (fun _ ↦ by rw [hP, hKμdef]) (fun s hs ↦ (hc0 s hs).1)
        hnodes hrel hmu hG hκC hAfl hroom).2 rfl
    refine ⟨hSF, sfR_solves_aux_pre Cn K hK χ₀ hχ η T T' b hηb k pn c t₁ _ hrun hB'
        hSF.toStepFactsCore, ?_⟩
    exact sfR_solves_aux_post Cn K hK χ₀ hχ η T T' b hηb k pn c t₁ _ hrun hB' hSF.toStepFactsCore
      (sfR_solves_aux_wfc K hK χ₀ hχ η T T' b k hSR pn c t₁ hrun hreg)
  · intro c T' Te hcDlo hcDhi hrun hB' hreg hψ1 hrec0 hroom
    have hA := hrun.1
    have hrec : ∀ s ∈ Icc (T.pl.t k) (T.pl.t k),
        StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
        StageCarried Cn T T' k s := by
      intro s hs
      have : s = T.pl.t k := le_antisymm hs.2 hs.1
      subst this; exact hrec0
    have hP : T'.pl.P (k + 1) = pn := sfR_book_aux_pn_eq _ K T T' k c pn (T.pl.t k) hrun hpns
    have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
    have hcar : ∀ s ∈ Icc (T.pl.t k) (T.pl.t k), StageCarried Cn T T' k s :=
      fun s hs ↦ (hrec s hs).2
    have hrecT := hrec0.1
    have ht0D : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
    obtain ⟨hρ1, hρ2⟩ := stepFactsR_suppliers_aux_rho_compare K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow
        Kc b T k βnext hD hlogN4 hKfix hZ pn hrun hpns hpa
    have hρrel : T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ min ρden ρσ :=
      le_min (hρ1.trans hρden) (hρ2.trans hρσ)
    have hψeq : T'.pl.psi0 (k + 1) = pn.psi0 := by unfold Tower.TowerData.psi0; rw [hP]
    have hϖS : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; rw [hψeq]; exact mul_nonneg hψn.le (Real.sqrt_nonneg _)
    have hnoX : ∀ sv : ℝ, Evolution.Crossed T' k sv → T'.pl.slow k (T.pl.t k) ≤
        sv + c.D + 1 / 20 := by
      intro sv hsv
      have hslow : T'.pl.slow k (T.pl.t k) =
          T'.pl.varpiS k * (T.pl.t k - T'.pl.manStart (k + 1)) := by
        rfl
      have h1 : T'.pl.slow k (T.pl.t k) ≤ 0 := by
        rw [hslow]; exact mul_nonpos_of_nonneg_of_nonpos hϖS (by linarith)
      have hu0 : (0 : ℝ) ≤ Tower.flatScheme.u0 := by change (0 : ℝ) ≤ 0.2; norm_num
      linarith [hsv.1]
    obtain ⟨-, hDl, hUl, -⟩ := hDrows c T' (T.pl.t k) pn.Λ le_rfl hlam hrun hB' hreg hrec hψ1
    have hNK : T'.NodeKinematics k (T.pl.t k) := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hA.pl.params 1 hk).1.symm ▸ rfl
    have hN1 : T'.pl.N 1 = T.pl.N 1 := by unfold Tower.TowerData.N; simp [hP1]
    have hβ1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
    have hG1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1 := by
      unfold TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge; rw [hP1]; congr 1
    have hlog1 : 4 ≤ Real.log (T.pl.N 1) := hlogN4 1 le_rfl hk
    have hβ1' : (T.pl.P 1).β ≤ 1 / 80 := (hSR.beta_dyadic 1 1 le_rfl le_rfl hk).2.1
    have habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
        T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) :=
      ((hD.absRing 1 le_rfl hk).2.1).abs5R_drift.1
    have hc0 := stepFactsR_suppliers_aux_carriers0 (Cn := Cn) hreg hNK hB'.xc_zero hrec0.2 hN1 hβ1
        hG1 hlog1 hβ1' habs1
    have hnodes := stepFactsR_suppliers_aux_nodes_all K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
        k βnext hD hlogN4 pn hrun hpnβ hpns hlam4 hreg hB' hrec
      (fun s hs ↦ (hc0 s hs).2)
    have hPk : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1.symm ▸ rfl
    have htInk : T'.pl.tIn k ≤ T.pl.t k := by
      change T'.pl.t (k - 1) ≤ T.pl.t k; rw [(hA.pl.times (k - 1) (Nat.sub_le k 1)).1];
          exact sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
    have hNk1 : 1 < T.pl.N k := by
      by_contra h; push Not at h
      have : Real.log (T.pl.N k) ≤ 0 :=
        Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
      linarith [hlogN4 k hk le_rfl]
    have hβpn : pn.β ≤ 1 / 80 := by
      rcases hD.beta with h | h <;> rw [hpnβ, h] <;>
          linarith [(hSR.beta_dyadic k k hk le_rfl le_rfl).2.1, (T.pl.P k).β_pos]
    have habsk := ((hD.absRing k hk le_rfl).2.1).abs5R_drift.1
    have habsn := (sfR_adapt_aux_absChild K hD pn hpnβ hlam.1).2.abs5R_drift.1
    have hdrel := sfR_adapt_aux_drel hk hcar pn hP hPk htInk htIn1 hNk1 hlam.2.1 hβpn habsk habsn
    have hrel : ∀ s ∈ Icc (T.pl.t k) (T.pl.t k), ‖T'.nodeRel (k + 1) s‖ ≤
        T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ∧
        ‖T'.node k s - T'.xc s‖ ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) :=
          fun s hs ↦ ⟨(hdrel s hs).2, (hdrel s hs).1⟩
    have hAfl : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n (T.pl.t k)).Aflat ∧
        (T'.nbg n (T.pl.t k)).Aflat ≤ AflatMax := by
      intro n hn1 hnk
      rcases Nat.lt_or_ge k n with hlt' | hle'
      · have hn : n = k + 1 := by omega
        subst hn
        obtain ⟨-, h1, hup, -⟩ :=
          sfR_adapt_p15_aux_Aflat_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext pn.Λ
              pn.aPrev hD c T' (T.pl.t k) (hpnβ ▸ hrun) hB'
          hrec0.2
        exact ⟨h1, hup.trans (le_trans (by linarith) hAM2)⟩
      · obtain ⟨h1, h2⟩ := sfR_adapt_aux_Aflat_built K hK χ₀ hχ η b Cr Cε En T T' k (T.pl.t k)
            hrecT n hn1 hle'
        refine ⟨h1, h2.trans ?_⟩
        have hPn : T'.pl.P n = T.pl.P n := (hA.pl.params n hle').1.symm ▸ rfl
        have e : (T'.pl.P n).gauge (Cr (T'.pl.P n).β) = T.pl.gaugeJ Cr n := by
          unfold Tower.TowerData.gaugeJ LayerParams.gauge; rw [hPn]; congr 1;
              unfold Tower.TowerData.N
              LayerParams.N; rw [ite_eq_right (by omega)]
        rw [e]
        have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
        exact (le_abs_self _).trans (hAM3 n hmem)
    have hSF :=
      (H c T' (T.pl.t k) Te (T.pl.N k ^ (-2 + 3 * (T.pl.P k).β)) pn.Λ hρrel hcDlo hcDhi le_rfl
          (by linarith [hTlen]) hrun hB' hreg
      (hP.trans hPeta) htIn1 hrec hnoX
      (fun hms ↦ absurd hms (not_le.2 ht0D)) (fun h ↦ absurd h (lt_irrefl _)) hDl hUl (fun h ↦
        absurd h (lt_irrefl _))
      (fun h ↦ absurd h (lt_irrefl _)) (fun s hs ↦ (hc0 s hs).1) hnodes hrel (fun h ↦
        absurd h (lt_irrefl _)) (fun h ↦ absurd h (lt_irrefl _))
      (fun h ↦ absurd h (lt_irrefl _)) hAfl hroom).2 rfl
    refine ⟨hSF, sfR_solves_aux_pre Cn K hK χ₀ hχ η T T' b hηb k pn c (T.pl.t k) _ hrun hB'
        hSF.toStepFactsCore, ?_⟩
    exact sfR_solves_aux_post Cn K hK χ₀ hχ η T T' b hηb k pn c (T.pl.t k) _ hrun hB'
        hSF.toStepFactsCore
      (sfR_solves_aux_wfc K hK χ₀ hχ η T T' b k hSR pn c (T.pl.t k) hrun hreg)
  · intro c T' t₁ Te Λ' hcDlo hcDhi hlt hΛle hlam' hrun hB' hreg hψ1 hrec hκC hnl _ hroom
    set pn' : LayerParams := { pn with Λ := Λ' } with hpn'
    have hpnEta : ({ pn' with Λ := pn.Λ } : LayerParams) = pn := by rw [hpn']
    have hψ0' : pn'.psi0 = pn.psi0 := rfl
    have hpns' : pn'.steer = T.pl.steerSched (k + 1) := hpns
    have hpnβ' : pn'.β = βnext := hpnβ
    have hpa' : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn'.aPrev ∧
        pn'.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := hpa
    have hlam4' : NStar pn'.β ≤ pn'.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn'.N ∧
        T.pl.sigmaFlat k ≤ pn'.N ^ (pn'.β / 4) ∧ Real.exp 1 ≤ pn'.N :=
      ⟨hlam'.1, hlam'.2.1, hlam'.2.2.1, hlam'.2.2.2.1⟩
    have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn'.β pn'.Λ
        pn'.aPrev t₁ := hrun
    have hA := hrun.1
    have hP : T'.pl.P (k + 1) = pn' := sfR_book_aux_pn_eq _ K T T' k c pn' t₁ hrun' hpns'
    have htIn1 : T'.pl.tIn (k + 1) = T.pl.t k := by
      change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
    have hcar : ∀ s ∈ Icc (T.pl.t k) t₁, StageCarried Cn T T' k s := fun s hs ↦ (hrec s hs).2
    have hrecT := (hrec t₁ ⟨hlt.le, le_rfl⟩).1
    have ht1 : t₁ ≤ T.pl.t k + Tlen := by
      have := stepFactsR_suppliers_aux_tlen K hK χ₀ hχ η Cr Cn Cε En b hSR hκ pn' hpns' hpa' c
          hlt hrun' hrec hnl
      have hvl : sfRVarpiLo T k pn' = sfRVarpiLo T k pn := rfl
      rw [hvl] at this; rw [hTlendef]; linarith
    obtain ⟨hρ1, hρ2⟩ := stepFactsR_suppliers_aux_rho_compare K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow
        Kc b T k βnext hD hlogN4 hKfix hZ pn' hrun' hpns' hpa'
    have hρrel : T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ≤ min ρden ρσ :=
      le_min (hρ1.trans hρden) (hρ2.trans hρσ)
    have hψeq : T'.pl.psi0 (k + 1) = pn.psi0 := by rw [← hψ0']; unfold Tower.TowerData.psi0; rw [hP]
    have hϖS : 0 ≤ T'.pl.varpiS k := by
      unfold Tower.TowerData.varpiS; rw [hψeq]; exact mul_nonneg hψn.le (Real.sqrt_nonneg _)
    have hbudget := sfR_adapt_aux_budget c hϖS hnl
    have hvarpi :=
      (stepFactsR_suppliers_aux_varpi K hK χ₀ hχ η b Cr Cn Cε En hSR hκ pn' hrun' hpns' hpa'
          (fun s hs ↦ (hrec s hs).1)).2
    obtain ⟨hDc, hDl, hUl, -⟩ := hDrows c T' t₁ Λ' hΛle hlam' hrun hB' hreg hrec hψ1
    have hKJrows : T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, (T'.nbg (k + 1) t₁).U t 0 = 0 ∧
        ∀ (q : Fin 2) (a b' : ℕ), a + b' ≤ pn.M →
        ContDiffOn ℝ ∞ (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) (Metric.ball 0 2) ∧
        |Analysis.mixedPartial a b' (fun x ↦ (T'.nbg (k + 1) t₁).U t x q) 0| ≤ KJ := by
      intro htk' t ht
      have hat := (hrecT.2.2.2.2.2.2.1 htk').1
      have h := stepFactsR_suppliers_aux_KJrows T' Cr k t₁ hat t ⟨by rw [htIn1]; exact ht.1, ht.2⟩
      rw [hP] at h
      have hCr : 0 ≤ Cr pn.β := by
        have := hD.cg _ pn.β_pos pn.β_le
        have : (0 : ℝ) < 8 / pn.β := by have := pn.β_pos; positivity
        linarith
      have hN1' : 1 ≤ pn'.N := le_trans (by have := Real.exp_one_gt_d9; linarith) hlam'.2.2.2.1
      have hg1' : 1 ≤ pn'.gauge (Cr pn'.β) := by
        have hlog : 1 ≤ Real.log pn'.N := by
          rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlam'.2.2.2.1)];
              exact hlam'.2.2.2.1
        unfold LayerParams.gauge; exact Real.one_le_rpow hlog hCr
      have hmonoK : pn'.gauge (Cr pn'.β) ≤ pn.gauge (Cr pn.β) := by
        have hm := stepFactsR_suppliers_aux_gauge_mono pn' pn.Λ (Cr pn.β) hΛle hCr hN1'
        rw [hpnEta] at hm; exact hm
      have hKJmono' : pn'.gauge (Cr pn'.β) ^ (pn'.M + 1) ≤ KJ := by
        rw [hKJdef]
        exact pow_le_pow_left₀ (by linarith [hg1']) hmonoK _
      exact ⟨h.1, fun q a b' hab ↦ ⟨(h.2 q a b' hab).1, (h.2 q a b' hab).2.trans hKJmono'⟩⟩
    have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hP1 : T'.pl.P 1 = T.pl.P 1 := (hA.pl.params 1 hk).1.symm ▸ rfl
    have hN1 : T'.pl.N 1 = T.pl.N 1 := by unfold Tower.TowerData.N; simp [hP1]
    have hβ1 : T'.betaL 1 = (T.pl.P 1).β := by unfold TowerData.betaL; rw [hP1]
    have hG1 : T'.gaugeL Cn 1 = T.pl.gaugeJ Cn 1 := by
      unfold TowerData.gaugeL Tower.TowerData.gaugeJ LayerParams.gauge; rw [hP1]; congr 1
    have hlog1 : 4 ≤ Real.log (T.pl.N 1) := hlogN4 1 le_rfl hk
    have hβ1' : (T.pl.P 1).β ≤ 1 / 80 := (hSR.beta_dyadic 1 1 le_rfl le_rfl hk).2.1
    have habs1 : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * T.pl.gaugeJ Cn 1 ≤
        T.pl.N 1 ^ (-2 + 9 * (T.pl.P 1).β / 4) :=
      ((hD.absRing 1 le_rfl hk).2.1).abs5R_drift.1
    have hc0 := stepFactsR_suppliers_aux_carriers0 (Cn := Cn) hreg hNK hB'.xc_zero
        (hcar t₁ ⟨hlt.le, le_rfl⟩) hN1 hβ1 hG1 hlog1 hβ1' habs1
    have hnodes := stepFactsR_suppliers_aux_nodes_all K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T
        k βnext hD hlogN4 pn' hrun' hpnβ' hpns' hlam4' hreg hB' hrec
      (fun s hs ↦ (hc0 s hs).2)
    have hPk : T'.pl.P k = T.pl.P k := (hA.pl.params k le_rfl).1.symm ▸ rfl
    have htInk : T'.pl.tIn k ≤ T.pl.t k := by
      change T'.pl.t (k - 1) ≤ T.pl.t k; rw [(hA.pl.times (k - 1) (Nat.sub_le k 1)).1];
          exact sfR_book_aux_t_mono hSR (k - 1) k (Nat.sub_le k 1) le_rfl
    have hNk1 : 1 < T.pl.N k := by
      by_contra h; push Not at h
      have : Real.log (T.pl.N k) ≤ 0 :=
        Real.log_nonpos (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl k).le h
      linarith [hlogN4 k hk le_rfl]
    have hβpn : pn.β ≤ 1 / 80 := by
      rcases hD.beta with h | h <;> rw [hpnβ, h] <;>
          linarith [(hSR.beta_dyadic k k hk le_rfl le_rfl).2.1, (T.pl.P k).β_pos]
    have habsk := ((hD.absRing k hk le_rfl).2.1).abs5R_drift.1
    have habsn := (sfR_adapt_aux_absChild K hD pn' hpnβ' hlam'.1).2.abs5R_drift.1
    have hdrel := sfR_adapt_aux_drel hk hcar pn' hP hPk htInk htIn1 hNk1 hlam'.2.1 hβpn habsk habsn
    have hrel : ∀ s ∈ Icc (T.pl.t k) t₁, ‖T'.nodeRel (k + 1) s‖ ≤
        T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) ∧
        ‖T'.node k s - T'.xc s‖ ≤ T.pl.N k ^ (-2 + 3 * (T.pl.P k).β) :=
          fun s hs ↦ ⟨(hdrel s hs).2, (hdrel s hs).1⟩
    have hgk : (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) = pn'.gauge (Cr pn'.β) := by rw [hP]
    have hCr0 : 0 ≤ Cr pn.β := by
      have := hD.cg _ pn.β_pos pn.β_le; have : (0 : ℝ) < 8 / pn.β := by have := pn.β_pos; positivity
      linarith
    have hN1'' : 1 ≤ pn'.N := le_trans (by have := Real.exp_one_gt_d9; linarith) hlam'.2.2.2.1
    have hgaugeHi' : pn'.gauge (Cr pn'.β) ≤ Kμ := by
      have hm := stepFactsR_suppliers_aux_gauge_mono pn' pn.Λ (Cr pn.β) hΛle hCr0 hN1''
      rw [hpnEta] at hm; rw [hKμdef]; exact hm
    have hg1'' : 0 ≤ pn'.gauge (Cr pn'.β) := by
      unfold LayerParams.gauge; exact Real.rpow_nonneg (Real.log_nonneg hN1'') _
    have hmu : T.pl.t k < t₁ → (∀ s ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).mu s| ≤ Kμ ∧
        |(T'.nbg (k + 1) t₁).imu s| ≤ Kμ * (t₁ - T.pl.t k)) ∧
        ContinuousOn (T'.nbg (k + 1) t₁).mu (Icc (T.pl.t k) t₁) := by
      intro htk'
      obtain ⟨hrows, hcont⟩ := sfR_adapt_aux_childRows K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrecT htk'
      rw [htIn1] at hrows hcont
      refine ⟨fun s hs ↦ ⟨?_, ?_⟩, hcont⟩
      · exact (hgk ▸ (hrows s hs).1).trans hgaugeHi'
      · have h3 := (hrows s hs).2.2.1
        rw [hgk] at h3
        have hle : pn'.gauge (Cr pn'.β) * (s - T.pl.t k) ≤ Kμ * (t₁ - T.pl.t k) :=
          mul_le_mul hgaugeHi' (by linarith [hs.2]) (by linarith [hs.1]) hKμ
        exact h3.trans hle
    have hG : T.pl.t k < t₁ → ∀ s ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).G s‖ ≤ AflatMax := by
      intro htk' s hs
      obtain ⟨hrows, -⟩ := sfR_adapt_aux_childRows K hK χ₀ hχ η b Cr Cε En T T' k t₁ hrecT htk'
      rw [htIn1] at hrows
      have h4 := (hrows s hs).2.2.2
      rw [hgk] at h4
      have hsq : 2 * pn'.gauge (Cr pn'.β) ^ 2 ≤ 2 * Kμ ^ 2 := by
        have := pow_le_pow_left₀ hg1'' hgaugeHi' 2; linarith
      exact h4.trans (hsq.trans hAM1)
    have hAfl : ∀ n, 1 ≤ n → n ≤ k + 1 → 1 ≤ (T'.nbg n t₁).Aflat ∧
        (T'.nbg n t₁).Aflat ≤ AflatMax := by
      intro n hn1 hnk
      rcases Nat.lt_or_ge k n with hlt' | hle'
      · have hn : n = k + 1 := by omega
        subst hn
        obtain ⟨-, h1, hup, -⟩ :=
          sfR_adapt_p15_aux_Aflat_child K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λ'
              pn.aPrev hD c T' t₁ (hpnβ ▸ hrun) hB'
          (hcar t₁ ⟨hlt.le, le_rfl⟩)
        exact ⟨h1, hup.trans (le_trans (by linarith) hAM2)⟩
      · obtain ⟨h1, h2⟩ := sfR_adapt_aux_Aflat_built K hK χ₀ hχ η b Cr Cε En T T' k t₁
            hrecT n hn1 hle'
        refine ⟨h1, h2.trans ?_⟩
        have hPn : T'.pl.P n = T.pl.P n := (hA.pl.params n hle').1.symm ▸ rfl
        have e : (T'.pl.P n).gauge (Cr (T'.pl.P n).β) = T.pl.gaugeJ Cr n := by
          unfold Tower.TowerData.gaugeJ LayerParams.gauge; rw [hPn]; congr 1;
              unfold Tower.TowerData.N
              LayerParams.N; rw [ite_eq_right (by omega)]
        rw [e]
        have hmem : n ∈ Finset.range (k + 1) := Finset.mem_range.2 (by omega)
        exact (le_abs_self _).trans (hAM3 n hmem)
    have hjet : T.pl.t k < t₁ → (T'.pl.P (k + 1)).gauge (Cr pn.β) ^ 2 ≤ Kμ ^ 2 := fun _ ↦ by
      rw [hP]; exact pow_le_pow_left₀ hg1'' hgaugeHi' 2
    exact (H c T' t₁ Te (T.pl.N k ^ (-2 + 3 * (T.pl.P k).β)) Λ' hρrel hcDlo hcDhi hlt.le ht1 hrun
        hB' hreg hP htIn1 hrec hbudget hvarpi
      hDc hDl hUl hKJrows hjet (fun s hs ↦ (hc0 s hs).1) hnodes hrel hmu hG hκC hAfl hroom).1

/-- The step facts of a ring stage: under the stage hypotheses there is a uniform family of step
constants such that the run at `t_k` and every later partial run with admissible gain satisfy the
local step facts and the pre- and post-conditions of the local step. -/
theorem stepFactsR_suppliers
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hNR : NodeRowsBound g κc Pr K hK χ₀ hχ η b Cr Cd En EnFloor NEn NCd Nrow)
    (hηb : ∀ s : ℝ, 0 ≤ s → b.η s = η (s / g.R₀))
    (CM : ℕ → ℝ)
    (hCM : ∀ M : ℕ, 0 ≤ CM M ∧ ∀ (G : Analysis.Poly M) (j : Fin 2), ∀ x ∈ Metric.ball (0 : R2) 1,
      |pd j (Analysis.Poly.eval G) x - pd j (Analysis.Poly.eval G) 0| ≤ 2 * CM M * ‖G‖ * ‖x‖)
    (hnondeg : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      T'.pl.N m ^ (-((T'.pl.P m).β / 2)) ≤ T'.pl.psi0 m →
      1 ≤ (T'.pl.P m).M ∧ 8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell ≤ 1 ∧
      (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
        (2 * CM (T'.pl.P m).M * (T'.pl.P m).gauge (Cr (T'.pl.P m).β) ^ 2 *
          (8 * (T'.pl.P m).gammaStar ^ 2 * (T'.pl.P m).ell)) ≤ 1 / 32)
    (habs14 : ∀ (T' : TowerData g κc Pr) (m : ℕ), 1 ≤ m → NStar (T'.pl.P m).β ≤ T'.pl.N m →
      32 * Real.log (1 / (T'.pl.P m).β) + 80 ≤ (T'.pl.P m).β * Real.log (T'.pl.N m))
    (hhalf : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 →
          NStar (T'.pl.P j).β ≤ T'.pl.N j →
      T'.gaugeL En j ≤ T'.gaugeL Cn j / 2) (henf : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → EnFloor β ≤ En β)
    (hthrEn : ∀ (T' : TowerData g κc Pr) (j : ℕ), 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤
          T'.pl.N j → NEn (T'.pl.P j).β ≤ T'.pl.N j)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (hKfix : (sfRcDen g b)⁻¹ ∈ Kc.fixed ∧ (sfRcSig g b)⁻¹ ∈ Kc.fixed)
    (pn : LayerParams) (hpnβ : pn.β = βnext) (hpnΛ : pn.Λ = Λnext)
          (hpns : pn.steer = T.pl.steerSched (k + 1))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ pn.aPrev ∧
          pn.aPrev ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hlam : NStar pn.β ≤ pn.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn.N ∧
          T.pl.sigmaFlat k ≤ pn.N ^ (pn.β / 4) ∧ Real.exp 1 ≤ pn.N ∧
      T.pl.N k ≤ (Real.log pn.N / (2 * pn.β)) ^ (4 / (T.pl.P k).β) ∧
          5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log pn.N)
    (Dlo Dhi : ℝ) (hDlo : Tower.flatScheme.u0 ≤ Dlo) (hDhi : Dhi ≤ Tower.flatScheme.Dhi) :
    ∃ ΓOf : ℝ → Evolution.StepConsts k, StepConstsUniformR k ΓOf ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te : ℝ),
          Dlo ≤ c.D →
          c.D ≤ Dhi → T.pl.t k < t₁ →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c t₁ (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (Te : ℝ), Dlo ≤
          c.D → c.D ≤ Dhi →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β pn.Λ pn.aPrev
          (T.pl.t k) → T'.BaseOKRing Cn b →
        T'.RunRegular k (T.pl.t k) →
        (∀ v ∈ Icc 0 (T.pl.t k), |deriv T'.pl.ψ v| ≤ 1) →
        (StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k (T.pl.t k) ∧
          StageCarried Cn T T' k (T.pl.t k)) →
        T.pl.t k + (ΓOf Te).r ≤ Te →
        Evolution.StepFacts K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePre K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te) ∧
          Evolution.SolvesStagePost K χ₀ hχ T T' b k pn c (T.pl.t k) (ΓOf Te)) ∧
      (∀ (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ Te Λ' : ℝ),
          Dlo ≤ c.D →
          c.D ≤ Dhi → T.pl.t k < t₁ →
        Λ' ≤ pn.Λ →
        (NStar pn.β ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧ 2 * Real.log (T.pl.N k) ≤
          Real.log ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.sigmaFlat k ≤ ({ pn with Λ := Λ' } : LayerParams).N ^ (pn.β / 4) ∧
          Real.exp 1 ≤ ({ pn with Λ := Λ' } : LayerParams).N ∧
          T.pl.N k ≤ (Real.log ({ pn with Λ := Λ' } : LayerParams).N / (2 * pn.β)) ^
            (4 / (T.pl.P k).β) ∧ 5.07 * pn.β * T.pl.rho k ^ (1 / 2 : ℝ) ≤
            Real.log ({ pn with Λ := Λ' } : LayerParams).N) →
        T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn.β Λ' pn.aPrev t₁ →
          T'.BaseOKRing Cn b → T'.RunRegular k t₁ →
        (∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1) →
        (∀ s ∈ Icc (T.pl.t k) t₁, StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T'
          k s ∧ StageCarried Cn T T' k s) →
        (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, |(T'.nbg (k + 1) t₁).kappaC t| ≤ 2 * κc) →
        Evolution.NotLandedBefore T' k c t₁ → t₁ ≤ T'.pl.ofSlow k (8 / 5) → t₁ + (ΓOf Te).r ≤ Te →
        Evolution.StepFactsFrame K χ₀ hχ T T' b k pn c t₁ (ΓOf Te)) := by
  refine stepFactsR_suppliers_aux_core K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext hD hηb CM hCM
    hnondeg habs14 hlogN4 hKfix pn hpnβ hpnΛ hpns hpa hlam Dlo Dhi hDlo hDhi ?_ Lit.crude_bounds.1
  intro c T' t₁ Λ' _ hlamM hrun0 hB' hreg hrec hψ1
  set pn' : LayerParams := { pn with Λ := Λ' }
  have hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c pn'.β pn'.Λ
      pn'.aPrev t₁ := hrun0
  have hk : 1 ≤ k := hD.hk
  have hlam4 : NStar pn'.β ≤ pn'.N ∧ 2 * Real.log (T.pl.N k) ≤ Real.log pn'.N ∧
      T.pl.sigmaFlat k ≤ pn'.N ^ (pn'.β / 4) ∧ Real.exp 1 ≤ pn'.N :=
    ⟨hlamM.1, hlamM.2.1, hlamM.2.2.1, hlamM.2.2.2.1⟩
  have hpnβ' : pn'.β = βnext := hpnβ
  have hpns' : pn'.steer = T.pl.steerSched (k + 1) := hpns
  obtain ⟨hthr, hgap, hNe⟩ :=
    stepFactsR_suppliers_aux_hthr K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD hlogN4
        pn' hrun hpnβ' hpns' hlam4
  have hP : T'.pl.P (k + 1) = pn' := sfR_book_aux_pn_eq _ K T T' k c pn' t₁ hrun hpns'
  have hrun' : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λ' pn.aPrev
      t₁ := by rw [← hpnβ]; exact hrun0
  have hA := hrun.1
  have hthrj : ∀ j, 1 ≤ j → j ≤ k + 1 → NStar (T'.pl.P j).β ≤ T'.pl.N j := by
    intro j hj1 hjk
    rcases Nat.lt_or_ge k j with hlt | hle
    · have hj : j = k + 1 := by omega
      subst hj
      rw [hP, show T'.pl.N (k + 1) =
          pn'.N by unfold Tower.TowerData.N; rw [ite_eq_right (by omega), hP]]
      exact hlamM.1
    · have hPj : T'.pl.P j = T.pl.P j := (hA.pl.params j hle).1.symm ▸ rfl
      have hNj : T'.pl.N j = T.pl.N j := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega), ite_eq_right (by omega), hPj]
      rw [hPj, hNj]; exact hD.thr j hj1 hle
  have hhalf' : ∀ j, 1 ≤ j → j ≤ k + 1 → T'.gaugeL En j ≤ T'.gaugeL Cn j / 2 :=
    fun j hj1 hjk ↦ hhalf T' j hj1 hjk (hthrj j hj1 hjk)
  have hlam' : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N) := by
    have hσ : T'.pl.sigmaFlat k = T.pl.sigmaFlat k := by
      unfold Tower.TowerData.sigmaFlat;
          rw [((TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hD.state.1.t_mono).1 k
            le_rfl).2.2.2.2.1]
    rw [hP, hσ, ← hpnβ]; exact hlamM
  have htk1 : T.pl.t k ≤ t₁ := hrun.2.2.2.1
  have hC2 := olderBackground_C2_along_run K hK χ₀ hχ η NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow Kc
      b T k βnext Λ' pn.aPrev
    hD hNR c T' t₁ hrun' hB' hreg (fun s hs ↦ (hrec s hs).2) (fun s hs ↦
      ⟨(hrec s hs).1.2.2.1, (hrec s hs).1.2.2.2.1⟩)
    (fun hlt j hj hjk ↦ ((hrec t₁ ⟨htk1, le_rfl⟩).1.2.2.2.2.2.1 hlt).1 j hj hjk) (fun hlt ↦
      (hrec t₁ ⟨htk1, le_rfl⟩).1.2.2.2.2.2.2.1 hlt)
    hψ1 hhalf' henf hthrEn hlam' hD.cn
  exact nbg_D_le_along_run K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λ' pn.aPrev hD c T'
      t₁ hrun' hreg hrec hψ1
    (fun m hm hguard ↦ hC2 m (by rcases hm with h | h <;> omega)
      (by rcases hm with h | h <;> omega) hguard) hthr hgap hNe

end Chain
end Tower
end EulerBlowup.Ring
