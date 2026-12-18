/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates
import Mathlib.Algebra.Order.Field.GeomSum

public import EulerBlowup.StageStep.NextStage.Schedule
import CAS.CEGA
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.BackgroundRows.Decomposition

/-!
# The backgrounds of the parent and the child

Along the run the velocity gradients of the parent and child backgrounds are at most `4 * sigmaFlat
k` (`nbg_D_le_along_run`) and the swirl gradient of the child background is close to `Glt (k + 1)`
(`nbg_G_close_ring`). The older layers stay in a narrow fan around the parent, and their conjugated
shears add up to a bounded total (`stage_fan_angle_ring`, `stage_conjOmega_older_ring`,
`stage_crossAngle_sum_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- With the site jet bounds of layer `i` and `|Omega i t| ≤ B`, the gradient of the layer velocity
at the centre is at most `exp (10⁻⁷) B + eps i · sigmaFlat i`. -/
private theorem nbg_D_le_along_run_aux_velnorm (T' : TowerData g κc Pr) (eps : ℕ → ℝ)
    (i : ℕ) (t : ℝ)
    (hJ : SiteJetBoundsRing T' eps i t) (B : ℝ) (hΩ : |T'.pl.Omega i t| ≤ B) :
    ‖fderiv ℝ (T'.pl.uL i t) 0‖ ≤ Real.exp 1e-7 * B + eps i * T'.pl.sigmaFlat i := by
  set w : R2 := (‖T'.pl.xi i t‖)⁻¹ • T'.pl.xi i t with hw
  have hw1 : ‖w‖ ≤ 1 := by
    rw [hw, norm_smul, norm_inv, norm_norm]
    rcases eq_or_ne ‖T'.pl.xi i t‖ 0 with h0 | h0
    · rw [h0]; simp
    · rw [inv_mul_cancel₀ h0]
  have hP : ‖ContinuousLinearMap.smulRight (innerSL ℝ w) (perp w)‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
        Tower.frame2D_facts_aux_norm_perp]
    nlinarith [norm_nonneg w]
  have hc := hJ.conj
  have hcpos : 0 < T'.conjFactor i t := lt_of_lt_of_le (Real.exp_pos _) hc.1
  have h1 : ‖(T'.conjFactor i t * T'.pl.Omega i t) • ContinuousLinearMap.smulRight (innerSL ℝ w)
      (perp w)‖ ≤ Real.exp 1e-7 * B := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hcpos]
    have hB : 0 ≤ B := (abs_nonneg _).trans hΩ
    calc T'.conjFactor i t * |T'.pl.Omega i t| * ‖ContinuousLinearMap.smulRight
          (innerSL ℝ w) (perp w)‖
        ≤ Real.exp 1e-7 * B * 1 :=
          mul_le_mul (mul_le_mul hc.2 hΩ (abs_nonneg _) (Real.exp_pos _).le) hP (norm_nonneg _)
            (mul_nonneg (Real.exp_pos _).le hB)
      _ = Real.exp 1e-7 * B := mul_one _
  have h2 := hJ.vel
  rw [← hw] at h2
  calc ‖fderiv ℝ (T'.pl.uL i t) 0‖
      ≤ ‖(T'.conjFactor i t * T'.pl.Omega i t) • ContinuousLinearMap.smulRight
        (innerSL ℝ w) (perp w)‖ +
          ‖fderiv ℝ (T'.pl.uL i t) 0 - (T'.conjFactor i t * T'.pl.Omega i t) •
            ContinuousLinearMap.smulRight (innerSL ℝ w) (perp w)‖ := by
        have :=
          norm_add_le ((T'.conjFactor i t * T'.pl.Omega i t) • ContinuousLinearMap.smulRight
              (innerSL ℝ w) (perp w))
          (fderiv ℝ (T'.pl.uL i t) 0 - (T'.conjFactor i t * T'.pl.Omega i t) •
            ContinuousLinearMap.smulRight (innerSL ℝ w) (perp w))
        rwa [add_sub_cancel] at this
    _ ≤ Real.exp 1e-7 * B + eps i * T'.pl.sigmaFlat i := add_le_add h1 h2

/-- Along a regular partial run the steering velocity has derivative `ψ'(u) J` at the origin for
every `u ∈ [0, t₁]`. -/
theorem nbg_D_le_along_run_aux_steerJet (T T' : TowerData g κc Pr) (k : ℕ)
    (c : Tower.ControlMember Tower.flatScheme)
    (βnext Λnext aPrevNext t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hreg : T'.RunRegular k t₁) :
    ∀ u ∈ Icc (0 : ℝ) t₁, HasFDerivAt (T'.vStS u) ((deriv T'.pl.ψ u) • Tower.Jop) 0 := by
  intro u hu0
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsteer, -, -, -⟩ := hrun
  obtain ⟨hηc, hst⟩ := hsteer
  have hvSt : T'.vSt u = ReducedSystem.vSt g η T'.xc T'.pl.ψ u := (hst u hu0).1
  have hxc : ‖T'.xc u‖ ≤ g.r₀ / 2 := by
    have := hreg.siteOK u hu0; linarith [g.R₀_le, g.r₀_pos]
  have h26 := (ReducedSystem.vSt_eq_rotation_near_node g η hηc T'.xc T'.pl.ψ u hxc).2.2.1
  have hJ : ReducedSystem.Jclm = Tower.Jop := by
    ext v i
    fin_cases i <;>
      simp [ReducedSystem.Jclm, Tower.Jop, e, EuclideanSpace.inner_single_left,
        ContinuousLinearMap.smulRight_apply]
  rw [hJ, ← hvSt] at h26
  have htr : HasFDerivAt (fun x : R2 ↦ T'.xc u + x) (ContinuousLinearMap.id ℝ R2) 0 :=
    (hasFDerivAt_id (0 : R2)).const_add _
  have hcomp :=
    (show HasFDerivAt (T'.vSt u) ((deriv T'.pl.ψ u) • Tower.Jop)
        (T'.xc u + 0) by rw [add_zero]; exact h26).comp (0 : R2) htr
  rw [ContinuousLinearMap.comp_id] at hcomp
  exact hcomp

/-- When the old layers of the run agree with the tower, their rates satisfy
`|Omega i u| ≤ 3.3 sigmaFlat i` on the step. -/
private theorem nbg_D_le_along_run_aux_Omega (T T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k)
    (hκ : 0 < κc) (s : ℝ)
    (hSC : Tower.StageCond T.pl T'.pl k s)
    (hlay : ∀ i ≤ k, 0 < T'.pl.Aflat i ∧ T'.pl.Aflat i = T.pl.Aflat i ∧ T'.pl.t i = T.pl.t i ∧
      T'.pl.sigmaFlat i = T.pl.sigmaFlat i ∧
      ∀ t' ≤ T.pl.t k, T'.pl.xiN i t' = T.pl.xiN i t')
    (hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j)
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) s) :
    ∀ i, i ≤ k → |T'.pl.Omega i u| ≤ 3.3 * T'.pl.sigmaFlat i := by
  intro i hik
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hlay i hi).2.2.1
  have htIn'le : T'.pl.tIn i ≤ u := by
    change T'.pl.t (i - 1) ≤ u
    rw [ht' (i - 1) (by omega)]
    exact (hti (i - 1) k (by omega) le_rfl).trans hu.1
  have hmem : u ∈ Icc (T'.pl.tIn i) s := ⟨htIn'le, hu.2⟩
  have ht'le : ∀ j, j ≤ k → T'.pl.t j ≤ u := fun j hj ↦ by
    rw [ht' j hj]; exact (hti j k hj le_rfl).trans hu.1
  rcases Nat.eq_zero_or_pos i with h0 | hi1
  · subst h0
    have hAf := (hlay 0 (by omega)).1
    have hgradw : Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad 0 (T'.pl.t 1) / T'.pl.Aflat 0 ∧
        T'.pl.Agrad 0 (T'.pl.t 1) / T'.pl.Aflat 0 ≤ Real.exp 0.123 := by
      have hmem1 : T'.pl.t 1 ∈ Icc (T'.pl.tIn 0) s :=
        ⟨by change T'.pl.t (0 - 1) ≤
             T'.pl.t 1; rw [show 0 - 1 = 0 by rfl, ht' 0 (by omega), ht' 1 hk]; exact hti 0
             1 (by omega) hk,
         (ht'le 1 hk).trans hu.2⟩
      have hg : T'.pl.t 0 ≤ T'.pl.t 1 := by
        rw [ht' 0 (by omega), ht' 1 hk]; exact hti 0 1 (by omega) hk
      rcases Nat.lt_or_ge (0 + 1) k with hi2 | hi1
      · exact (hSC.1 0 (by omega)).grad (T'.pl.t 1) hmem1 hg
      · exact (hSC.2.1 0 (by omega)).grad (T'.pl.t 1) hmem1 hg
    have hcl : T'.pl.clock 0 u ∈ Icc (2.12 : ℝ) 2.467 := by
      rcases Nat.lt_or_ge (0 + 1) k with hi2 | hi1
      · exact (hSC.1 0 (by omega)).clock u hmem (ht'le 1 hk)
      · exact (hSC.2.1 0 (by omega)).clock u hmem (ht'le 1 hk)
    obtain ⟨hg1, hg2⟩ := hgradw
    rw [div_le_iff₀ hAf] at hg2
    rw [le_div_iff₀ hAf] at hg1
    have hσS2 : T'.pl.sigmaS2 0 ≤ Real.exp 0.0615 * T'.pl.sigmaFlat 0 := by
      unfold Tower.TowerData.sigmaS2 Tower.TowerData.sigmaFlat
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 hκ.le)
      rw [show κc * (Real.exp 0.123 * T'.pl.Aflat 0) =
          Real.exp 0.123 * (κc * T'.pl.Aflat 0) by ring,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
        show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
      exact h
    have hσpos : 0 < T'.pl.sigmaS2 0 := by
      unfold Tower.TowerData.sigmaS2
      refine Real.sqrt_pos.2 (mul_pos hκ ?_)
      exact lt_of_lt_of_le (by positivity) hg1
    have heq : T'.pl.Omega 0 u = T'.pl.clock 0 u * T'.pl.sigmaS2 0 := by
      unfold Tower.TowerData.clock; rw [div_mul_cancel₀ _ hσpos.ne']
    have hσf : 0 ≤ T'.pl.sigmaFlat 0 := Real.sqrt_nonneg _
    obtain ⟨-, -, -, he615, -⟩ := Tower.chain_drive_man_budget_aux_expnum
    rw [heq, abs_mul, abs_of_pos hσpos, abs_of_nonneg (by linarith [hcl.1])]
    calc T'.pl.clock 0 u * T'.pl.sigmaS2 0 ≤ 2.467 * (Real.exp 0.0615 * T'.pl.sigmaFlat 0) :=
          mul_le_mul hcl.2 hσS2 hσpos.le (by norm_num)
      _ ≤ 3.3 * T'.pl.sigmaFlat 0 := by nlinarith
  · exact (hSC.2.2.1 i hi1 hik).1.Omega_le u hmem (ht'le i hik)

/-- Velocity gradients of the parent and child backgrounds along the run: given the records, the
carried conditions, `|ψ'| ≤ 1` and the `C²` bounds near the nodes, the derivative fields of both
node backgrounds are at most `4 sigmaFlat k`, the parent velocity is differentiable at the node and
vanishes there, and `4 sigmaFlat k ≥ 1`. -/
theorem nbg_D_le_along_run
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) t₁,
      StageRecords (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr Cε En T T' k s ∧
      StageCarried Cn T T' k s)
    (hψdot : ∀ v ∈ Icc 0 t₁, |deriv T'.pl.ψ v| ≤ 1)
    (hC2 : ∀ m, m = k ∨ m = k + 1 → (m = k + 1 → T.pl.t k < t₁) → ∀ u ∈ Icc (T'.pl.tIn m) t₁,
      ∀ x ∈ Metric.closedBall (0 : R2) (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)),
        DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (T'.Vlt m u) x‖ ≤ 4 * T'.gaugeL Cr m ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤
          8 * T'.gaugeL Cr m ^ 3)
    (hthr : ∀ m, m = k ∨ m = k + 1 →
      16 * T'.gaugeL Cr m ^ 3 * T'.gaugeL Cn m * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) ≤ 1)
    (hgap : T'.pl.N (k + 1) ^ (-2 + 2 * T'.betaL (k + 1)) * T'.gaugeL Cn (k + 1) ≤
      T'.pl.N (k + 1) ^ (-2 + 9 / 4 * (T'.pl.P (k + 1)).β))
    (hNe : Real.exp 1 ≤ (T'.pl.P (k + 1)).N) :
    (T.pl.t k < t₁ → ∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg (k + 1) t₁).D t‖ ≤ 4 * T.pl.sigmaFlat k) ∧
    (∀ t ∈ Icc (T.pl.t k) t₁, ‖(T'.nbg k t₁).D t‖ ≤ 4 * T.pl.sigmaFlat k ∧
      DifferentiableAt ℝ ((T'.nbg k t₁).U t) 0) ∧
    (∀ t ∈ Icc (T'.pl.tIn k) t₁, (T'.nbg k t₁).U t 0 = 0) ∧
    1 ≤ 4 * T.pl.sigmaFlat k := by
  have htkt1 : T.pl.t k ≤ t₁ := hrun.2.2.2.1
  obtain ⟨hκ, hk, htk', -, -, -, htInk1, htInk, htkm1, hlay, -, hεkσ, -, hσpos1, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ t₁ hD hrun
      ⟨htkt1, le_rfl⟩
  have hSR := hD.state.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht0 : 0 ≤ T.pl.t k := by have := hti 0 k (Nat.zero_le _) le_rfl; rwa [hSR.t_zero] at this
  have htIn_le : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have hltk : T'.pl.tIn k < t₁ := lt_of_lt_of_le (by rw [htInk]; exact htkm1) htkt1
  obtain ⟨hwfk, -, -, -⟩ :=
    nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg k hk
    (by omega) hltk
  obtain ⟨-, hσmono, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hSR.toStateCore
  have hσeq : ∀ i ≤ k, T'.pl.sigmaFlat i = T.pl.sigmaFlat i := fun i hi ↦ (hlay i hi).2.2.2.1
  have hσk : (316 : ℝ) ≤ T.pl.sigmaFlat k := hSR.sigmaFlat_ge_316 k le_rfl
  have hσnn : ∀ i, 0 ≤ T.pl.sigmaFlat i := fun i ↦ Real.sqrt_nonneg _
  have h3 : 1 ≤ 4 * T.pl.sigmaFlat k := by linarith
  have hNk : T'.pl.N k = T.pl.N k := by
    obtain ⟨hA, -⟩ := hrun
    obtain ⟨hsc1, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hSR.t_mono
    exact (hsc1 k le_rfl).2.2.2.1
  have hPk : T'.pl.P k = T.pl.P k := (hrun.1.pl.params k le_rfl).1
  have hN1 : ∀ m, m = k ∨ m = k + 1 → (1 : ℝ) ≤ T'.pl.N m := by
    intro m hm
    have he : (1 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    rcases hm with h | h
    · subst h
      rw [hNk]
      have hl := (manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T m βnext hD).1
      have hNpos : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
      by_contra hlt
      push Not at hlt
      have : Real.log (T.pl.N m) < 0 := Real.log_neg hNpos hlt
      linarith
    · subst h
      have : T'.pl.N (k + 1) = (T'.pl.P (k + 1)).N := by
        unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
      rw [this]; exact he.trans hNe
  have hgapm : ∀ m, m = k ∨ m = k + 1 →
      T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m ≤
        T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
    intro m hm
    rcases hm with h | h
    · subst h
      have habs := ((hD.absRing m hk le_rfl).2.1).abs5R_drift.1
      have hgCn : T'.gaugeL Cn m = Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
        simp only [TowerData.gaugeL, Layer.LayerParams.gauge, Tower.gaugeP, hPk, Tower.TowerData.N,
            ite_eq_right (show m ≠ 0 by omega)]
      rw [hgCn]; unfold TowerData.betaL; rw [hPk, hNk]
      rw [show (-2 + 9 / 4 * (T.pl.P m).β) = (-2 + 9 * (T.pl.P m).β / 4) by ring]
      exact habs
    · subst h; exact hgap
  have hcore : ∀ m, m = k ∨ m = k + 1 → (m = k + 1 → T.pl.t k < t₁) → ∀ u ∈ Icc (T.pl.t k) t₁,
      ‖(T'.nbg m t₁).D u‖ ≤ 4 * T.pl.sigmaFlat k := by
    intro m hm hguard u hu
    have hu0 : u ∈ Icc (0 : ℝ) t₁ := ⟨ht0.trans hu.1, hu.2⟩
    have hm1 : 1 ≤ m := by rcases hm with h | h <;> omega
    have hmk1 : m ≤ k + 1 := by rcases hm with h | h <;> omega
    have htInm : T'.pl.tIn m ≤ u := by
      rcases hm with h | h
      · subst h; exact htIn_le.trans hu.1
      · subst h; rw [htInk1]; exact hu.1
    obtain ⟨hRec, hCar⟩ := hrec u hu
    obtain ⟨hSC, -, -, -, hSJ, -, -⟩ := hRec
    rw [chainR_drive_window_aux_nbgD T' m t₁ u htInm hu.2]
    have hst := nbg_D_le_along_run_aux_steerJet K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁
        hrun hreg u hu0
    have hjets : ∀ i, i < m → SiteJetBoundsRing T' (T'.epsJRing Cε) i u :=
      fun i hi ↦ hSJ i (by omega)
    have hdist : ‖T'.nodeRel m u‖ ≤ T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m := by
      rcases hm with h | h
      · subst h; exact (hCar.2.1 m hk le_rfl).dist u ⟨htInm, le_rfl⟩
      · subst h; exact hCar.2.2.1 u ⟨htInm, le_rfl⟩
    have hNpos : 0 < T'.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl m
    have hdist2 : ‖T'.nodeRel m u‖ ≤ 2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := by
      have := hgapm m hm
      have h0 : 0 ≤ T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) := Real.rpow_nonneg hNpos.le _
      linarith
    have hC2seg : ∀ x ∈ segment ℝ (0 : R2) (T'.nodeRel m u),
        DifferentiableAt ℝ (T'.Vlt m u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt m u)) x ∧
        ‖fderiv ℝ (fderiv ℝ (T'.Vlt m u)) x‖ ≤ 8 * T'.gaugeL Cr m ^ 3 := by
      intro x hx
      have hseg : segment ℝ (0 : R2) (T'.nodeRel m u) ⊆
          Metric.closedBall (0 : R2) ‖T'.nodeRel m u‖ :=
        (convex_closedBall _ _).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
          (by rw [Metric.mem_closedBall, dist_zero_right])
      have hxball : x ∈ Metric.closedBall (0 : R2)
          (2 * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖x‖ ≤ ‖T'.nodeRel m u‖ := by
          have := hseg hx; rwa [Metric.mem_closedBall, dist_zero_right] at this
        exact h1.trans hdist2
      obtain ⟨hd1, hd2, -, hH⟩ := hC2 m hm hguard u ⟨htInm, hu.2⟩ x hxball
      exact ⟨hd1, hd2, hH⟩
    obtain ⟨E, hE, hEn⟩ := K0f_nbg_D_split T' m u u htInm le_rfl hst.differentiableAt
        (fun i hi ↦ (hjets i hi).diffu)
      (8 * T'.gaugeL Cr m ^ 3) hC2seg
    rw [hE, hst.fderiv]
    have hψ : |deriv T'.pl.ψ u| ≤ 1 := hψdot u hu0
    have hJ : ‖(deriv T'.pl.ψ u) • Tower.Jop‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc |deriv T'.pl.ψ u| * ‖Tower.Jop‖ ≤
            1 * 1 := mul_le_mul hψ SolutionConstruction.timeReg_bgTimeData_aux_A2ii_Jop_norm
            (norm_nonneg _) zero_le_one
        _ = 1 := one_mul _
    have hΩ := nbg_D_le_along_run_aux_Omega T T' k hk hκ u hSC hlay hti u ⟨hu.1, le_rfl⟩
    have hvel : ∀ i ∈ Finset.range m, ‖fderiv ℝ (T'.pl.uL i u) 0‖ ≤
        Real.exp 1e-7 * (3.3 * T.pl.sigmaFlat i) + T'.epsJRing Cε i * T.pl.sigmaFlat i := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      have hik : i ≤ k := by omega
      have h := nbg_D_le_along_run_aux_velnorm T' (T'.epsJRing Cε) i u (hjets i hi')
          (3.3 * T'.pl.sigmaFlat i) (hΩ i hik)
      rwa [hσeq i hik] at h
    have hsumv : ‖∑ i ∈ Finset.range m, fderiv ℝ (T'.pl.uL i u) 0‖ ≤
        ∑ i ∈ Finset.range m, (Real.exp 1e-7 * (3.3 * T.pl.sigmaFlat i) +
          T'.epsJRing Cε i * T.pl.sigmaFlat i) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum hvel)
    have hσS : ∑ i ∈ Finset.range m, T.pl.sigmaFlat i ≤ (1 + 2e-5) * T.pl.sigmaFlat k := by
      have h1 := hσsum m hm1 hmk1
      have h2 : T.pl.sigmaFlat (m - 1) ≤ T.pl.sigmaFlat k := hσmono (m - 1) k (by omega) le_rfl
      nlinarith
    have hεS : ∑ i ∈ Finset.range m, T'.epsJRing Cε i * T.pl.sigmaFlat i ≤
        1.1e-5 * T.pl.sigmaFlat k := by
      have hold : ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T.pl.sigmaFlat i ≤
          2.7e-8 * ((1 + 2e-5) * T.pl.sigmaFlat (k - 1)) := by
        calc ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T.pl.sigmaFlat i ≤ ∑ i ∈ Finset.range k,
              2.7e-8 * T.pl.sigmaFlat i :=
              Finset.sum_le_sum fun i hi ↦
                mul_le_mul_of_nonneg_right (hεold i (Finset.mem_range.1 hi)).2 (hσnn i)
          _ = 2.7e-8 * ∑ i ∈ Finset.range k, T.pl.sigmaFlat i := by rw [Finset.mul_sum]
          _ ≤ 2.7e-8 * ((1 + 2e-5) * T.pl.sigmaFlat (k - 1)) :=
            mul_le_mul_of_nonneg_left (hσsum k hk (by omega)) (by norm_num)
      have hk1k : T.pl.sigmaFlat (k - 1) ≤ T.pl.sigmaFlat k := hσmono (k - 1) k (by omega) le_rfl
      rcases hm with h | h
      · subst h; linarith [hσnn (m - 1)]
      · subst h
        rw [Finset.sum_range_succ]
        have hεk : T'.epsJRing Cε k * T.pl.sigmaFlat k ≤ 1e-5 * T.pl.sigmaFlat (k - 1) := by
          rw [← hσeq k le_rfl, ← hσeq (k - 1) (by omega)]; exact hεkσ
        linarith [hσnn (k - 1)]
    have he7 : Real.exp 1e-7 ≤ 1 + 2e-7 := by cega
    have hsumv' : ‖∑ i ∈ Finset.range m, fderiv ℝ (T'.pl.uL i u) 0‖ ≤ 3.302 * T.pl.sigmaFlat k := by
      refine hsumv.trans ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hS0 : 0 ≤ ∑ i ∈ Finset.range m, T.pl.sigmaFlat i := Finset.sum_nonneg fun i _ ↦ hσnn i
      have h1 : Real.exp 1e-7 * (3.3 * ∑ i ∈ Finset.range m, T.pl.sigmaFlat i) ≤
          (1 + 2e-7) * (3.3 * ((1 + 2e-5) * T.pl.sigmaFlat k)) :=
        mul_le_mul he7 (by linarith) (by positivity) (by norm_num)
      nlinarith [hσk]
    have hEn' : ‖E‖ ≤ 1 / 2 := by
      refine hEn.trans ?_
      have hth := hthr m hm
      have hN := hN1 m hm
      have hsplit : T'.pl.N m ^ (-2 + 2 * T'.betaL m) = T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β) *
          T'.pl.N m ^ (-((T'.pl.P m).β / 4)) := by
        rw [← Real.rpow_add hNpos]; unfold TowerData.betaL; congr 1; ring
      have hsmall : T'.pl.N m ^ (-((T'.pl.P m).β / 4)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hN (by linarith [(T'.pl.P m).β_pos])
      have hlogN : 0 ≤ Real.log (T'.pl.N m) := Real.log_nonneg hN
      have hGr : 0 ≤ T'.gaugeL Cr m := by
        change 0 ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β)
        unfold Layer.LayerParams.gauge
        have : (T'.pl.P m).N = T'.pl.N m := by
          unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]
        rw [this]; exact Real.rpow_nonneg hlogN _
      have hG3 : 0 ≤ 8 * T'.gaugeL Cr m ^ 3 := by positivity
      have hhalf : T'.pl.N m ^ (-((T'.pl.P m).β / 4)) / 2 ≤ 1 / 2 := by linarith
      have hq0 : 0 ≤ T'.pl.N m ^ (-((T'.pl.P m).β / 4)) / 2 := by
        have := Real.rpow_nonneg hNpos.le (-((T'.pl.P m).β / 4)); linarith
      calc 8 * T'.gaugeL Cr m ^ 3 * ‖T'.nodeRel m u‖
          ≤ 8 * T'.gaugeL Cr m ^ 3 * (T'.pl.N m ^ (-2 + 2 * T'.betaL m) * T'.gaugeL Cn m) :=
            mul_le_mul_of_nonneg_left hdist hG3
        _ = (16 * T'.gaugeL Cr m ^ 3 * T'.gaugeL Cn m * T'.pl.N m ^ (-2 + 9 / 4 * (T'.pl.P m).β)) *
              (T'.pl.N m ^ (-((T'.pl.P m).β / 4)) / 2) := by rw [hsplit]; ring
        _ ≤ 1 * (1 / 2) := mul_le_mul hth hhalf hq0 zero_le_one
        _ = 1 / 2 := one_mul _
    calc ‖(deriv T'.pl.ψ u) • Tower.Jop + ∑ i ∈ Finset.range m, fderiv ℝ (T'.pl.uL i u) 0 + E‖
        ≤ ‖(deriv T'.pl.ψ u) • Tower.Jop‖ + ‖∑ i ∈ Finset.range m,
          fderiv ℝ (T'.pl.uL i u) 0‖ + ‖E‖ :=
          norm_add₃_le
      _ ≤ 1 + 3.302 * T.pl.sigmaFlat k + 1 / 2 := by linarith [hJ, hsumv', hEn']
      _ ≤ 4 * T.pl.sigmaFlat k := by linarith
  refine ⟨fun htk t ht ↦ hcore (k + 1) (Or.inr rfl) (fun _ ↦ htk) t ht, fun t ht ↦
      ⟨hcore k (Or.inl rfl) (fun h ↦ absurd h (by omega)) t ht, ?_⟩, fun t ht ↦ ?_, h3⟩
  · exact hwfk.differentiableAt_U_zero t ⟨htIn_le.trans ht.1, ht.2⟩
  · exact hwfk.restU t ht

/-- The swirl gradient of the child background is close to the layer value: with a Lipschitz bound
`L` on the Hessian of `GamFlat (k + 1)` near the node and `Aflat k ≥ 1`,
`‖G t - Glt (k + 1) t‖ ≤ 0.01 Aflat k` on the step. -/
theorem nbg_G_close_ring (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (s : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c βnext Λnext aPrevNext s)
    (hoff : ∀ u ∈ Icc (T.pl.t k) s, ‖T'.nodeRel (k + 1) u‖ ≤
      T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))
    (G₀ L : ℝ) (hG₀ : 0 ≤ G₀) (hL : 0 ≤ L)
    (hΓ0 : ∀ u ∈ Icc (T.pl.t k) s, ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) 0‖ ≤ G₀)
    (hΓ : ∀ u ∈ Icc (T.pl.t k) s,
      ContDiffOn ℝ 2 (T'.GamFlat (k + 1) u)
      (Metric.ball (0 : R2) (2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)))) ∧
      ∀ x ∈ Metric.ball (0 : R2) (2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))),
      ∀ y ∈ Metric.ball (0 : R2) (2 *
        (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1))),
        ‖fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u)) x - fderiv ℝ (fderiv ℝ (T'.GamFlat (k + 1) u))
          y‖ ≤ L * ‖x - y‖)
    (hsmallG : (1 + G₀ + L) *
      (T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * T'.gaugeL Cn (k + 1)) ≤ 1e-3)
    (hgL : 1 ≤ T'.gaugeL Cn (k + 1)) (hN1 : 1 ≤ T'.pl.N (k + 1))
    (hcore : ∀ u ∈ Icc (T.pl.t k) s, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u))
    (hA : 1 ≤ T.pl.Aflat k) :
    ∀ t ∈ Icc (T.pl.t k) s, ‖(T'.nbg (k + 1) s).G t - T'.pl.Glt (k + 1) t‖ ≤
      0.01 * T.pl.Aflat k := by
  intro t ht
  have hag : T.AgreesUpTo T' k := hrun.1
  have htk : T'.pl.t k = T.pl.t k := (hag.pl.times k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) ≤ t := by change T'.pl.t (k + 1 - 1) ≤ t; simpa [htk] using ht.1
  set gL := T'.gaugeL Cn (k + 1)
  set r : ℝ := T'.pl.N (k + 1) ^ (-2 + 2 * (T'.pl.P (k + 1)).β) * gL
  set F : R2 → ℝ := T'.GamFlat (k + 1) t
  set d : R2 := T'.nodeRel (k + 1) t
  have hNpos : 0 < T'.pl.N (k + 1) := zero_lt_one.trans_le hN1
  have hgL0 : 0 < gL := zero_lt_one.trans_le hgL
  have hr0 : 0 < r := mul_pos (Real.rpow_pos_of_pos hNpos _) hgL0
  have hr1 : r ≤ 1e-3 := by nlinarith [hr0.le]
  have hG0r : G₀ * r ≤ 1e-3 := by nlinarith [hr0.le]
  have hLr : L * r ≤ 1e-3 := by nlinarith [hr0.le]
  have hdr : ‖d‖ ≤ r := hoff t ht
  obtain ⟨hC2, hLip⟩ := hΓ t ht
  have hB : IsOpen (Metric.ball (0 : R2) (2 * r)) := Metric.isOpen_ball
  have h0B : (0 : R2) ∈ Metric.ball (0 : R2) (2 * r) := Metric.mem_ball_self (by linarith)
  have hdB : d ∈ Metric.ball (0 : R2) (2 * r) := by rw [Metric.mem_ball, dist_zero_right]; linarith
  have hdF : ∀ x ∈ Metric.ball (0 : R2) (2 * r), DifferentiableAt ℝ F x := fun x hx ↦
    ((hC2.differentiableOn (by norm_num)) x hx).differentiableAt (hB.mem_nhds hx)
  have hg1 : ContDiffOn ℝ 1 (fderiv ℝ F) (Metric.ball 0 (2 * r)) :=
    hC2.fderiv_of_isOpen hB (by norm_num)
  have hdF' : ∀ x ∈ Metric.ball (0 : R2) (2 * r), DifferentiableAt ℝ (fderiv ℝ F) x := fun x hx ↦
    ((hg1.differentiableOn (by norm_num)) x hx).differentiableAt (hB.mem_nhds hx)
  have hH : ∀ x ∈ Metric.ball (0 : R2) (2 * r), ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ G₀ + L * (2 * r) := by
    intro x hx
    have hx' : ‖x - 0‖ < 2 * r := by rw [sub_zero]; rwa [Metric.mem_ball, dist_zero_right] at hx
    have h1 := hLip x hx 0 h0B
    calc ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ ‖fderiv ℝ (fderiv ℝ F) 0‖ + ‖fderiv ℝ (fderiv ℝ F) x -
          fderiv ℝ (fderiv ℝ F) 0‖ := by
          have := norm_add_le (fderiv ℝ (fderiv ℝ F) 0) (fderiv ℝ (fderiv ℝ F) x -
              fderiv ℝ (fderiv ℝ F) 0)
          rwa [add_sub_cancel] at this
      _ ≤ G₀ + L * ‖x - 0‖ := add_le_add (hΓ0 t ht) h1
      _ ≤ G₀ + L * (2 * r) := by nlinarith [hL]
  have hmvt : ‖fderiv ℝ F d - fderiv ℝ F 0‖ ≤ (G₀ + L * (2 * r)) * ‖d - 0‖ :=
    (convex_ball (0 : R2) (2 * r)).norm_image_sub_le_of_norm_fderiv_le hdF' hH h0B hdB
  have hK0 : 0 ≤ G₀ + L * (2 * r) := by positivity
  have hΔ : ‖fderiv ℝ F d - fderiv ℝ F 0‖ ≤ (G₀ + L * (2 * r)) * r := by
    rw [sub_zero] at hmvt; exact hmvt.trans (mul_le_mul_of_nonneg_left hdr hK0)
  have hcl : max (min t s) (T'.pl.tIn (k + 1)) = t := by rw [min_eq_left ht.2, max_eq_left htIn]
  have hTh : (T'.nbg (k + 1) s).Th t = fun x ↦ F (d + x) := by
    funext x
    change T'.GamFlat (k + 1) (min t s)
        (T'.nodeRel (k + 1) (max (min t s) (T'.pl.tIn (k + 1))) + x) = _
    rw [hcl, min_eq_left ht.2]
  have hnode : ∀ c : Fin 2, pd c ((T'.nbg (k + 1) s).Th t) 0 = fderiv ℝ F d (e c) := by
    intro c; change fderiv ℝ ((T'.nbg (k + 1) s).Th t) 0 (e c) = _
    rw [hTh, fderiv_comp_add_left, add_zero]
  have hGS : HasFDerivAt (T'.GamBarS t) (0 : R2 →L[ℝ] ℝ) 0 :=
    (hasFDerivAt_comp_add_left (T'.xc t) (f := T'.GamBar) (f' := (0 : R2 →L[ℝ] ℝ)) (x := 0)).2
      (by rw [add_zero]; exact hcore t ht)
  have hF0 : DifferentiableAt ℝ F 0 := hdF 0 h0B
  have hThlt : (fun x ↦ T'.pl.Thlt (k + 1) (min t t) x) = fun x ↦ F x - T'.GamBarS t x := by
    funext x; rw [min_self]
    change (∑ i ∈ Finset.range (k + 1), T'.pl.θL i t x) = T'.GamFlat (k + 1) t x - T'.GamBarS t x
    simp [Tower.TowerData.GamFlat]
  have hsite : ∀ c : Fin 2, pd c ((T'.pl.bg (k + 1) t).Th t) 0 = fderiv ℝ F 0 (e c) := by
    intro c; change fderiv ℝ (fun x ↦ T'.pl.Thlt (k + 1) (min t t) x) 0 (e c) = _
    rw [hThlt, fderiv_fun_sub hF0 hGS.differentiableAt, hGS.fderiv]; simp
  have hdiff : (T'.nbg (k + 1) s).G t - T'.pl.Glt (k + 1) t =
      ((fderiv ℝ F d - fderiv ℝ F 0) (e 0)) • e 0 +
        ((fderiv ℝ F d - fderiv ℝ F 0) (e 1)) • e 1 := by
    show (T'.nbg (k + 1) s).toBackground.G t - T'.pl.Glt (k + 1) t = _
    simp only [Layer.Background.G, Tower.TowerData.Glt, hnode, hsite, sub_apply]
    simp only [sub_smul]; abel
  have he : ∀ c : Fin 2, ‖(e c : R2)‖ = 1 := fun c ↦ by
    change ‖EuclideanSpace.single c (1 : ℝ)‖ = 1; rw [PiLp.norm_single]; simp
  have hcomp : ∀ c : Fin 2, |(fderiv ℝ F d - fderiv ℝ F 0) (e c)| ≤ ‖fderiv ℝ F d - fderiv ℝ F 0‖ :=
    fun c ↦ by
    have := (fderiv ℝ F d - fderiv ℝ F 0).le_opNorm (e c)
    rw [he, mul_one, Real.norm_eq_abs] at this; exact this
  rw [hdiff]
  calc ‖((fderiv ℝ F d - fderiv ℝ F 0) (e 0)) • (e 0 : R2) +
        ((fderiv ℝ F d - fderiv ℝ F 0) (e 1)) • e 1‖
      ≤ ‖((fderiv ℝ F d - fderiv ℝ F 0) (e 0)) • (e 0 : R2)‖ +
        ‖((fderiv ℝ F d - fderiv ℝ F 0) (e 1)) • (e 1 : R2)‖ := norm_add_le _ _
    _ = |(fderiv ℝ F d - fderiv ℝ F 0) (e 0)| + |(fderiv ℝ F d - fderiv ℝ F 0) (e 1)| := by
        rw [norm_smul, norm_smul, he, he, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * ((G₀ + L * (2 * r)) * r) := by linarith [hcomp 0, hcomp 1, hΔ]
    _ ≤ 0.01 * T.pl.Aflat k := by
      nlinarith [hG0r, hLr, hr1, hr0.le, hL, hG₀, hA, mul_nonneg hL hr0.le]

/-- The conjugated shears of the older layers have bounded total effect: on every carried PDE
window, `(∑_{j < k} |conjFactor j · Omega j|) (w - t k) ≤ 3.98`. -/
theorem stage_conjOmega_older_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) *
        (w - T.pl.t k) ≤ 3.98 := by
  intro w hw hcar hpre u hu
  obtain ⟨hκ, hk, _, _, htks, htst, _, _, _, hlay, hσsum, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have hSC : Tower.StageCond T.pl T'.pl k u := (hcar u hu).1.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk) (show j ∈
      {l : ℕ | l ≤ k} from hjk) hij
  have hΩ := nbg_D_le_along_run_aux_Omega T T' k hk hκ u hSC hlay hti u ⟨hu.1, le_rfl⟩
  have hconj : ∀ j ≤ k, |T'.conjFactor j u| ≤ Real.exp 1e-7 := by
    intro j hj
    have h := ((hpre u hu).2.2.1 j hj).conj
    rw [abs_le]; constructor
    · linarith [Real.exp_pos (-1e-7 : ℝ), h.1]
    · exact h.2
  have hexp : Real.exp (1e-7 : ℝ) ≤ 1.001 := by cega
  have hσnn : ∀ j, 0 ≤ T'.pl.sigmaFlat j := fun j ↦ Real.sqrt_nonneg _
  have hsched := schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨_, hς1, _⟩ := hsched.2.2.2.2.2.2.2.2.2.2 k hk le_rfl
  have hlen : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2]
  have hlen0 : 0 ≤ w - T.pl.t k := by linarith [hw.1]
  have hsumσ : ∑ j ∈ Finset.range k, T'.pl.sigmaFlat j ≤
      (1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1) := by
    have : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
    rw [this, Finset.sum_range_succ]; linarith
  have hσk1 : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hterm : ∀ j ∈ Finset.range (k + 1), |T'.conjFactor j u * T'.pl.Omega j u| ≤
      3.31 * T'.pl.sigmaFlat j := by
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [abs_mul]
    calc |T'.conjFactor j u| * |T'.pl.Omega j u| ≤ 1.001 * (3.3 * T'.pl.sigmaFlat j) :=
          mul_le_mul ((hconj j hjk).trans hexp) (hΩ j hjk) (abs_nonneg _) (by norm_num)
      _ ≤ 3.31 * T'.pl.sigmaFlat j := by nlinarith [hσnn j]
  have hsum : ∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| ≤
      3.31 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1)) := by
    calc ∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|
        ≤ ∑ j ∈ Finset.range k, 3.31 * T'.pl.sigmaFlat j :=
          Finset.sum_le_sum fun j hj ↦
            hterm j (Finset.mem_range.2 ((Finset.mem_range.1 hj).trans (Nat.lt_succ_self k)))
      _ = 3.31 * (∑ j ∈ Finset.range k, T'.pl.sigmaFlat j) := by rw [Finset.mul_sum]
      _ ≤ 3.31 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1)) := by linarith
  have hσk1nn : 0 ≤ T.pl.sigmaFlat (k - 1) := Real.sqrt_nonneg _
  calc (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u|) * (w - T.pl.t k)
      ≤ (3.31 * ((1 + 1.1e-5) * T.pl.sigmaFlat (k - 1))) * T.pl.varsigma k :=
        mul_le_mul hsum hlen hlen0 (by positivity)
    _ = 3.31 * (1 + 1.1e-5) * (T.pl.sigmaFlat (k - 1) * T.pl.varsigma k) := by ring
    _ ≤ 3.31 * (1 + 1.1e-5) * 1.2 := by gcongr
    _ ≤ 3.98 := by norm_num

/-- The squared modulus of the complex number `v 0 + i v 1` is `‖v‖²`. -/
private theorem stage_fan_angle_ring_aux_normSq (v : R2) :
    Complex.normSq ((Complex.mk (v 0) (v 1))) = ‖v‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Complex.normSq_apply, Real.norm_eq_abs, sq]

/-- For nonzero `a`, `b` the cross product `⟨â, perp b̂⟩` is the sine of the angle from `b` to `a`,
written with `Complex.arg`. -/
private theorem stage_fan_angle_ring_aux_inner_sin (a b : R2) (ha : a ≠ 0) (hb : b ≠ 0) :
    inner ℝ (Tower.unitVec a) (Layer.perp (Tower.unitVec b)) =
      Real.sin (Complex.arg ((Complex.mk (a 0) (a 1)) *
        (starRingEnd ℂ) ((Complex.mk (b 0) (b 1))))) := by
  have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.2 ha
  have hnb : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  have hL : inner ℝ (Tower.unitVec a) (Layer.perp (Tower.unitVec b)) =
      (a 1 * b 0 - a 0 * b 1) / (‖a‖ * ‖b‖) := by
    simp only [Tower.unitVec, Layer.perp, e, inner_add_right, inner_smul_right, inner_smul_left,
        EuclideanSpace.inner_single_right,
      PiLp.smul_apply, smul_eq_mul, conj_trivial]
    field_simp
    ring
  set w : ℂ := (Complex.mk (a 0) (a 1)) * (starRingEnd ℂ) ((Complex.mk (b 0) (b 1))) with hw
  have hR : Real.sin (Complex.arg w) = w.im / ‖w‖ := Complex.sin_arg w
  have hwim : w.im = a 1 * b 0 - a 0 * b 1 := by
    simp [hw, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hwabs : ‖w‖ = ‖a‖ * ‖b‖ := by
    rw [hw, norm_mul, Complex.norm_conj]
    have h1 : ‖(Complex.mk (a 0) (a 1))‖ = ‖a‖ := by
      have h := stage_fan_angle_ring_aux_normSq a
      rw [Complex.normSq_eq_norm_sq] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    have h2 : ‖(Complex.mk (b 0) (b 1))‖ = ‖b‖ := by
      have h := stage_fan_angle_ring_aux_normSq b
      rw [Complex.normSq_eq_norm_sq] at h
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
    rw [h1, h2]
  rw [hL, hR, hwim, hwabs]

/-- The sine of the angle between `z j` and `z k` is the sine of the sum of the consecutive
angles. -/
private theorem stage_fan_angle_ring_aux_telescope (z : ℕ → ℂ) (hz : ∀ i, z i ≠ 0) (j k : ℕ)
    (hjk : j ≤ k) :
    Real.sin (Complex.arg (z j * (starRingEnd ℂ) (z k))) =
      Real.sin (∑ i ∈ Finset.Ico j k, Complex.arg (z i * (starRingEnd ℂ) (z (i + 1)))) := by
  set u : ℕ → ℂ := fun i ↦ (‖z i‖ : ℂ)⁻¹ * z i with hu
  have hnz : ∀ i, (‖z i‖ : ℝ) ≠ 0 := fun i ↦ norm_ne_zero_iff.2 (hz i)
  have hun : ∀ i, ‖u i‖ = 1 := by
    intro i; simp only [hu, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact inv_mul_cancel₀ (hnz i)
  have harg : ∀ i l, Complex.arg (u i * (starRingEnd ℂ) (u l)) =
      Complex.arg (z i * (starRingEnd ℂ) (z l)) := by
    intro i l
    have hpos : 0 < (‖z i‖)⁻¹ * (‖z l‖)⁻¹ :=
      mul_pos (inv_pos.2 (norm_pos_iff.2 (hz i))) (inv_pos.2 (norm_pos_iff.2 (hz l)))
    have : u i * (starRingEnd ℂ) (u l) =
        (((‖z i‖)⁻¹ * (‖z l‖)⁻¹ : ℝ) : ℂ) * (z i * (starRingEnd ℂ) (z l)) := by
      cas
    rw [this, Complex.arg_ofReal_mul hpos _]
  have hexp : ∀ w : ℂ, ‖w‖ = 1 → w = Complex.exp (Complex.arg w * Complex.I) := by
    intro w hw1
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw1] at h; simpa using h.symm
  have hunit : ∀ i l, ‖u i * (starRingEnd ℂ) (u l)‖ = 1 := by
    intro i l; rw [norm_mul, Complex.norm_conj, hun, hun, mul_one]
  have htel : ∀ n, u j * (starRingEnd ℂ) (u (j + n)) = ∏ i ∈ Finset.Ico j (j + n),
      (u i * (starRingEnd ℂ) (u (i + 1))) := by
    intro n
    induction n with
    | zero =>
      simp only [add_zero, Finset.Ico_self, Finset.prod_empty]
      have h1 : u j * (starRingEnd ℂ) (u j) = ((‖u j‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, hun]; norm_num
    | succ n ih =>
      rw [show j + (n + 1) = (j + n) + 1 by ring, Finset.prod_Ico_succ_top (by omega), ← ih]
      have h1 : (starRingEnd ℂ) (u (j + n)) * u (j + n) = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hun]; simp
      calc u j * (starRingEnd ℂ) (u (j + n + 1))
          = u j * ((starRingEnd ℂ) (u (j + n)) * u (j + n)) * (starRingEnd ℂ) (u (j + n + 1)) := by
            rw [h1, mul_one]
        _ = u j * (starRingEnd ℂ) (u (j + n)) *
            (u (j + n) * (starRingEnd ℂ) (u (j + n + 1))) := by ring
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hjk
  have hprod : u j * (starRingEnd ℂ) (u (j + n)) =
      Complex.exp ((∑ i ∈ Finset.Ico j (j + n),
        Complex.arg (z i * (starRingEnd ℂ) (z (i + 1))) : ℝ) * Complex.I) := by
    rw [htel n]
    rw [Finset.prod_congr rfl (fun i _ ↦ hexp _ (hunit i (i + 1)))]
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [harg]
  have hsinL : Real.sin (Complex.arg (z j * (starRingEnd ℂ) (z (j + n)))) =
      (u j * (starRingEnd ℂ) (u (j + n))).im := by
    rw [← harg j (j + n)]
    have h := Complex.sin_arg (u j * (starRingEnd ℂ) (u (j + n)))
    rw [hunit, div_one] at h
    exact h
  rw [hsinL, hprod, Complex.exp_ofReal_mul_I_im]

/-- A nonnegative sequence that shrinks by a factor at least `1055` at each step sums to at most
`(1055 / 1054) δ j`. -/
private theorem stage_fan_angle_ring_aux_geom (δ : ℕ → ℝ) (j : ℕ) :
    ∀ n : ℕ, (∀ i, j ≤ i → i ≤ j + n → 0 ≤ δ i) →
    (∀ i, j ≤ i → i < j + n → 1055 * δ (i + 1) ≤ δ i) →
      ∑ i ∈ Finset.Ico j (j + n + 1), δ i ≤ (1055 / 1054) * δ j := by
  intro n h0 hr
  have hdec : ∀ m ≤ n, δ (j + m) ≤ δ j * (1 / 1055) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 := hr (j + m) (by omega) (by omega)
      rw [show j + (m + 1) = j + m + 1 by ring]
      have : δ (j + m + 1) ≤ δ (j + m) / 1055 := by rw [le_div_iff₀ (by norm_num)]; linarith
      calc δ (j + m + 1) ≤ δ (j + m) / 1055 := this
        _ ≤ δ j * (1 / 1055) ^ m / 1055 := by gcongr
        _ = δ j * (1 / 1055) ^ (m + 1) := by ring
  have hδj : 0 ≤ δ j := h0 j le_rfl (by omega)
  calc ∑ i ∈ Finset.Ico j (j + n + 1), δ i = ∑ m ∈ Finset.range (n + 1), δ (j + m) := by
        rw [Finset.sum_Ico_eq_sum_range, show j + n + 1 - j = n + 1 by omega]
    _ ≤ ∑ m ∈ Finset.range (n + 1), δ j * (1 / 1055) ^ m := Finset.sum_le_sum fun m hm ↦
        hdec m (by simpa [Nat.lt_succ_iff] using hm)
    _ = δ j * ∑ m ∈ Finset.range (n + 1), (1 / 1055 : ℝ) ^ m := by rw [Finset.mul_sum]
    _ ≤ δ j * (1055 / 1054) := by
        refine mul_le_mul_of_nonneg_left ?_ hδj
        have h := geom_sum_Ico_le_of_lt_one (show (0 : ℝ) ≤ 1/1055 by norm_num)
            (show (1/1055 : ℝ) < 1 by norm_num) (m := 0) (n := n + 1)
        rw [← Finset.range_eq_Ico] at h
        refine h.trans ?_
        norm_num
    _ = (1055 / 1054) * δ j := by ring

/-- The older layers stay in a narrow fan around the parent: on every carried PDE window,
`|⟨unitVec (xi j u), perp (unitVec (xi k u))⟩| ≤ 0.7 psi0 (j + 1)` for every `j < k`. -/
theorem stage_fan_angle_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ u ∈ Icc (T.pl.t k) w, ∀ j, j < k →
        |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
            0.7 * T'.pl.psi0 (j + 1) := by
  intro w hw hcar _ u hu j hjk
  obtain ⟨hκ, _, _, _, _, _, _, _, _, hlay, -, -, _, _, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have hag := hrun.1.pl
  have hSC : Tower.StageCond T.pl T'.pl k u := (hcar u hu).1.1
  have hti : ∀ i ≤ k, T'.pl.t i ≤ u := fun i hi ↦ by
    rw [(hlay i hi).2.2.1]
    exact le_trans (hSR.t_mono.monotoneOn (show i ∈ {j : ℕ | j ≤ k} from hi) (show k ∈
        {j : ℕ | j ≤ k} from show k ≤ k from le_rfl) hi) hu.1
  have htIn : ∀ i ≤ k, T'.pl.tIn i ≤ u := fun i hi ↦ by
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0; change T'.pl.t 0 ≤ u; exact hti 0 (Nat.zero_le _)
    · change T'.pl.t (i - 1) ≤ u; exact hti (i - 1) (by omega)
  have hψpos : ∀ m, 1 ≤ m → m ≤ k → 0 < T'.pl.psi0 m := by
    intro m hm1 hmk
    have h :=
      ((schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state).1 m
          hm1 hmk).1
    have e : T'.pl.psi0 m = T.pl.psi0 m := by
      unfold Tower.TowerData.psi0; rw [(hag.params m hmk).1]
    rw [e]; exact h
  have hang : ∀ m, m + 1 ≤ k → 0 ≤ T'.pl.delta m u ∧
      T'.pl.delta m u ≤ 0.312 * T'.pl.psi0 (m + 1) := by
    intro m hm
    have hψ := hψpos (m + 1) (by omega) hm
    rcases Nat.lt_or_ge (m + 1) k with hlt | hge
    · have h := (hSC.1 m (by omega)).angle u ⟨htIn m (by omega), le_rfl⟩ (hti (m + 1) hm)
      exact ⟨le_trans (by positivity) h.1, h.2⟩
    · have h := (hSC.2.1 m (by omega)).angle u ⟨htIn m (by omega), le_rfl⟩ (hti (m + 1) hm)
      exact ⟨le_trans (by positivity) h.1, h.2⟩
  have hratio : ∀ m, m + 2 ≤ k → 1055 * T'.pl.delta (m + 1) u ≤ T'.pl.delta m u := by
    intro m hm
    have hW := hSC.1 m hm
    have hr := hW.ratio u ⟨htIn m (by omega), le_rfl⟩ (hti (m + 2) hm)
    have hρ : (1e10 : ℝ) ≤ T'.pl.rho (m + 1) := by
      have h := hSR.S7_rho (m + 1) (by omega) (by omega)
      unfold Tower.TowerData.rho at h ⊢
      rw [Nat.add_sub_cancel] at h ⊢
      rw [(hlay (m + 1) (by omega)).2.1, (hlay m (by omega)).2.1]; exact h
    have hcube : (1055 : ℝ) ≤ 0.49 * T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) := by
      have h1 : (2154 : ℝ) ≤ T'.pl.rho (m + 1) ^ (1 / 3 : ℝ) := by
        have e : (2154 : ℝ) = ((2154 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := by norm_num
        have h3 : (2154 : ℝ) ^ (3 : ℕ) ≤ T'.pl.rho (m + 1) := le_trans (by norm_num) hρ
        rw [e]
        exact Real.rpow_le_rpow (by positivity) h3 (by norm_num)
      linarith
    have hδ1 := (hang (m + 1) (by omega)).1
    rcases eq_or_lt_of_le hδ1 with h0 | hpos
    · rw [← h0, mul_zero]; exact (hang m (by omega)).1
    · have := (le_div_iff₀ hpos).1 (hcube.trans hr)
      linarith
  have hξne : ∀ i ≤ k, T'.pl.xiN i u ≠ 0 := by
    intro i hik
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hf : ‖frameE2 (T'.pl.ψ u)‖ = 1 := by
        have h5 := (Tower.WindowKit.child_sweep_band_aux_frame (frameE2 (T'.pl.ψ u))).2.2.2.2
        have h2 : ‖frameE2 (T'.pl.ψ u)‖ ^ 2 = 1 := by rw [h5]; simp [frameE2, e]
        nlinarith [norm_nonneg (frameE2 (T'.pl.ψ u))]
      intro h0
      unfold Tower.TowerData.xiN at h0
      rw [ite_eq_left rfl] at h0
      rw [h0, norm_zero] at hf
      exact zero_ne_one hf
    · have hA := ((hSC.2.2.1 i hpos hik).1.A_window u ⟨htIn i hik, le_rfl⟩ (hti i hik)).1
      have hAp : 0 < T'.pl.Agrad i u := lt_of_lt_of_le (by linarith [(hlay i hik).1]) hA
      intro h0
      unfold Tower.TowerData.Agrad Tower.TowerData.xi at hAp
      rw [h0, smul_zero, norm_zero, mul_zero] at hAp
      exact lt_irrefl _ hAp
  have hNpos : ∀ i, 0 < T'.pl.N i := fun i ↦ by
    unfold Tower.TowerData.N; split_ifs
    · exact T'.pl.base.N0_pos
    · exact Real.exp_pos _
  have hxine : ∀ i ≤ k, T'.pl.xi i u ≠ 0 := fun i hi ↦ by
    change T'.pl.N i • T'.pl.xiN i u ≠ 0; exact smul_ne_zero (hNpos i).ne' (hξne i hi)
  have hZ : ∀ i, (Complex.mk (T'.pl.xi i u 0) (T'.pl.xi i u 1)) =
      ((T'.pl.N i : ℝ) : ℂ) * T'.pl.zc i u := by
    intro i; apply Complex.ext <;> simp [Tower.TowerData.zc, Tower.TowerData.xi]
  have hzne : ∀ i, T'.pl.xiN i u ≠ 0 → T'.pl.zc i u ≠ 0 := by
    intro i hne h0
    apply hne
    have h1 : T'.pl.xiN i u 0 = 0 := by
      have := congrArg Complex.re h0; simpa [Tower.TowerData.zc] using this
    have h2 : T'.pl.xiN i u 1 = 0 := by
      have := congrArg Complex.im h0; simpa [Tower.TowerData.zc] using this
    ext q; fin_cases q <;> simp [h1, h2]
  have hid := stage_fan_angle_ring_aux_inner_sin (T'.pl.xi j u) (T'.pl.xi k u) (hxine j hjk.le)
      (hxine k le_rfl)
  have harg : Complex.arg ((Complex.mk (T'.pl.xi j u 0) (T'.pl.xi j u 1)) *
      (starRingEnd ℂ) (Complex.mk (T'.pl.xi k u 0) (T'.pl.xi k u 1))) =
      Complex.arg (T'.pl.zc j u * (starRingEnd ℂ) (T'.pl.zc k u)) := by
    rw [hZ j, hZ k, map_mul, Complex.conj_ofReal]
    have : ((T'.pl.N j : ℝ) : ℂ) * T'.pl.zc j u *
        (((T'.pl.N k : ℝ) : ℂ) * (starRingEnd ℂ) (T'.pl.zc k u)) =
        (((T'.pl.N j * T'.pl.N k : ℝ)) : ℂ) * (T'.pl.zc j u * (starRingEnd ℂ) (T'.pl.zc k u)) := by
          push_cast; ring
    rw [this, Complex.arg_ofReal_mul (mul_pos (hNpos j) (hNpos k)) _]
  classical
  set z : ℕ → ℂ := fun i ↦ if i ≤ k then T'.pl.zc i u else 1 with hzdef
  have hz' : ∀ i, z i ≠ 0 := by grind
  have htel := stage_fan_angle_ring_aux_telescope z hz' j k hjk.le
  have hzj : z j = T'.pl.zc j u := by simp [hzdef, hjk.le]
  have hzk : z k = T'.pl.zc k u := by simp [hzdef]
  have hsum : ∑ i ∈ Finset.Ico j k, Complex.arg (z i * (starRingEnd ℂ) (z (i + 1))) =
      ∑ i ∈ Finset.Ico j k, T'.pl.delta i u := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.1 hi
    simp only [hzdef, ite_eq_left (show i ≤ k by omega), ite_eq_left (show i + 1 ≤ k by omega)]
    rfl
  rw [hid, harg, ← hzj, ← hzk, htel, hsum]
  obtain ⟨n, hn⟩ : ∃ n, k = j + n + 1 := ⟨k - j - 1, by omega⟩
  have hgeom := stage_fan_angle_ring_aux_geom (fun i ↦ T'.pl.delta i u) j n
    (fun i _ hin ↦ (hang i (by omega)).1) (fun i _ hin ↦ hratio i (by omega))
  rw [← hn] at hgeom
  have hnn : 0 ≤ ∑ i ∈ Finset.Ico j k, T'.pl.delta i u :=
    Finset.sum_nonneg fun i hi ↦ (hang i (by have := (Finset.mem_Ico.1 hi).2; omega)).1
  have hδj := (hang j (by omega)).2
  have hψj := hψpos (j + 1) (by omega) (by omega)
  calc |Real.sin (∑ i ∈ Finset.Ico j k, T'.pl.delta i u)| ≤ |∑ i ∈ Finset.Ico j k,
        T'.pl.delta i u| := Real.abs_sin_le_abs
    _ = ∑ i ∈ Finset.Ico j k, T'.pl.delta i u := abs_of_nonneg hnn
    _ ≤ (1055 / 1054) * T'.pl.delta j u := hgeom
    _ ≤ (1055 / 1054) * (0.312 * T'.pl.psi0 (j + 1)) := by gcongr
    _ ≤ 0.7 * T'.pl.psi0 (j + 1) := by nlinarith

/-- The cross terms of the older shears are small: on every carried PDE window,
`(∑_{j < k} |conjFactor j · Omega j| · |sin angle (xi j, xi k)|) (w - t k) ≤ 1/4`. -/
theorem stage_crossAngle_sum_ring
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hera : t₁ - T.pl.t k ≤ T.pl.varsigma k) :
    ∀ w ∈ Icc (T.pl.t k) t₁,
      (∀ s ∈ Icc (T.pl.t k) w, StageCarried Cn T T' k s) →
      (∀ u ∈ Icc (T.pl.t k) w, StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧
        StageSizes (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k u ∧ StageJets Cε T' k u ∧
        Tower.StageH2 T'.pl k u) →
      ∀ u ∈ Icc (T.pl.t k) w, (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (w -
              T.pl.t k) ≤ 1 / 4 := by
  intro w hw hcar hpre u hu
  obtain ⟨hκ, hk, _, _, htks, htst, _, _, _, hlay, hσsum, -, _, hσpos, -, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ w hD hrun hw
  have hSR := hD.state.1
  have hag := hrun.1.pl
  have hSC : Tower.StageCond T.pl T'.pl k u := (hcar u hu).1.1
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk) (show j ∈
      {l : ℕ | l ≤ k} from hjk) hij
  have hΩ := nbg_D_le_along_run_aux_Omega T T' k hk hκ u hSC hlay hti u ⟨hu.1, le_rfl⟩
  have hconj : ∀ j ≤ k, |T'.conjFactor j u| ≤ Real.exp 1e-7 := by
    intro j hj
    have h := ((hpre u hu).2.2.1 j hj).conj
    rw [abs_le]; constructor
    · linarith [Real.exp_pos (-1e-7 : ℝ), h.1]
    · exact h.2
  have hexp : Real.exp (1e-7 : ℝ) ≤ 1.001 := by cega
  have hfan := stage_fan_angle_ring K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun
    w hw hcar hpre u hu
  have hsched := schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  have hψ : ∀ j, j + 1 ≤ k → 0 < T'.pl.psi0 (j + 1) ∧ T'.pl.psi0 (j + 1) ≤ 0.0069 := by
    intro j hj
    have h := hsched.1 (j + 1) (by omega) hj
    have e : T'.pl.psi0 (j + 1) = T.pl.psi0 (j + 1) := by
      unfold Tower.TowerData.psi0; rw [(hag.params (j + 1) hj).1]
    rw [e]; exact ⟨h.1, h.2.1⟩
  obtain ⟨_, hς1, -⟩ := hsched.2.2.2.2.2.2.2.2.2.2 k hk le_rfl
  have hlen : w - T.pl.t k ≤ T.pl.varsigma k := by linarith [hw.2]
  have hlen0 : 0 ≤ w - T.pl.t k := by linarith [hw.1]
  have hσnn : ∀ j, 0 ≤ T'.pl.sigmaFlat j := fun j ↦ Real.sqrt_nonneg _
  have hsumσ : ∑ j ∈ Finset.range k, T'.pl.sigmaFlat j ≤
      (1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1) := by
    have : Finset.range k = Finset.range (k - 1 + 1) := by rw [Nat.sub_add_cancel hk]
    rw [this, Finset.sum_range_succ]; linarith
  have hσk1 : T'.pl.sigmaFlat (k - 1) = T.pl.sigmaFlat (k - 1) := (hlay (k - 1) (by omega)).2.2.2.1
  have hterm : ∀ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
      |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
          0.016 * T'.pl.sigmaFlat j := by
    intro j hj
    have hjk := Finset.mem_range.1 hj
    have h1 : |T'.conjFactor j u * T'.pl.Omega j u| ≤ 1.001 * (3.3 * T'.pl.sigmaFlat j) := by
      rw [abs_mul]
      exact mul_le_mul ((hconj j hjk.le).trans hexp) (hΩ j hjk.le) (abs_nonneg _) (by norm_num)
    have h2 : |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
        0.7 * 0.0069 :=
      (hfan j hjk).trans (mul_le_mul_of_nonneg_left (hψ j hjk).2 (by norm_num))
    calc _ ≤ (1.001 * (3.3 * T'.pl.sigmaFlat j)) * (0.7 * 0.0069) := mul_le_mul h1 h2 (abs_nonneg _)
          (by nlinarith [hσnn j])
      _ ≤ 0.016 * T'.pl.sigmaFlat j := by nlinarith [hσnn j]
  calc (∑ j ∈ Finset.range k, |T'.conjFactor j u * T'.pl.Omega j u| *
          |inner ℝ (Tower.unitVec (T'.pl.xi j u)) (perp (Tower.unitVec (T'.pl.xi k u)))|) * (w -
              T.pl.t k)
      ≤ (∑ j ∈ Finset.range k, 0.016 * T'.pl.sigmaFlat j) * (w - T.pl.t k) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum hterm) hlen0
    _ = 0.016 * (∑ j ∈ Finset.range k, T'.pl.sigmaFlat j) * (w - T.pl.t k) := by rw [Finset.mul_sum]
    _ ≤ 0.016 * ((1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1)) * T.pl.varsigma k := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsumσ (by norm_num)) hlen hlen0
        have := hσnn (k - 1); positivity
    _ = 0.016 * (1 + 1.1e-5) * (T.pl.sigmaFlat (k - 1) * T.pl.varsigma k) := by rw [hσk1]; ring
    _ ≤ 0.016 * (1 + 1.1e-5) * 1.2 := by apply mul_le_mul_of_nonneg_left hς1; norm_num
    _ ≤ 1 / 4 := by norm_num

end Chain

/-- Products of diagonal maps: `diag(1, a) ∘ diag(1, c) = diag(1, ac)`. -/
theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_mul (a c : ℝ) :
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (a • e 1)).comp
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (c • e 1))
    = (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((a * c) • e 1) := by
  ext v i
  fin_cases i <;> simp [e, mul_assoc, mul_comm]

/-- `diag(1, 1)` is the identity. -/
theorem base_stepFacts_aux_kin_ring_s_pot_4_aux_diag_one :
    ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight ((1 : ℝ) • e 1))
    = ContinuousLinearMap.id ℝ R2 := by
  ext v i
  fin_cases i <;> simp [e]

end Tower
end EulerBlowup.Ring
