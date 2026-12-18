/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import Mathlib.Analysis.Complex.ExponentialBounds

public import EulerBlowup.StageStep.NextStage.Burnin
import CAS.CEGA
import EulerBlowup.StageStep.NextStage.CentreRows.GrowingNode
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates

/-!
# The steering angle of the new layer and the manoeuvre schedule

The steering angle of layer `k + 1` is positive, at most `1 / 800` and at most the gauge of the
layer (`psi0_succ_bounds`, `psi0_next_facts`). The schedule lemmas of the manoeuvre compare the
steering scales of consecutive stages and bound the amplitudes and the fan of angles of the older
layers.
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

/-- After the manoeuvre start of layer `k + 1`, the slow clock `slow k` of a tower with
`0 < varpiS k` is nonnegative and nondecreasing. -/
theorem manR_sched_aux_slow (T' : TowerData g κc Pr) (hϖ : 0 < T'.pl.varpiS k)
    (u v : ℝ) (hu : T'.pl.manStart (k + 1) ≤ u) (huv : u ≤ v) :
    0 ≤ T'.pl.slow k u ∧ T'.pl.slow k u ≤ T'.pl.slow k v := by
  exact Tower.chain_drive_classfacts_aux_slow T'.pl k hϖ u v hu huv

/-- Unit-vector facts of the manoeuvre on a stage window: all `N i` are positive, the wave vectors
`xi i t` and `xiN i t` of the layers `i ≤ k` are nonzero, `unitVec (xi i t)` has length 1 and
components `(-sin τ, cos τ)` for the tilt `τ = tauTilt i t`, and its squared distance to `e 1` is at
most `τ²`. -/
theorem manR_sched_aux_units
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (t : ℝ) (htI : t ∈ Icc (T.pl.t k) ts) :
    (∀ i, 0 < T'.pl.N i) ∧ (∀ i ≤ k, T'.pl.xi i t ≠ 0) ∧ (∀ i ≤ k, T'.pl.xiN i t ≠ 0) ∧
    (∀ i ≤ k, ‖Tower.unitVec (T'.pl.xi i t)‖ = 1) ∧
    (∀ i ≤ k, (Tower.unitVec (T'.pl.xi i t)) 1 = Real.cos (T'.pl.tauTilt i t) ∧
      (Tower.unitVec (T'.pl.xi i t)) 0 = -Real.sin (T'.pl.tauTilt i t)) ∧
    (∀ i ≤ k, ‖Tower.unitVec (T'.pl.xi i t) - e 1‖ ^ 2 ≤ T'.pl.tauTilt i t ^ 2) := by
  obtain ⟨_, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hsumσ, -, hψk, hσpos, -, _⟩ :=
    chainR_drive_window_aux_consts (hD := hD) (hrun := hrun) (hts := hts)
  have hSR := hD.state.1
  obtain ⟨hag, -⟩ := hrun
  obtain ⟨hSCt, hPDEt, hSJt⟩ := hrec t htI
  have hk0 : k ≠ 0 := by omega
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  have htk_le : T'.pl.t k ≤ t := by rw [htk]; exact htI.1
  have hN : ∀ i, 0 < T'.pl.N i := by
    intro i; unfold Tower.TowerData.N; split_ifs
    · rw [hag.pl.base]; exact T.pl.base.N0_pos
    · exact Real.exp_pos _
  have hAgrad_pos : ∀ i ≤ k, 0 < T'.pl.Agrad i t := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      have hf : ∀ s, ‖Layer.frameE2 (T'.pl.ψ s)‖ = 1 := fun s ↦ by
        have h5 := (Tower.WindowKit.child_sweep_band_aux_frame (Layer.frameE2 (T'.pl.ψ s))).2.2.2.2
        have h2 : ‖Layer.frameE2 (T'.pl.ψ s)‖ ^ 2 = 1 := by rw [h5]; simp [Layer.frameE2, e]
        nlinarith [norm_nonneg (Layer.frameE2 (T'.pl.ψ s))]
      have : T'.pl.Agrad 0 t = T'.pl.Aflat 0 := by
        change T'.pl.Agrad 0 t = T'.pl.Agrad 0 (T'.pl.t 0)
        unfold Tower.TowerData.Agrad Tower.TowerData.Theta Tower.TowerData.xi Tower.TowerData.N
            Tower.TowerData.xiN
        simp [norm_smul, hf]
      rw [this]; exact (hlay 0 (by omega)).1
    · rcases eq_or_lt_of_le hi with hik | hik
      · subst hik
        have h := (hSCt.2.2.2.2.1 t ⟨htI.1, le_rfl⟩).1
        rw [le_div_iff₀ (hlay i le_rfl).1] at h
        exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hlay i le_rfl).1) h
      · have hIL := (hSCt.2.2.1 i hpos hik.le).1
        have hti : T'.pl.t i ≤ t := (hmono _ _ hik.le le_rfl).trans htk_le
        have htIn : T'.pl.tIn i ≤ t := by
          change T'.pl.t (i - 1) ≤ t; exact (hmono _ _ (by omega) le_rfl).trans htk_le
        have := (hIL.A_window t ⟨htIn, le_rfl⟩ hti).1
        linarith [(hlay i hik.le).1]
  have hxine : ∀ i ≤ k, T'.pl.xi i t ≠ 0 := by
    intro i hi hzero
    have h2 : T'.pl.Agrad i t = 0 := by
      unfold Tower.TowerData.Agrad; rw [hzero, norm_zero, mul_zero]
    linarith [hAgrad_pos i hi]
  have hxiNne : ∀ i ≤ k, T'.pl.xiN i t ≠ 0 := by
    intro i hi h; apply hxine i hi; unfold Tower.TowerData.xi; rw [h, smul_zero]
  have hunit : ∀ i ≤ k, ‖Tower.unitVec (T'.pl.xi i t)‖ = 1 := by
    intro i hi
    unfold Tower.unitVec
    rw [norm_smul, one_div, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hxine i hi))]
  have htrig : ∀ i ≤ k, (Tower.unitVec (T'.pl.xi i t)) 1 = Real.cos (T'.pl.tauTilt i t) ∧
      (Tower.unitVec (T'.pl.xi i t)) 0 = -Real.sin (T'.pl.tauTilt i t) := by
    intro i hi
    have htr := Tower.WindowKit.child_sweep_band_aux_trig
        (Tower.unitVec (T'.pl.xi i t)) (hunit i hi)
    have hc : 0 < T'.pl.N i / ‖T'.pl.xi i t‖ := div_pos (hN i) (norm_pos_iff.2 (hxine i hi))
    have hv : Tower.unitVec (T'.pl.xi i t) = (T'.pl.N i / ‖T'.pl.xi i t‖) • T'.pl.xiN i t := by
      unfold Tower.unitVec Tower.TowerData.xi; rw [smul_smul]; congr 1; field_simp
    have harg :
        Complex.arg ((⟨(Tower.unitVec (T'.pl.xi i t)) 0, (Tower.unitVec (T'.pl.xi i t)) 1⟩ : ℂ) *
        (starRingEnd ℂ) Complex.I) = T'.pl.tauTilt i t := by
      unfold Tower.TowerData.tauTilt Tower.TowerData.zc
      rw [hv]
      have hce :
          (⟨((T'.pl.N i / ‖T'.pl.xi i t‖) • T'.pl.xiN i t) 0,
            ((T'.pl.N i / ‖T'.pl.xi i t‖) • T'.pl.xiN i t) 1⟩ : ℂ) =
          ((T'.pl.N i / ‖T'.pl.xi i t‖ : ℝ) : ℂ) * (⟨T'.pl.xiN i t 0, T'.pl.xiN i t 1⟩ : ℂ) := by
        apply Complex.ext <;> simp
      rw [hce, mul_assoc]
      exact Complex.arg_ofReal_mul hc _
    rw [harg] at htr; exact htr
  have hdist : ∀ i ≤ k, ‖Tower.unitVec (T'.pl.xi i t) - e 1‖ ^ 2 ≤ T'.pl.tauTilt i t ^ 2 := by
    intro i hi
    rw [(Tower.chain_drive_classfacts_aux_perp (Tower.unitVec (T'.pl.xi i t))
        (Tower.unitVec (T'.pl.xi i t))).2.2.1 (hunit i hi),
      (htrig i hi).1]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := T'.pl.tauTilt i t)]
  exact ⟨hN, hxine, hxiNne, hunit, htrig, hdist⟩

/-- Size facts of the schedule along a stage window: the steering prefactors lie in `[0, 0.3182]`,
the amplitudes satisfy `frakA i ≥ 10⁵`, `sigmaFlat i = √(frakA i)` and
`frakA i ≥ 10¹⁰ frakA (i - 1)`, the older steering angles are at most `0.0069`, and the sum of
`frakA i ^ (-1/6)` over `i ≤ k` is at most `0.151`. After the manoeuvre start the new angle
`psi0 (k + 1)` is in `(0, 10⁻³]` with the matching bounds against `sigmaFlat k`. -/
theorem manR_sched_aux_sizes0
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k) :
    (∀ m, m ≤ k + 1 → 0 ≤ T.pl.steerSched m ∧ T.pl.steerSched m ≤ 0.3182) ∧
    (∀ i, i ≤ k → (1e5 : ℝ) ≤ T.pl.frakA i ∧ T'.pl.sigmaFlat i = Real.sqrt (T.pl.frakA i) ∧
      (1 ≤ i → (1e10 : ℝ) * T.pl.frakA (i - 1) ≤ T.pl.frakA i)) ∧
    (∀ i, i < k → 0 < T'.pl.psi0 (i + 1) ∧ T'.pl.psi0 (i + 1) ≤ 0.0069 ∧
      T'.pl.sigmaFlat i * T'.pl.psi0 (i + 1) ^ 2 ≤ 0.1014 * T.pl.frakA i ^ (-(1 / 6 : ℝ))) ∧
    (T'.pl.manStart (k + 1) ≤ ts → 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1e-3 ∧
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) * T'.pl.psi0 (k + 1) ^ 2 ≤
        0.1085 * T.pl.frakA k ^ (-(1 / 6 : ℝ)) ∧
      Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤ 1.07 * T'.pl.sigmaFlat k) ∧
    (∑ i ∈ Finset.range (k + 1), T.pl.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
  obtain ⟨hκ, hk, _, ht0D, _, _, _, _, _, hagree, hlay2, -, -, -, hψ0, hsteer, -⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun ts hts
  refine Tower.steer_frakA_sizes_of_stage T.pl T'.pl k ts hk hD.state.1.toStateCore
    (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state).1
    (fun i hi ↦ (hagree i hi).2.2.2.1) ⟨(hlay2 k le_rfl).1, (hagree k le_rfl).2.2.1⟩
    (fun i hi ↦ (hlay2 (i + 1) (by omega)).2.2) hψ0 (fun hms ↦
      ⟨((hrec (T'.pl.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.pl.manStart (k + 1))
        ⟨ht0D.le, le_rfl⟩, ?_⟩)
  have hpin : (T'.pl.P (k + 1)).aPrev = κc * T'.pl.Agrad k (T'.pl.manStart (k + 1)) := by
    rw [hrun.2.2.2.2.2.2.2.1, haman hms]; rfl
  change (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
  rw [hsteer, hpin]

/-- The weighted jet errors of the older layers are small along a stage window:
`∑_{i < k} epsJRing Cε i · sigmaFlat i ≤ 5·10⁻⁶`. -/
theorem manR_sched_aux_err0
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k) :
    ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i ≤ 5e-6 := by
  obtain ⟨_, hk, _, _, _, _, _, _, _, hagree, hlay2, -, -, hψk, _, _, -⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun ts hts
  obtain ⟨hθb, hfrak, _, -, hsum⟩ := manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts)
    (hrec := hrec) (haman := haman)
  have hepsJ : ∀ i, 1 ≤ i → i ≤ k → T'.epsJRing Cε i = T.pl.epsJ Cε i := by
    intro i hi1 hi
    rw [K0i_epsJRing_succ T' Cε i hi1]
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), (hlay2 i hi).2.1]
  have heps0 : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
    unfold TowerData.epsJRing TowerData.gaugeL TowerData.betaL
    rw [ite_eq_left rfl, ite_eq_left rfl, (hagree 1 hk).2.1, (hlay2 1 hk).2.1]
  obtain ⟨hab1, _⟩ := hD.abs10
  have hεb : ∀ i < k, T'.epsJRing Cε i ≤ 2.7e-4 * T.pl.psi0Sched (i + 1) ^ 2 := by
    intro i hi
    have he : Real.exp (-0.05) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have he0 : 0 < Real.exp (-0.05) := Real.exp_pos _
    have hsq : (Real.exp (-0.05) * T.pl.psi0Sched (i + 1)) ^ 2 ≤ T.pl.psi0Sched (i + 1) ^ 2 := by
      rw [mul_pow]; nlinarith [pow_le_one₀ he0.le he (n := 2), sq_nonneg (T.pl.psi0Sched (i + 1))]
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      rw [heps0]
      obtain ⟨-, -, h3⟩ := hD.eps0
      refine h3.trans ?_
      nlinarith
    · rw [hepsJ i hpos hi.le]
      obtain ⟨-, hε⟩ := hab1 i (by omega)
      refine hε.trans ?_
      nlinarith
  have hεσ : ∀ i < k, T'.epsJRing Cε i * T'.pl.sigmaFlat i ≤
      2.74e-5 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by
    intro i hi
    obtain ⟨ha5, hσ, -⟩ := hfrak i hi.le
    have hSched : T.pl.psi0Sched (i + 1) = T.pl.steerSched (i + 1) * T.pl.frakA i ^
        (-(1 / 3 : ℝ)) := by
      rfl
    have ha0 : 0 < T.pl.frakA i := by linarith
    have hkey : Real.sqrt (T.pl.frakA i) * (T.pl.frakA i ^ (-(1 / 3 : ℝ))) ^ 2 =
        T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ha0.le, ← Real.rpow_add ha0]
      norm_num
    have hθ2 : T.pl.steerSched (i + 1) ^ 2 ≤ 0.1013 := by
      have := hθb (i + 1) (by omega); nlinarith
    have hprod : T'.pl.sigmaFlat i * T.pl.psi0Sched (i + 1) ^ 2 ≤
        0.1013 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by
      rw [hσ, hSched, mul_pow, show Real.sqrt (T.pl.frakA i) *
          (T.pl.steerSched (i + 1) ^ 2 * (T.pl.frakA i ^ (-(1 / 3 : ℝ))) ^ 2)
        = T.pl.steerSched (i + 1) ^ 2 *
          (Real.sqrt (T.pl.frakA i) * (T.pl.frakA i ^ (-(1 / 3 : ℝ))) ^ 2) by ring, hkey]
      exact mul_le_mul_of_nonneg_right hθ2 (Real.rpow_nonneg ha0.le _)
    have hσ0 : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
    calc T'.epsJRing Cε i * T'.pl.sigmaFlat i ≤ (2.7e-4 * T.pl.psi0Sched (i + 1) ^ 2) *
          T'.pl.sigmaFlat i :=
          mul_le_mul_of_nonneg_right (hεb i hi) hσ0
      _ = 2.7e-4 * (T'.pl.sigmaFlat i * T.pl.psi0Sched (i + 1) ^ 2) := by ring
      _ ≤ 2.7e-4 * (0.1013 * T.pl.frakA i ^ (-(1 / 6 : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
      _ ≤ 2.74e-5 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by
        nlinarith [Real.rpow_nonneg ha0.le (-(1 / 6 : ℝ))]
  have ha6 : ∀ i ≤ k, 0 ≤ T.pl.frakA i ^ (-(1 / 6 : ℝ)) := fun i hi ↦
    Real.rpow_nonneg (by linarith [(hfrak i hi).1]) _
  have hsumk : (∑ i ∈ Finset.range k, T.pl.frakA i ^ (-(1 / 6 : ℝ))) ≤ 0.151 := by
    refine le_trans ?_ hsum
    rw [Finset.sum_range_succ]
    linarith [ha6 k le_rfl]
  calc ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i
      ≤ ∑ i ∈ Finset.range k, 2.74e-5 * T.pl.frakA i ^ (-(1 / 6 : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ hεσ i (Finset.mem_range.1 hi)
    _ = 2.74e-5 * ∑ i ∈ Finset.range k, T.pl.frakA i ^ (-(1 / 6 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ 2.74e-5 * 0.151 := mul_le_mul_of_nonneg_left hsumk (by norm_num)
    _ ≤ 5e-6 := by norm_num

/-- The amplitude schedule under the stage hypotheses: `frakA 0 = 10⁵`, `frakA n ≥ 10⁵`, each ratio
`rho n ≥ 2.8·10²³` with `frakA n = frakA (n - 1) · rho n`, and `frakA 1 ≥ 2.8·10²⁸`. The steering
scale `steerSched m · frakA (m - 1) ^ (1/6)` of stage 1 is at most `1.2365·10⁻⁴` times that of stage
2, and each later one is at most `1.9·10⁻¹²` times the next. -/
theorem manR_sched_aux_sched
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    T.pl.frakA 0 = 1e5 ∧
    (∀ n, n ≤ k → (1e5 : ℝ) ≤ T.pl.frakA n) ∧
    (∀ n, 1 ≤ n → n ≤ k → (2.8e23 : ℝ) ≤ T.pl.rho n ∧
      T.pl.frakA n = T.pl.frakA (n - 1) * T.pl.rho n) ∧
    (2.8e28 : ℝ) ≤ T.pl.frakA 1 ∧
    T.pl.steerSched 1 * T.pl.frakA 0 ^ (1 / 6 : ℝ) ≤
      1.2365e-4 * (T.pl.steerSched 2 * T.pl.frakA 1 ^ (1 / 6 : ℝ)) ∧
    (∀ m, 2 ≤ m → m ≤ k →
      T.pl.steerSched m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ) ≤
        1.9e-12 * (T.pl.steerSched (m + 1) * T.pl.frakA m ^ (1 / 6 : ℝ))) :=
  Tower.frakA_steerSched_growth T.pl k hD.state.1.Aflat_pos
    (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T
      Cn k hD.state).2.2.2.2.2.2.2.2.2.1
    hD.base.normalisation hD.hk

/-- The steering scale of layer `k + 1` is large: `steerSched (k + 1) · frakA k ^ (1/6)` is at least
`17000`, at least `9·10¹⁵` once `k ≥ 2`, and `√(frakA (k - 1)) ≤ 1.8904·10⁻¹² √(frakA k)`. -/
theorem manR_sched_aux_Vk
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    (17000 : ℝ) ≤ T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) ∧
    (2 ≤ k → (9e15 : ℝ) ≤ T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.sqrt (T.pl.frakA (k - 1)) ≤ 1.8904e-12 * Real.sqrt (T.pl.frakA k) :=
  Tower.steerSched_scale_bounds T.pl k hD.state.1.Aflat_pos
    (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T
      Cn k hD.state).2.2.2.2.2.2.2.2.2.1
    hD.base.normalisation hD.hk

/-- The frequency of layer `k` is huge: `log (N k) ≥ 316` and `N k ^ (-1/2) ≤ 10⁻¹⁵`. -/
theorem manR_sched_aux_Nk
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext) :
    (316 : ℝ) ≤ Real.log (T.pl.N k) ∧ T.pl.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 :=
  Tower.log_N_ge_of_stateCore T.pl k hD.hk hD.state.1.toStateCore hD.basesmall.2.2.1
    hD.base.normalisation

/-- Links the actual steering products to the schedule after the manoeuvre start: for each layer
`sigmaFlat (m - 1) · psi0 m` lies within factors `exp(4·10⁻⁷)` and `exp(-0.042)` of
`steerSched m · frakA (m - 1) ^ (1/6)`, the same holds for layer `k + 1`, `varpiS k` is at least
`exp(-5·10⁻⁷) psi0 (k + 1) sigmaFlat k`, and `sigmaFlat i = √(frakA i) > 0`. -/
theorem manR_sched_aux_link
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) :
    (∀ m, 1 ≤ m → m ≤ k →
      T'.pl.sigmaFlat (m - 1) * T'.pl.psi0 m ≤
        Real.exp 4e-7 * (T.pl.steerSched m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) ∧
      Real.exp (-0.042) * (T.pl.steerSched m * T.pl.frakA (m - 1) ^ (1 / 6 : ℝ)) ≤
        T'.pl.sigmaFlat (m - 1) * T'.pl.psi0 m) ∧
    Real.exp (-0.041) * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) ≤
      T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) ∧
    T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) ≤
      Real.exp 4e-7 * (T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ)) ∧
    Real.exp (-(5e-7 : ℝ)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ T'.pl.varpiS k ∧
    Real.sqrt (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ≤ Real.exp 0.0615 * T'.pl.sigmaFlat k ∧
    (0 < T'.pl.sigmaFlat k ∧ ∀ i, i ≤ k → T'.pl.sigmaFlat i = Real.sqrt (T.pl.frakA i) ∧
      0 < T'.pl.sigmaFlat i) := by
  obtain ⟨hκ, hk, _, ht0D, _, _, _, _, _, hlay, -⟩ :=
    chainR_drive_window_aux_consts (c := c) (T' := T') (t₁ := t₁) (ts := ts) (hD := hD)
      (hrun := hrun) (hts := hts)
  obtain ⟨hθb, hfrak, _, hnew, -⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁) (ts := ts)
      (hD := hD) (hrun := hrun)
    (hts := hts) (hrec := hrec) (haman := haman)
  obtain ⟨hsz1, -, -, -, -, -, -, -, -, hρ, -⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
  refine Tower.lever_bounds_of_stage T.pl T'.pl k hk hκ hD.state.1.Aflat_pos hρ
      hD.base.normalisation hsz1
    (hθb (k + 1) le_rfl).1 (fun i hi ↦ (hfrak i hi).2.1) ⟨(hlay k le_rfl).1, (hlay k le_rfl).2.1⟩
    (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2) (hnew hms).1
    ⟨((hrec (T'.pl.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.pl.manStart (k + 1))
      ⟨ht0D.le, le_rfl⟩, ?_⟩
  have hpin : (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k := by
    rw [hrun.2.2.2.2.2.2.2.1]; exact haman hms
  change (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
  rw [hrun.2.2.1, hpin]; rfl

/-- After the manoeuvre start the new angle satisfies `0 < psi0 (k + 1) ≤ 1.1·10⁻¹⁰`, the jet error
of layer `k` is in `[0, 2.7·10⁻⁴ psi0 (k + 1)²]`, and `psi0 (k + 1)` equals
`steerSched (k + 1) · (κc · Agrad k (manStart (k + 1))) ^ (-1/3)`. -/
theorem manR_sched_aux_link2
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) :
    (0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1.1e-10) ∧
    (0 ≤ T'.epsJRing Cε k ∧ T'.epsJRing Cε k ≤ 2.7e-4 * T'.pl.psi0 (k + 1) ^ 2) ∧
    T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * (κc * T'.pl.Agrad k (T'.pl.manStart (k + 1))) ^
      (-(1 / 3 : ℝ)) := by
  obtain ⟨hκ, hk, -, ht0D, -, -, -, -, -, hlay, -⟩ :=
    chainR_drive_window_aux_consts (c := c) (T' := T') (t₁ := t₁) (ts := ts) (hD := hD)
      (hrun := hrun) (hts := hts)
  obtain ⟨hθb, hfrak, -, hnew, -⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁) (ts := ts)
      (hD := hD) (hrun := hrun)
    (hts := hts) (hrec := hrec) (haman := haman)
  refine Tower.psi0_next_small_of_stage Cε T.pl T'.pl k _ hk hD.state.1.toStateCore
      hD.state.1.Aflat_pos
    (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k
      hD.state).2.2.2.2.2.2.2.2.2.1
    hD.base.normalisation (fun i hi ↦ (hfrak i hi).2.2) (hθb (k + 1) le_rfl).1
      ⟨(hlay k le_rfl).1, (hlay k le_rfl).2.1⟩
    (hnew hms).1
    ⟨((hrec (T'.pl.manStart (k + 1)) ⟨ht0D.le, hms⟩).1).2.2.2.2.1 (T'.pl.manStart (k + 1))
      ⟨ht0D.le, le_rfl⟩, ?_⟩
    hD.abs10 ?_
  · have hpin : (T'.pl.P (k + 1)).aPrev = T'.pl.frakAman k := by
      rw [hrun.2.2.2.2.2.2.2.1]; exact haman hms
    change (T'.pl.P (k + 1)).steer * (T'.pl.P (k + 1)).aPrev ^ (-(1 / 3 : ℝ)) = _
    rw [hrun.2.2.1, hpin]; rfl
  · rw [K0i_epsJRing_succ T' Cε k hk]
    unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega),
      (hrun.1.pl.params k le_rfl).1]

/-- Window bounds at each time `u` of a stage window: the rates `Omega i u` are at most `2.63` and
`3.3` times `sigmaFlat i`, the gradient amplitudes `Agrad i u` stay within `exp(0.123)` of the flat
amplitudes `Aflat i` (and above `exp(-10⁻⁶) Aflat k` for the top layer), `‖Glt k u‖` is bounded by
the dressed sum of the older `Agrad i u`, and the flat amplitudes are positive and geometric with
ratio at least `2.8·10²³`. -/
theorem manR_sched_aux_windows
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) ts) :
    (∀ i, i < k → |T'.pl.Omega i u| ≤ 2.63 * T'.pl.sigmaFlat i) ∧
    |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k ∧
    (Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k ≤ T'.pl.Agrad k u ∧
        T'.pl.Agrad k u ≤ Real.exp 0.123 * T'.pl.Aflat k) ∧
    (∀ i, i < k → 0 ≤ T'.pl.Agrad i u ∧ T'.pl.Agrad i u ≤ Real.exp 0.123 * T'.pl.Aflat i) ∧
    ‖T'.pl.Glt k u‖ ≤ ∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ∧
    (∑ i ∈ Finset.range k, T'.pl.Aflat i) ≤ (1 + 2e-10) * T'.pl.Aflat (k - 1) ∧
        2.8e23 * T'.pl.Aflat (k - 1) ≤ T'.pl.Aflat k ∧
    (∀ i, i ≤ k → 0 < T'.pl.Aflat i) := by
  obtain ⟨hκ, hk, _, _, _, _, _, _, _, hlay, -, -, _, -, _, _⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  obtain ⟨hSC, -, hSJ⟩ := hrec u hu
  obtain ⟨-, -, -, -, -, _, _⟩ := Tower.chain_drive_man_budget_aux_expnum
  have hti : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hj ↦ by
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hSR.t_mono (show i ∈ {i | i ≤ k} by change i ≤ k; omega)
          (show j ∈ {i | i ≤ k} from hj) h).le
  have ht' : ∀ i, i ≤ k → T'.pl.t i = T.pl.t i := fun i hi ↦ (hlay i hi).2.2.1
  have ht'le : ∀ i, i ≤ k → T'.pl.t i ≤ u := fun i hi ↦ by
    rw [ht' i hi]; exact (hti i k hi le_rfl).trans hu.1
  have htIn'le : ∀ i, i ≤ k + 1 → ∀ v, T.pl.t (i - 1) ≤ v → T'.pl.tIn i ≤ v := fun i hi v hv ↦ by
    change T'.pl.t (i - 1) ≤ v; rw [ht' (i - 1) (by omega)]; exact hv
  have hgradw : ∀ i, i < k → ∀ v, T.pl.t i ≤ v → v ≤ u →
      Real.exp (-(1e-6 : ℝ)) ≤ T'.pl.Agrad i v / T'.pl.Aflat i ∧ T'.pl.Agrad i v / T'.pl.Aflat i ≤
        Real.exp 0.123 := by
    intro i hi v hv hvu
    have hmem : v ∈ Icc (T'.pl.tIn i) u :=
      ⟨htIn'le i (by omega) v ((hti (i - 1) i (by omega) (by omega)).trans hv), hvu⟩
    have hg : T'.pl.t i ≤ v := by rw [ht' i hi.le]; exact hv
    rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
    · exact (hSC.1 i hi2).grad v hmem hg
    · exact (hSC.2.1 i (by omega)).grad v hmem hg
  have hAf : ∀ i, i ≤ k → 0 < T'.pl.Aflat i := fun i hi ↦ (hlay i hi).1
  have hW1 : ∀ i, i < k → |T'.pl.Omega i u| ≤ 2.63 * T'.pl.sigmaFlat i := by
    intro i hi
    have hAfi := hAf i hi.le
    obtain ⟨-, hg2⟩ :=
      hgradw i hi (T'.pl.t (i + 1))
          (by rw [ht' (i + 1) (by omega)]; exact hti i (i + 1) (by omega) (by omega))
      (ht'le (i + 1) (by omega))
    rw [div_le_iff₀ hAfi] at hg2
    have hApos : 0 ≤ T'.pl.Agrad i (T'.pl.t (i + 1)) := by unfold Tower.TowerData.Agrad; positivity
    have hσS2 : T'.pl.sigmaS2 i ≤ Real.exp 0.0615 * T'.pl.sigmaFlat i := by
      unfold Tower.TowerData.sigmaS2 Tower.TowerData.sigmaFlat
      have h := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hg2 hκ.le)
      rw [show κc * (Real.exp 0.123 * T'.pl.Aflat i) =
          Real.exp 0.123 * (κc * T'.pl.Aflat i) by ring,
        Real.sqrt_mul (Real.exp_pos _).le, Real.sqrt_eq_rpow (Real.exp _), ← Real.exp_mul,
        show (0.123 : ℝ) * (1 / 2) = 0.0615 by norm_num] at h
      exact h
    have hσpos : 0 < T'.pl.sigmaS2 i := by
      unfold Tower.TowerData.sigmaS2
      refine Real.sqrt_pos.2 (mul_pos hκ ?_)
      obtain ⟨hg1, -⟩ :=
        hgradw i hi (T'.pl.t (i + 1))
            (by rw [ht' (i + 1) (by omega)]; exact hti i (i + 1) (by omega) (by omega))
        (ht'le (i + 1) (by omega))
      rw [le_div_iff₀ hAfi] at hg1
      exact lt_of_lt_of_le (by positivity) hg1
    have hcl : T'.pl.clock i u ∈ Icc (2.12 : ℝ) 2.467 := by
      have hmem : u ∈ Icc (T'.pl.tIn i) u :=
        ⟨htIn'le i (by omega) u ((hti (i - 1) k (by omega) le_rfl).trans hu.1), le_rfl⟩
      rcases Nat.lt_or_ge (i + 1) k with hi2 | hi1
      · exact (hSC.1 i hi2).clock u hmem (ht'le (i + 1) (by omega))
      · exact (hSC.2.1 i (by omega)).clock u hmem (ht'le (i + 1) (by omega))
    have heq : T'.pl.Omega i u = T'.pl.clock i u * T'.pl.sigmaS2 i := by
      unfold Tower.TowerData.clock; rw [div_mul_cancel₀ _ hσpos.ne']
    have hσf : 0 ≤ T'.pl.sigmaFlat i := Real.sqrt_nonneg _
    rw [heq, abs_mul, abs_of_pos hσpos, abs_of_nonneg (by linarith [hcl.1])]
    calc T'.pl.clock i u * T'.pl.sigmaS2 i ≤ 2.467 * (Real.exp 0.0615 * T'.pl.sigmaFlat i) :=
          mul_le_mul hcl.2 hσS2 hσpos.le (by norm_num)
      _ ≤ 2.63 * T'.pl.sigmaFlat i := by
          obtain ⟨-, -, -, he615, -⟩ := Tower.chain_drive_man_budget_aux_expnum
          nlinarith
  have hW2 : |T'.pl.Omega k u| ≤ 3.3 * T'.pl.sigmaFlat k :=
    (hSC.2.2.1 k hk le_rfl).1.Omega_le u
      ⟨htIn'le k (by omega) u ((hti (k - 1) k (by omega) le_rfl).trans hu.1), le_rfl⟩
      (ht'le k le_rfl)
  have hW3 : Real.exp (-(1e-6 : ℝ)) * T'.pl.Aflat k ≤ T'.pl.Agrad k u ∧
      T'.pl.Agrad k u ≤ Real.exp 0.123 * T'.pl.Aflat k := by
    obtain ⟨h1, h2⟩ := hSC.2.2.2.2.1 u ⟨hu.1, le_rfl⟩
    have hAfk := hAf k le_rfl
    rw [le_div_iff₀ hAfk] at h1; rw [div_le_iff₀ hAfk] at h2
    exact ⟨h1, h2⟩
  have hW4 : ∀ i, i < k → 0 ≤ T'.pl.Agrad i u ∧
      T'.pl.Agrad i u ≤ Real.exp 0.123 * T'.pl.Aflat i := by
    intro i hi
    obtain ⟨-, h2⟩ := hgradw i hi u ((hti i k hi.le le_rfl).trans hu.1) le_rfl
    rw [div_le_iff₀ (hAf i hi.le)] at h2
    exact ⟨by unfold Tower.TowerData.Agrad; positivity, h2⟩
  have hW5 : ‖T'.pl.Glt k u‖ ≤ ∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u := by
    have hJ : ∀ i, i ≤ k → SiteJetBoundsRing T' (T'.epsJRing Cε) i u := hSJ
    have hTh : (T'.pl.bg k u).Th u = fun x ↦ ∑ i ∈ Finset.range k, T'.pl.θL i u x := by
      funext x; change T'.pl.Thlt k (min u u) x = _; rw [min_self]; rfl
    have hdiff : ∀ i ∈ Finset.range k, DifferentiableAt ℝ (T'.pl.θL i u) 0 := fun i hi ↦
      (hJ i (Finset.mem_range.1 hi).le).diffθ
    have hpd : ∀ j : Fin 2, pd j (fun x ↦ ∑ i ∈ Finset.range k, T'.pl.θL i u x) 0 =
        ∑ i ∈ Finset.range k, pd j (T'.pl.θL i u) 0 := by
      intro j
      change fderiv ℝ (fun x ↦ ∑ i ∈ Finset.range k, T'.pl.θL i u x) 0 (e j) = _
      rw [fderiv_fun_sum hdiff, sum_apply]
      rfl
    have hG : T'.pl.Glt k u = ∑ i ∈ Finset.range k,
        ((pd 0 (T'.pl.θL i u) 0) • e 0 + (pd 1 (T'.pl.θL i u) 0) • e 1) := by
      unfold Tower.TowerData.Glt Layer.Background.G
      rw [hTh, hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
    rw [hG]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hik : i ≤ k := (Finset.mem_range.1 hi).le
    have h := (hJ i hik).theta
    have hA : T'.pl.Agrad i u = ‖T'.pl.Theta i u • T'.pl.xi i u‖ := by
      unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
    have hn := norm_sub_norm_le ((pd 0 (T'.pl.θL i u) 0) • e 0 + (pd 1 (T'.pl.θL i u) 0) • e 1)
        (T'.pl.Theta i u • T'.pl.xi i u)
    rw [← hA] at hn
    linarith
  obtain ⟨-, -, hρm, -, -, -⟩ := manR_sched_aux_sched (hD := hD)
  have hAfeq : ∀ i, i ≤ k → T'.pl.Aflat i = T.pl.Aflat i := fun i hi ↦ (hlay i hi).2.1
  have hApos : ∀ i, i ≤ k → 0 < T.pl.Aflat i := fun i hi ↦ by rw [← hAfeq i hi]; exact hAf i hi
  have hstep : ∀ n, 1 ≤ n → n ≤ k → 2.8e23 * T.pl.Aflat (n - 1) ≤ T.pl.Aflat n := by
    intro n hn1 hnk
    obtain ⟨hρ, hmul⟩ := hρm n hn1 hnk
    have h1 : κc * T.pl.Aflat n = κc * T.pl.Aflat (n - 1) * T.pl.rho n := hmul
    have h2 : T.pl.Aflat n = T.pl.Aflat (n - 1) * T.pl.rho n := by grind
    rw [h2]; nlinarith [hApos (n - 1) (by omega)]
  have htail : ∀ k', k' ≤ k → ∑ i ∈ Finset.range k', T.pl.Aflat i ≤ 2e-10 * T.pl.Aflat k' := by
    intro k' hk'
    induction k' with
    | zero => simp only [Finset.sum_range_zero]; have := hApos 0 (by omega); positivity
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := ih (by omega)
      have h2 := hstep (m + 1) (by omega) hk'
      rw [Nat.add_sub_cancel] at h2
      nlinarith [hApos m (by omega)]
  have hW6a : ∑ i ∈ Finset.range k, T'.pl.Aflat i ≤ (1 + 2e-10) * T'.pl.Aflat (k - 1) := by
    have hsplit : ∑ i ∈ Finset.range k, T'.pl.Aflat i =
        (∑ i ∈ Finset.range (k - 1), T'.pl.Aflat i) + T'.pl.Aflat (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [Finset.sum_range_succ]
    rw [hsplit, hAfeq (k - 1) (by omega)]
    have : ∑ i ∈ Finset.range (k - 1), T'.pl.Aflat i = ∑ i ∈ Finset.range (k - 1), T.pl.Aflat i :=
      Finset.sum_congr rfl fun i hi ↦ hAfeq i (by have := Finset.mem_range.1 hi; omega)
    rw [this]; linarith [htail (k - 1) (by omega)]
  have hW6b : 2.8e23 * T'.pl.Aflat (k - 1) ≤ T'.pl.Aflat k := by grind
  exact ⟨hW1, hW2, hW3, hW4, hW5, hW6a, hW6b, hAf⟩

/-- Consecutive unit wave vectors are close:
`‖unitVec (xi j t) - unitVec (xi (j + 1) t)‖ ≤ 0.312 · psi0 (j + 1)` for every `j < k` and every
time of the stage window. -/
theorem manR_sched_aux_fanstep
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (t : ℝ) (htI : t ∈ Icc (T.pl.t k) ts) :
    ∀ j < k, ‖Tower.unitVec (T'.pl.xi j t) - Tower.unitVec (T'.pl.xi (j + 1) t)‖ ^ 2 ≤
      (0.312 * T'.pl.psi0 (j + 1)) ^ 2 := by
  obtain ⟨_, _, htk, _, _, _, _, _, _, hlay, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨_, _, hold, _, _⟩ := manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman)
  have hSR := hD.state.1
  obtain ⟨hSCt, _, _⟩ := hrec t htI
  have hmono : ∀ i j, i ≤ j → j ≤ k → T'.pl.t i ≤ T'.pl.t j := by
    intro i j hij hjk
    rw [(hlay i (hij.trans hjk)).2.2.1, (hlay j hjk).2.2.1]
    exact hSR.t_mono.monotoneOn (show i ∈ {l : ℕ | l ≤ k} from show i ≤ k from hij.trans hjk)
      (show j ∈ {l : ℕ | l ≤ k} from show j ≤ k from hjk) hij
  have htk_le : T'.pl.t k ≤ t := by rw [htk]; exact htI.1
  obtain ⟨hN, _, hxiNne, hunit, _, _⟩ := manR_sched_aux_units (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (t := t) (htI := htI)
  have hcosδ : ∀ j < k, Real.cos (T'.pl.delta j t) =
      inner ℝ (Tower.unitVec (T'.pl.xi j t)) (Tower.unitVec (T'.pl.xi (j + 1) t)) := by
    intro j hj
    unfold Tower.TowerData.delta
    have hzne : ∀ i ≤ k, T'.pl.zc i t ≠ 0 := by
      intro i hi h
      apply hxiNne i hi
      unfold Tower.TowerData.zc at h
      have h0 := congrArg Complex.re h; have h1 :=
        congrArg Complex.im h; simp only [Fin.isValue, Complex.zero_re, Complex.zero_im] at h0 h1
      ext l; fin_cases l
      · exact h0
      · exact h1
    have hw : T'.pl.zc j t * (starRingEnd ℂ) (T'.pl.zc (j + 1) t) ≠ 0 :=
      mul_ne_zero (hzne j hj.le) (by rw [map_ne_zero]; exact hzne (j + 1) hj)
    rw [Complex.cos_arg hw, Complex.norm_mul, Complex.norm_conj]
    have hre : (T'.pl.zc j t * (starRingEnd ℂ) (T'.pl.zc (j + 1) t)).re =
        inner ℝ (T'.pl.xiN j t) (T'.pl.xiN (j + 1) t) := by
      unfold Tower.TowerData.zc; rw [BoussinesqBlowup.inner_coord]; simp [Complex.mul_re]
    have hnz : ∀ i, ‖T'.pl.zc i t‖ = ‖T'.pl.xiN i t‖ := by
      intro i
      unfold Tower.TowerData.zc
      rw [Complex.norm_eq_sqrt_sq_add_sq, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hre, hnz, hnz]
    unfold Tower.unitVec Tower.TowerData.xi
    rw [inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (hN j), abs_of_pos (hN (j + 1))]
    simp only [conj_trivial]
    have hn0 := (norm_pos_iff.2 (hxiNne j hj.le)).ne'
    have hn1 := (norm_pos_iff.2 (hxiNne (j + 1) hj)).ne'
    have hN0 := (hN j).ne'; have hN1 := (hN (j + 1)).ne'
    field_simp
  have hfanb : ∀ j < k, ‖Tower.unitVec (T'.pl.xi j t) - Tower.unitVec (T'.pl.xi (j + 1) t)‖ ^ 2 ≤
      (0.312 * T'.pl.psi0 (j + 1)) ^ 2 := by
    intro j hj
    have hδ : 0 ≤ T'.pl.delta j t ∧ T'.pl.delta j t ≤ 0.312 * T'.pl.psi0 (j + 1) := by
      have hjt : T'.pl.t (j + 1) ≤ t := (hmono _ _ (by omega) le_rfl).trans htk_le
      have htInj : T'.pl.tIn j ≤ t := by
        change T'.pl.t (j - 1) ≤ t; exact (hmono _ _ (by omega) le_rfl).trans htk_le
      by_cases hj2 : j + 2 ≤ k
      · obtain ⟨h1, h2⟩ := (hSCt.1 j hj2).angle t ⟨htInj, le_rfl⟩ hjt
        have hp := (hold j hj).1; exact ⟨by nlinarith, h2⟩
      · have hjeq : j + 1 = k := by omega
        obtain ⟨h1, h2⟩ := (hSCt.2.1 j hjeq).angle t ⟨htInj, le_rfl⟩ hjt
        have hp := (hold j hj).1; exact ⟨by nlinarith, h2⟩
    have h :=
      (Tower.chain_drive_classfacts_aux_fan _ _ (hunit j hj.le)
          (hunit (j + 1) (by omega)) _ (hcosδ j hj)).2
    exact h.trans (pow_le_pow_left₀ hδ.1 hδ.2 2)
  exact hfanb

/-- Geometric sums of the steering angles after the manoeuvre start: the tail sums of `psi0 (j + 1)`
from `i` are at most `1.0005 psi0 (i + 1)`, and the weighted sums of `sigmaFlat i · psi0 (i + 1)`
are at most `1.31·10⁻⁴` and `1.00014` times `sigmaFlat (k - 1) · psi0 k`. -/
theorem manR_sched_aux_fanSum
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) :
    (∀ i, i < k → ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) ≤ 1.0005 * T'.pl.psi0 (i + 1)) ∧
    (∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i * T'.pl.psi0 (i + 1)) ≤
      1.31e-4 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) ∧
    (∑ i ∈ Finset.range k, T'.pl.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) ≤
      1.00014 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) := by
  obtain ⟨hκ, hk, -⟩ :=
    chainR_drive_window_aux_consts (c := c) (T' := T') (t₁ := t₁) (ts := ts) (hD := hD)
      (hrun := hrun) (hts := hts)
  obtain ⟨hθb, _, hψold, -, -⟩ := manR_sched_aux_sizes0 (c := c) (T' := T') (t₁ := t₁) (ts := ts)
      (hD := hD) (hrun := hrun)
    (hts := hts) (hrec := hrec) (haman := haman)
  obtain ⟨hbuilt, -, -, -, -, -, hσ⟩ := manR_sched_aux_link (c := c) (T' := T') (t₁ := t₁)
      (ts := ts) (hD := hD) (hrun := hrun)
    (hts := hts) (hrec := hrec) (haman := haman) (hms := hms)
  obtain ⟨hsz1, hsz2, hsz3, -, -, -, -, -, -, hρ, -⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
  exact Tower.psi0_fan_sums_of_schedule T.pl T'.pl k hk hD.state.1.Aflat_pos hD.base.normalisation
      hsz1 hsz2 hsz3 hρ
    (fun m hm ↦ (hθb m hm).1) (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2) (fun i hi ↦ (hψold i hi).1)
    (fun i hi ↦ (hσ i hi).2) hbuilt

/-- After the manoeuvre start the layer below is negligible against the new steering:
`Aflat (k - 1) ≤ 3.6·10⁻¹⁴ Aflat k psi0 (k + 1)` and
`sigmaFlat (k - 1) ≤ 0.02 sigmaFlat k psi0 (k + 1)`. -/
theorem manR_sched_aux_rho
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) :
    T'.pl.Aflat (k - 1) ≤ 3.6e-14 * T'.pl.Aflat k * T'.pl.psi0 (k + 1) ∧
    T'.pl.sigmaFlat (k - 1) ≤ 0.02 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) := by
  obtain ⟨-, hk, -, -, -, -, -, -, -, hlay, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨-, hlev_lo, -, -, -, hσkpos, hσ⟩ :=
    manR_sched_aux_link (hD := hD) (hrun := hrun) (hts := hts)
    (hrec := hrec) (haman := haman) (hms := hms)
  exact Tower.aflat_prev_small_of_lever T.pl T'.pl k hk hD.state.1.Aflat_pos
    (schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T
      Cn k hD.state).2.2.2.2.2.2.2.2.2.1
    hD.base.normalisation (fun i hi ↦ ⟨(hlay i hi).1, (hlay i hi).2.1⟩)
      (fun i hi ↦ (hσ i hi).1) hσkpos hlev_lo

/-- If the tilt of layer `k` vanishes before the manoeuvre start and stays below `π / 2` in absolute
value after it, then `|tauTilt k u| < π / 2` on the whole window. -/
theorem manR_sched_aux_tilt
    (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2)) :
    ∀ u ∈ Icc (T.pl.t k) ts, |T'.pl.tauTilt k u| < Real.pi / 2 := by grind

/-- The fan of angles after the manoeuvre start: the wave vectors of layers `i ≤ k` are nonzero with
angles `phiAng i u ∈ (0, π)`, consecutive angle gaps `delta j u` lie in
`[0.1538, 0.312] · psi0 (j + 1)`, the top angle is the smallest and within `π / 2` of the others,
the older rates `Omega i u` are nonnegative, and the steering angles sum to at most `0.007`. -/
theorem manR_sched_aux_fan
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) ts) :
    (∀ i, i ≤ k → T'.pl.xiN i u ≠ 0 ∧ T'.pl.xi i u ≠ 0 ∧ T'.pl.phiAng i u ∈ Ioo 0 Real.pi) ∧
    (∀ j, j < k → T'.pl.delta j u = T'.pl.phiAng j u - T'.pl.phiAng (j + 1) u ∧
      T'.pl.delta j u ∈ Icc (0.1538 * T'.pl.psi0 (j + 1)) (0.312 * T'.pl.psi0 (j + 1))) ∧
    (∀ i, i < k → T'.pl.phiAng k u ≤ T'.pl.phiAng i u ∧ T'.pl.phiAng i u - T'.pl.phiAng k u ≤
      Real.pi / 2 ∧ 0 ≤ T'.pl.Omega i u) ∧
    (∀ i, i < k → 0 < T'.pl.psi0 (i + 1) ∧ T'.pl.psi0 (i + 1) ≤ 0.0069) ∧
    (∑ j ∈ Finset.range k, T'.pl.psi0 (j + 1)) ≤ 0.007 := by
  obtain ⟨hκ, -, _, _, _, _, _, _, _, hlay, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨-, -, hψold, -⟩ :=
    manR_sched_aux_sizes0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman
  obtain ⟨_, hxi, hxiN, -, -, -⟩ :=
    manR_sched_aux_units K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman u hu
  obtain ⟨hscal1, hscal2, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
  obtain ⟨hsz1, hsz2, hsz3, -⟩ :=
    schedule_sizes_ring (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k hD.state
  exact Tower.angle_fan_of_stage T.pl T'.pl k u hD.state.1.toStateCore (fun i hi ↦
      ⟨(hlay i hi).1, (hlay i hi).2.2.1⟩)
    hu.1 (hrec u hu).1 hxi hxiN hψold hsz1 hsz2 hsz3 (fun m hm ↦ (hscal1 m hm).2.2.2.2.2.2.2.2)
    (fun m hm ↦ (hscal2 m hm).2)
    (manR_sched_aux_tilt T k T' t₁ ts hts hms hexc u hu)

/-- Inner-product geometry of the fan used by the manoeuvre budget: for `i < k` the component of
`unitVec (xi i u)` across `unitVec (xi k u)` and `sin (phiAng i u - phiAng k u)` are at most
`0.312 ∑_{i ≤ j < k} psi0 (j + 1)`, and the angle difference is nonnegative. -/
theorem manR_sched_aux_geom
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ ts : ℝ)
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2)) (u : ℝ) (hu :
        u ∈ Icc (T.pl.t k) ts) :
    ∀ i, i < k →
      |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
          0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) ∧
      |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u))| ≤ 1 ∧
      Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u) ≤ 0.312 * ∑ j ∈ Finset.Ico i k,
          T'.pl.psi0 (j + 1) ∧
      0 ≤ T'.pl.phiAng i u - T'.pl.phiAng k u := by
  obtain ⟨-, -, -, hnorm, -, -⟩ := manR_sched_aux_units (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (t := u) (htI := hu)
  have hstep := manR_sched_aux_fanstep (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman) (t := u) (htI := hu)
  obtain ⟨-, hδ, hord, hψb, -⟩ := manR_sched_aux_fan (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hu)
  intro i hi
  have hchord : ∀ j, j < k → ‖Tower.unitVec (T'.pl.xi j u) - Tower.unitVec (T'.pl.xi (j + 1) u)‖ ≤
      0.312 * T'.pl.psi0 (j + 1) := by
    intro j hj
    have hp : 0 ≤ 0.312 * T'.pl.psi0 (j + 1) := by have := (hψb j hj).1; positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hp two_ne_zero).1 (hstep j hj)
  have hpoly : ∀ n, i ≤ n → n ≤ k → ‖Tower.unitVec (T'.pl.xi i u) - Tower.unitVec (T'.pl.xi n u)‖ ≤
      ∑ j ∈ Finset.Ico i n, 0.312 * T'.pl.psi0 (j + 1) := by
    intro n hin hnk
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      rw [Finset.sum_Ico_succ_top him]
      calc ‖Tower.unitVec (T'.pl.xi i u) - Tower.unitVec (T'.pl.xi (m + 1) u)‖
          ≤ ‖Tower.unitVec (T'.pl.xi i u) - Tower.unitVec (T'.pl.xi m u)‖ +
            ‖Tower.unitVec (T'.pl.xi m u) -
            Tower.unitVec (T'.pl.xi (m + 1) u)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add (ih (by omega)) (hchord m (by omega))
  have hE : ‖Tower.unitVec (T'.pl.xi i u) - Tower.unitVec (T'.pl.xi k u)‖ ≤
      0.312 * ∑ j ∈ Finset.Ico i k,
      T'.pl.psi0 (j + 1) := by
    rw [Finset.mul_sum]; exact hpoly k hi.le le_rfl
  have huk : ‖Tower.unitVec (T'.pl.xi k u)‖ = 1 := hnorm k le_rfl
  have hui : ‖Tower.unitVec (T'.pl.xi i u)‖ = 1 := hnorm i hi.le
  have htel : ∀ n, i ≤ n → n ≤ k → T'.pl.phiAng i u - T'.pl.phiAng n u ≤ ∑ j ∈ Finset.Ico i n,
      0.312 * T'.pl.psi0 (j + 1) := by
    intro n hin hnk
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ m him ih =>
      rw [Finset.sum_Ico_succ_top him]
      have h1 := ih (by omega)
      have h2 := hδ m (by omega)
      have h3 := h2.2.2
      rw [h2.1] at h3
      linarith
  have hx0 : 0 ≤ T'.pl.phiAng i u - T'.pl.phiAng k u := by have := (hord i hi).1; linarith
  have hxE : T'.pl.phiAng i u - T'.pl.phiAng k u ≤ 0.312 * ∑ j ∈ Finset.Ico i k,
      T'.pl.psi0 (j + 1) := by
    rw [Finset.mul_sum]; exact htel k hi.le le_rfl
  refine ⟨?_, ?_, (Real.sin_le hx0).trans hxE, hx0⟩
  · have h :=
      (Tower.chain_drive_classfacts_aux_perp (Tower.unitVec (T'.pl.xi i u))
          (Tower.unitVec (T'.pl.xi k u))).2.2.2
    rw [huk, one_pow, mul_one] at h
    have h2 := Real.sqrt_le_sqrt h
    rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at h2
    exact h2.trans hE
  · have := abs_real_inner_le_norm (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u))
    rw [hui, huk, mul_one] at this; exact this

/-- Elementary gauge bound: for `L ≥ 632`, `β > 0` and `C ≥ 4 + 8 / β`, `302 L / β ≤ L ^ C`. It
supplies the last step of `psi0_next_facts_exp`. -/
private theorem psi0_next_facts_aux_gauge (L β C : ℝ) (hL : (632 : ℝ) ≤ L) (hβ : 0 < β)
    (hC : 4 + 8 / β ≤ C) :
    302 * L / β ≤ L ^ C := by
  have hL0 : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hmono : L ^ (4 + 8 / β) ≤ L ^ C := Real.rpow_le_rpow_of_exponent_le hL1 hC
  refine le_trans ?_ hmono
  rw [Real.rpow_add hL0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have h8 : 0 < 8 / β := by positivity
  have hexp : 8 / β ≤ L ^ (8 / β) := by
    rw [Real.rpow_def_of_pos hL0]
    have h2 : 8 / β ≤ Real.log L * (8 / β) := by nlinarith
    calc 8 / β ≤ 8 / β + 1 := by linarith
      _ ≤ Real.exp (8 / β) := Real.add_one_le_exp _
      _ ≤ Real.exp (Real.log L * (8 / β)) := Real.exp_le_exp.2 h2
  have hL4 : (632 : ℝ) ^ (3 : ℕ) * L ≤ L ^ (4 : ℕ) := by
    have h3 : (632 : ℝ) ^ (3 : ℕ) ≤ L ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hL 3
    have : L ^ (4 : ℕ) = L ^ (3 : ℕ) * L := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right h3 hL0.le
  rw [div_le_iff₀ hβ]
  have h8β : 8 ≤ L ^ (8 / β) * β := by
    have := mul_le_mul_of_nonneg_right hexp hβ.le; rwa [div_mul_cancel₀ _ hβ.ne'] at this
  have hpos4 : 0 ≤ L ^ (4 : ℕ) := by positivity
  have h5 := mul_le_mul_of_nonneg_left h8β hpos4
  rw [show L ^ (4 : ℕ) * L ^ (8 / β) * β = L ^ (4 : ℕ) * (L ^ (8 / β) * β) by ring]
  linarith

/-- Squared gauge bound: for `L ≥ 632`, `0 < β ≤ 1/80` and `C ≥ 4 + 8 / β`,
`20 (302 L / β)² ≤ L ^ C`. It supplies the gauge step of `psi0_sq_facts`. -/
private theorem psi0_sq_facts_aux_gauge2 (L β C : ℝ) (hL : (632 : ℝ) ≤ L) (hβ : 0 < β)
    (hβ1 : β ≤ 1 / 80)
    (hC : 4 + 8 / β ≤ C) :
    20 * (302 * L / β) ^ 2 ≤ L ^ C := by
  have hL0 : 0 < L := by linarith
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hmono : L ^ (4 + 8 / β) ≤ L ^ C := Real.rpow_le_rpow_of_exponent_le hL1 hC
  refine le_trans ?_ hmono
  rw [Real.rpow_add hL0, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hlogL : 6 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]
    have h := Real.exp_one_lt_d9
    have h6 : Real.exp 6 = Real.exp 1 ^ 6 := by rw [← exp_natCast_mul]; norm_num
    have hp : Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := pow_le_pow_left₀ (Real.exp_pos 1).le h.le 6
    rw [h6]
    have : (2.7182818286 : ℝ) ^ 6 ≤ 632 := by norm_num
    linarith
  have hexp : 576 / β ^ 2 ≤ L ^ (8 / β) := by
    rw [Real.rpow_def_of_pos hL0]
    have h8 : 0 ≤ 8 / β := by positivity
    have hx : 24 / β ≤ Real.log L * (8 / β) / 2 := by
      have := mul_le_mul_of_nonneg_right hlogL h8
      have e : Real.log L * (8 / β) / 2 = Real.log L * (8 / β) * (1 / 2) := by ring
      rw [e]
      have e2 : 24 / β = 6 * (8 / β) * (1 / 2) := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right this (by norm_num)
    have h1 : 1 + 24 / β ≤ Real.exp (Real.log L * (8 / β) / 2) :=
      le_trans (by linarith) (Real.add_one_le_exp _)
    have h0 : 0 ≤ 1 + 24 / β := by positivity
    have h2 := mul_le_mul h1 h1 h0 (Real.exp_pos _).le
    rw [← Real.exp_add, add_halves] at h2
    have h3 : 576 / β ^ 2 = (24 / β) * (24 / β) := by field_simp; norm_num
    have h4 : (24 / β) * (24 / β) ≤ (1 + 24 / β) * (1 + 24 / β) := by grind
    rw [h3]
    exact h4.trans h2
  have hβ2 : 0 < β ^ 2 := by positivity
  have hL2 : (632 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith
  calc 20 * (302 * L / β) ^ 2 = (20 * 302 ^ 2) * L ^ 2 / β ^ 2 := by field_simp
    _ ≤ (576 * L ^ 2) * L ^ 2 / β ^ 2 := by
        apply div_le_div_of_nonneg_right _ hβ2.le
        nlinarith
    _ = L ^ 4 * (576 / β ^ 2) := by field_simp
    _ ≤ L ^ 4 * L ^ (8 / β) := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- First case of `psi0_succ_bounds`, steering prefactor `0.45 / √2`: when
`a ^ (1/3) ≤ 1.0428 F ^ (1/3)` and `ρ ≥ 10¹⁰`, the angle `0.45 / √2 · a ^ (-1/3)` is positive, at
most `1/800`, and ten over it is at most `1530 √ρ`. -/
private theorem psi0_sq_facts_aux_caseA (a F ρ : ℝ) (hρ : (1e10 : ℝ) ≤ ρ) (ha0 : 0 < a)
    (hFeq : F = 1e5 * ρ) (ha_lo : 0.999 * F ≤ a)
    (hcube_hi : a ^ (1 / 3 : ℝ) ≤ 1.0428 * F ^ (1 / 3 : ℝ)) :
    0 < 0.45 / Real.sqrt 2 ∧ 0.45 / Real.sqrt 2 * a ^ (-(1 / 3 : ℝ)) ≤ 1 / 800 ∧
      10 * a ^ (1 / 3 : ℝ) / (0.45 / Real.sqrt 2) ≤ 1530 * ρ ^ (1 / 2 : ℝ) := by
  have hρ0 : 0 < ρ := by linarith
  have hthird : ∀ x : ℝ, 0 ≤ x → (x ^ (3 : ℕ)) ^ (1 / 3 : ℝ) = x := fun x hx ↦ by
    rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast hx (by norm_num)
  have h1e5 : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.416 := by cega
  have hs2 : Real.sqrt 2 ≤ 1.41422 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hs2' : (1.4142 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have hθpos : 0 < 0.45 / Real.sqrt 2 := by positivity
  have hθlo : (0.3181 : ℝ) ≤ 0.45 / Real.sqrt 2 := by rw [le_div_iff₀ hs2pos]; linarith
  have hθhi : 0.45 / Real.sqrt 2 ≤ 0.3183 := by rw [div_le_iff₀ hs2pos]; linarith
  have hainv : a ^ (-(1 / 3 : ℝ)) = (a ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ha0.le _
  have ha3pos : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hr : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
  refine ⟨hθpos, ?_, ?_⟩
  · have ha6 : ((1000 : ℝ) ^ (3 : ℕ)) ≤ a := by norm_num; linarith
    have h100 : (1000 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      calc (1000 : ℝ) = ((1000 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := (hthird 1000 (by norm_num)).symm
        _ ≤ a ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) ha6 (by norm_num)
    rw [hainv]
    have hi : (a ^ (1 / 3 : ℝ))⁻¹ ≤ 1 / 1000 := by rw [inv_le_comm₀ ha3pos (by norm_num)]; linarith
    calc 0.45 / Real.sqrt 2 * (a ^ (1 / 3 : ℝ))⁻¹ ≤
          0.3183 * (1 / 1000) := mul_le_mul hθhi hi (by positivity) (by norm_num)
      _ ≤ 1 / 800 := by norm_num
  · have hρ1 : (1 : ℝ) ≤ ρ := by linarith
    have hF3 : F ^ (1 / 3 : ℝ) ≤ 46.416 * ρ ^ (1 / 2 : ℝ) := by
      rw [hFeq, Real.mul_rpow (by norm_num) hρ0.le]
      have h2 : ρ ^ (1 / 3 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hρ1 (by norm_num)
      exact mul_le_mul h1e5 h2 (Real.rpow_nonneg hρ0.le _) (by norm_num)
    rw [div_le_iff₀ hθpos]
    have h4 : 1530 * ρ ^ (1 / 2 : ℝ) * 0.3181 ≤ 1530 * ρ ^ (1 / 2 : ℝ) * (0.45 / Real.sqrt 2) :=
      mul_le_mul_of_nonneg_left hθlo (by positivity)
    linarith

/-- Second case of `psi0_succ_bounds`, steering prefactor `55.2 F ^ (1/3) ρ ^ (-1/2)`: the resulting
angle is positive, at most `1/800`, and ten over it is at most `1530 √ρ`. -/
private theorem psi0_sq_facts_aux_caseB (a F ρ : ℝ) (hF : 0 < F) (hρ : (1e10 : ℝ) ≤ ρ) (ha0 : 0 < a)
    (hcube_lo : (0.999 * F) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ))
    (hcube_hi : a ^ (1 / 3 : ℝ) ≤ 1.0428 * F ^ (1 / 3 : ℝ)) :
    0 < 55.2 * F ^ (1 / 3 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) ∧
    55.2 * F ^ (1 / 3 : ℝ) * ρ ^ (-(1 / 2 : ℝ)) * a ^ (-(1 / 3 : ℝ)) ≤ 1 / 800 ∧
      10 * a ^ (1 / 3 : ℝ) / (55.2 * F ^ (1 / 3 : ℝ) * ρ ^ (-(1 / 2 : ℝ))) ≤
        1530 * ρ ^ (1 / 2 : ℝ) := by
  have hρ0 : 0 < ρ := by linarith
  have hainv : a ^ (-(1 / 3 : ℝ)) = (a ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ha0.le _
  have ha3pos : 0 < a ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ha0 _
  have hF3 : 0 < F ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hF _
  have hr : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
  have hρm : ρ ^ (-(1 / 2 : ℝ)) = (ρ ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg hρ0.le _
  have hρhalf : (1e5 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) := by
    have h : ((1e5 : ℝ) ^ (2 : ℕ)) ≤ ρ := by norm_num; linarith
    calc (1e5 : ℝ) = (((1e5 : ℝ) ^ (2 : ℕ))) ^ (1 / 2 : ℝ) := by norm_num
      _ ≤ ρ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) h (by norm_num)
  rw [hρm]
  have hθpos : 0 < 55.2 * F ^ (1 / 3 : ℝ) * (ρ ^ (1 / 2 : ℝ))⁻¹ := by positivity
  refine ⟨hθpos, ?_, ?_⟩
  · rw [hainv]
    have hlo' : (0.999 : ℝ) ^ (1 / 3 : ℝ) * F ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hF.le]; exact hcube_lo
    have h999 : (0.99 : ℝ) ≤ (0.999 : ℝ) ^ (1 / 3 : ℝ) := by cega
    have h2 : 0.99 * F ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
      (mul_le_mul_of_nonneg_right h999 hF3.le).trans hlo'
    have hq : F ^ (1 / 3 : ℝ) * (a ^ (1 / 3 : ℝ))⁻¹ ≤ 1 / 0.99 := by
      rw [← div_eq_mul_inv, div_le_iff₀ ha3pos]
      calc F ^ (1 / 3 : ℝ) = (1 / 0.99) * (0.99 * F ^ (1 / 3 : ℝ)) := by ring
        _ ≤ (1 / 0.99) * a ^ (1 / 3 : ℝ) := mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hρinv : (ρ ^ (1 / 2 : ℝ))⁻¹ ≤ 1e-5 := by rw [inv_le_comm₀ hr (by norm_num)]; linarith
    calc 55.2 * F ^ (1 / 3 : ℝ) * (ρ ^ (1 / 2 : ℝ))⁻¹ * (a ^ (1 / 3 : ℝ))⁻¹
        = 55.2 * (F ^ (1 / 3 : ℝ) * (a ^ (1 / 3 : ℝ))⁻¹) * (ρ ^ (1 / 2 : ℝ))⁻¹ := by ring
      _ ≤ 55.2 * (1 / 0.99) * 1e-5 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq (by norm_num)) hρinv (by positivity)
            (by positivity)
      _ ≤ 1 / 800 := by norm_num
  · rw [div_le_iff₀ hθpos]
    have hrr : 1530 * ρ ^ (1 / 2 : ℝ) * (55.2 * F ^ (1 / 3 : ℝ) * (ρ ^ (1 / 2 : ℝ))⁻¹) =
        1530 * 55.2 * F ^ (1 / 3 : ℝ) := by
      grind
    rw [hrr]; linarith

/-- The steering angle of layer `k + 1` is positive and at most `1 / 800`, and `10` over it is at
most `1530 * rho k ^ (1 / 2)`. -/
private theorem psi0_succ_bounds
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ))) :
    0 < (T'.pl.P (k + 1)).psi0 ∧ (T'.pl.P (k + 1)).psi0 ≤ 1 / 800 ∧
      10 / (T'.pl.P (k + 1)).psi0 ≤ 1530 * T.pl.rho k ^ (1 / 2 : ℝ) := by
  have hSR := hD.state.1
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hAfk : 0 < T.pl.Aflat k := hSR.Aflat_pos k le_rfl
  have hAfk1 : 0 < T.pl.Aflat (k - 1) := hSR.Aflat_pos (k - 1) (by omega)
  have hfA0 : T.pl.frakA 0 = 1e5 := by
    unfold Tower.TowerData.frakA
    rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0]
    exact hD.base.normalisation
  have hrho : (1e10 : ℝ) ≤ T.pl.rho k := hSR.S7_rho k hk le_rfl
  have hFk : T.pl.frakA k = T.pl.frakA (k - 1) * T.pl.rho k := by
    unfold Tower.TowerData.frakA Tower.TowerData.rho; field_simp
  have hF : 0 < T.pl.frakA k := mul_pos hκ hAfk
  set a := aPrevNext
  have ha_lo : Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k ≤ a := by
    calc Real.exp (-(1e-6 : ℝ)) * T.pl.frakA k = κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) := by
          unfold Tower.TowerData.frakA; ring
      _ ≤ a := hpa.1
  have ha_hi : a ≤ Real.exp 0.123 * T.pl.frakA k := by
    calc a ≤ κc * (Real.exp 0.123 * T.pl.Aflat k) := hpa.2
      _ = Real.exp 0.123 * T.pl.frakA k := by unfold Tower.TowerData.frakA; ring
  have he6 : (0.999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
    have := Real.add_one_le_exp (-(1e-6 : ℝ)); linarith
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos (by linarith) hF) ha_lo
  obtain ⟨-, -, he41, -, -, -, -⟩ := Tower.chain_drive_man_budget_aux_expnum
  have hcube_hi : a ^ (1 / 3 : ℝ) ≤ 1.0428 * T.pl.frakA k ^ (1 / 3 : ℝ) := by
    have h1 : a ^ (1 / 3 : ℝ) ≤ (Real.exp 0.123 * T.pl.frakA k) ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow ha0.le ha_hi (by norm_num)
    rw [Real.mul_rpow (Real.exp_pos _).le hF.le, ← Real.exp_mul,
        show (0.123 : ℝ) * (1 / 3) = 0.041 by norm_num] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right he41 (Real.rpow_nonneg hF.le _))
  have ha_lo' : 0.999 * T.pl.frakA k ≤ a := le_trans (mul_le_mul_of_nonneg_right he6 hF.le) ha_lo
  have hcube_lo : (0.999 * T.pl.frakA k) ^ (1 / 3 : ℝ) ≤ a ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) ha_lo' (by norm_num)
  have hainv : a ^ (-(1 / 3 : ℝ)) = (a ^ (1 / 3 : ℝ))⁻¹ := Real.rpow_neg ha0.le _
  have hψ : (T'.pl.P (k + 1)).psi0 = T.pl.steerSched (k + 1) * a ^ (-(1 / 3 : ℝ)) := hψpin
  have key : 0 < T.pl.steerSched (k + 1) ∧ T.pl.steerSched (k + 1) * a ^ (-(1 / 3 : ℝ)) ≤ 1 / 800 ∧
      10 * a ^ (1 / 3 : ℝ) / T.pl.steerSched (k + 1) ≤ 1530 * T.pl.rho k ^ (1 / 2 : ℝ) := by
    by_cases hk2 : k + 1 ≤ 2
    · have hθ : T.pl.steerSched (k + 1) = 0.45 / Real.sqrt 2 := by
        unfold Tower.TowerData.steerSched Tower.Schedule.steerR; rw [ite_eq_left hk2]
      have hFeq : T.pl.frakA k = 1e5 * T.pl.rho k := by grind
      rw [hθ]
      exact psi0_sq_facts_aux_caseA a (T.pl.frakA k) (T.pl.rho k) hrho ha0 hFeq ha_lo' hcube_hi
    · have hθ : T.pl.steerSched (k + 1) = 55.2 * T.pl.frakA k ^ (1 / 3 : ℝ) * T.pl.rho k ^
          (-(1 / 2 : ℝ)) := by
        unfold Tower.TowerData.steerSched Tower.Schedule.steerR;
            rw [ite_eq_right hk2, Nat.add_sub_cancel]
      rw [hθ]
      exact psi0_sq_facts_aux_caseB a (T.pl.frakA k) (T.pl.rho k) hF hrho ha0 hcube_lo hcube_hi
  obtain ⟨hθpos, hψle, hQ⟩ := key
  refine ⟨by rw [hψ, hainv]; positivity, by rw [hψ]; exact hψle, ?_⟩
  have hq : 10 / (T'.pl.P (k + 1)).psi0 = 10 * a ^ (1 / 3 : ℝ) / T.pl.steerSched (k + 1) := by grind
  rw [hq]; exact hQ

/-- The steering angle of layer `k + 1` pinned to `steerSched (k + 1) · aPrevNext ^ (-1/3)` is in
`(0, 1/800]`, and `2000 / psi0²` is at most the gauge of the new layer, given the size conditions
`hlam` on the new frequency and `aPrevNext` within `exp(-10⁻⁶)` and `exp(0.123)` of `κc Aflat k`. -/
theorem psi0_sq_facts
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β)
    (hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ))) :
    0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 800 ∧
      2000 / (T'.pl.P (k + 1)).psi0 ^ 2 ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := by
  obtain ⟨hψpos, hψle, hQ⟩ := psi0_succ_bounds (hD := hD) (T' := T') (hpa := hpa) (hψpin := hψpin)
  set L := Real.log (T'.pl.P (k + 1)).N
  set β := (T'.pl.P (k + 1)).β
  have hβ : 0 < β := (T'.pl.P (k + 1)).β_pos
  have hβle : β ≤ 1 / 80 := (T'.pl.P (k + 1)).β_le
  have hL : (632 : ℝ) ≤ L := by
    have h1 := (manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD).1
    have h2 := hlam.2.1
    linarith
  have hL0 : 0 < L := by linarith
  have hr_le : T.pl.rho k ^ (1 / 2 : ℝ) ≤ L / (5.07 * β) := by
    rw [le_div_iff₀ (by positivity)]
    calc T.pl.rho k ^ (1 / 2 : ℝ) * (5.07 * β) = 5.07 * β * T.pl.rho k ^ (1 / 2 : ℝ) := by ring
      _ ≤ L := hlam.2.2.2.2.2
  have h1 : 10 / (T'.pl.P (k + 1)).psi0 ≤ 302 * L / β := by
    refine hQ.trans ?_
    calc 1530 * T.pl.rho k ^ (1 / 2 : ℝ) ≤
          1530 * (L / (5.07 * β)) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
      _ = (1530 / 5.07) * L / β := by field_simp
      _ ≤ 302 * L / β := div_le_div_of_nonneg_right (by nlinarith [hL0]) hβ.le
  refine ⟨hψpos, hψle, ?_⟩
  have hsq : 2000 / (T'.pl.P (k + 1)).psi0 ^ 2 = 20 * (10 / (T'.pl.P (k + 1)).psi0) ^ 2 := by ring
  rw [hsq]
  have h2 : (10 / (T'.pl.P (k + 1)).psi0) ^ 2 ≤ (302 * L / β) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  have hCrβ : 4 + 8 / β ≤ Cr β := by have := hCr β hβ hβle; linarith
  calc 20 * (10 / (T'.pl.P (k + 1)).psi0) ^ 2 ≤ 20 * (302 * L / β) ^ 2 := by linarith only [h2]
    _ ≤ L ^ Cr β := psi0_sq_facts_aux_gauge2 L β (Cr β) hL hβ hβle hCrβ

/-- Under the size conditions on the new frequency, `10 / psi0` of the new layer is at most
`log (N) ^ e` for every exponent `e ≥ 8 / β + 4`. -/
theorem psi0_next_facts_exp
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)))
    (e : ℝ) (he : 8 / (T'.pl.P (k + 1)).β + 4 ≤ e) :
    10 / (T'.pl.P (k + 1)).psi0 ≤ Real.log ((T'.pl.P (k + 1)).N) ^ e := by
  obtain ⟨-, -, hQ⟩ := psi0_succ_bounds (hD := hD) (T' := T') (hpa := hpa) (hψpin := hψpin)
  set L := Real.log (T'.pl.P (k + 1)).N
  set β := (T'.pl.P (k + 1)).β
  have hβ : 0 < β := (T'.pl.P (k + 1)).β_pos
  have hβle : β ≤ 1 / 80 := (T'.pl.P (k + 1)).β_le
  have hL : (632 : ℝ) ≤ L := by
    have h1 := (manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD).1
    linarith
  have hL0 : 0 < L := by linarith
  have hr_le : T.pl.rho k ^ (1 / 2 : ℝ) ≤ L / (5.07 * β) := by
    rw [le_div_iff₀ (by positivity)]
    calc T.pl.rho k ^ (1 / 2 : ℝ) * (5.07 * β) = 5.07 * β * T.pl.rho k ^ (1 / 2 : ℝ) := by ring
      _ ≤ L := hlam.2.2.2.2.2
  have h1 : 10 / (T'.pl.P (k + 1)).psi0 ≤ 302 * L / β := by
    refine hQ.trans ?_
    calc 1530 * T.pl.rho k ^ (1 / 2 : ℝ) ≤
          1530 * (L / (5.07 * β)) := mul_le_mul_of_nonneg_left hr_le (by norm_num)
      _ = (1530 / 5.07) * L / β := by field_simp
      _ ≤ 302 * L / β := div_le_div_of_nonneg_right (by nlinarith [hL0]) hβ.le
  refine h1.trans ?_
  have he' : 4 + 8 / β ≤ e := by linarith
  exact psi0_next_facts_aux_gauge L β e hL hβ he'

/-- The pinned steering angle of layer `k + 1` is in `(0, 1/100]` and `10 / psi0` of the new layer
is at most its gauge `gauge (Cr β)`. -/
theorem psi0_next_facts
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (T' : TowerData g κc Pr)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β)
    (hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ))) :
    0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 100 ∧
      10 / (T'.pl.P (k + 1)).psi0 ≤ (T'.pl.P (k + 1)).gauge (Cr (T'.pl.P (k + 1)).β) := by
  obtain ⟨h0, h1, -⟩ := psi0_succ_bounds (hD := hD) (T' := T') (hpa := hpa) (hψpin := hψpin)
  have hβ := (T'.pl.P (k + 1)).β_pos
  exact ⟨h0, h1.trans (by norm_num), psi0_next_facts_exp (hD := hD) (T' := T')
    (hlam := hlam) (hpa := hpa) (hψpin := hψpin) (e := Cr (T'.pl.P (k + 1)).β)
    (he := hCr _ hβ (T'.pl.P (k + 1)).β_le)⟩

/-- Floor for the new steering angle against the old frequency: if `10 / psi0 k ≤ gaugeJ C k`, then
`N k ^ (-β / 2) ≤ psi0 (k + 1) · gaugeJ C k` along a partial run. -/
theorem psi0_next_floor_k
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (C : ℝ → ℝ) (hC : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ C β)
    (hψk : 10 / T.pl.psi0 k ≤ T.pl.gaugeJ C k) :
    T'.pl.N k ^ (-((T'.pl.P k).β / 2)) ≤ T'.pl.psi0 (k + 1) * T'.pl.gaugeJ C k := by
  have hSR := hD.state.1
  have hSP := hD.state.2
  have hk : 1 ≤ k := hD.hk
  obtain ⟨hag, -, hst, -, -, -, -, haP, -⟩ := hrun
  have hκ : 0 < κc := hD.kpos
  have hψpin : T'.pl.psi0 (k + 1) = T.pl.steerSched (k + 1) * aPrevNext ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0; rw [hst, haP]
  obtain ⟨hψpos, -, hq⟩ : 0 < T'.pl.psi0 (k + 1) ∧ T'.pl.psi0 (k + 1) ≤ 1 / 800 ∧
      10 / T'.pl.psi0 (k + 1) ≤ 1530 * T.pl.rho k ^ (1 / 2 : ℝ) :=
        psi0_succ_bounds (hD := hD) (T' := T') (hpa := hpa) (hψpin := hψpin)
  obtain ⟨hsc, -, -, -, -, -⟩ :=
    Tower.state_transport_aux_dict T.pl T'.pl k hag.pl hk hSR.t_zero hSR.t_mono
  have hPk : T'.pl.P k = T.pl.P k := (hsc k le_rfl).2.2.1
  have hNk : T'.pl.N k = T.pl.N k := (hsc k le_rfl).2.2.2.1
  have hJk : T'.pl.gaugeJ C k = T.pl.gaugeJ C k := by unfold Tower.TowerData.gaugeJ; rw [hPk, hNk]
  rw [hPk, hNk, hJk]
  have hNkeq : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
  have hβk := (T.pl.P k).β_pos; have hβk' := (T.pl.P k).β_le
  have hNthr := hD.thr k hk le_rfl
  have hNe : Real.exp 1 ≤ T.pl.N k := by
    rw [hNkeq]; exact (Tower.nthrAbs_spec _ _ _ ((hD.nabs _ hβk).trans (hNkeq ▸ hNthr)) hβk hβk').1
  have hNpos : 0 < T.pl.N k := (Real.exp_pos 1).trans_le hNe
  obtain ⟨tv, -, -, -, -, -, -, hexpΛ, hup32⟩ := hSP.birth k hk le_rfl
  have hg0 : 0 ≤ T.pl.growth k (T.pl.t k) := (Real.exp_pos _).le.trans hexpΛ
  have hpark0 : 0 < (T.pl.P k).thetaPark := by
    unfold Layer.LayerParams.thetaPark; exact Real.rpow_pos_of_pos (by rw [← hNkeq]; exact hNpos) _
  have hup : T.pl.growth k (T.pl.t k) * (T.pl.P k).thetaSeed ≤ 64 * (T.pl.P k).thetaPark := by
    linarith
  obtain ⟨hρb, hψkpos⟩ := rInputsRing_of_run_aux_rho (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cn k
      hD.state k hk le_rfl hNe hg0 hup
  have hGk1 : 1 ≤ T.pl.gaugeJ C k := by
    have := div_pos (by norm_num : (0 : ℝ) < 10) hψkpos
    have h2 : 10 / T.pl.psi0 k ≤ T.pl.gaugeJ C k := hψk
    have hNk' : T.pl.gaugeJ C k = Real.log (T.pl.N k) ^ (C (T.pl.P k).β) := rfl
    rw [hNk']
    have hl1 : 1 ≤ Real.log (T.pl.N k) := by rw [Real.le_log_iff_exp_le hNpos]; exact hNe
    have hC1 : 1 ≤ C (T.pl.P k).β := by linarith [hC _ hβk hβk']
    exact Real.one_le_rpow hl1 (by linarith [hC1])
  have hρG : T.pl.rho k ≤ 36.48 * T.pl.N k ^ (T.pl.P k).β * T.pl.gaugeJ C k := by
    have h1 : 364.8 * T.pl.N k ^ (T.pl.P k).β / T.pl.psi0 k =
        36.48 * T.pl.N k ^ (T.pl.P k).β * (10 / T.pl.psi0 k) := by ring
    rw [h1] at hρb
    exact hρb.trans (mul_le_mul_of_nonneg_left hψk (by positivity))
  have hL : (316 : ℝ) ≤ Real.log (T.pl.N k) :=
    (manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD).1
  have hCn3 : (3 : ℝ) ≤ C (T.pl.P k).β := hC _ hβk hβk'
  have hG6 : (1e6 : ℝ) ≤ T.pl.gaugeJ C k := by
    have hNk' : T.pl.gaugeJ C k = Real.log (T.pl.N k) ^ (C (T.pl.P k).β) := rfl
    have hl1 : 1 ≤ Real.log (T.pl.N k) := by linarith
    have h3 : Real.log (T.pl.N k) ^ (3 : ℝ) ≤ Real.log (T.pl.N k) ^ (C (T.pl.P k).β) :=
      Real.rpow_le_rpow_of_exponent_le hl1 hCn3
    have h632 : (316 : ℝ) ^ (3 : ℝ) ≤ Real.log (T.pl.N k) ^ (3 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hL (by norm_num)
    rw [hNk']; linarith
  set G := T.pl.gaugeJ C k
  set N := T.pl.N k
  set β := (T.pl.P k).β
  set ψ := T'.pl.psi0 (k + 1)
  have hb : 0 < N ^ β := Real.rpow_pos_of_pos hNpos _
  have hh : 0 < N ^ (β / 2) := Real.rpow_pos_of_pos hNpos _
  have hh2 : N ^ (β / 2) * N ^ (β / 2) = N ^ β := by rw [← Real.rpow_add hNpos]; ring_nf
  have hsq : T.pl.rho k ^ (1 / 2 : ℝ) ≤ N ^ (β / 2) * (G / 153) := by
    have h0 : 0 ≤ N ^ (β / 2) * (G / 153) := by positivity
    rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left h0]
    have e : (N ^ (β / 2) * (G / 153)) ^ 2 = N ^ β * (G ^ 2 / 23409) := by rw [mul_pow, ← hh2]; ring
    rw [e]
    have hG2 : 36.48 * G ≤ G ^ 2 / 23409 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 23409), pow_two]
      have := mul_le_mul_of_nonneg_left hG6 (show 0 ≤ G by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left hG2 hb.le
    linarith
  have hq' : 10 / ψ ≤ 10 * (N ^ (β / 2) * G) := by linarith
  have hprod : 1 ≤ ψ * (N ^ (β / 2) * G) := by
    rw [div_le_iff₀ hψpos] at hq'; linarith
  have hneg : N ^ (-(β / 2)) = (N ^ (β / 2))⁻¹ := Real.rpow_neg hNpos.le _
  rw [hneg, inv_eq_one_div, div_le_iff₀ hh]
  linarith [show ψ * (N ^ (β / 2) * G) = ψ * G * N ^ (β / 2) by ring]

/-- Inverse bound for the chain step: when every layer `j ≤ k + 1` satisfies
`10 / psi0 j ≤ gaugeL Cr j` and `k ≥ 1`, `psi0 (k + 1)⁻¹ ≤ N k ^ (β / 2) · gaugeL Cr k`. -/
theorem chainAt_psi0_next_inv_le
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hlam : NStar βnext ≤ (T'.pl.P (k + 1)).N ∧ 2 * Real.log (T.pl.N k) ≤
      Real.log ((T'.pl.P (k + 1)).N) ∧
      T'.pl.sigmaFlat k ≤ (T'.pl.P (k + 1)).N ^ ((T'.pl.P (k + 1)).β / 4) ∧
      Real.exp 1 ≤ (T'.pl.P (k + 1)).N ∧
      T.pl.N k ≤ (Real.log ((T'.pl.P (k + 1)).N) / (2 * (T'.pl.P (k + 1)).β)) ^ (4 / (T.pl.P k).β) ∧
      5.07 * (T'.pl.P (k + 1)).β * T.pl.rho k ^ (1 / 2 : ℝ) ≤ Real.log ((T'.pl.P (k + 1)).N))
    (hpa : κc * (Real.exp (-(1e-6 : ℝ)) * T.pl.Aflat k) ≤ aPrevNext ∧
      aPrevNext ≤ κc * (Real.exp 0.123 * T.pl.Aflat k))
    (hCr : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 8 / β + 4 ≤ Cr β)
    (hγ : ∀ j, 1 ≤ j → j ≤ k + 1 → 10 / T'.pl.psi0 j ≤ T'.gaugeL Cr j) (hk1 : 1 ≤ k) :
    (T'.pl.psi0 (k + 1))⁻¹ ≤ T'.pl.N k ^ ((T'.pl.P k).β / 2) * T'.gaugeL Cr k := by
  have hCr3 : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → 3 ≤ Cr β := fun β hβ hβ' ↦ by
    have h1 := hCr β hβ hβ'; have h8 : (0 : ℝ) < 8 / β := by positivity
    linarith
  obtain ⟨hscal, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hD.state.1.t_mono
  have hPj : T'.pl.P k = T.pl.P k := (hscal k le_rfl).2.2.1
  have hNkP : T.pl.N k = (T.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
  have hNkP' : T'.pl.N k = (T'.pl.P k).N := by simp [Tower.TowerData.N, show k ≠ 0 by omega]
  have hJL : T'.pl.gaugeJ Cr k = T'.gaugeL Cr k := by
    rw [pdeR_row4_interval_form_s_cyl_6_aux_gaugeL T' Cr k (by omega)]; rfl
  have hψk : 10 / T.pl.psi0 k ≤ T.pl.gaugeJ Cr k := by
    have h := hγ k hk1 (by omega)
    rw [← hJL] at h
    have e1 : T'.pl.psi0 k = T.pl.psi0 k := by grind
    have e2 : T'.pl.gaugeJ Cr k = T.pl.gaugeJ Cr k := by
      unfold Tower.TowerData.gaugeJ; rw [hNkP, hNkP', hPj]
    rw [e1, e2] at h; exact h
  have hfl := psi0_next_floor_k (hD := hD) (c := c) (T' := T') (t₁ := t₁) (hrun := hrun)
      (hpa := hpa) (C := Cr) (hC := hCr3) (hψk := hψk)
  have hψpos : 0 < T'.pl.psi0 (k + 1) :=
    (psi0_next_facts (hD := hD) (T' := T') (hlam := hlam) (hpa := hpa) (hCr := hCr)
      (hψpin := by
         change (T'.pl.P (k + 1)).psi0 = _
         unfold LayerParams.psi0
         rw [hrun.2.2.1, hrun.2.2.2.2.2.2.2.1])).1
  have hNk0 : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hpow : T'.pl.N k ^ (-((T'.pl.P k).β / 2)) * T'.pl.N k ^ ((T'.pl.P k).β / 2) = 1 := by
    rw [← Real.rpow_add hNk0]; simp
  rw [inv_le_iff_one_le_mul₀ hψpos]
  have h1 := mul_le_mul_of_nonneg_right hfl (Real.rpow_nonneg hNk0.le ((T'.pl.P k).β / 2))
  rw [hpow, hJL] at h1
  exact le_of_le_of_eq h1 (by ring)

end Chain
end Tower
end EulerBlowup.Ring
