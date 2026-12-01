/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.NextStage.ManoeuvreBudget
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed
import EulerBlowup.StageStep.NextStage.Drive.WindowEstimates

public import EulerBlowup.StageStep.NextStage.Schedule
import CAS.CEGA
public import BoussinesqBlowup.Evolution.StageLaws.Laws.Regularity

/-!
# The error budget of the manoeuvre

`manR_budget` bounds the errors that the older layers and the jets of the parent feed into the
manoeuvre, pointwise and integrated over the manoeuvre, while the child coordinate stays below `7`
in size and the tilt of the parent below `π / 2`.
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

/-- Pointwise error budget of the manoeuvre: the jet and shear errors of the older layers and the
parent, weighted by `ψ₀`, are at most `5·10⁻¹¹ ϖ_k` for `k = 1` and `6·10⁻¹² ϖ_k` after. -/
private theorem manR_budget_s_cyl_3_aux_budget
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
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      |T'.pl.childC k u| ≤ 7 ∧
      (∀ i, i ≤ k → T'.pl.xi i u ≠ 0) ∧
      2 * T'.epsJRing Cε k * T'.pl.sigmaFlat k +
          (∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
              |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
                inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
            2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i))
        ≤ (if k = 1 then 3.0e-4 else 3.5e-12) * T'.pl.varpiS k ∧
      T'.pl.psi0 (k + 1) * (T'.epsJRing Cε k * T'.pl.sigmaFlat k +
          ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i)) +
        49 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) /
          T'.pl.psi0 (k + 1)
        ≤ (if k = 1 then 5e-11 else 6e-12) * T'.pl.varpiS k := by
  obtain ⟨_, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ,
      hψ0, hσpos1, hεold, _⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.0069 := by
    have h := (manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts)
        (hrec := hrec) (haman := haman)).2.2.1 (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at h
    exact ⟨h.1, h.2.1⟩
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    manR_sched_aux_link (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
        (haman := haman) (hms := hms)
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ := manR_sched_aux_link2 (hD := hD) (hrun := hrun)
      (hts := hts) (hrec := hrec) (haman := haman) (hms := hms)
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ := manR_sched_aux_sched (T := T) (k := k) (hD := hD)
  obtain ⟨hV1, hV2, hσratio⟩ := manR_sched_aux_Vk (T := T) (k := k) (hD := hD)
  obtain ⟨-, hNr⟩ := manR_sched_aux_Nk (T := T) (k := k) (hD := hD)
  obtain ⟨-, hWsum, hfs⟩ := manR_sched_aux_fanSum (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (hms := hms)
  have herr := manR_sched_aux_err0 (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman)
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  obtain ⟨he4, _, he41, _, _, _, _⟩ := BoussinesqBlowup.Tower.chain_drive_man_budget_aux_expnum
  have hNeq : T'.pl.N k = T.pl.N k := (hscal1 k le_rfl).2.2.2.1
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.pl.steerSched k * T.pl.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i :=
    ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by grind
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hϖ' : Real.exp (-(5e-7 : ℝ)) * W ≤ T'.pl.varpiS k := by
    rw [hWdef, mul_comm (T'.pl.sigmaFlat k)]; exact hϖ
  have he5' : (0.9999995 : ℝ) ≤ Real.exp (-(5e-7 : ℝ)) := by
    have := Real.add_one_le_exp (-(5e-7 : ℝ)); linarith
  have hϖW : 0.9999995 * W ≤ T'.pl.varpiS k := (mul_le_mul_of_nonneg_right he5' hWpos.le).trans hϖ'
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hεold i (Finset.mem_range.1 hi)).1 (hσ i (Finset.mem_range.1 hi).le).2.le
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg ((manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts)
          (hrec := hrec) (haman := haman)).1 k (by omega)).1
        (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) := by
          refine mul_le_mul_of_nonneg_left
              (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (if k = 1 then (16286 : ℝ) else 8.6e15) ≤ W := by
    have h958 : (0.958 : ℝ) ≤ Real.exp (-0.041) := by
      have := Real.add_one_le_exp (-(0.041 : ℝ)); linarith
    split_ifs with h1
    · have : 0.958 * 17000 ≤ Real.exp (-0.041) * Vk := mul_le_mul h958 hV1 (by norm_num)
          (Real.exp_pos _).le
      linarith
    · have : 0.958 * 9e15 ≤ Real.exp (-0.041) * Vk := mul_le_mul h958 (hV2 (by omega)) (by norm_num)
          (Real.exp_pos _).le
      linarith
  intro u hu
  have hut : u ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨hΩ, _, _, _, _, _, _, _⟩ := manR_sched_aux_windows (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (u := u) (hu := hut)
  have hgeom := manR_sched_aux_geom (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hut)
  obtain ⟨hfan1, -, -, -, -⟩ := manR_sched_aux_fan (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hut)
  refine ⟨hcapU u hu, fun i hi ↦ (hfan1 i hi).2.1, ?_, ?_⟩
  · have hsum : ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
        |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
        1.64112 * (∑ i ∈ Finset.range k,
            T'.pl.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) + 2 * E := by
      rw [hEdef, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik := Finset.mem_range.1 hi
      obtain ⟨hperp, hcos, -, -⟩ := hgeom i hik
      have hΩi := hΩ i hik
      have hab : |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
          inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
            2 * (0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) := by
        rw [abs_mul, abs_mul, abs_two]
        have h1 := mul_le_mul hcos hperp (abs_nonneg _) zero_le_one
        linarith
      have hσi := (hσ i hik.le).2
      have h2 : |T'.pl.Omega i u| * |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u))
          (Tower.unitVec (T'.pl.xi k u)) *
          inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| ≤
          (2.63 * T'.pl.sigmaFlat i) * (2 * (0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1))) :=
        mul_le_mul hΩi hab (abs_nonneg _) (by positivity)
      linarith
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hεσ : 2 * T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤ 5.94e-14 * W := by
      have h1 : T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤
          2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * T'.pl.sigmaFlat k :=
        mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 : 2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * T'.pl.sigmaFlat k =
          2.7e-4 * T'.pl.psi0 (k + 1) * W := by rw [hWdef]; ring
      rw [h2] at h1
      have h3 : 2.7e-4 * T'.pl.psi0 (k + 1) * W ≤ 2.7e-4 * 1.1e-10 * W := by
        have := mul_le_mul_of_nonneg_right hψsmall hWpos.le
        have h4 : 2.7e-4 * T'.pl.psi0 (k + 1) * W = 2.7e-4 * (T'.pl.psi0 (k + 1) * W) := by ring
        rw [h4]; linarith
      linarith
    split_ifs at hratio hWbig hc with h1
    · rw [ite_eq_left h1]
      linarith [hsum, hfs, hratio, hWbig, hεσ, hE, hϖW]
    · rw [ite_eq_right h1]
      linarith [hsum, hfs, hratio, hWbig, hεσ, hE, hϖW]
  · have hσall : ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i ≤
        (1 + 1.1e-5) * T'.pl.sigmaFlat (k - 1) := by
      have hsplit : ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i =
          (∑ i ∈ Finset.range (k - 1), T'.pl.sigmaFlat i) + T'.pl.sigmaFlat (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        rw [Finset.sum_range_succ]
      rw [hsplit]; linarith
    have hσk1 : T'.pl.sigmaFlat (k - 1) ≤ 1.8904e-12 * T'.pl.sigmaFlat k := by
      rw [(hσ (k - 1) (by omega)).1, (hσ k le_rfl).1]; exact hσratio
    have hsumΩ : ∑ i ∈ Finset.range k,
        (|T'.pl.Omega i u| + 2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
        2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.pl.sigmaFlat k)) + 2 * E := by
      rw [Finset.sum_add_distrib, hEdef, Finset.mul_sum]
      have h1 : ∑ i ∈ Finset.range k, |T'.pl.Omega i u| ≤ ∑ i ∈ Finset.range k,
          2.63 * T'.pl.sigmaFlat i :=
        Finset.sum_le_sum fun i hi ↦ hΩ i (Finset.mem_range.1 hi)
      rw [← Finset.mul_sum] at h1
      have h2 : 2.63 * ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i ≤
          2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.pl.sigmaFlat k)) :=
        mul_le_mul_of_nonneg_left (hσall.trans (mul_le_mul_of_nonneg_left hσk1 (by norm_num)))
          (by norm_num)
      have h3 : ∑ i ∈ Finset.range k, 2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i =
          ∑ i ∈ Finset.range k, 2 * (T'.epsJRing Cε i * T'.pl.sigmaFlat i) :=
        Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h3]; linarith
    have hNr' : T'.pl.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 := by rw [hNeq]; exact hNr
    have hNr0 : 0 ≤ T'.pl.N k ^ (-(1 / 2 : ℝ)) := by
      rw [hNeq]; exact Real.rpow_nonneg
          (by unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; unfold Layer.LayerParams.N;
               exact (Real.exp_pos _).le) _
    have hterm4 : 49 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) /
        T'.pl.psi0 (k + 1) ≤ 1.33e-17 * W := by
      rw [div_le_iff₀ hψ0']
      have h1 : T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ)) ≤
          (2.7e-4 * T'.pl.psi0 (k + 1) ^ 2) * T'.pl.sigmaFlat k * 1e-15 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hεk hσkpos.le) hNr' hNr0 (by positivity)
      have h2 : (2.7e-4 * T'.pl.psi0 (k + 1) ^ 2) * T'.pl.sigmaFlat k * 1e-15 =
          1.323e-17 / 49 * (T'.pl.psi0 (k + 1) * W) := by
        rw [hWdef]; ring
      have h0 : 0 ≤ T'.pl.psi0 (k + 1) * W := by positivity
      calc 49 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ)))
          ≤ 49 * (1.323e-17 / 49 * (T'.pl.psi0 (k + 1) * W)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num)
        _ = 1.323e-17 * (T'.pl.psi0 (k + 1) * W) := by ring
        _ ≤ 1.33e-17 * (T'.pl.psi0 (k + 1) * W) := mul_le_mul_of_nonneg_right (by norm_num) h0
        _ = 1.33e-17 * W * T'.pl.psi0 (k + 1) := by ring
    have hterm1 : T'.pl.psi0 (k + 1) * (T'.epsJRing Cε k * T'.pl.sigmaFlat k) ≤ 3e-14 * W := by
      have h1 : T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤
          2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * T'.pl.sigmaFlat k :=
        mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 := mul_le_mul_of_nonneg_left h1 hψ0'.le
      have h3 : T'.pl.psi0 (k + 1) * (2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * T'.pl.sigmaFlat k) =
          2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * W := by rw [hWdef]; ring
      rw [h3] at h2
      have h4 : T'.pl.psi0 (k + 1) ^ 2 ≤ 1.1e-10 ^ 2 := pow_le_pow_left₀ hψ0'.le hψsmall 2
      have h5 : 2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * W ≤ 2.7e-4 * 1.1e-10 ^ 2 * W :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by norm_num)) hWpos.le
      linarith
    have hmain : T'.pl.psi0 (k + 1) * ∑ i ∈ Finset.range k,
        (|T'.pl.Omega i u| + 2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
        4.9719e-12 * W + 2 * 1.1e-10 * E := by
      have h := mul_le_mul_of_nonneg_left hsumΩ hψ0'.le
      have h2 : T'.pl.psi0 (k + 1) *
          (2.63 * ((1 + 1.1e-5) * (1.8904e-12 * T'.pl.sigmaFlat k)) + 2 * E) =
          2.63 * (1 + 1.1e-5) * 1.8904e-12 * W + 2 * T'.pl.psi0 (k + 1) * E := by rw [hWdef]; ring
      rw [h2] at h
      have h3 : 2 * T'.pl.psi0 (k + 1) * E ≤ 2 * 1.1e-10 * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψsmall (by norm_num)) hE0
      linarith
    rw [mul_add]
    split_ifs at hWbig with h1
    · rw [ite_eq_left h1]; linarith [hmain, hterm1, hterm4, hWbig, hE, hE0, hϖW]
    · rw [ite_eq_right h1]; linarith [hmain, hterm1, hterm4, hWbig, hE, hE0, hϖW]

/-- Along the run the flat amplitude of the child is positive. -/
theorem manR_budget_s_cyl_3_aux_aflat4
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (htk : T.pl.t k < ts)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts,
      (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s) :
    0 < T'.pl.Aflat4 (k + 1) := by
  have hk : 1 ≤ k := hD.hk
  have hR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hR.t_mono
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htk' : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have htsI : ts ∈ Icc (T.pl.t k) ts := ⟨hts.1, le_rfl⟩
  obtain ⟨-, -, hcore⟩ := chainR_burnin (hD := hD) (hrun := hrun) (hB' := hB') (hts := hts)
      (hcar := hcar ts htsI)
    (hm := hk) (hmk := le_rfl)
  have ht0 : 0 ≤ T.pl.t k := by
    have := htmono 0 k (Nat.zero_le _) le_rfl; rw [hR.t_zero] at this; exact this
  have htints : T'.pl.tIn (k + 1) ≤ ts := by rw [htIn]; exact hts.1
  have hc := hcore (T'.pl.tIn (k + 1)) ⟨by rw [htIn]; exact ht0, htints⟩
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hins : T'.node (k + 1) (T'.pl.tIn (k + 1)) = T'.xc (T'.pl.tIn (k + 1)) :=
    hNK.insert (k + 1) (by omega) le_rfl (htints.trans hts.2)
  have hdiff : ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn (k + 1))) 0 := by
    intro i hi
    have hf := (hA.pl.fields i (by omega) (T.pl.t k) le_rfl).1
    rw [htIn, hf]
    exact (hD.jetsPrefix i (by omega) (T.pl.t k) ⟨htmono i k (by omega) le_rfl, le_rfl⟩).diffθ
  have hK0 := (K0e_nbg_Aflat T' (k + 1) ts htints hc.fderiv hc.differentiableAt hdiff hins).1
  obtain ⟨⟨R, -, -, Kc', hRH, -⟩, -⟩ := hgrow ts ⟨htk, le_rfl⟩
  have h1 : 1 ≤ (T'.nbg (k + 1) ts).Aflat := hRH.gauge.Aflat.1
  rw [hK0] at h1; linarith

/-- Rate budget of the manoeuvre: the shears of the older layers across the crests of the parent
plus the jet errors are at most `3·10⁻¹⁴ σ_k ψ₀ + 0.82068 σ_{k-1} ψ₀(k)` plus the jet errors. -/
private theorem manR_budget_s_rd_1_aux_rate1
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
          (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) ≤
        1.36e-13 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) +
          0.82068 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) +
          3.8e-10 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) ∧
      T'.epsJRing Cε k * T'.pl.sigmaFlat k *
        (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
            |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
              inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
            T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
        3e-14 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) +
                0.82068 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) +
          (∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i) := by
  obtain ⟨_, hk, htk', ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ,
      hψ0, hσpos1, hεold, _⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    manR_sched_aux_link (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
        (haman := haman) (hms := hms)
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ := manR_sched_aux_link2 (hD := hD) (hrun := hrun)
      (hts := hts) (hrec := hrec) (haman := haman) (hms := hms)
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ := manR_sched_aux_sched (T := T) (k := k) (hD := hD)
  obtain ⟨hV1, hV2, hσratio⟩ := manR_sched_aux_Vk (T := T) (k := k) (hD := hD)
  obtain ⟨-, hNr⟩ := manR_sched_aux_Nk (T := T) (k := k) (hD := hD)
  obtain ⟨-, hWsum, hfs⟩ := manR_sched_aux_fanSum (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (hms := hms)
  obtain ⟨hAρ1, hσk1W⟩ := manR_sched_aux_rho (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman) (hms := hms)
  have herr := manR_sched_aux_err0 (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman)
  have hsizes := manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman)
  obtain ⟨hscal1, -, -, -⟩ :=
    TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hrun.1.pl hSR.t_mono
  obtain ⟨he4, he42, he41, he615, he5, he999, he123⟩ := Tower.chain_drive_man_budget_aux_expnum
  have hNeq : T'.pl.N k = T.pl.N k := (hscal1 k le_rfl).2.2.2.1
  have hψk1 : 0 < T'.pl.psi0 k := by
    have := (hsizes.2.2.1 (k - 1) (by omega)).1; rwa [Nat.sub_add_cancel hk] at this
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.pl.steerSched k * T.pl.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i :=
    ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1nn : 0 ≤ W1 := by rw [hW1def]; exact (mul_pos (hσ (k - 1) (by omega)).2 hψk1).le
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by rw [hW1def, hVk1def]; exact (hbuilt k hk le_rfl).1
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hE0 : 0 ≤ E := by
    rw [hEdef]
    exact Finset.sum_nonneg fun i hi ↦
        mul_nonneg (hεold i (Finset.mem_range.1 hi)).1 (hσ i (Finset.mem_range.1 hi).le).2.le
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg (hsizes.1 k (by omega)).1
          (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) :=
          mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (16286 : ℝ) ≤ W := by linarith
  have hdur0 : 0 ≤ U - T'.pl.manStart (k + 1) := by linarith [hU.1]
  have hdur : (U - T'.pl.manStart (k + 1)) * W ≤ 3.8 := by
    have h := helapsed hms
    rw [hWdef, mul_comm (T'.pl.sigmaFlat k)]
    have : (U - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (by linarith [hU.2]) (mul_pos hψ0' hσkpos).le
    linarith
  have hεsum : 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k ≤ 1.85e-8 := by
    have hag := hrun.1
    have hagree := Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hag.pl hSR.t_mono
    have hepsJ : ∀ i, 1 ≤ i → i ≤ k → T'.epsJRing Cε i = T.pl.epsJ Cε i := by
      intro i hi1 hi
      rw [K0i_epsJRing_succ T' Cε i hi1]
      unfold Tower.TowerData.epsJ Tower.TowerData.gaugeJ Tower.TowerData.N
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), (hag.pl.params i hi).1]
    have heps0 : T'.epsJRing Cε 0 = T.epsJRing Cε 0 := by
      unfold TowerData.epsJRing TowerData.gaugeL TowerData.betaL
      rw [ite_eq_left rfl, ite_eq_left rfl, (hagree 1 hk).2.1, (hag.pl.params 1 hk).1]
    obtain ⟨hab1, -⟩ := hD.abs10
    have h3 := (Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10).2.2
    have hT0 : T.pl.epsJ Cε 0 = 0 := by simp [Tower.TowerData.epsJ]
    obtain ⟨-, hε0small, -⟩ := hD.eps0
    unfold TowerEstimates.epsUpTo
    rw [← Finset.sum_div, mul_div_cancel₀ _ (by norm_num : (1.84 : ℝ) ≠ 0)]
    have hterm : ∀ i ∈ Finset.range k, T'.epsJRing Cε i ≤
        T.pl.epsJ Cε i + (if i = 0 then 1e-10 else 0) := by
      intro i hi
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; rw [heps0, hT0, ite_eq_left rfl]; linarith
      · rw [hepsJ i hpos (Finset.mem_range.1 hi).le, ite_eq_right (by omega)]; linarith
    have h4 : ∑ i' ∈ Finset.range k, T'.epsJRing Cε i' ≤
        (∑ i' ∈ Finset.range k, T.pl.epsJ Cε i') + 1e-10 := by
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' (Finset.range k) 0 (fun _ ↦ (1e-10 : ℝ))]
      split_ifs <;> linarith
    have h5 : ∑ i' ∈ Finset.range k, T.pl.epsJ Cε i' ≤ ∑ i' ∈ Finset.range (k + 1),
        T.pl.epsJ Cε i' := by
      rw [Finset.sum_range_succ]; linarith [(hab1 k le_rfl).1]
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)] at h3
    linarith
  intro u hu
  have hut : u ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨hΩ, hΩk, hAk, hAi, hG, hAsum, hAρ, hAf⟩ :=
    manR_sched_aux_windows (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
        (u := u) (hu := hut)
  have hgeom := manR_sched_aux_geom (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hut)
  obtain ⟨hfan1, -, hord, hψb, -⟩ := manR_sched_aux_fan (hD := hD) (hrun := hrun) (hts := hts)
      (hrec := hrec) (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hut)
  have hAkpos : 0 < T'.pl.Agrad k u :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) hAk.1
  have hGb : ‖T'.pl.Glt k u‖ ≤ 1.1405 * T'.pl.Aflat (k - 1) := by
    refine hG.trans ?_
    have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ≤ ∑ i ∈ Finset.range k,
        1.1404 * T'.pl.Aflat i := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik := Finset.mem_range.1 hi
      obtain ⟨hA0i, hAi2⟩ := hAi i hik
      obtain ⟨_, hε1⟩ := hεold i hik
      have hAfi := (hAf i hik.le).le
      calc (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ≤
            (1 + 2.7e-8) * (Real.exp 0.123 * T'.pl.Aflat i) :=
            mul_le_mul (by linarith) hAi2 hA0i (by norm_num)
        _ ≤ (1 + 2.7e-8) * (1.1403 * T'.pl.Aflat i) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he123 hAfi) (by norm_num)
        _ ≤ 1.1404 * T'.pl.Aflat i := by linarith
    rw [← Finset.mul_sum] at h1
    have := hAf (k - 1) (by omega)
    have h2 := mul_le_mul_of_nonneg_left hAsum (by norm_num : (0 : ℝ) ≤ 1.1404)
    linarith
  have hterm1 : ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u ≤ 1.36e-13 * W := by
    rw [div_le_iff₀ hAkpos]
    have h1 : ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| ≤
        (1.1405 * T'.pl.Aflat (k - 1)) * (3.3 * T'.pl.sigmaFlat k) :=
      mul_le_mul hGb hΩk (abs_nonneg _) (by have := hAf (k - 1) (by omega); positivity)
    have h2 : (1.1405 * T'.pl.Aflat (k - 1)) * (3.3 * T'.pl.sigmaFlat k) ≤
        1.1405 * (3.6e-14 * T'.pl.Aflat k * T'.pl.psi0 (k + 1)) * (3.3 * T'.pl.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAρ1 (by norm_num)) (by positivity)
    have h3 : 1.1405 * (3.6e-14 * T'.pl.Aflat k * T'.pl.psi0 (k + 1)) * (3.3 * T'.pl.sigmaFlat k) =
        1.354914e-13 * (W * T'.pl.Aflat k) := by
      cas
    have hA := (hAf k le_rfl).le
    have h5 : 0.999 * T'.pl.Aflat k ≤ T'.pl.Agrad k u :=
      (mul_le_mul_of_nonneg_right he999 hA).trans hAk.1
    have h6 : W * (0.999 * T'.pl.Aflat k) ≤ W * T'.pl.Agrad k u :=
      mul_le_mul_of_nonneg_left h5 hWpos.le
    have h7 : 0 ≤ W * T'.pl.Aflat k := mul_nonneg hWpos.le hA
    calc ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| ≤
          1.354914e-13 * (W * T'.pl.Aflat k) := by linarith [h1, h2, h3.le]
      _ ≤ 1.35864e-13 * (W * T'.pl.Aflat k) := mul_le_mul_of_nonneg_right (by norm_num) h7
      _ = 1.36e-13 * (W * (0.999 * T'.pl.Aflat k)) := by ring
      _ ≤ 1.36e-13 * (W * T'.pl.Agrad k u) := mul_le_mul_of_nonneg_left h6 (by norm_num)
      _ = 1.36e-13 * W * T'.pl.Agrad k u := by ring
  have hterm2 : ∑ i ∈ Finset.range k,
      T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u) ≤
      0.82056 * ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i * ∑ j ∈ Finset.Ico i k,
        T'.pl.psi0 (j + 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik := Finset.mem_range.1 hi
    obtain ⟨-, -, hsin, -⟩ := hgeom i hik
    have hΩ0 := (hord i hik).2.2
    have hΩi := hΩ i hik
    rw [abs_of_nonneg hΩ0] at hΩi
    have hS0 : 0 ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) := by
      have : 0 ≤ ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) :=
        Finset.sum_nonneg fun j hj ↦ (hψb j (Finset.mem_Ico.1 hj).2).1.le
      positivity
    calc T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u) ≤
          T'.pl.Omega i u * (0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) :=
          mul_le_mul_of_nonneg_left hsin hΩ0
      _ ≤ (2.63 * T'.pl.sigmaFlat i) * (0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) :=
        mul_le_mul_of_nonneg_right hΩi hS0
      _ = _ := by ring
  have hterm5 : ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
      0.82056 * (∑ i ∈ Finset.range k,
            T'.pl.sigmaFlat i * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1)) + E := by
    rw [hEdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hik := Finset.mem_range.1 hi
    obtain ⟨hperp, hcos, -, -⟩ := hgeom i hik
    have hΩi := hΩ i hik
    have hab : |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))|
        ≤ 0.312 * ∑ j ∈ Finset.Ico i k, T'.pl.psi0 (j + 1) := by
      rw [abs_mul]
      have h1 := mul_le_mul hcos hperp (abs_nonneg _) zero_le_one
      linarith
    have h2 := mul_le_mul hΩi hab (abs_nonneg _) (by have := (hσ i hik.le).2; positivity)
    linarith
  have hB : ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
      (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
      1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) ≤
      1.36e-13 * W + 0.82068 * W1 + 3.8e-10 * W := by
    have h3 : 1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) ≤
        1.85e-8 * (0.02 * W) :=
      mul_le_mul hεsum hσk1W (hσ (k - 1) (by omega)).2.le (by norm_num)
    have h2 : 0.82056 * ∑ i ∈ Finset.range k, T'.pl.sigmaFlat i * ∑ j ∈ Finset.Ico i k,
        T'.pl.psi0 (j + 1) ≤ 0.82056 * (1.00014 * W1) := by
      rw [hW1def]; exact mul_le_mul_of_nonneg_left hfs (by norm_num)
    linarith [hterm1, hterm2, hW1nn, hWpos]
  have hL : T'.epsJRing Cε k * T'.pl.sigmaFlat k *
      (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
      ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
            inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤ 3e-14 * W + 0.82068 * W1 + E := by
    have hNr' : T'.pl.N k ^ (-(1 / 2 : ℝ)) ≤ 1e-15 := by rw [hNeq]; exact hNr
    have hNr0 : 0 ≤ T'.pl.N k ^ (-(1 / 2 : ℝ)) := by
      rw [hNeq]
      refine Real.rpow_nonneg ?_ _
      unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; unfold Layer.LayerParams.N;
          exact (Real.exp_pos _).le
    have hεσ : T'.epsJRing Cε k * T'.pl.sigmaFlat k ≤ 2.7e-4 * T'.pl.psi0 (k + 1) * W := by
      have h1 := mul_le_mul_of_nonneg_right hεk hσkpos.le
      have h2 : 2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * T'.pl.sigmaFlat k =
          2.7e-4 * T'.pl.psi0 (k + 1) * W := by rw [hWdef]; ring
      linarith [h1, h2.le]
    have hfac : 1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1) ≤
        1 + 7e-15 / T'.pl.psi0 (k + 1) := by
      have :=
        div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hNr' (by norm_num : (0 : ℝ) ≤ 7)) hψ0'.le
      linarith
    have hfac0 : 0 ≤ 1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1) := by positivity
    have h4 : T'.epsJRing Cε k * T'.pl.sigmaFlat k *
        (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) ≤
        2.7e-4 * T'.pl.psi0 (k + 1) * W * (1 + 7e-15 / T'.pl.psi0 (k + 1)) :=
      mul_le_mul hεσ hfac hfac0 (by positivity)
    have h5 : 2.7e-4 * T'.pl.psi0 (k + 1) * W * (1 + 7e-15 / T'.pl.psi0 (k + 1)) =
        2.7e-4 * (T'.pl.psi0 (k + 1) + 7e-15) * W := by
      field_simp
    rw [h5] at h4
    have h6 : 2.7e-4 * (T'.pl.psi0 (k + 1) + 7e-15) * W ≤ 3e-14 * W := by
      have : 2.7e-4 * (T'.pl.psi0 (k + 1) + 7e-15) ≤ 3e-14 := by linarith [hψsmall]
      exact mul_le_mul_of_nonneg_right this hWpos.le
    linarith [hterm5, hW1nn]
  rw [hWdef, hW1def, hEdef] at *
  exact ⟨hB, hL⟩

set_option maxHeartbeats 800000 in
-- 394161 heartbeats: 11 `linarith`, 5 `positivity`, 5 `norm_num`; 148-line proof, 19-line statement
/-- The gradient ratio term of the manoeuvre stays below `2·10⁻⁵`. -/
private theorem manR_budget_s_unq_2_aux_rate2
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      ‖T'.pl.xiN (k + 1) u‖ / inner ℝ (perp (T'.pl.xiN (k + 1) u))
        ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) *
          ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
            T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u
        ≤ 2e-5 := by
  obtain ⟨_, hk, _, ht0D, _, _, _, _, _, _, _, _, hψ0, _, hεold, _⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  obtain ⟨_, hlev_lo, hlev_hi, _, _, hσkpos, _⟩ :=
    manR_sched_aux_link K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    manR_sched_aux_link2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman hms
  obtain ⟨hV1, hV2, _⟩ := manR_sched_aux_Vk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  obtain ⟨-, _⟩ := manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  obtain ⟨-, _, _⟩ := manR_sched_aux_fanSum K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ ts hD hrun hts hrec haman hms
  obtain ⟨hAρ1, hσk1W⟩ := manR_sched_aux_rho K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ ts hD hrun hts hrec haman hms
  obtain ⟨_, _, _, _, _, he999, he123⟩ := BoussinesqBlowup.Tower.chain_drive_man_budget_aux_expnum
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.pl.steerSched k * T.pl.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i :=
    ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  intro u hu
  have hut : u ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
  obtain ⟨_, _, hAk, hAi, _, hAsum, _, hAf⟩ :=
    manR_sched_aux_windows K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c
        T' t₁ ts hD hrun hts hrec u hut
  have hAkpos : 0 < T'.pl.Agrad k u :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) (hAf k le_rfl)) hAk.1
  have hkh := hkhatU u hu
  have hkpos : 0 < T'.pl.khat k u := by linarith
  have hcap := hcapU u hu
  have hxk : T'.pl.xiN k u ≠ 0 :=
    (manR_sched_aux_units K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman u hut).2.2.1 k le_rfl
  have hunit : ‖(‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hxk)]
  have hpars := BoussinesqBlowup.Tower.chain_drive_man_budget_aux_parseval (T'.pl.xiN (k + 1) u)
      ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) hunit
  have hkdef : inner ℝ (perp (T'.pl.xiN (k + 1) u)) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) =
      T'.pl.khat k u := rfl
  have hC : inner ℝ (T'.pl.xiN (k + 1) u) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) =
      T'.pl.childC k u * T'.pl.khat k u / T'.pl.psi0 (k + 1) := by
    have : T'.pl.childC k u =
        T'.pl.psi0 (k + 1) * inner ℝ (T'.pl.xiN (k + 1) u) ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) /
        T'.pl.khat k u := rfl
    rw [this]; field_simp
  rw [hkdef]
  rw [hC, hkdef] at hpars
  have hQ0 : 0 ≤ T'.pl.khat k u * (1 + 7 / T'.pl.psi0 (k + 1)) := by positivity
  have hQ : ‖T'.pl.xiN (k + 1) u‖ ≤ T'.pl.khat k u * (1 + 7 / T'.pl.psi0 (k + 1)) := by
    have h1 : (T'.pl.childC k u * T'.pl.khat k u / T'.pl.psi0 (k + 1)) ^ 2 ≤
        (7 * T'.pl.khat k u / T'.pl.psi0 (k + 1)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _)
      have := abs_le.1 hcap
      nlinarith
    have h2 : ‖T'.pl.xiN (k + 1) u‖ ^ 2 ≤ (T'.pl.khat k u * (1 + 7 / T'.pl.psi0 (k + 1))) ^ 2 := by
      rw [hpars]
      have h3 : (T'.pl.khat k u * (1 + 7 / T'.pl.psi0 (k + 1))) ^ 2 =
          T'.pl.khat k u ^ 2 + 2 * T'.pl.khat k u * (7 * T'.pl.khat k u / T'.pl.psi0 (k + 1)) +
            (7 * T'.pl.khat k u / T'.pl.psi0 (k + 1)) ^ 2 := by
        ring
      rw [h3]
      have : 0 ≤ 2 * T'.pl.khat k u * (7 * T'.pl.khat k u / T'.pl.psi0 (k + 1)) := by positivity
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hQ0 two_ne_zero).1 h2
  have hN : (∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
      T'.epsJRing Cε k * T'.pl.Agrad k u ≤
      7.5e-14 * T'.pl.psi0 (k + 1) * T'.pl.Aflat k := by
    have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ≤
        1.1405 * T'.pl.Aflat (k - 1) := by
      have h1 : ∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ≤
          ∑ i ∈ Finset.range k, 1.1404 * T'.pl.Aflat i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hik := Finset.mem_range.1 hi
        obtain ⟨hA0i, hAi2⟩ := hAi i hik
        obtain ⟨_, hε1⟩ := hεold i hik
        have hAfi := (hAf i hik.le).le
        calc (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u ≤
              (1 + 2.7e-8) * (Real.exp 0.123 * T'.pl.Aflat i) :=
              mul_le_mul (by linarith) hAi2 hA0i (by norm_num)
          _ ≤ (1 + 2.7e-8) * (1.1403 * T'.pl.Aflat i) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he123 hAfi) (by norm_num)
          _ ≤ 1.1404 * T'.pl.Aflat i := by linarith
      rw [← Finset.mul_sum] at h1
      have := hAf (k - 1) (by omega)
      have h2 := mul_le_mul_of_nonneg_left hAsum (by norm_num : (0 : ℝ) ≤ 1.1404)
      linarith
    have h2 : T'.epsJRing Cε k * T'.pl.Agrad k u ≤
        2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * (1.1403 * T'.pl.Aflat k) :=
      mul_le_mul hεk (hAk.2.trans (mul_le_mul_of_nonneg_right he123 (hAf k le_rfl).le)) hAkpos.le
        (by positivity)
    have h3 : T'.pl.psi0 (k + 1) ^ 2 ≤ 1.1e-10 * T'.pl.psi0 (k + 1) := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hψsmall hψ0'.le
    have hAfk := (hAf k le_rfl).le
    have h4 : 2.7e-4 * T'.pl.psi0 (k + 1) ^ 2 * (1.1403 * T'.pl.Aflat k) ≤
        2.7e-4 * (1.1e-10 * T'.pl.psi0 (k + 1)) * (1.1403 * T'.pl.Aflat k) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
    have h5 := mul_le_mul_of_nonneg_left hAρ1 (by norm_num : (0 : ℝ) ≤ 1.1405)
    linarith [h1, h2, h4, h5, mul_nonneg hψ0'.le hAfk]
  have hN0 : 0 ≤ (∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
      T'.epsJRing Cε k * T'.pl.Agrad k u := by
    refine add_nonneg (Finset.sum_nonneg fun i hi ↦ ?_) (mul_nonneg hεk0 hAkpos.le)
    have hik := Finset.mem_range.1 hi
    exact mul_nonneg (by linarith [(hεold i hik).1]) (hAi i hik).1
  have hQ' : ‖T'.pl.xiN (k + 1) u‖ / T'.pl.khat k u ≤ 1 + 7 / T'.pl.psi0 (k + 1) := by
    rw [div_le_iff₀ hkpos]; linarith
  have hprod : (1 + 7 / T'.pl.psi0 (k + 1)) *
      ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
        T'.epsJRing Cε k * T'.pl.Agrad k u)
      ≤ 5.3e-13 * T'.pl.Aflat k := by
    have hAfk := (hAf k le_rfl).le
    have h1 : (1 + 7 / T'.pl.psi0 (k + 1)) * (7.5e-14 * T'.pl.psi0 (k + 1) * T'.pl.Aflat k) =
        7.5e-14 * (T'.pl.psi0 (k + 1) + 7) * T'.pl.Aflat k := by field_simp
    calc (1 + 7 / T'.pl.psi0 (k + 1)) * ((∑ i ∈ Finset.range k,
        (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) + T'.epsJRing Cε k * T'.pl.Agrad k u)
        ≤ (1 + 7 / T'.pl.psi0 (k + 1)) * (7.5e-14 * T'.pl.psi0 (k + 1) * T'.pl.Aflat k) :=
          mul_le_mul_of_nonneg_left hN (by positivity)
      _ = 7.5e-14 * (T'.pl.psi0 (k + 1) + 7) * T'.pl.Aflat k := h1
      _ ≤ 5.3e-13 * T'.pl.Aflat k := by
        have : 7.5e-14 * (T'.pl.psi0 (k + 1) + 7) ≤ 5.3e-13 := by linarith [hψsmall]
        have h2 := mul_le_mul_of_nonneg_right this hAfk
        linarith
  calc ‖T'.pl.xiN (k + 1) u‖ / T'.pl.khat k u *
        ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
          T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u
      = ‖T'.pl.xiN (k + 1) u‖ / T'.pl.khat k u *
        (((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
          T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u) := by ring
    _ ≤ (1 + 7 / T'.pl.psi0 (k + 1)) *
        (((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
          T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u) :=
        mul_le_mul_of_nonneg_right hQ' (div_nonneg hN0 hAkpos.le)
    _ = (1 + 7 / T'.pl.psi0 (k + 1)) *
        ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
          T'.epsJRing Cε k * T'.pl.Agrad k u) / T'.pl.Agrad k u := by ring
    _ ≤ 5.3e-13 * T'.pl.Aflat k / T'.pl.Agrad k u := div_le_div_of_nonneg_right hprod hAkpos.le
    _ ≤ 2e-5 := by
        rw [div_le_iff₀ hAkpos]
        have h5 := (mul_le_mul_of_nonneg_right he999 (hAf k le_rfl).le).trans hAk.1
        have := hAf k le_rfl
        linarith

/-- The gradient ratio term of the manoeuvre stays below `2·10⁻⁵` while the child slope stays below
7. -/
private theorem manR_budget_s_unq_2_aux_rate
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hms : T'.pl.manStart (k + 1) ≤ ts) (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u)
    (hB1 : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
        (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) ≤
        1.36e-13 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) +
          0.82068 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) +
        3.8e-10 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)))
    (hL1 : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      T'.epsJRing Cε k * T'.pl.sigmaFlat k *
        (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
        ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
        |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
        inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
        T'.epsJRing Cε i * T'.pl.sigmaFlat i) ≤
        3e-14 * (T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1)) +
            0.82068 * (T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k) +
        (∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i)) :
    ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
      (‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
          (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) * (U -
            T'.pl.manStart (k + 1))
        ≤ (if k = 1 then 0.0013 else 0.0007) ∧
      ((‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
          (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) +
        (T'.epsJRing Cε k * T'.pl.sigmaFlat k *
            (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
              |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
                inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
            T'.epsJRing Cε i * T'.pl.sigmaFlat i))) * (U - T'.pl.manStart (k + 1))
        ≤ (if k = 1 then 0.0013 else 0.0007) ∧
      ‖T'.pl.xiN (k + 1) u‖ / inner ℝ (perp (T'.pl.xiN (k + 1) u))
                  ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) *
          ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
                  T'.epsJRing Cε k * T'.pl.Agrad k u) /
            T'.pl.Agrad k u
        ≤ 2e-5 := by
  obtain ⟨_, hk, htk, ht0D, htks, _, htInk1, htInk, htkm1, hlay, hσsum, hεkσ,
      hψ0, hσpos1, hεold, _⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hψk : 0 < T'.pl.psi0 k := by
    have h :=
      ((manR_sched_aux_sizes0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext
          c T' t₁ ts hD hrun hts hrec haman).2.2.1 (k - 1) (by omega)).1
    rwa [Nat.sub_add_cancel hk] at h
  have hSR := hD.state.1
  obtain ⟨hbuilt, hlev_lo, hlev_hi, hϖ, hsq_hi, hσkpos, hσ⟩ :=
    manR_sched_aux_link K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman hms
  obtain ⟨⟨hψ0', hψsmall⟩, ⟨hεk0, hεk⟩, -⟩ :=
    manR_sched_aux_link2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman hms
  obtain ⟨_, hfloor, hρm, _, hkey1, hkey2⟩ :=
    manR_sched_aux_sched K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  obtain ⟨hV1, hV2, hσratio⟩ :=
    manR_sched_aux_Vk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  obtain ⟨-, hNr⟩ := manR_sched_aux_Nk K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
  obtain ⟨-, hWsum, hfs⟩ :=
    manR_sched_aux_fanSum K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext aPrevNext c T'
        t₁ ts hD hrun hts hrec haman hms
  obtain ⟨hAρ1, hσk1W⟩ := manR_sched_aux_rho K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext c T' t₁ ts hD hrun hts hrec haman hms
  have herr := manR_sched_aux_err0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts hrec haman
  obtain ⟨he4, _, he41, _, _, _, _⟩ := BoussinesqBlowup.Tower.chain_drive_man_budget_aux_expnum
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = T'.pl.sigmaFlat k * T'.pl.psi0 (k + 1) := ⟨_, rfl⟩
  obtain ⟨W1, hW1def⟩ : ∃ W1 : ℝ, W1 = T'.pl.sigmaFlat (k - 1) * T'.pl.psi0 k := ⟨_, rfl⟩
  obtain ⟨Vk, hVkdef⟩ : ∃ Vk : ℝ, Vk = T.pl.steerSched (k + 1) * T.pl.frakA k ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨Vk1, hVk1def⟩ : ∃ Vk1 : ℝ, Vk1 = T.pl.steerSched k * T.pl.frakA (k - 1) ^ (1 / 6 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = ∑ i ∈ Finset.range k, T'.epsJRing Cε i * T'.pl.sigmaFlat i :=
    ⟨_, rfl⟩
  rw [← hWdef] at hlev_lo hlev_hi hσk1W
  rw [← hVkdef] at hlev_lo hlev_hi hV1 hV2
  have hWpos : 0 < W := by rw [hWdef]; exact mul_pos hσkpos hψ0'
  have hW1le : W1 ≤ Real.exp 4e-7 * Vk1 := by rw [hW1def, hVk1def]; exact (hbuilt k hk le_rfl).1
  have hVkle : Vk ≤ 1.0428 * W := by
    have hexp : Real.exp 0.041 * Real.exp (-0.041) = 1 := by rw [← Real.exp_add]; norm_num
    have h := mul_le_mul_of_nonneg_left hlev_lo (Real.exp_pos 0.041).le
    rw [← mul_assoc, hexp, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right he41 hWpos.le)
  have hE : E ≤ 5e-6 := by rw [hEdef]; exact herr
  have hratio : W1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * (1.000001 * (1.0428 * W)) := by
    have hV : Vk1 ≤ (if k = 1 then 1.2365e-4 else 1.9e-12) * Vk := by
      split_ifs with h1
      · subst h1; rw [hVk1def, hVkdef]; exact hkey1
      · rw [hVk1def, hVkdef]; exact hkey2 k (by omega) le_rfl
    have hc : 0 ≤ (if k = 1 then (1.2365e-4 : ℝ) else 1.9e-12) := by split_ifs <;> norm_num
    have hVk1nn : 0 ≤ Vk1 := by
      rw [hVk1def]
      exact mul_nonneg ((manR_sched_aux_sizes0 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
          Λnext aPrevNext c T' t₁ ts hD hrun hts hrec haman).1 k (by omega)).1
        (Real.rpow_nonneg (by linarith [hfloor (k - 1) (by omega)]) _)
    calc W1 ≤ Real.exp 4e-7 * Vk1 := hW1le
      _ ≤ 1.000001 * Vk1 := mul_le_mul_of_nonneg_right he4 hVk1nn
      _ ≤ 1.000001 * ((if k = 1 then 1.2365e-4 else 1.9e-12) * (1.0428 * W)) :=
          mul_le_mul_of_nonneg_left (hV.trans (mul_le_mul_of_nonneg_left hVkle hc)) (by norm_num)
      _ = _ := by ring
  have hWbig : (16286 : ℝ) ≤ W := by linarith
  have hdur0 : 0 ≤ U - T'.pl.manStart (k + 1) := by linarith [hU.1]
  have hdur : (U - T'.pl.manStart (k + 1)) * W ≤ 3.8 := by
    have h := helapsed hms
    rw [hWdef, mul_comm (T'.pl.sigmaFlat k)]
    have : (U - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤
        (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) :=
      mul_le_mul_of_nonneg_right (by linarith [hU.2]) (mul_pos hψ0' hσkpos).le
    linarith
  intro u hu
  obtain hB := hB1 u hu
  obtain hL := hL1 u hu
  have hfeed := manR_budget_s_unq_2_aux_rate2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext hD c T' t₁ hrun ts hts hrec haman hms U hU hcapU hkhatU u hu
  rw [← hWdef, ← hW1def] at hB
  rw [← hWdef, ← hW1def, ← hEdef] at hL
  refine ⟨?_, ?_, hfeed⟩
  · have hBW : ‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
        (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
        1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1) ≤
          (if k = 1 then 1.0583e-4 else 3.9e-10) * W := by
      split_ifs at hratio with h1
      · rw [ite_eq_left h1]; linarith [hB, hratio]
      · rw [ite_eq_right h1]; linarith [hB, hratio]
    have h := mul_le_mul_of_nonneg_right hBW hdur0
    split_ifs at h with h1
    · rw [ite_eq_left h1]
      have h2 : 1.0583e-4 * W * (U - T'.pl.manStart (k + 1)) =
          1.0583e-4 * ((U - T'.pl.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
    · rw [ite_eq_right h1]
      have h2 : 3.9e-10 * W * (U - T'.pl.manStart (k + 1)) =
          3.9e-10 * ((U - T'.pl.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
  · have hBLW : (‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
          (∑ i ∈ Finset.range k, T'.pl.Omega i u * Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
          1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) +
        (T'.epsJRing Cε k * T'.pl.sigmaFlat k *
          (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
          ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
              |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
                inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
            T'.epsJRing Cε i * T'.pl.sigmaFlat i)) ≤ (if k = 1 then 2.1165e-4 else 1e-9) * W := by
      have hEW : E ≤ 3.1e-10 * W := by linarith [hE, hWbig]
      split_ifs at hratio with h1
      · rw [ite_eq_left h1]; linarith [hB, hL, hratio, hEW]
      · rw [ite_eq_right h1]; linarith [hB, hL, hratio, hEW]
    have h := mul_le_mul_of_nonneg_right hBLW hdur0
    split_ifs at h with h1
    · rw [ite_eq_left h1]
      have h2 : 2.1165e-4 * W * (U - T'.pl.manStart (k + 1)) =
          2.1165e-4 * ((U - T'.pl.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]
    · rw [ite_eq_right h1]
      have h2 : 1e-9 * W * (U - T'.pl.manStart (k + 1)) =
          1e-9 * ((U - T'.pl.manStart (k + 1)) * W) := by ring
      rw [h2] at h; linarith [hdur]

/-- The error budget of the manoeuvre: while the child coordinate stays below 7 and the parent tilt
below `π/2`, the errors from the older layers and the parent jets are bounded pointwise and
integrated over the manoeuvre, the gradient ratio term is at most `2·10⁻⁵`, and the flat amplitude
of the child is positive. -/
theorem manR_budget
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (htk : T.pl.t k < ts)
    (helapsed : T'.pl.manStart (k + 1) ≤ ts →
      (ts - T'.pl.manStart (k + 1)) * (T'.pl.psi0 (k + 1) * T'.pl.sigmaFlat k) ≤ 3.8)
    (hov : ∀ sv : ℝ, Evolution.Tower.Crossed T'.pl k sv → T'.pl.slow k ts ≤ sv + c.D + 1 / 20)
    (hrec : ∀ s ∈ Icc (T.pl.t k) ts, Tower.StageCond T.pl T'.pl k s ∧
      StagePDE (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cr T' k s ∧ StageJets Cε T' k s)
    (hcar : ∀ s ∈ Icc (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hgrow : ∀ s ∈ Ioc (T.pl.t k) ts, (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b).layerPropOn T' Cr k s)
    (hms : T'.pl.manStart (k + 1) ≤ ts)
    (haman : T'.pl.manStart (k + 1) ≤ ts → aPrevNext = T'.pl.frakAman k)
    (hexc : ∀ t' ∈ Icc (T.pl.t k) ts, (t' ≤ T'.pl.manStart (k + 1) → T'.pl.tauTilt k t' = 0) ∧
      (T'.pl.manStart (k + 1) ≤ t' → |T'.pl.tauTilt k t'| < Real.pi / 2))
    (U : ℝ) (hU : U ∈ Icc (T'.pl.manStart (k + 1)) ts)
    (hcapU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, |T'.pl.childC k u| ≤ 7)
    (hlevU : ∀ u ∈ Icc (T.pl.t k) U, 0 < inner ℝ (perp (T'.pl.xiN (k + 1) u)) (T'.pl.xiN k u))
    (hkhatU : ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U, 1 / 2 ≤ T'.pl.khat k u) :
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        |T'.pl.childC k u| ≤ 7 ∧
        (∀ i, i ≤ k → T'.pl.xi i u ≠ 0) ∧
        2 * T'.epsJRing Cε k * T'.pl.sigmaFlat k +
            (∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
                |2 * inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
                  inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
              2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i))
          ≤ (if k = 1 then 3.0e-4 else 3.5e-12) * T'.pl.varpiS k ∧
        T'.pl.psi0 (k + 1) * (T'.epsJRing Cε k * T'.pl.sigmaFlat k +
            ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| + 2 * T'.epsJRing Cε i * T'.pl.sigmaFlat i)) +
          49 * (T'.epsJRing Cε k * T'.pl.sigmaFlat k * T'.pl.N k ^ (-(1 / 2 : ℝ))) /
            T'.pl.psi0 (k + 1)
          ≤ (if k = 1 then 5e-11 else 6e-12) * T'.pl.varpiS k) ∧
    ((∀ i, i < k → 0 ≤ T'.epsJRing Cε i ∧ T'.pl.sigmaFlat i ≤ T'.pl.sigmaFlat (k - 1)) ∧
      ∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        (∀ i, i < k → T'.pl.xiN i u ≠ 0 ∧ T'.pl.phiAng i u ∈ Ioo 0 Real.pi ∧
            T'.pl.phiAng k u ≤ T'.pl.phiAng i u ∧
            T'.pl.phiAng i u - T'.pl.phiAng k u ≤ Real.pi / 2 ∧ 0 ≤ T'.pl.Omega i u) ∧
        (‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
            (∑ i ∈ Finset.range k, T'.pl.Omega i u *
              Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
            1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) * (U -
              T'.pl.manStart (k + 1))
          ≤ (if k = 1 then 0.0013 else 0.0007)) ∧
    (∀ u ∈ Icc (T'.pl.manStart (k + 1)) U,
        |T'.pl.childC k u| ≤ 7 ∧
        ((‖T'.pl.Glt k u‖ * |T'.pl.Omega k u| / T'.pl.Agrad k u +
            (∑ i ∈ Finset.range k, T'.pl.Omega i u *
              Real.sin (T'.pl.phiAng i u - T'.pl.phiAng k u)) +
            1.84 * TowerEstimates.epsUpTo (T'.epsJRing Cε) k * T'.pl.sigmaFlat (k - 1)) +
          (T'.epsJRing Cε k * T'.pl.sigmaFlat k *
            (1 + 7 * T'.pl.N k ^ (-(1 / 2 : ℝ)) / T'.pl.psi0 (k + 1)) +
            ∑ i ∈ Finset.range k, (|T'.pl.Omega i u| *
                |inner ℝ (Tower.unitVec (T'.pl.xi i u)) (Tower.unitVec (T'.pl.xi k u)) *
                  inner ℝ (Tower.unitVec (T'.pl.xi i u)) (perp (Tower.unitVec (T'.pl.xi k u)))| +
              T'.epsJRing Cε i * T'.pl.sigmaFlat i))) * (U - T'.pl.manStart (k + 1))
          ≤ (if k = 1 then 0.0013 else 0.0007) ∧
        ‖T'.pl.xiN (k + 1) u‖ / inner ℝ (perp (T'.pl.xiN (k + 1) u))
            ((‖T'.pl.xiN k u‖)⁻¹ • T'.pl.xiN k u) *
            ((∑ i ∈ Finset.range k, (1 + T'.epsJRing Cε i) * T'.pl.Agrad i u) +
              T'.epsJRing Cε k * T'.pl.Agrad k u) /
              T'.pl.Agrad k u
          ≤ 2e-5) ∧
    (∀ u ∈ Icc (T.pl.t k) U, |T'.pl.tauTilt k u| < Real.pi / 2) ∧ 0 < T'.pl.Aflat4 (k + 1) := by
  have hk : 1 ≤ k := hD.hk
  obtain ⟨_, -, _, ht0D, _, _, -, -, -, _, -, -, _, _, hεold, -⟩ :=
    chainR_drive_window_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext c T' t₁ ts hD hrun hts
  have hsizes := manR_sched_aux_sizes0 (hD := hD) (hrun := hrun) (hts := hts) (hrec := hrec)
      (haman := haman)
  have hBud := manR_budget_s_cyl_3_aux_budget K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext
    c T' t₁ ts hD hrun hts hrec haman hms hexc U hU hcapU
  have hR1 := manR_budget_s_rd_1_aux_rate1 (hD := hD) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (hreg := hreg)
    (ts := ts) (hts := hts) (htk := htk) (helapsed := helapsed) (hov := hov) (hrec := hrec)
      (haman := haman) (hcar := hcar)
    (hgrow := hgrow) (hms := hms) (hexc := hexc) (U := U) (hU := hU) (hcapU := hcapU)
      (hlevU := hlevU) (hkhatU := hkhatU)
  have hR := manR_budget_s_unq_2_aux_rate (hD := hD) (c := c) (T' := T') (t₁ := t₁)
      (hrun := hrun) (ts := ts)
    (hts := hts) (helapsed := helapsed) (hrec := hrec) (haman := haman) (hms := hms) (U := U)
      (hU := hU) (hcapU := hcapU)
    (hkhatU := hkhatU) (hB1 := fun u hu ↦ (hR1 u hu).1) (hL1 := fun u hu ↦ (hR1 u hu).2)
  have hTilt := manR_sched_aux_tilt (hts := hts) (hms := hms) (hexc := hexc)
  have hA4 := manR_budget_s_cyl_3_aux_aflat4 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext
      Λnext aPrevNext
    hD c T' t₁ hrun hB' ts hts htk hcar hgrow
  have hfrak := hsizes.2.1
  have hmono : ∀ i n, i ≤ n → n ≤ k → T.pl.frakA i ≤ T.pl.frakA n := by
    intro i n hin hnk
    induction n, hin using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih =>
      have h1 := ih (by omega)
      have h2 := (hfrak (m + 1) hnk).2.2 (by omega)
      rw [Nat.add_sub_cancel] at h2
      have h3 := (hfrak m (by omega)).1
      linarith
  refine ⟨hBud, ⟨fun i hi ↦ ⟨(hεold i hi).1, ?_⟩, fun u hu ↦ ⟨fun i hi ↦ ?_, (hR u hu).1⟩⟩,
    fun u hu ↦ ⟨hcapU u hu, (hR u hu).2.1, (hR u hu).2.2⟩, fun u hu ↦
      hTilt u ⟨hu.1, hu.2.trans hU.2⟩, hA4⟩
  · rw [(hfrak i hi.le).2.1, (hfrak (k - 1) (by omega)).2.1]
    exact Real.sqrt_le_sqrt (hmono i (k - 1) (by omega) (by omega))
  · have hut : u ∈ Icc (T.pl.t k) ts := ⟨ht0D.le.trans hu.1, hu.2.trans hU.2⟩
    obtain ⟨hfan1, -, hord, -, -⟩ := manR_sched_aux_fan (hD := hD) (hrun := hrun)
        (hts := hts) (hrec := hrec)
      (haman := haman) (hms := hms) (hexc := hexc) (u := u) (hu := hut)
    exact ⟨(hfan1 i hi.le).1, (hfan1 i hi.le).2.2, (hord i hi).1, (hord i hi).2.1, (hord i hi).2.2⟩

end Chain
end Tower
end EulerBlowup.Ring
