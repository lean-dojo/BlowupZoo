/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.Iteration.ExactEquation
import BoussinesqBlowup.Original.Layer.Strain
import BoussinesqBlowup.Original.Layer.TimeRates.Shear.NonlocalShear
import Mathlib.Analysis.Calculus.ContDiff.Bounds

public import BoussinesqBlowup.Original.Layer.TimeRates.Shear.StructuredShear.CorrectorRows
import BoussinesqBlowup.Original.Lit.PotentialTheory

/-!
# Time rows of the structured shear

Bounds the time derivatives of the whole shear decomposition and of the shear at the site
(`timeRows_shearDecomp`, `timeRows_siteShear`) and of the cross term at the site
(`timeRows_leverCross`). They combine into the structured shear rows `StructuredShearTimeRows`
(`structuredShearTimeRows`) with the threshold `NthrSS` (`nthrSS_spec`). The rows of
`shearDelta` and of the corrector coefficient are in
`BoussinesqBlowup.Layer.TimeRates.Shear.StructuredShear.CorrectorRows`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal
namespace BoussinesqBlowup
namespace Layer

set_option maxHeartbeats 400000 in
-- 278374 heartbeats: 35 `simp`, 13 `positivity`, 3 `nlinarith`; 468-line proof, 24-line statement

/-- Time rows of the shear decomposition of the layer. Above a threshold, after the ramp, with
background time data of order `i ≤ m0` with rate `L ≥ Nprev` and time rows `bbar L ^ a` on `[t₁, τ]`
and `bbarE L ^ a` on the stage of the amplitude generator, there is a function `δ`, smooth on
`[t₁, τ]`, with `j'`-th time derivatives at most
`Cs j' (L + (bbar + bbarE) σ) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed`.

The velocity gradient `∇u_layer(0)` is smooth on `[t₁, τ]`, and the `j'`-th time derivatives of
`∇u_layer(0) + (Ω + δ) shear(ξ)` are at most
`Cs j' (L + (bbar + bbarE) σ) ^ j' N ^ (-(15/4) β) ν growth(t) θ_seed`, for `j' ≤ i + 1`. Here
`δ = -shearDelta`, and the remainder collects the node parts (`shearDecomp_node_rows`), the nonlocal
parts (`shearDecomp_nonlocal_rows`) and the correction term (`corrCoeff_timeRows`). -/
private theorem timeRows_shearDecomp (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∃ δ : ℝ → ℝ, ContDiffOn ℝ ∞ δ (Icc t₁ B.τ) ∧
      ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) (Icc t₁ B.τ) ∧
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' δ (Icc t₁ B.τ) t| ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
            (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi p.N s))
              (Icc t₁ B.τ) t‖ ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  have hP := Lit.potential_theory_R2
  by_cases hβ : 0 < β ∧ β ≤ 1 / 80
  swap
  · exact ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, fun p hpβ _ ↦ absurd ⟨hpβ ▸ p.β_pos, hpβ ▸ p.β_le⟩ hβ⟩
  obtain ⟨hβ0, hβ1⟩ := hβ
  set m0β : ℕ := Nat.floor (1 / (8 * β)) - 10 with hm0β
  set Mβ : ℕ := Nat.ceil (1 / β ^ 2) with hMβ
  set Kmax : ℕ := 2 * (m0β + 1) + 3 with hKmax
  choose Cn hCn0 Nn hN2 using fun K ↦ shearDecomp_node_rows Pr β Cg K
  choose Cnl hCnl0 Nnl hN3 using fun K ↦ shearDecomp_nonlocal_rows Pr β Cg K
  obtain ⟨Cc, hCc0, N5, hC5⟩ := corrCoeff_timeRows Pr β Cg 2
  obtain ⟨Cd, hCd0, N6, hC6⟩ := shearDecomp_delta_rows Pr β Cg
  obtain ⟨Nph, hphase⟩ := phaseHyp_of_gaugeHyp β Cg
  obtain ⟨N0, h0⟩ := piece_smooth Pr β Cg
  obtain ⟨Ns, hsmooth⟩ := uLayer_decay_smooth_aux Pr β Cg
  obtain ⟨cS, _, hSA⟩ := timeRows_siteAmps Pr
  obtain ⟨NS1, hS1⟩ := hSA β Cg
  obtain ⟨Nn', hNn'⟩ := corrector_small_aux_unifN Nn Kmax
  obtain ⟨Nnl', hNnl'⟩ := corrector_small_aux_unifN Nnl Kmax
  set Kβ : ℝ := (Mβ : ℝ) * ((2 : ℝ) ^ Mβ + 1) * 2 with hKβ
  obtain ⟨Nab, hNab⟩ := polylog_absorb Kβ 0 (3 / 4 * β) (by positivity)
  set CV : ℝ := ‖fderiv ℝ (corrVel Pr) 0‖ with hCV
  have hCV0 : 0 ≤ CV := norm_nonneg _
  set Cs : ℕ → ℝ := fun j' ↦ Cd j' + Cn (2 * j' + 3) j' + Cnl (2 * j' + 3) j' +
      Cc j' * CV + 1 with hCs
  have hCs0 : ∀ n, 0 ≤ Cs n := fun n ↦ by
    have := hCd0 n; have := hCn0 (2 * n + 3) n; have := hCnl0 (2 * n + 3) n; have :=
      hCc0 n; simp only [hCs]; positivity
  refine ⟨Cs, hCs0, max (max (max (max Nn' Nnl') (max N5 N6)) (max (max Nph N0) (max Ns NS1)))
      (max Nab (Real.exp 1)), ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hamp bbarE hbbarE hNL hampE
  simp only [max_le_iff] at hpN
  obtain ⟨⟨⟨⟨hNn, hNnl⟩, hN5, hN6⟩, ⟨hNph, hN0⟩, hNs, hNS1⟩, hNab', -⟩ := hpN
  have hm0 : p.m0 = m0β := by simp [LayerParams.m0, hm0β, hpβ]
  have hM : p.M = Mβ := by simp [LayerParams.M, hMβ, hpβ]
  set J := Icc B.tIn B.τ
  set J' := Icc t₁ B.τ
  have hNprev1 : 1 ≤ Nprev := hG.Nprev.1
  have ht₁0 : B.tIn ≤ t₁ := by have := inv_pos.2 (lt_of_lt_of_le one_pos hNprev1); linarith
  have hJ'J : J' ⊆ J := Icc_subset_Icc ht₁0 le_rfl
  have hU' : UniqueDiffOn ℝ J' := uniqueDiffOn_Icc ht₁τ
  have ht₁J' : t₁ ∈ J' := left_mem_Icc.2 ht₁τ.le
  have hL1 : 1 ≤ L := hNprev1.trans hNL
  set N := p.N
  have hNpos : 0 < N := Real.exp_pos _
  have hN1 : 1 ≤ N := (Real.one_le_exp zero_le_one).trans hG.N_ge
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar0 : 0 ≤ bbar := by
    have h := hamp 0 (Nat.zero_le _) t₁ ht₁J'
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hnu : 0 ≤ B.nu κ N := by unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set rr : ℝ := L + (bbar + bbarE) * B.sigma κ with hrr
  have hr1 : ∀ n : ℕ, (L + bbar * B.sigma κ) ^ n ≤ rr ^ n := fun n ↦
    pow_le_pow_left₀ (by positivity) (by rw [hrr]; nlinarith) n
  have hr2 : ∀ n : ℕ, (L + bbarE * B.sigma κ) ^ n ≤ rr ^ n := fun n ↦
    pow_le_pow_left₀ (by positivity) (by rw [hrr]; nlinarith) n
  have hcap : ∀ j' ≤ i + 1, 2 * (2 * j' + 3) + 2 ≤ 2 * p.M + 3 := fun j' hj' ↦ by
    have hi' : i ≤ Nat.floor (1 / (8 * β)) - 10 := by have h := hi; rw [hm0, hm0β] at h; exact h
    rw [hM, hMβ]; exact timeRows_shearDecomp_aux_cap hβ0 hβ1 hj' hi'
  have hKle : ∀ j' ≤ i + 1, 2 * j' + 3 ≤ Kmax := fun j' hj' ↦ by rw [hKmax]; omega
  have hc2 := fun j' (hj' : j' ≤ i + 1) ↦
      hN2 (2 * j' + 3) p hpβ ((hNn' _ (hKle j' hj')).trans hNn) R K Nprev hG hH hA
    i L hBg t₁ bbar ht₁ ht₁τ hamp (hcap j' hj')
  have hc3 := fun j' (hj' : j' ≤ i + 1) ↦
      hN3 (2 * j' + 3) p hpβ ((hNnl' _ (hKle j' hj')).trans hNnl) R K Nprev hG hH hA
    i L hBg t₁ bbarE ht₁ ht₁τ hNL hbbarE hampE
  have hc5 := hC5 p hpβ hN5 R K Nprev hG hH hA i L hBg hi t₁ bbarE ht₁0 ht₁τ hNL hbbarE hampE
  have hc6 := hC6 p hpβ hN6 R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hamp
  have hsa := hS1 p hpβ hNS1 R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hamp
  have hsm := h0 p hpβ hN0 R K Nprev hG hH
  set g : ℕ → ℕ × Fin 2 → ℝ → R2 → ℝ :=
    fun j lq s ↦ (piece Pr p R Nprev (j + 1)).om.g lq.1 lq.2 s with hgdef
  set sj : ℕ → Finset (ℕ × Fin 2) := fun j ↦
    Finset.range ((piece Pr p R Nprev (j + 1)).om.L + 1) ×ˢ (Finset.univ : Finset (Fin 2)) with hsj
  set F2 : ℕ → ℕ → ℕ × Fin 2 → ℝ → (R2 →L[ℝ] R2) := fun K' j lq s ↦
    fderiv ℝ (uK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K') 0 -
      (g j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • shearCLM (R.xi N s) with hF2
  set F3 : ℕ → ℕ → ℕ × Fin 2 → ℝ → (R2 →L[ℝ] R2) := fun K' j lq s ↦
    fderiv ℝ (biotSavart (rK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K'))
      0 with hF3
  set V : R2 →L[ℝ] R2 := fderiv ℝ (corrVel Pr) 0
  set δ : ℝ → ℝ := fun s ↦ -shearDelta Pr p R Nprev s with hδ
  have hdec : ∀ (K' : ℕ), ∀ s ∈ J', fderiv ℝ (uLayer Pr p R Nprev s) 0 +
      (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi N s) =
      (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, (if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0)) +
        corrCoeff Pr p R Nprev s • V := by
    intro K' s hs
    have hsJ : s ∈ J := hJ'J hs
    have hXs : ContDiff ℝ ∞ (R.X s) := uLayer_decay_X_aux R s
    have hph := hphase p hpβ hNph R K Nprev hG hH s hsJ
    obtain ⟨hsp, hball⟩ := layer_tsupport_subset_seedSupp Pr p R K Nprev hH s hsJ
    obtain ⟨hΩsm, -, -⟩ := hsmooth p hpβ hNs R K Nprev hG hH s hsJ
    have hM1 : 1 ≤ p.M := by rw [hM, hMβ]; exact Nat.one_le_ceil_iff.2 (by positivity)
    have I2 : ∀ y, omegaPieces Pr p R Nprev s y =
        ∑ j ∈ Finset.range p.M, Pres2.realOm R.X N (piece Pr p R Nprev (j + 1)) s y := by
      intro y
      unfold omegaPieces
      rw [Finset.sum_range_succ']
      have hz : Pres2.realOm R.X N (piece Pr p R Nprev 0) s y = 0 := by
        simp [piece, pieceFam, Pres2.realOm, Pres2.zero, Analysis.Pres.zero]
      rw [hz, add_zero]
    have hgq : ∀ j, 1 ≤ j → ∀ (l : ℕ) (q : Fin 2),
        ContDiff ℝ (⊤ : ℕ∞) ((piece Pr p R Nprev j).om.g l q s) ∧
        tsupport ((piece Pr p R Nprev j).om.g l q s) ⊆ Metric.ball (0 : R2) (p.gammaStar * p.ell) :=
      fun j hj l q ↦ ⟨(hsm j hj s hsJ l q).2.1.1, ((hsp j hj l q).2.1).trans hball⟩
    have hpiece := fun j (hj : 1 ≤ j) ↦
        biotSavart_realOm_eq_sum R N (piece Pr p R Nprev j) s hXs (hgq j hj)
    have hpc : ∀ j ∈ Finset.range p.M,
        ContDiff ℝ (⊤ : ℕ∞) (Pres2.realOm R.X N (piece Pr p R Nprev (j + 1)) s) ∧
        HasCompactSupport (Pres2.realOm R.X N (piece Pr p R Nprev (j + 1)) s) :=
      fun j _ ↦ ⟨(hpiece (j + 1) (Nat.succ_pos j)).2.1, (hpiece (j + 1) (Nat.succ_pos j)).2.2.1⟩
    obtain ⟨-, hSc, hbs⟩ := biotSavart_finset_sum (Finset.range p.M)
      (fun j ↦ Pres2.realOm R.X N (piece Pr p R Nprev (j + 1)) s) hpc
    have e2 : omegaPieces Pr p R Nprev s =
        fun y ↦ ∑ j ∈ Finset.range p.M, Pres2.realOm R.X N (piece Pr p R Nprev (j + 1)) s y :=
          funext I2
    have hΩc : HasCompactSupport (omegaPieces Pr p R Nprev s) := by rw [e2]; exact hSc
    set BS : ℕ → ℕ × Fin 2 → R2 → R2 := fun j lq ↦
      biotSavart (packet N lq.1 (R.X s) (Analysis.slotPhase lq.2) (g j lq s)) with hBS
    have hUfun : uLayer Pr p R Nprev s = fun y ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y) +
        corrCoeff Pr p R Nprev s • corrVel Pr y := by
      change biotSavart (fun y ↦ omegaPieces Pr p R Nprev s y +
          corrCoeff Pr p R Nprev s * Pr.χc y) = _
      rw [biotSavart_add _ _ hΩsm hΩc (contDiff_const.mul Pr.hχc.smooth)
          Pr.hχc.compact.mul_left, e2, hbs,
        biotSavart_const_mul Pr.hχc.smooth Pr.hχc.compact]
      funext y
      simp only [hBS, hsj, hgdef]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [(hpiece (j + 1) (Nat.succ_pos j)).2.2.2]
    have hBSd : ∀ j lq, Differentiable ℝ (BS j lq) := fun j lq ↦ by
      simp only [hBS]
      obtain ⟨hc, hs'⟩ := (hpiece (j + 1) (Nat.succ_pos j)).1 lq.1 lq.2
      exact (biotSavart_contDiff hP _ hc hs').differentiable (by simp)
    have hCVd : Differentiable ℝ (corrVel Pr) :=
      (biotSavart_contDiff hP _ Pr.hχc.smooth Pr.hχc.compact).differentiable (by simp)
    have hderiv : fderiv ℝ (uLayer Pr p R Nprev s) 0 =
        (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) +
          corrCoeff Pr p R Nprev s • V := by
      rw [hUfun]
      have h1 : HasFDerivAt (fun y ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, BS j lq y)
          (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j, fderiv ℝ (BS j lq) 0) 0 :=
        HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun lq _ ↦ (hBSd j lq 0).hasFDerivAt
      have h2 := (hCVd 0).hasFDerivAt.const_smul (corrCoeff Pr p R Nprev s)
      exact (h1.add h2).fderiv
    set Sh : R2 →L[ℝ] R2 := shearCLM (R.xi N s) with hSh
    have hpk : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, fderiv ℝ (BS j lq) 0 =
        if 1 ≤
          lq.1 then
          (F2 K' j lq s - F3 K' j lq s) + (g j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) •
           Sh else 0 := by
      intro j _ lq _
      by_cases hl : 1 ≤ lq.1
      · rw [ite_eq_left hl]
        obtain ⟨hgc, hgs⟩ := hgq (j + 1) (Nat.succ_pos j) lq.1 lq.2
        have hid := biotSavart_packet_sub_uK (R.X s) p.M p.gammaStar K.CX _ hph N hN1 lq.1 hl
            (g j lq s) hgc hgs K'
          (Analysis.slotPhase lq.2)
        have huK :=
          (contDiff_uK (R.X s) p.M p.gammaStar K.CX _ hph N hN1 lq.1 hl
              (g j lq s) hgc hgs K'
          (Analysis.slotPhase lq.2)).2
        have hrKfun :
            biotSavart (rK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K') =
            fun y ↦ uK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K' y -
              BS j lq y := by
          funext y
          have h := hid y
          simp only [hBS]
          rw [sub_eq_iff_eq_add] at h
          rw [h]; abel
        have huKd :
            DifferentiableAt ℝ (uK N (phiL lq.1 (R.X s))
              (Analysis.slotPhase lq.2) (g j lq s) K') 0 :=
          huK.differentiable (by simp) 0
        have hrKd :
            DifferentiableAt ℝ (biotSavart
              (rK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K')) 0 := by
          rw [hrKfun]; exact huKd.sub (hBSd j lq 0)
        have hBSfun : BS j lq = fun y ↦
            uK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K' y -
            biotSavart (rK N (phiL lq.1 (R.X s)) (Analysis.slotPhase lq.2) (g j lq s) K') y := by
          funext y; rw [hrKfun]; simp
        rw [hBSfun, fderiv_fun_sub huKd hrKd]
        simp only [hF2, hF3, hSh]
        abel
      · rw [ite_eq_right hl]
        have hl0 : lq.1 = 0 := by omega
        have hg0 : g j lq s = fun _ ↦ 0 := by
          simp only [hgdef, hl0]
          exact (piece_bands Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.2.2.2.2.1 lq.2 s
        simp only [hBS, hg0, biotSavart_packet_zero]
        exact fderiv_const_apply _
    have hLom : (piece Pr p R Nprev 1).om.L = 1 := by rfl
    have hg10 : g 0 (1, (0 : Fin 2)) s 0 = -R.Omega N (ramp Pr B Nprev) p.thetaSeed s := by
      have h := (mainPiece_coef Pr p R Nprev s 0).2.1
      have hb : R.backLabel s B.tIn 0 = 0 := map_zero _
      simp only [hgdef, zero_add]
      rw [h, hb, smul_zero, Pr.hf.eq_one 0 (by simp)]
      simp only [RecipeKin.Omega]; ring
    have hgz1 : ∀ (l : ℕ) (q : Fin 2), (l, q) ≠ (1, (0 : Fin 2)) →
        g 0 (l, q) s 0 = 0 := fun l q h ↦ by
      simp only [hgdef, zero_add]; exact ((mainPiece_coef Pr p R Nprev s 0).2.2 l q h).2
    have hite : ∀ (c : Prop) [Decidable c] (a : ℝ), (if c then a • Sh else 0) =
        (if c then a else 0) • Sh := by
      intro c _ a
      by_cases hc : c
      · rw [ite_eq_left hc, ite_eq_left hc]
      · rw [ite_eq_right hc, ite_eq_right hc, zero_smul ℝ Sh]
    have hmain :
        (∑ lq ∈ sj 0,
          (if 1 ≤ lq.1 then (g 0 lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
        (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s) • Sh := by
      simp only [hsj, zero_add, hLom]
      rw [Finset.sum_product]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.sum_univ_two, zero_add]
      simp only [le_refl, ite_true]
      rw [hgz1 1 1 (by decide), zero_mul, zero_smul ℝ Sh, add_zero, hg10, Analysis.slotPhase]
      simp
    have hcorr : (∑ j ∈ Finset.range (p.M - 1), ∑ lq ∈ sj (j + 1),
        (if 1 ≤ lq.1 then (g (j + 1) lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
        shearDelta Pr p R Nprev s • Sh := by
      simp only [shearDelta]
      rw [Finset.sum_smul (R := ℝ) (M := R2 →L[ℝ] R2)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_smul (R := ℝ) (M := R2 →L[ℝ] R2)]
      refine Finset.sum_congr rfl fun lq _ ↦ ?_
      rw [hite]
    have hleads : (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        (if 1 ≤ lq.1 then (g j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0)) =
        (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s + shearDelta Pr p R Nprev s) • Sh := by
      have hrange : Finset.range p.M = Finset.range (p.M - 1 + 1) := by rw [Nat.sub_add_cancel hM1]
      rw [hrange, Finset.sum_range_succ', hcorr, hmain,
        ← add_smul (shearDelta Pr p R Nprev s) (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s) Sh]
      congr 1; exact add_comm _ _
    have hsplit : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
        (if 1 ≤
          lq.1 then
          (F2 K' j lq s - F3 K' j lq s) +
           (g j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0) =
        (if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) +
          (if 1 ≤ lq.1 then (g j lq s 0 * Real.cos (Analysis.slotPhase lq.2)) • Sh else 0) := by
      intro j _ lq _; split_ifs <;> simp
    rw [hderiv, Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun lq hlq ↦
        (hpk j hj lq hlq).trans (hsplit j hj lq hlq)]
    simp only [Finset.sum_add_distrib]
    rw [hleads]
    have hcancel : (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s + shearDelta Pr p R Nprev s) • Sh +
        (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • Sh = 0 := by
      rw [← add_smul (-R.Omega N (ramp Pr B Nprev) p.thetaSeed s + shearDelta Pr p R Nprev s)
        (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) Sh]
      have h0 : -R.Omega N (ramp Pr B Nprev) p.thetaSeed s + shearDelta Pr p R Nprev s +
          (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) = 0 := by simp only [hδ]; ring
      rw [h0, zero_smul ℝ Sh]
    have key : ∀ (A Bv Cv D : R2 →L[ℝ] R2), Bv + D = 0 → A + Bv + Cv + D = A + Cv := by
      intro A Bv Cv D h; rw [← add_zero (A + Cv), ← h]; abel
    exact key _ _ _ _ hcancel
  have hF23 : ∀ j' ≤ i + 1, ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j, 1 ≤ lq.1 →
      ContDiffOn ℝ ∞ (F2 (2 * j' + 3) j lq) J' ∧ ContDiffOn ℝ ∞ (F3 (2 * j' + 3) j lq) J' ∧
      ∀ t ∈ J', ‖iteratedDerivWithin j' (F2 (2 * j' + 3) j lq) J' t‖ ≤
          Cn (2 * j' + 3) j' * (L + bbar * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * envScale p R (j + 1) t) ∧
        ‖iteratedDerivWithin j' (F3 (2 * j' + 3) j lq) J' t‖ ≤
          Cnl (2 * j' + 3) j' * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * envScale p R (j + 1) t) := by
    intro j' hj' j hj lq _ hl
    have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
    obtain ⟨h2s, h2r⟩ := hc2 j' hj' (j + 1) (Nat.succ_pos j) hjM lq.1 hl lq.2
    obtain ⟨h3s, h3r⟩ := hc3 j' hj' (j + 1) (Nat.succ_pos j) hjM lq.1 hl lq.2
    exact ⟨h2s, h3s, fun t ht ↦ ⟨h2r j' hj' t ht, h3r j' hj' le_rfl t ht⟩⟩
  have hsumS : ∀ j' ≤ i + 1, ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
      ContDiffOn ℝ ∞ (fun s ↦ if 1 ≤
        lq.1 then F2 (2 * j' + 3) j lq s - F3 (2 * j' + 3) j lq s else 0) J' := by
    intro j' hj' j hj lq hlq
    by_cases hl : 1 ≤ lq.1
    · simp only [hl, ite_true]; obtain ⟨h2, h3, -⟩ := hF23 j' hj' j hj lq hlq hl; exact h2.sub h3
    · simp only [hl, ite_false]; exact contDiffOn_const
  have hRS : ∀ j' ≤ i + 1, ContDiffOn ℝ ∞ (fun s ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
      (if 1 ≤ lq.1 then F2 (2 * j' + 3) j lq s - F3 (2 * j' + 3) j lq s else 0)) +
        corrCoeff Pr p R Nprev s • V) J' :=
    fun j' hj' ↦ (ContDiffOn.sum fun j hj ↦ ContDiffOn.sum fun lq hlq ↦
      hsumS j' hj' j hj lq hlq).add
      (hc5.1.smul contDiffOn_const)
  have hδs : ContDiffOn ℝ ∞ δ J' := hc6.1.neg
  have hΩs : ContDiffOn ℝ ∞ (fun s ↦ R.Omega N (ramp Pr B Nprev) p.thetaSeed s) J' := by
    have hw : ContDiffOn ℝ ∞ (fun s ↦ ramp Pr B Nprev s) J' :=
      ((Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn)
    have hD : ContDiffOn ℝ ∞ (fun s ↦ R.whatD s) J' :=
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hsa.1.2
    exact contDiffOn_const.mul ((hw.mul contDiffOn_const).mul hD)
  have hξ0 : ∀ s ∈ J', R.xi N s ≠ 0 := by
    intro s hs h
    have h1 := (hH.stretch s (hJ'J hs)).1
    have h2 : R.xi N s = N • R.xiN s := rfl
    rw [h2, smul_eq_zero] at h
    rcases h with h | h
    · exact hNpos.ne' h
    · rw [h, norm_zero] at h1; exact absurd h1 (not_le.2 (Real.rpow_pos_of_pos two_pos _))
  have hSs : ContDiffOn ℝ ∞ (fun s ↦ shearCLM (R.xi N s)) J' := by
    have h := (xiShear_timeRows ht₁τ (c := max cS 2) (le_max_right _ _) (jm := 0)
        (L := L) (by linarith) (fun s ↦ R.xi N s)
      hsa.1.1 hξ0 ?_).2.2
    · exact h.1
    · intro j hj t _
      have hj0 : j = 0 := Nat.le_zero.1 hj
      subst hj0
      simp only [iteratedDerivWithin_zero, pow_zero, mul_one]
      have : (1 : ℝ) ≤ rowG (max cS 2) 0 := by
        unfold rowG; exact one_le_pow₀ (le_trans (by norm_num) (le_max_right _ _))
      exact le_mul_of_one_le_left (norm_nonneg _) this
  have hWs : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
      (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi N s)) J' :=
    (hRS 0 (Nat.zero_le _)).congr fun s hs ↦ hdec 3 s hs
  have hUs : ContDiffOn ℝ ∞ (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0) J' := by
    have h := hWs.sub ((hΩs.add hδs).smul hSs)
    exact h.congr fun s _ ↦ (add_sub_cancel_right _ _).symm
  refine ⟨δ, hδs, hUs, ?_⟩
  intro j' hj' t ht
  refine ⟨?_, ?_⟩
  · rw [hδ, iteratedDerivWithin_fun_neg, abs_neg]
    refine (hc6.2 j' hj' t ht).trans ?_
    have hG0 : 0 ≤ B.nu κ N * (R.growth t * p.thetaSeed) :=
      mul_nonneg hnu (mul_nonneg (hA t (hJ'J ht)).1 (Real.rpow_pos_of_pos hNpos _).le)
    have h1 : Cd j' ≤ Cs j' := by
      have := hCn0 (2 * j' + 3) j'; have := hCnl0 (2 * j' + 3) j'; have :=
        hCc0 j'; simp only [hCs]; nlinarith
    have h7 : 0 ≤ N ^ (-(7 / 4 * p.β)) := Real.rpow_nonneg hNpos.le _
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul h1 (hr1 j') (pow_nonneg (by positivity) _) (hCs0 j')) h7) hG0
  · set K' : ℕ := 2 * j' + 3 with hK'
    have hEq : EqOn (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
        (R.Omega N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi N s))
        (fun s ↦ (∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
          (if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0)) +
          corrCoeff Pr p R Nprev s • V) J' := fun s hs ↦ hdec K' s hs
    rw [(iteratedDerivWithin_congr hEq) ht]
    have hin := fun j (hj : j ∈ Finset.range p.M) ↦
      shearDecomp_node_rows_aux_sum ht₁τ (sj j) _ (fun lq hlq ↦ hsumS j' hj' j hj lq hlq) j' t ht
    have hout := shearDecomp_node_rows_aux_sum ht₁τ (Finset.range p.M) _
        (fun j hj ↦ (hin j hj).1) j' t ht
    have hcV := shearDecomp_node_rows_aux_smul_const ht₁τ _ hc5.1 V j' t ht
    have h1 : ContDiffWithinAt ℝ j' (fun s ↦ ∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        (if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0)) J' t := (hout.1 t ht).of_le
          (by exact_mod_cast le_top)
    have h2 : ContDiffWithinAt ℝ j' (fun s ↦ corrCoeff Pr p R Nprev s • V) J' t :=
      (hcV.1 t ht).of_le (by exact_mod_cast le_top)
    rw [iteratedDerivWithin_fun_add ht hU' h1 h2, hout.2, hcV.2,
        Finset.sum_congr rfl fun j hj ↦ (hin j hj).2]
    have hGT0 : 0 ≤ R.growth t * p.thetaSeed :=
      mul_nonneg (hA t (hJ'J ht)).1 (Real.rpow_pos_of_pos hNpos _).le
    have hνGT : 0 ≤ B.nu κ N * (R.growth t * p.thetaSeed) := mul_nonneg hnu hGT0
    have he0 : 0 ≤ N ^ (-(4 * p.β + p.β / 2)) := Real.rpow_nonneg hNpos.le _
    have hrr0 : 0 ≤ rr := by rw [hrr]; positivity
    have hterm : ∀ j ∈ Finset.range p.M, ∀ lq ∈ sj j,
        ‖iteratedDerivWithin j' (fun s ↦
          if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) J' t‖ ≤
          (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
            (B.nu κ N * (R.growth t * p.thetaSeed)) := by
      intro j hj lq hlq
      have hR0 : 0 ≤ (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) := by
        have := hCn0 K' j'; have := hCnl0 K' j'; positivity
      by_cases hl : 1 ≤ lq.1
      · obtain ⟨h2s, h3s, hr⟩ := hF23 j' hj' j hj lq hlq hl
        obtain ⟨hb2, hb3⟩ := hr t ht
        have hf : (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) =
            F2 K' j lq - F3 K' j lq := by
          funext s; rw [ite_eq_left hl]; rfl
        rw [hf, iteratedDerivWithin_sub ht hU' ((h2s t ht).of_le (by exact_mod_cast le_top))
          ((h3s t ht).of_le (by exact_mod_cast le_top))]
        refine (norm_sub_le _ _).trans ?_
        obtain ⟨hES0, hES⟩ := corrCoeff_timeRows_aux_envScale p R (j + 1) t hN1
            (Nat.succ_pos j) hGT0
        have hνES : B.nu κ N * envScale p R (j + 1) t ≤ B.nu κ N * (R.growth t * p.thetaSeed) :=
          mul_le_mul_of_nonneg_left hES hnu
        have hνES0 : 0 ≤ B.nu κ N * envScale p R (j + 1) t := mul_nonneg hnu hES0
        calc ‖iteratedDerivWithin j' (F2 K' j lq) J' t‖ + ‖iteratedDerivWithin j' (F3 K' j lq) J' t‖
            ≤ Cn K' j' * (L + bbar * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * envScale p R (j + 1) t) +
              Cnl K' j' * (L + bbarE * B.sigma κ) ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
                (B.nu κ N * envScale p R (j + 1) t) :=
              add_le_add hb2 hb3
          _ ≤ Cn K' j' * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * (R.growth t * p.thetaSeed)) +
              Cnl K' j' * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
                (B.nu κ N * (R.growth t * p.thetaSeed)) := by
              have hc2 := hCn0 K' j'; have hc3 := hCnl0 K' j'
              exact add_le_add
                (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hr1 j') hc2) he0) hνES hνES0 (by positivity))
                (mul_le_mul (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left (hr2 j') hc3) he0) hνES hνES0 (by positivity))
          _ = (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
              (B.nu κ N * (R.growth t * p.thetaSeed)) := by ring
      · have hf : (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) = fun _ ↦
            (0 : R2 →L[ℝ] R2) := by
          cas
        rw [hf, iteratedDerivWithin_const]
        split_ifs <;> simpa using hR0
    have hcard : ∀ j ∈ Finset.range p.M, ((sj j).card : ℝ) ≤ ((2 : ℝ) ^ Mβ + 1) * 2 := by
      intro j hj
      have hjM : j + 1 ≤ p.M := Nat.succ_le_of_lt (Finset.mem_range.1 hj)
      have hL := (piece_bands Pr p R Nprev (j + 1) (Nat.succ_pos j)).2.1
      have h2 : 2 ^ (j + 1) ≤ 2 ^ Mβ := Nat.pow_le_pow_right (by norm_num) (hM ▸ hjM)
      simp only [hsj, Finset.card_product, Finset.card_range, Finset.card_univ, Fintype.card_fin]
      have : ((piece Pr p R Nprev (j + 1)).om.L + 1) * 2 ≤ (2 ^ Mβ + 1) * 2 := by omega
      exact_mod_cast this
    set X : ℝ := (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(4 * p.β + p.β / 2)) *
        (B.nu κ N * (R.growth t * p.thetaSeed)) with hX
    have hX0 : 0 ≤ X := by have := hCn0 K' j'; have := hCnl0 K' j'; positivity
    have hS1 : ‖∑ j ∈ Finset.range p.M, ∑ lq ∈ sj j,
        iteratedDerivWithin j' (fun s ↦ if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) J' t‖ ≤
          Kβ * X := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ j ∈ Finset.range p.M, ‖∑ lq ∈ sj j,
            iteratedDerivWithin j' (fun s ↦
              if 1 ≤ lq.1 then F2 K' j lq s - F3 K' j lq s else 0) J' t‖
          ≤ ∑ j ∈ Finset.range p.M, ((2 : ℝ) ^ Mβ + 1) * 2 * X := by
            refine Finset.sum_le_sum fun j hj ↦ (norm_sum_le _ _).trans ?_
            refine (Finset.sum_le_sum fun lq hlq ↦ hterm j hj lq hlq).trans ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hcard j hj) hX0
        _ = Kβ * X := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hM, hKβ]; ring
    have hS2 : ‖iteratedDerivWithin j' (corrCoeff Pr p R Nprev) J' t • V‖ ≤
        Cc j' * rr ^ j' * N ^ (-((2 : ℕ) : ℝ)) * (B.nu κ N * (R.growth t * p.thetaSeed)) * CV := by
      rw [norm_smul, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_right ((hc5.2 j' hj' t ht).trans ?_) hCV0
      exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hr2 j') (hCc0 j'))
        (Real.rpow_nonneg hNpos.le _)) hνGT
    have hKβN : Kβ * N ^ (-(4 * p.β + p.β / 2)) ≤ N ^ (-(15 / 4 * p.β)) := by
      have h := hNab N hNab'
      rw [Real.rpow_zero, mul_one] at h
      have hsplit : N ^ (-(4 * p.β + p.β / 2)) = N ^ (-(3 / 4 * β)) * N ^ (-(15 / 4 * p.β)) := by
        rw [← Real.rpow_add hNpos, hpβ]; ring_nf
      rw [hsplit, ← mul_assoc]
      refine mul_le_of_le_one_left (Real.rpow_nonneg hNpos.le _) ?_
      calc Kβ * N ^ (-(3 / 4 * β)) ≤ N ^ (3 / 4 * β) * N ^ (-(3 / 4 * β)) :=
            mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hNpos.le _)
        _ = 1 := by rw [← Real.rpow_add hNpos]; simp
    have hN2 : N ^ (-((2 : ℕ) : ℝ)) ≤ N ^ (-(15 / 4 * p.β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hpβ]; push_cast; linarith)
    have h15 : 0 ≤ N ^ (-(15 / 4 * p.β)) := Real.rpow_nonneg hNpos.le _
    refine (norm_add_le _ _).trans ((add_le_add hS1 hS2).trans ?_)
    have hc2 := hCn0 K' j'; have hc3 := hCnl0 K' j'; have hcc := hCc0 j'; have hcd := hCd0 j'
    calc Kβ * X + Cc j' * rr ^ j' * N ^ (-((2 : ℕ) : ℝ)) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) * CV
        = (Cn K' j' + Cnl K' j') * rr ^ j' * (Kβ * N ^ (-(4 * p.β + p.β / 2))) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) +
          Cc j' * CV * rr ^ j' * N ^ (-((2 : ℕ) : ℝ)) *
            (B.nu κ N * (R.growth t * p.thetaSeed)) := by rw [hX]; ring
      _ ≤ (Cn K' j' + Cnl K' j') * rr ^ j' * N ^ (-(15 / 4 * p.β)) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) +
          Cc j' * CV * rr ^ j' * N ^ (-(15 / 4 * p.β)) *
            (B.nu κ N * (R.growth t * p.thetaSeed)) := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKβN (by positivity)) hνGT
          · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN2 (by positivity)) hνGT
      _ = (Cn K' j' + Cnl K' j' + Cc j' * CV) * rr ^ j' * N ^ (-(15 / 4 * p.β)) *
          (B.nu κ N * (R.growth t * p.thetaSeed)) := by
          ring
      _ ≤ Cs j' * rr ^ j' * N ^ (-(15 / 4 * p.β)) * (B.nu κ N * (R.growth t * p.thetaSeed)) := by
          apply mul_le_mul_of_nonneg_right _ hνGT
          apply mul_le_mul_of_nonneg_right _ h15
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg hrr0 _)
          simp only [hCs, hK']; linarith

/-- Leibniz rule for a bilinear map `B` of norm at most one: if `‖∂ₜ^k f‖ ≤ cf k Rf ^ k X` and
`‖∂ₜ^k g‖ ≤ cg k Rg ^ k Y` with `Rf, Rg ≤ R`, then
`‖∂ₜ^n B(f, g)‖ ≤ (∑_k n.choose k · cf k cg (n - k)) R ^ n X Y`. -/
theorem timeRows_siteShear_aux_leib {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {a b : ℝ} (hab : a < b)
    (B : E →L[ℝ] F →L[ℝ] G)
    (hB : ‖B‖ ≤ 1) {f : ℝ → E} {g : ℝ → F} (hf : ContDiffOn ℝ ∞ f (Icc a b))
    (hg : ContDiffOn ℝ ∞ g (Icc a b))
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc a b) {cf cg : ℕ → ℝ} {Rf Rg R X Y : ℝ} (h0f : ∀ k, 0 ≤ cf k)
    (h0g : ∀ k, 0 ≤ cg k)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hRf : 0 ≤ Rf) (hRg : 0 ≤ Rg) (hRfR : Rf ≤ R) (hRgR : Rg ≤ R)
    (hfb : ∀ k ≤ n, ‖iteratedDerivWithin k f (Icc a b) t‖ ≤ cf k * Rf ^ k * X)
    (hgb : ∀ k ≤ n, ‖iteratedDerivWithin k g (Icc a b) t‖ ≤ cg k * Rg ^ k * Y) :
    ‖iteratedDerivWithin n (fun s ↦ B (f s) (g s)) (Icc a b) t‖ ≤
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * cf k * cg (n - k)) * R ^ n * (X * Y) := by
  have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
  rw [← norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (N := ((n : ℕ) : ℕ∞ω))
    (hf.of_le (by exact_mod_cast le_top)) (hg.of_le (by exact_mod_cast le_top)) hU ht
      (n := n) le_rfl hB
  refine h.trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin,
      norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin]
  have h1 := hfb k hk'
  have h2 := hgb (n - k) (Nat.sub_le n k)
  have hRn : R ^ n = R ^ k * R ^ (n - k) := (pow_mul_pow_sub R hk').symm
  have hR0 : 0 ≤ R := hRf.trans hRfR
  calc (n.choose k : ℝ) * ‖iteratedDerivWithin k f (Icc a b) t‖ * ‖iteratedDerivWithin
        (n - k) g (Icc a b) t‖
      ≤ (n.choose k : ℝ) * (cf k * Rf ^ k * X) * (cg (n - k) * Rg ^ (n - k) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (h0f k) (pow_nonneg hRf k)) hX))
    _ ≤ (n.choose k : ℝ) * (cf k * R ^ k * X) * (cg (n - k) * R ^ (n - k) * Y) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hRf hRfR k) (h0f k)) hX) (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRg hRgR _) (h0g _)) hY)
          (mul_nonneg (mul_nonneg (h0g _) (pow_nonneg hRg _)) hY)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg (h0f k) (pow_nonneg hR0 k)) hX))
    _ = (n.choose k : ℝ) * cf k * cg (n - k) * R ^ n * (X * Y) := by rw [hRn]; ring

/-- Under `S4Hyp` the wave vector `ξ` of the layer does not vanish on the stage. -/
theorem timeRows_siteShear_aux_xi_ne {κ : ℝ} {B : Background} {p : LayerParams}
    (R : RecipeKin κ p.M B) (K : S4Const)
    (hH : S4Hyp R p K) : ∀ t ∈ Icc B.tIn B.τ, R.xi p.N t ≠ 0 := by
  intro t ht
  have hNpos : 0 < p.N := Real.exp_pos _
  have h := (hH.stretch t ht).1
  have hc0 : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have hne : R.xiN t ≠ 0 := norm_pos_iff.1 (hc0.trans_le h)
  change p.N • R.xiN t ≠ 0
  exact smul_ne_zero hNpos.ne' hne

/-- The vorticity amplitude `Ω` of the layer is smooth on an interval where the propagator column
`R̂(s, tIn) e₀` is smooth. -/
private theorem timeRows_siteShear_aux_Omega_smooth (Pr : Profiles) {κ : ℝ} {B : Background}
    {p : LayerParams}
    (R : RecipeKin κ p.M B) (Nprev : ℝ) {a b : ℝ}
    (hR : ContDiffOn ℝ ∞ (fun s ↦ R.Rhat s B.tIn (e 0)) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s) (Icc a b) := by
  have hw : ContDiff ℝ ∞ (ramp Pr B Nprev) := by
    unfold ramp; exact Pr.hw.smooth.comp ((contDiff_const.mul (contDiff_id.sub contDiff_const)))
  have hW : ContDiffOn ℝ ∞ (fun s ↦ R.whatD s) (Icc a b) := by
    have : (fun s ↦ R.whatD s) = fun s ↦
        (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) (R.Rhat s B.tIn (e 0)) := by
      rfl
    rw [this]; exact (EuclideanSpace.proj (1 : Fin 2)).contDiff.comp_contDiffOn hR
  unfold RecipeKin.Omega
  exact contDiffOn_const.mul ((hw.contDiffOn.mul contDiffOn_const).mul hW)

/-- Time rates of the shear at the site. Under the hypotheses of `timeRows_shearDecomp`, the `j'`-th
time derivative of `∇u_layer(0) + Ω shear(ξ)` on `[t₁, τ]` is at most
`Cs j' (L + (bbar + bbarE) σ) ^ j' N ^ (-(7/4) β) ν growth(t) θ_seed` for `j' ≤ i + 1`. The term
`δ shear(ξ)` is bounded with `timeRows_siteShear_aux_leib` and `xiShear_timeRows`. -/
private theorem timeRows_siteShear (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨c, hc1, hampAll⟩ := timeRows_siteAmps Pr
  obtain ⟨Namp, hamp⟩ := hampAll β Cg
  obtain ⟨Cs, hCs0, Nsd, hsd⟩ := timeRows_shearDecomp Pr β Cg
  set c' : ℝ := max c 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  set cS : ℕ → ℝ := fun j ↦ 36 * c' ^ 12 * rowG c' j * (18 * c' ^ 12) ^ j with hcS
  have hcS0 : ∀ j, 0 ≤ cS j := fun j ↦ by simp only [hcS]; unfold rowG; positivity
  set D : ℕ → ℝ := fun n ↦ Cs n + ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * Cs k * cS (n - k) with hD
  have hD0 : ∀ n, 0 ≤ D n := fun n ↦
    add_nonneg (hCs0 n) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs0 k)) (hcS0 _))
  refine ⟨D, hD0, max Namp Nsd, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL
      hampE j' hj' t ht
  have hNamp : Namp ≤ p.N := (le_max_left _ _).trans hpN
  have hNsd : Nsd ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hN1 : 1 ≤ p.N := (Real.one_lt_exp_iff.2 one_pos).le.trans hG.N_ge
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hLR : L ≤ Rt := by rw [hRt]; nlinarith
  have hR0 : 0 ≤ Rt := hL0.trans hLR
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  have hX0 : 0 ≤ B.nu κ p.N * GT := mul_nonneg hnu hGT0
  obtain ⟨⟨hξs, hRs⟩, hrowsA⟩ := hamp p hpβ hNamp R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hampR
  obtain ⟨δ, hδs, hUs, hrows⟩ :=
    hsd p hpβ hNsd R K Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL hampE
  have hξ0 : ∀ s ∈ Icc t₁ B.τ, R.xi p.N s ≠ 0 :=
    fun s hs ↦ timeRows_siteShear_aux_xi_ne R K hH s (hsub hs)
  have hξrows : ∀ j ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) s‖ ≤
        rowG c' j * L ^ j * ‖R.xi p.N s‖ :=
    fun j hj s hs ↦ ((hrowsA j hj s hs).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (timeRows_solOp_aux_rowG_mono hc1 hcc' j) (pow_nonneg hL0 _))
        (norm_nonneg _))
  obtain ⟨-, -, hS⟩ := xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL0
      (fun s ↦ R.xi p.N s) hξs hξ0 hξrows
  obtain ⟨hSs, hSb⟩ := hS
  have hSb' : ∀ k ≤ j', ‖iteratedDerivWithin k (fun s ↦ shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
      cS k * L ^ k * 1 := by
    intro k hk
    refine (hSb k (hk.trans hj') t ht).trans (le_of_eq ?_)
    simp only [hcS]; rw [mul_pow]; ring
  have hΩs := timeRows_siteShear_aux_Omega_smooth Pr R Nprev hRs
  set Sf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ shearCLM (R.xi p.N s) with hSf
  set Wf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
    (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi p.N s) with hWf
  set Vf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ ContinuousLinearMap.lsmul ℝ ℝ (δ s) (Sf s) with hVf
  have hWs : ContDiffOn ℝ ∞ Wf (Icc t₁ B.τ) := hUs.add ((hΩs.add hδs).smul hSs)
  have hVs : ContDiffOn ℝ ∞ Vf (Icc t₁ B.τ) := by fun_prop
  have hF : (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 + R.Omega p.N (ramp Pr B Nprev) p.thetaSeed
      s • shearCLM (R.xi p.N s))
      = Wf - Vf := by
    funext s
    simp only [hWf, hVf, hSf, Pi.sub_apply, ContinuousLinearMap.lsmul_apply]
    rw [show (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi p.N s) =
      R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • shearCLM (R.xi p.N s) +
        δ s • shearCLM (R.xi p.N s) from
      add_smul (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s) (δ s) (shearCLM (R.xi p.N s))]
    abel
  rw [hF, iteratedDerivWithin_sub ht hU ((hWs t ht).of_le (by exact_mod_cast le_top))
    ((hVs t ht).of_le (by exact_mod_cast le_top))]
  refine (norm_sub_le _ _).trans ?_
  have hW := (hrows j' hj' t ht).2
  have hV : ‖iteratedDerivWithin j' Vf (Icc t₁ B.τ) t‖ ≤
      (∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * Cs k * cS (j' - k)) * Rt ^ j' *
        (p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) * 1) := by
    refine timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.lsmul ℝ ℝ)
        ContinuousLinearMap.opNorm_lsmul_le hδs hSs j' ht
      hCs0 hcS0 (by positivity) zero_le_one hR0 hL0 le_rfl hLR ?_ hSb'
    intro k hk
    rw [Real.norm_eq_abs]
    exact ((hrows k (hk.trans hj') t ht).1).trans (le_of_eq (by ring))
  have hN15 : p.N ^ (-(15 / 4 * p.β)) ≤ p.N ^ (-(7 / 4 * p.β)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith only [p.β_pos])
  have hW' : ‖iteratedDerivWithin j' Wf (Icc t₁ B.τ) t‖ ≤ Cs j' * Rt ^ j' * p.N ^ (-(7 / 4 * p.β)) *
      (B.nu κ p.N * GT) := by
    refine hW.trans ?_
    exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hN15 (mul_nonneg (hCs0 _) (pow_nonneg hR0 _))) hX0
  calc ‖iteratedDerivWithin j' Wf (Icc t₁ B.τ) t‖ + ‖iteratedDerivWithin j' Vf (Icc t₁ B.τ) t‖
      ≤ Cs j' * Rt ^ j' * p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) +
        (∑ k ∈ Finset.range (j' + 1), (j'.choose k : ℝ) * Cs k * cS (j' - k)) * Rt ^ j' *
          (p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) * 1) := add_le_add hW' hV
    _ = D j' * Rt ^ j' * p.N ^ (-(7 / 4 * p.β)) * (B.nu κ p.N * GT) := by simp only [hD]; ring

/-- Time rates of the cross term at the site. Under the hypotheses of `timeRows_shearDecomp`, the
`j'`-th time derivative of `⟨ξ̂, ∇u_layer(0) ξ̂^⊥⟩`, with `ξ̂ = ξ / |ξ|`, is at most
`Cs j' (L + (bbar + bbarE) σ) ^ j' N ^ (-(15/4) β) ν growth(t) θ_seed` for `j' ≤ i + 1`. The shear
matrix kills `ξ̂^⊥`, so only the remainder of the shear decomposition contributes. -/
private theorem timeRows_leverCross (Pr : Profiles) (β Cg : ℝ) :
    ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ, ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ (bbarE : ℝ), 0 ≤ bbarE → Nprev ≤ L →
      (∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
          bbarE * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (uLayer Pr p R Nprev s) 0) (perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          Cs j' * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  classical
  obtain ⟨c, hc1, hampAll⟩ := timeRows_siteAmps Pr
  obtain ⟨Namp, hamp⟩ := hampAll β Cg
  obtain ⟨Cs, hCs0, Nsd, hsd⟩ := timeRows_shearDecomp Pr β Cg
  set c' : ℝ := max c 2
  have hc'2 : 2 ≤ c' := le_max_right _ _
  have hcc' : c ≤ c' := le_max_left _ _
  have hrow0 : ∀ j, 0 ≤ rowG c' j := fun j ↦ by unfold rowG; positivity
  set E₁ : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * Cs k * rowG c' (m - k)
  have hE₁0 : ∀ m, 0 ≤ E₁ m := fun m ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCs0 k)) (hrow0 _)
  set E₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * rowG c' k * E₁ (n - k)
  have hE₂0 : ∀ n, 0 ≤ E₂ n := fun n ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hrow0 k)) (hE₁0 _)
  set cQ : ℕ → ℝ := fun n ↦ rowG c' n * (18 * c' ^ 12) ^ n with hcQ
  have hcQ0 : ∀ n, 0 ≤ cQ n := fun n ↦ mul_nonneg (hrow0 n) (by positivity)
  set D : ℕ → ℝ := fun j ↦ ∑ k ∈ Finset.range (j + 1), (j.choose k : ℝ) * cQ k * E₂ (j - k)
  have hD0 : ∀ j, 0 ≤ D j := fun j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hcQ0 k)) (hE₂0 _)
  refine ⟨D, hD0, max Namp Nsd, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL
      hampE j' hj' t ht
  have hNamp : Namp ≤ p.N := (le_max_left _ _).trans hpN
  have hNsd : Nsd ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hU : UniqueDiffOn ℝ (Icc t₁ B.τ) := uniqueDiffOn_Icc ht₁τ
  have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
  have htIn : B.tIn ≤ t₁ := by linarith
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := Icc_subset_Icc htIn le_rfl
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  set Rt : ℝ := L + (bbar + bbarE) * B.sigma κ with hRt
  have hLR : L ≤ Rt := by rw [hRt]; nlinarith
  have hR0 : 0 ≤ Rt := hL0.trans hLR
  have hnu : 0 ≤ B.nu κ p.N := by
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  set GT : ℝ := R.growth t * p.thetaSeed
  have hGT0 : 0 ≤ GT := mul_nonneg (hA t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le
  set X₀ : ℝ := p.N ^ (-(15 / 4 * p.β)) * (B.nu κ p.N * GT) with hX₀
  have hX₀0 : 0 ≤ X₀ := mul_nonneg (Real.rpow_nonneg hNpos.le _) (mul_nonneg hnu hGT0)
  obtain ⟨⟨hξs, hRs⟩, hrowsA⟩ := hamp p hpβ hNamp R K Nprev hG hH hA i L hBg t₁ bbar ht₁ ht₁τ hampR
  obtain ⟨δ, hδs, hUs, hrows⟩ :=
    hsd p hpβ hNsd R K Nprev hG hH hA i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE hNL hampE
  have hξ0 : ∀ s ∈ Icc t₁ B.τ, R.xi p.N s ≠ 0 :=
    fun s hs ↦ timeRows_siteShear_aux_xi_ne R K hH s (hsub hs)
  have hξrows : ∀ j ≤ i + 1, ∀ s ∈ Icc t₁ B.τ,
      ‖iteratedDerivWithin j (fun s ↦ R.xi p.N s) (Icc t₁ B.τ) s‖ ≤
        rowG c' j * L ^ j * ‖R.xi p.N s‖ :=
    fun j hj s hs ↦ ((hrowsA j hj s hs).1).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (timeRows_solOp_aux_rowG_mono hc1 hcc' j) (pow_nonneg hL0 _))
        (norm_nonneg _))
  obtain ⟨⟨hqs, hqb⟩, -, hS⟩ :=
    xiShear_timeRows ht₁τ hc'2 (jm := i + 1) hL0 (fun s ↦ R.xi p.N s) hξs hξ0 hξrows
  have hΩs := timeRows_siteShear_aux_Omega_smooth Pr R Nprev hRs
  obtain ⟨Lp, hLp⟩ := timeRows_props_aux_perpL
  set ξf : ℝ → R2 := fun s ↦ R.xi p.N s with hξf
  set ξt : R2 := R.xi p.N t with hξt
  have hξt0 : ξt ≠ 0 := hξ0 t ht
  set Wf : ℝ → (R2 →L[ℝ] R2) := fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
    (R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s + δ s) • shearCLM (R.xi p.N s) with hWf
  have hWs : ContDiffOn ℝ ∞ Wf (Icc t₁ B.τ) := hUs.add ((hΩs.add hδs).smul hS.1)
  have hWb : ∀ k ≤ j', ‖iteratedDerivWithin k Wf (Icc t₁ B.τ) t‖ ≤ Cs k * Rt ^ k * X₀ := fun k hk ↦
    ((hrows k (hk.trans hj') t ht).2).trans (le_of_eq (by simp only [hX₀]; ring))
  set Jf : ℝ → R2 := fun s ↦ Lp (ξf s) with hJf
  have hJs : ContDiffOn ℝ ∞ Jf (Icc t₁ B.τ) := Lp.contDiff.comp_contDiffOn hξs
  have hJb : ∀ k ≤ j', ‖iteratedDerivWithin k Jf (Icc t₁ B.τ) t‖ ≤ rowG c' k * L ^ k * ‖ξt‖ := by
    intro k hk
    simp only [hJf]
    rw [timeRows_Xt_aux_clm Lp ((hξs t ht).of_le (by exact_mod_cast le_top)) hU ht, hLp,
      Tower.frame2D_facts_aux_norm_perp]
    exact hξrows k (hk.trans hj') t ht
  set Af : ℝ → R2 := fun s ↦ (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)) (Wf s) (Jf s) with hAf
  have hAs : ContDiffOn ℝ ∞ Af (Icc t₁ B.τ) := hWs.clm_apply hJs
  have hidn : ‖ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hAb : ∀ m ≤ j', ‖iteratedDerivWithin m Af (Icc t₁ B.τ) t‖ ≤ E₁ m * Rt ^ m * (X₀ * ‖ξt‖) :=
    fun m hm ↦
    timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.id ℝ (R2 →L[ℝ] R2)) hidn hWs hJs m ht
      hCs0 hrow0 hX₀0
      (norm_nonneg _) hR0 hL0 le_rfl hLR (fun k hk ↦ hWb k (hk.trans hm))
        (fun k hk ↦ hJb k (hk.trans hm))
  set Bi : R2 →L[ℝ] R2 →L[ℝ] ℝ := innerSL ℝ (E := R2) with hBi
  have hBin : ‖Bi‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, hBi, innerSL_apply_norm]
  set Pf : ℝ → ℝ := fun s ↦ Bi (ξf s) (Af s) with hPf
  have hPs : ContDiffOn ℝ ∞ Pf (Icc t₁ B.τ) := (Bi.contDiff.comp_contDiffOn hξs).clm_apply hAs
  have hξb : ∀ k ≤ j', ‖iteratedDerivWithin k ξf (Icc t₁ B.τ) t‖ ≤ rowG c' k * L ^ k * ‖ξt‖ :=
    fun k hk ↦
    hξrows k (hk.trans hj') t ht
  have hPb : ∀ n ≤ j', ‖iteratedDerivWithin n Pf (Icc t₁ B.τ) t‖ ≤
      E₂ n * Rt ^ n * (‖ξt‖ * (X₀ * ‖ξt‖)) := fun n hn ↦
    timeRows_siteShear_aux_leib ht₁τ Bi hBin hξs hAs n ht hrow0 hE₁0 (norm_nonneg _) (by positivity)
      hL0 hR0 hLR le_rfl (fun k hk ↦ hξb k (hk.trans hn)) (fun k hk ↦ hAb k (hk.trans hn))
  set qf : ℝ → ℝ := fun s ↦ (‖R.xi p.N s‖ ^ 2)⁻¹ with hqf
  have hqb' : ∀ n ≤ j', ‖iteratedDerivWithin n qf (Icc t₁ B.τ) t‖ ≤
      cQ n * L ^ n * (‖ξt‖ ^ 2)⁻¹ := by
    intro n hn
    rw [Real.norm_eq_abs]
    refine (hqb n (hn.trans hj') t ht).trans (le_of_eq ?_)
    simp only [hcQ, hξt]; rw [mul_pow]; ring
  have hmuln : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le _ _
  have hG : ‖iteratedDerivWithin j' (fun s ↦ ContinuousLinearMap.mul ℝ ℝ (qf s) (Pf s))
      (Icc t₁ B.τ) t‖ ≤
      D j' * Rt ^ j' * ((‖ξt‖ ^ 2)⁻¹ * (‖ξt‖ * (X₀ * ‖ξt‖))) :=
    timeRows_siteShear_aux_leib ht₁τ (ContinuousLinearMap.mul ℝ ℝ) hmuln hqs hPs j' ht hcQ0 hE₂0
      (by positivity)
      (by positivity) hL0 hR0 hLR le_rfl hqb' hPb
  have hfun : (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
      ((fderiv ℝ (uLayer Pr p R Nprev s) 0) (perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s)))) =
      fun s ↦ ContinuousLinearMap.mul ℝ ℝ (qf s) (Pf s) := by
    funext s
    simp only [ContinuousLinearMap.mul_apply', hqf, hPf, hBi, hAf, hJf, hξf, hWf,
        ContinuousLinearMap.id_apply, hLp]
    rw [Tower.frame2D_facts_aux_perp_smul, map_smul, real_inner_smul_left, real_inner_smul_right,
      add_apply, smul_apply, site_cross_sharp_aux_shear, smul_zero, add_zero,
      ← mul_assoc, ← mul_inv, ← sq]
    congr 1
  rw [hfun, ← Real.norm_eq_abs]
  refine hG.trans (le_of_eq ?_)
  have hcan : (‖ξt‖ ^ 2)⁻¹ * (‖ξt‖ * (X₀ * ‖ξt‖)) = X₀ := by
    field_simp
  rw [hcan, hX₀]; ring

/-- The structured shear rows of a layer: for every `β` and gauge constant `Cg`, above a threshold,
with `PotentialTheoryR2`, background time data of order `i ≤ m0` with rate `L ≥ Nprev`, a time `t₁`
after the ramp and time rows `bbar L ^ a` of the amplitude generator on `[t₁, τ]`, the `j'`-th time
derivatives for `j' ≤ i + 1` of `∇u_layer(0) + Ω shear(ξ)` and of the cross term
`⟨ξ̂, ∇u_layer(0) ξ̂^⊥⟩` are at most `Cs j' (log N) ^ Cs j' (L + bbar σ) ^ j'` times
`N ^ (-(7/4) β) ν growth(t) θ_seed` and `N ^ (-(15/4) β) ν growth(t) θ_seed`. -/
def StructuredShearTimeRows (Pr : Profiles) : Prop :=
    ∀ (β Cg : ℝ), ∃ Cs : ℕ → ℝ, (∀ n, 0 ≤ Cs n) ∧ ∃ Nthr : ℝ,
      ∀ (p : LayerParams), p.β = β → Nthr ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(7 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (uLayer Pr p R Nprev s) 0) (perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          Cs j' * Real.log p.N ^ Cs j' * (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(15 / 4 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed))

/-- The structured shear rows hold. The time rows of the amplitude generator on the whole stage,
which `timeRows_siteShear` and `timeRows_leverCross` also need, come from `timeRows_ampGen`, and
their polylogarithmic size goes into the constants `Cs (log N) ^ Cs`. -/
theorem structuredShearTimeRows (Pr : Profiles) : StructuredShearTimeRows Pr := by
  classical
  intro β Cg
  by_cases hP : PotentialTheoryR2
  swap
  · refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, 0, ?_⟩
    intro p _ _ κ B R K Nprev _ _ _ hP'
    exact absurd hP' hP
  obtain ⟨C1, hC1, N1, h1⟩ := timeRows_siteShear Pr β Cg
  obtain ⟨C2, hC2, N2, h2⟩ := timeRows_leverCross Pr β Cg
  obtain ⟨Cb, hCb1, hCbm, Nb, hb⟩ := timeRows_ampGen β Cg
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = Nat.floor (1 / (8 * β)) - 10 := ⟨_, rfl⟩
  have hCb0 : ∀ n, 0 ≤ Cb n := fun n ↦ zero_le_one.trans (hCb1 n)
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 * Cb m := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; linarith [hCb1 m]
  have hA0 : 0 ≤ A := zero_le_one.trans hA1
  obtain ⟨ex, hex⟩ : ∃ ex : ℝ, ex = Cb m + |Cg| := ⟨_, rfl⟩
  have hex0 : 0 ≤ ex := by rw [hex]; exact add_nonneg (hCb0 m) (abs_nonneg _)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℕ → ℝ, Cs = fun n ↦ (C1 n + C2 n) * A ^ n + n * ex := ⟨_, rfl⟩
  have hCsn : ∀ n, Cs n = (C1 n + C2 n) * A ^ n + n * ex := fun n ↦ by rw [hCs]
  have hCs0 : ∀ n, 0 ≤ Cs n := fun n ↦ by
    rw [hCsn]
    exact add_nonneg (mul_nonneg (add_nonneg (hC1 n) (hC2 n)) (pow_nonneg hA0 n))
        (mul_nonneg (Nat.cast_nonneg _) hex0)
  refine ⟨Cs, hCs0, max (max N1 N2) Nb, ?_⟩
  intro p hpβ hpN κ B R K Nprev hG hH hA' _ i L hBg hi hNL t₁ bbar ht₁ ht₁τ hampR j' hj' t ht
  have hN1' : N1 ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hpN
  have hN2' : N2 ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hpN
  have hNb' : Nb ≤ p.N := (le_max_right _ _).trans hpN
  have hNpos : 0 < p.N := Real.exp_pos _
  have hlog : 1 ≤ Real.log p.N := by
    have := Real.log_le_log (Real.exp_pos 1) hG.N_ge
    rwa [Real.log_exp] at this
  have hlog0 : 0 ≤ Real.log p.N := zero_le_one.trans hlog
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hσ0 : 0 ≤ B.sigma κ := Real.sqrt_nonneg _
  have hbbar : 0 ≤ bbar := by
    have h := hampR 0 (Nat.zero_le _) t₁ (left_mem_Icc.2 ht₁τ.le)
    rw [pow_zero, mul_one] at h
    exact (norm_nonneg _).trans h
  have hm0 : p.m0 = m := by rw [hm, LayerParams.m0, hpβ]
  have him : i ≤ m := hm0 ▸ hi
  have hgauge : p.gauge Cg ≤ Real.log p.N ^ |Cg| := by
    unfold LayerParams.gauge; exact Real.rpow_le_rpow_of_exponent_le hlog (le_abs_self _)
  have hg0 : 0 ≤ p.gauge Cg := by unfold LayerParams.gauge; exact Real.rpow_nonneg hlog0 _
  have hσ : B.sigma κ ≤ Real.log p.N ^ |Cg| := by
    obtain ⟨_, hkg, -⟩ := hG.kappa
    obtain ⟨hA1f, hAg⟩ := hG.Aflat
    have h1 : B.sigma κ ≤ p.gauge Cg := by
      unfold Background.sigma
      calc Real.sqrt (κ * B.Aflat) ≤ Real.sqrt (p.gauge Cg * p.gauge Cg) :=
            Real.sqrt_le_sqrt (mul_le_mul hkg hAg (by linarith) hg0)
        _ = p.gauge Cg := Real.sqrt_mul_self hg0
    exact h1.trans hgauge
  obtain ⟨-, hbE⟩ := hb p hpβ hNb' R K Nprev hG hH hA' i L hBg
  set bbarE : ℝ := Cb i * Real.log p.N ^ Cb i * L with hbbarE
  have hbbarE0 : 0 ≤ bbarE := by have := hCb0 i; positivity
  have hampE : ∀ a ≤ i, ∀ s ∈ Icc B.tIn B.τ,
      ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc B.tIn B.τ) s‖ ≤
        bbarE * L ^ a := by
    intro a ha s hs
    refine (hbE a ha s hs).trans ?_
    rw [hbbarE, pow_succ]
    have h1 : Cb a * Real.log p.N ^ Cb a ≤ Cb i * Real.log p.N ^ Cb i :=
      mul_le_mul (hCbm a i ha) (Real.rpow_le_rpow_of_exponent_le hlog (hCbm a i ha))
        (Real.rpow_nonneg hlog0 _) (hCb0 i)
    calc Cb a * Real.log p.N ^ Cb a * (L ^ a * L) =
          (Cb a * Real.log p.N ^ Cb a) * L * L ^ a := by ring
      _ ≤ (Cb i * Real.log p.N ^ Cb i) * L * L ^ a :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hL0) (pow_nonneg hL0 _)
      _ = Cb i * Real.log p.N ^ Cb i * L * L ^ a := by ring
  have hr1 := h1 p hpβ hN1' R K Nprev hG hH hA' i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE0 hNL
      hampE j' hj' t ht
  have hr2 := h2 p hpβ hN2' R K Nprev hG hH hA' i L hBg hi t₁ bbar ht₁ ht₁τ hampR bbarE hbbarE0 hNL
      hampE j' hj' t ht
  set R1 : ℝ := L + bbar * B.sigma κ with hR1
  have hR10 : 0 ≤ R1 := by positivity
  have hLR1 : L ≤ R1 := by rw [hR1]; nlinarith
  have hLe : Real.log p.N ^ Cb i ≤ Real.log p.N ^ Cb m :=
    Real.rpow_le_rpow_of_exponent_le hlog (hCbm i m him)
  have hE1 : 1 ≤ Cb m * Real.log p.N ^ ex :=
    one_le_mul_of_one_le_of_one_le (hCb1 m) (Real.one_le_rpow hlog hex0)
  have hpow : Real.log p.N ^ Cb m * Real.log p.N ^ |Cg| = Real.log p.N ^ ex := by
    rw [← Real.rpow_add (by linarith), hex]
  have hrate : L + (bbar + bbarE) * B.sigma κ ≤ (A * Real.log p.N ^ ex) * R1 := by
    have hb1 : bbarE * B.sigma κ ≤ Cb m * Real.log p.N ^ ex * R1 := by
      rw [hbbarE, ← hpow]
      calc Cb i * Real.log p.N ^ Cb i * L * B.sigma κ
          ≤ Cb m * Real.log p.N ^ Cb m * R1 * Real.log p.N ^ |Cg| :=
            mul_le_mul
              (mul_le_mul (mul_le_mul (hCbm i m him) hLe (Real.rpow_nonneg hlog0 _) (hCb0 m))
                hLR1 hL0
              (mul_nonneg (hCb0 m) (Real.rpow_nonneg hlog0 _))) hσ hσ0
                (by have := hCb0 m; positivity)
        _ = Cb m * (Real.log p.N ^ Cb m * Real.log p.N ^ |Cg|) * R1 := by ring
    have hb2 : R1 ≤ Cb m * Real.log p.N ^ ex * R1 := le_mul_of_one_le_left hR10 hE1
    calc L + (bbar + bbarE) * B.sigma κ = R1 + bbarE * B.sigma κ := by rw [hR1]; ring
      _ ≤ Cb m * Real.log p.N ^ ex * R1 + Cb m * Real.log p.N ^ ex * R1 := add_le_add hb2 hb1
      _ = (A * Real.log p.N ^ ex) * R1 := by rw [hA]; ring
  have hrate0 : 0 ≤ L + (bbar + bbarE) * B.sigma κ := by positivity
  have hratej : (L + (bbar + bbarE) * B.sigma κ) ^ j' ≤
      A ^ j' * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j' := by
    refine (pow_le_pow_left₀ hrate0 hrate j').trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (Real.log p.N ^ ex), ← Real.rpow_mul hlog0]
    ring_nf
  have hT1 : 0 ≤ (C1 j' + C2 j') * A ^ j' :=
    mul_nonneg (add_nonneg (hC1 j') (hC2 j')) (pow_nonneg hA0 j')
  have hT2 : 0 ≤ (j' : ℝ) * ex := mul_nonneg (Nat.cast_nonneg _) hex0
  have hexp : Real.log p.N ^ ((j' : ℝ) * ex) ≤ Real.log p.N ^ Cs j' := by
    refine Real.rpow_le_rpow_of_exponent_le hlog ?_
    rw [hCsn]; exact le_add_of_nonneg_left hT1
  have hCj1 : C1 j' * A ^ j' ≤ Cs j' := by
    rw [hCsn]
    have : C1 j' * A ^ j' ≤ (C1 j' + C2 j') * A ^ j' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hC2 j')) (pow_nonneg hA0 j')
    exact this.trans (le_add_of_nonneg_right hT2)
  have hCj2 : C2 j' * A ^ j' ≤ Cs j' := by
    rw [hCsn]
    have : C2 j' * A ^ j' ≤ (C1 j' + C2 j') * A ^ j' :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC1 j')) (pow_nonneg hA0 j')
    exact this.trans (le_add_of_nonneg_right hT2)
  have hsub : Icc t₁ B.τ ⊆ Icc B.tIn B.τ := by
    have hNp1 : 0 < Nprev⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos hG.Nprev.1)
    exact Icc_subset_Icc (by linarith) le_rfl
  have hX0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by
    refine mul_nonneg ?_ (mul_nonneg (hA' t (hsub ht)).1 (Real.rpow_pos_of_pos hNpos _).le)
    unfold Background.nu; exact mul_nonneg hNpos.le (Real.sqrt_nonneg _)
  have key : ∀ (C : ℝ) (a : ℝ), 0 ≤ C → C * A ^ j' ≤ Cs j' →
      C * (L + (bbar + bbarE) * B.sigma κ) ^ j' * p.N ^ a *
        (B.nu κ p.N * (R.growth t * p.thetaSeed)) ≤
        Cs j' * Real.log p.N ^ Cs j' * R1 ^ j' * p.N ^ a *
          (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
    intro C a hC hCA
    refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNpos.le _)) hX0
    calc C * (L + (bbar + bbarE) * B.sigma κ) ^ j' ≤
          C * (A ^ j' * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j') :=
          mul_le_mul_of_nonneg_left hratej hC
      _ = (C * A ^ j') * Real.log p.N ^ ((j' : ℝ) * ex) * R1 ^ j' := by ring
      _ ≤ Cs j' * Real.log p.N ^ Cs j' * R1 ^ j' :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCA hexp (Real.rpow_nonneg hlog0 _) (hCs0 _))
            (pow_nonneg hR10 _)
  exact ⟨hr1.trans (key (C1 j') _ (hC1 j') hCj1), hr2.trans (key (C2 j') _ (hC2 j') hCj2)⟩

/-- A bound `x ≤ C lg ^ C R ^ j N ^ a Y` becomes `x ≤ R ^ j N ^ a' Y` once the polylogarithmic
factor `C lg ^ C` is at most `N ^ (β / 8)` and `β / 8 + a = a'`. -/
theorem le_of_polylog_absorb {x C lg N β a a' R Y : ℝ} {j : ℕ} (hN : 0 < N)
    (hR : 0 ≤ R) (hY : 0 ≤ Y)
    (habs : C * lg ^ C ≤ N ^ (β / 8)) (he : β / 8 + a = a')
    (h : x ≤ C * lg ^ C * R ^ j * N ^ a * Y) :
    x ≤ R ^ j * N ^ a' * Y := by
  refine h.trans ?_
  calc C * lg ^ C * R ^ j * N ^ a * Y = (C * lg ^ C) * (R ^ j * N ^ a * Y) := by ring
    _ ≤ N ^ (β / 8) * (R ^ j * N ^ a * Y) :=
        mul_le_mul_of_nonneg_right habs
          (mul_nonneg (mul_nonneg (pow_nonneg hR j) (Real.rpow_nonneg hN.le a)) hY)
    _ = R ^ j * N ^ a' * Y := by rw [← he, Real.rpow_add hN]; ring

/-- The frequency threshold of the structured shear rows: the maximum of the threshold they provide,
of `e`, and of the thresholds above which `N ^ (β/8)` absorbs their polylogarithmic constants for
the orders up to `m0 + 1`. -/
def NthrSS (Pr : Profiles) (h : StructuredShearTimeRows Pr) (β Cg : ℝ) : ℝ :=
  max (max (Classical.choose (Classical.choose_spec (h β Cg)).2) (Real.exp 1))
    (∑ n ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2),
      |if hβ :
          0 < β then Classical.choose (polylog_absorb (Classical.choose (h β Cg) n)
            (Classical.choose (h β Cg) n)
        (β / 8) (div_pos hβ (by norm_num))) else 0|)

/-- The structured shear rows above `NthrSS`, with the constants absorbed: the `j'`-th time
derivatives of `∇u_layer(0) + Ω shear(ξ)` and of the cross term are at most
`(L + bbar σ) ^ j' N ^ (-(13/8) β) ν growth(t) θ_seed` and
`(L + bbar σ) ^ j' N ^ (-(29/8) β) ν growth(t) θ_seed`. -/
theorem nthrSS_spec (Pr : Profiles) (h : StructuredShearTimeRows Pr) (β Cg : ℝ) :
    ∀ (p : LayerParams), p.β = β → NthrSS Pr h β Cg ≤ p.N →
      ∀ {κ : ℝ} {B : Background} (R : RecipeKin κ p.M B) (K : S4Const) (Nprev : ℝ),
      GaugeHyp κ p B K Nprev Cg → S4Hyp R p K → AmpBound p R → PotentialTheoryR2 →
      ∀ (i : ℕ) (L : ℝ), BgTimeData κ p B K i L → i ≤ p.m0 → Nprev ≤ L →
      ∀ (t₁ bbar : ℝ), B.tIn + Nprev⁻¹ ≤ t₁ → t₁ < B.τ →
      (∀ a ≤ i, ∀ s ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin a (fun s ↦ ampGen (aCoef B R.Xt s) (bCoef R.Xt s)) (Icc t₁ B.τ) s‖ ≤
          bbar * L ^ a) →
      ∀ j' ≤ i + 1, ∀ t ∈ Icc t₁ B.τ,
        ‖iteratedDerivWithin j' (fun s ↦ fderiv ℝ (uLayer Pr p R Nprev s) 0 +
            R.Omega p.N (ramp Pr B Nprev) p.thetaSeed s • shearCLM (R.xi p.N s)) (Icc t₁ B.τ) t‖ ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(13 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) ∧
        |iteratedDerivWithin j' (fun s ↦ inner ℝ (‖R.xi p.N s‖⁻¹ • R.xi p.N s)
            ((fderiv ℝ (uLayer Pr p R Nprev s) 0) (perp (‖R.xi p.N s‖⁻¹ • R.xi p.N s))))
              (Icc t₁ B.τ) t| ≤
          (L + bbar * B.sigma κ) ^ j' * p.N ^ (-(29 / 8 * p.β)) *
            (B.nu κ p.N * (R.growth t * p.thetaSeed)) := by
  intro p hpβ hpN κ B R K Nprev hGa hH hA hP i L hBg him hNL t₁ bbar ht₁ ht₁τ hamp j' hj' t ht
  have hS := Classical.choose_spec (h β Cg)
  have hS2 := Classical.choose_spec hS.2
  have hβ : 0 < β := hpβ ▸ p.β_pos
  have hN1 : Classical.choose hS.2 ≤ p.N := by
    refine le_trans ?_ hpN
    unfold NthrSS
    exact (le_max_left _ (Real.exp 1)).trans (le_max_left _ _)
  obtain ⟨h1, h2⟩ := hS2 p hpβ hN1 R K Nprev hGa hH hA hP i L hBg him hNL t₁ bbar ht₁ ht₁τ
      hamp j' hj' t ht
  have hNpos : 0 < p.N := p.N_pos
  have hm0 : p.m0 = Nat.floor (1 / (8 * β)) - 10 := by unfold LayerParams.m0; rw [hpβ]
  have hmem : j' ∈ Finset.range (Nat.floor (1 / (8 * β)) - 10 + 2) := Finset.mem_range.2 (by omega)
  have hPA := polylog_absorb (Classical.choose (h β Cg) j') (Classical.choose (h β Cg) j') (β / 8)
    (div_pos hβ (by norm_num))
  have hN0 : Classical.choose hPA ≤ p.N := by
    refine le_trans ?_ hpN
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_ (Finset.single_le_sum (fun n _ ↦ abs_nonneg _) hmem)
    rw [dite_eq_left hβ]
    exact le_abs_self _
  have habs : Classical.choose (h β Cg) j' * Real.log p.N ^ Classical.choose (h β Cg) j' ≤
      p.N ^ (β / 8) :=
    Classical.choose_spec hPA p.N hN0
  have hL1 : 1 ≤ L := K.P_one.trans hBg.P_le
  have hNinv : 0 ≤ Nprev⁻¹ := inv_nonneg.2 (zero_le_one.trans hGa.Nprev.1)
  have htIn : B.tIn ≤ t := by linarith [ht.1]
  have hgr : 0 ≤ R.growth t := (hA t ⟨htIn, ht.2⟩).1
  have hbbar : 0 ≤ bbar := by
    have h' := hamp 0 (Nat.zero_le _) t₁ ⟨le_rfl, ht₁τ.le⟩
    rw [pow_zero, mul_one] at h'
    exact (norm_nonneg _).trans h'
  have hσ : 0 ≤ B.sigma κ := by unfold Background.sigma; exact Real.sqrt_nonneg _
  have hν : 0 ≤ B.nu κ p.N := (piece_size_om_aux_nu p B K Nprev Cg hGa).1
  have hΘ : 0 ≤ p.thetaSeed := by unfold LayerParams.thetaSeed; exact Real.rpow_nonneg hNpos.le _
  have hR0 : 0 ≤ L + bbar * B.sigma κ := by positivity
  have hY0 : 0 ≤ B.nu κ p.N * (R.growth t * p.thetaSeed) := by positivity
  exact ⟨le_of_polylog_absorb hNpos hR0 hY0 habs (by rw [hpβ]; ring) h1,
    le_of_polylog_absorb hNpos hR0 hY0 habs (by rw [hpβ]; ring) h2⟩

end Layer
end BoussinesqBlowup
