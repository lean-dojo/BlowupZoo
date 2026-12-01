/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.RecipeKinExists
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates
import CAS.CEGA

/-!
# Durations, the torque and the feed

Towers that agree up to stage `k` share their scalars (`agrees_scalars`), and the length of a stage
is at most its window plus its manoeuvre (`stage_elapsed`, `RInputs.durations`). The lever clock of
a layer grows at most at the rate `e^{0.123} 0.312 κ A_m ψ₀` (`torque_increment`), and the strain
of a layer over one stage is at most `2.621 σ_{m-1} ς` (`strain_stage`). Under the inputs of
Theorem R this bounds the fan of angles, the torque and the feed of each stage (`RInputs.fan`,
`RInputs.torque`, `RInputs.feed`).
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- Towers that agree up to stage `k`, with strictly increasing stage times, have the same stage
times, manoeuvre starts, layer parameters, frequencies, amplitudes, `σ`, `ς` and base for layers up
to `k`. -/
theorem agrees_scalars (T₀ T : Tower.TowerData κ Pr) (k : ℕ) (h : T₀.AgreesUpTo T k)
    (hmono : StrictMonoOn T₀.t {i | i ≤ k}) :
    (∀ i, i ≤ k → T.t i = T₀.t i ∧ T.manStart i = T₀.manStart i ∧ T.P i = T₀.P i ∧ T.N i = T₀.N i ∧
      T.Aflat i = T₀.Aflat i ∧ T.frakA i = T₀.frakA i ∧ T.rho i = T₀.rho i ∧
      T.sigmaFlat i = T₀.sigmaFlat i ∧
      T.psi0 i = T₀.psi0 i) ∧
    (∀ i, i ≤ k + 1 → T.steerSched i = T₀.steerSched i ∧ T.psi0Sched i = T₀.psi0Sched i) ∧
    (∀ i, i ≤ k → T.varsigma i = T₀.varsigma i) ∧ T.base = T₀.base := by
  have hb : T.base = T₀.base := h.base
  have hP : ∀ i, i ≤ k → T.P i = T₀.P i := fun i hi ↦ (h.params i hi).1
  have ht : ∀ i, i ≤ k → T.t i = T₀.t i := fun i hi ↦ (h.times i hi).1
  have hms : ∀ i, i ≤ k → T.manStart i = T₀.manStart i := fun i hi ↦ (h.times i hi).2
  have htle : ∀ i, i ≤ k → T₀.t i ≤ T₀.t k := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  have hN : ∀ i, i ≤ k → T.N i = T₀.N i := by
    intro i hi
    unfold Tower.TowerData.N
    rw [hb, hP i hi]
  have htIn : ∀ i, i ≤ k → T.tIn i = T₀.tIn i := fun i hi ↦ by
    unfold Tower.TowerData.tIn; exact ht (i - 1) (by omega)
  have hTheta : ∀ i, i ≤ k → T.Theta i (T.t i) = T₀.Theta i (T₀.t i) := by
    intro i hi
    unfold Tower.TowerData.Theta
    rw [hb, hP i hi]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ite_false]
      unfold Tower.TowerData.ramp Tower.TowerData.growth
      rw [hN (i - 1) (by omega), htIn i hi, ht i hi]
      have hk :=
        (h.kin i hi (T₀.tIn i) (by unfold Tower.TowerData.tIn; exact htle (i - 1) (by omega))
        (T₀.t i) (htle i hi)).2
      rw [hk]
  have hxiN : ∀ i, i ≤ k → T.xiN i (T.t i) = T₀.xiN i (T₀.t i) := by
    intro i hi
    unfold Tower.TowerData.xiN
    rw [ht i hi]
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]
      rw [h.control (T₀.t 0) (htle 0 (by omega))]
    · simp only [hi0, ite_false]
      rw [(h.fields i hi (T₀.t i) (htle i hi)).2.2.2]
  have hAflat : ∀ i, i ≤ k → T.Aflat i = T₀.Aflat i := by
    intro i hi
    unfold Tower.TowerData.Aflat Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hTheta i hi, hN i hi, hxiN i hi]
  have hfrakA : ∀ i, i ≤ k → T.frakA i = T₀.frakA i := fun i hi ↦ by
    unfold Tower.TowerData.frakA; rw [hAflat i hi]
  have hrho : ∀ i, i ≤ k → T.rho i = T₀.rho i := fun i hi ↦ by
    unfold Tower.TowerData.rho; rw [hAflat i hi, hAflat (i - 1) (by omega)]
  have hσ : ∀ i, i ≤ k → T.sigmaFlat i = T₀.sigmaFlat i := fun i hi ↦ by
    unfold Tower.TowerData.sigmaFlat; rw [hAflat i hi]
  have hss : ∀ i, i ≤ k + 1 → T.steerSched i = T₀.steerSched i := by
    intro i hi
    unfold Tower.TowerData.steerSched Tower.Schedule.steerR
    by_cases h2 : i ≤ 2
    · simp [h2]
    · simp only [h2, ite_false]
      rw [hfrakA (i - 1) (by omega), hrho (i - 1) (by omega)]
  have hψS : ∀ i, i ≤ k + 1 → T.psi0Sched i = T₀.psi0Sched i := fun i hi ↦ by
    unfold Tower.TowerData.psi0Sched; rw [hss i hi, hfrakA (i - 1) (by omega)]
  have hvs : ∀ i, i ≤ k → T.varsigma i = T₀.varsigma i := fun i hi ↦ by
    unfold Tower.TowerData.varsigma
    rw [hfrakA (i - 1) (by omega), hfrakA i hi, hss (i + 1) (by omega)]
  refine ⟨fun i hi ↦ ⟨ht i hi, hms i hi, hP i hi, hN i hi, hAflat i hi, hfrakA i hi,
      hrho i hi, hσ i hi, ?_⟩,
    fun i hi ↦ ⟨hss i hi, hψS i hi⟩, hvs, hb⟩
  unfold Tower.TowerData.psi0; rw [hP i hi]

/-- Under the stage state and the class facts, the stirrer angle is differentiable on `[0, t]` with
continuous derivative `deriv ψ`, and `|ψ'| ≤ 1` there. -/
theorem steering_facts (T : Tower.TowerData κ Pr) (k : ℕ) (t : ℝ) (Cg : ℝ → ℝ) (hS : T.State Cg k)
    (hB : T.BaseOK)
    (hwf : (T.bg 1 t).WellFormed) (hclass : ClassFacts T k t) (htk : T.t k ≤ t)
    (hψt : DifferentiableAt ℝ T.ψ t) :
    (∀ u ∈ Icc 0 t, HasDerivWithinAt T.ψ (deriv T.ψ u) (Icc 0 t) u) ∧
    ContinuousOn (deriv T.ψ) (Icc 0 t) ∧
    (∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.ψ u) ∧ ∀ u ∈ Icc 0 t, |deriv T.ψ u| ≤ 1 := by
  have ht0 : T.t 0 = 0 := hB.t_zero
  have hIcc : Icc (T.bg 1 t).tIn (T.bg 1 t).τ = Icc 0 t := by
    change Icc (T.t (1 - 1)) t = Icc 0 t
    rw [show (1 : ℕ) - 1 = 0 from rfl, ht0]
  have h0t : 0 < t := by
    have h := hwf.tIn_lt
    rw [show (T.bg 1 t).tIn = T.t (1 - 1) from rfl, show (1 : ℕ) - 1 = 0 from rfl, ht0] at h
    exact h
  have hsm : ContDiffOn ℝ (⊤ : ℕ∞) T.ψ (Icc 0 t) := by
    have h := hwf.smoothψ
    rw [hIcc] at h
    exact h.congr fun s hs ↦ by change T.ψ s = T.ψ (min s t); rw [min_eq_left hs.2]
  have hU : UniqueDiffOn ℝ (Icc 0 t) := uniqueDiffOn_Icc h0t
  have hdiffOn : DifferentiableOn ℝ T.ψ (Icc 0 t) := hsm.differentiableOn (by simp)
  have hint0 : ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ T.ψ u := fun u hu ↦
    (hdiffOn u ⟨hu.1.le, hu.2.le⟩).differentiableAt (Icc_mem_nhds hu.1 hu.2)
  have hwpos : 0 < T.base.firstFreeLength / Real.sqrt (κ * T.base.A0) := by
    have h2 : 0 < κ * T.base.A0 := by rw [hB.normalisation]; norm_num
    exact div_pos T.base.firstFreeLength_pos (Real.sqrt_pos.2 h2)
  have hzero : HasDerivWithinAt T.ψ 0 (Icc 0 t) 0 := by
    have hev : T.ψ =ᶠ[nhdsWithin 0 (Icc 0 t)] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (inter_mem_nhdsWithin (Icc 0 t) (Iio_mem_nhds hwpos))
        fun s hs ↦ hB.free_window s ⟨hs.1.1, hs.2.le⟩
    exact (hasDerivWithinAt_const (0 : ℝ) (Icc 0 t) (0 : ℝ)).congr_of_eventuallyEq hev
      (hB.free_window 0 ⟨le_rfl, hwpos.le⟩)
  have h1 : ∀ u ∈ Icc 0 t, HasDerivWithinAt T.ψ (deriv T.ψ u) (Icc 0 t) u := by
    intro u hu
    by_cases hd : DifferentiableAt ℝ T.ψ u
    · exact hd.hasDerivAt.hasDerivWithinAt
    · have hu0 : u = 0 := by grind
      subst hu0
      rw [deriv_zero_of_not_differentiableAt hd]
      exact hzero
  refine ⟨h1, ?_, hint0, fun u hu ↦ ?_⟩
  · exact (hsm.continuousOn_derivWithin hU (by simp)).congr fun u hu ↦
        ((h1 u hu).derivWithin (hU u hu)).symm
  · by_cases hk : T.t k ≤ u
    · exact hclass.steerRate u ⟨hk, hu.2⟩
    · push Not at hk
      have htkpos : 0 < T.t k := lt_of_le_of_lt hu.1 hk
      have hsub : Icc 0 (T.t k) ⊆ Icc 0 t := Icc_subset_Icc le_rfl htk
      have hmem : u ∈ Icc 0 (T.t k) := ⟨hu.1, hk.le⟩
      have hw : derivWithin T.ψ (Icc 0 (T.t k)) u = deriv T.ψ u :=
        ((h1 u hu).mono hsub).derivWithin (uniqueDiffOn_Icc htkpos u hmem)
      have h := hS.1.S9_vel u hmem
      rwa [hw] at h

/-- With the ramp over, Hypothesis H1 at `T.t m` and a temperature amplitude that does not vanish,
the amplitude of layer `m` stays negative on `[T.t m, τ']`, with positive growth and ramp equal to
`1`. -/
theorem theta_sign (T : Tower.TowerData κ Pr) (m : ℕ) (τ' C : ℝ) (hA4 : 1 ≤ m → 0 < T.Aflat4 m)
    (hkin : 1 ≤ m → ∃ R : RecipeKin κ (T.P m).M (T.bg m τ'), T.IsKinOn m τ' R ∧
      (T.bg m τ').WellFormed)
    (hH1 : 1 ≤ m → T.H1m m C (T.t m)) (hramp : 1 ≤ m → T.tIn m + (T.N (m - 1))⁻¹ ≤ T.t m)
    (htm : T.t m ≤ τ')
    (hΘne : ∀ u ∈ Icc (T.t m) τ', T.Theta m u ≠ 0) :
    ∀ u ∈ Icc (T.t m) τ', T.Theta m u < 0 ∧ (1 ≤ m → 0 < T.growth m u ∧ T.ramp m u = 1) := by
  intro u hu
  rcases Nat.eq_zero_or_pos m with hm0 | hm1
  · subst hm0
    refine ⟨?_, fun h ↦ absurd h (by norm_num)⟩
    change (if (0 : ℕ) = 0 then T.base.Theta0 else
      Tower.TowerData.sgnAmp * (T.ramp 0 u * (T.P 0).thetaSeed * T.growth 0 u)) < 0
    rw [ite_eq_left rfl]
    unfold BaseParams.Theta0
    have h1 := T.base.N0_pos
    have h2 := T.base.A0_ge
    exact neg_neg_of_pos (div_pos (by linarith) h1)
  · obtain ⟨R, hK, hwf⟩ := hkin hm1
    have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
    have hm0 : m ≠ 0 := by omega
    have hN : 0 < T.N (m - 1) := by
      unfold Tower.TowerData.N
      split_ifs
      · exact T.base.N0_pos
      · exact Real.exp_pos _
    have hNinv : 0 < (T.N (m - 1))⁻¹ := inv_pos.2 hN
    have hrm := hramp hm1
    have hin : T.tIn m ≤ T.t m := by linarith
    have htIn : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, hin.trans htm⟩
    have htm' : T.t m ∈ Icc (T.tIn m) τ' := ⟨hin, htm⟩
    have hw1 : ∀ v ∈ Icc (T.t m) τ', T.ramp m v = 1 := fun v hv ↦
      (Layer.ramp_flat Pr (T.bg m τ') (T.N (m - 1)) hN v).2
        (show T.tIn m + (T.N (m - 1))⁻¹ ≤ v by linarith [hv.1])
    have hNm : 0 < (T.P m).N := Real.exp_pos _
    have hθs : 0 < (T.P m).thetaSeed := Real.rpow_pos_of_pos hNm _
    have hTheta : ∀ v ∈ Icc (T.t m) τ', T.Theta m v = -((T.P m).thetaSeed * T.growth m v) :=
      fun v hv ↦ by
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp; rw [ite_eq_right hm0, hw1 v hv]; ring
    have hprop := R.prop
    rw [hIcc] at hprop
    have hgR : ∀ v ∈ Icc (T.tIn m) τ', T.growth m v = R.Rhat v (T.tIn m) (e 0) 0 := fun v hv ↦ by
      change T.Rhat m v (T.tIn m) (e 0) 0 = _; rw [hK.Rhat_eq (T.tIn m) htIn v hv]
    have hid : R.Rhat (T.tIn m) (T.tIn m) = ContinuousLinearMap.id ℝ R2 := hprop.init _ htIn
    have hg_in : T.growth m (T.tIn m) = 1 := by rw [hgR _ htIn, hid]; simp [e]
    have hRc : ContinuousOn (fun v ↦ R.Rhat v (T.tIn m)) (Icc (T.tIn m) τ') :=
      fun v hv ↦ (hprop.eqn _ htIn v hv).continuousWithinAt
    have hgc : ContinuousOn (T.growth m) (Icc (T.tIn m) τ') := by
      have h : ContinuousOn (fun v ↦ R.Rhat v (T.tIn m) (e 0) 0) (Icc (T.tIn m) τ') :=
        (PiLp.continuous_apply 2 _ 0).comp_continuousOn (hRc.clm_apply continuousOn_const)
      exact h.congr fun v hv ↦ hgR v hv
    have hgen := Layer.ampGen_coef_continuousOn (T.bg m τ') hwf κ (T.P m).M R.Xt R.phase
    rw [hIcc] at hgen
    have hcoc := Layer.linPropagator_cocycle _ (T.tIn m) τ' hgen R.Rhat hprop (T.tIn m)
        htIn (T.t m) htm'
      (T.tIn m) htIn
    rw [hid] at hcoc
    have hne : T.Rhat m (T.t m) (T.tIn m) ≠ 0 := by
      intro h0
      rw [← hK.Rhat_eq _ htIn _ htm'] at h0
      rw [h0, ContinuousLinearMap.comp_zero] at hcoc
      have h := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (e 0) 0) hcoc
      simp [e] at h
    have hH := hH1 hm1
    have hC1 : 1 ≤ C := by
      have h := hH (T.tIn m) ⟨le_rfl, hin⟩ (T.tIn m) ⟨le_rfl, hin⟩
      rw [hg_in, mul_one, mul_one, ← hK.Rhat_eq _ htIn _ htIn, hid,
          ContinuousLinearMap.norm_id] at h
      exact h
    have hgpos_tm : 0 < T.growth m (T.t m) := by
      have h := hH (T.tIn m) ⟨le_rfl, hin⟩ (T.t m) ⟨hin, le_rfl⟩
      rw [hg_in, mul_one] at h
      have hnorm : 0 < ‖T.Rhat m (T.t m) (T.tIn m)‖ := norm_pos_iff.2 hne
      by_contra hle
      push Not at hle
      have : C * T.growth m (T.t m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    have hgne : ∀ v ∈ Icc (T.t m) τ', T.growth m v ≠ 0 := fun v hv h0 ↦
      hΘne v hv (by rw [hTheta v hv, h0]; ring)
    have hgpos : 0 < T.growth m u := by
      by_contra hle
      push Not at hle
      have hlt : T.growth m u < 0 := lt_of_le_of_ne hle (hgne u hu)
      have hcu : ContinuousOn (T.growth m) (Icc (T.t m) u) := hgc.mono (Icc_subset_Icc hin hu.2)
      obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hu.1 hcu ⟨hlt.le, hgpos_tm.le⟩
      exact hgne c ⟨hc.1, hc.2.trans hu.2⟩ hc0
    refine ⟨?_, fun _ ↦ ⟨hgpos, hw1 u hu⟩⟩
    rw [hTheta u hu]
    nlinarith

/-- If stage `k` lasts at most `e^{0.0022} ς_k`, then the time since `T.t (m - 1)` is at most
`e^{0.0022}` times the sum of `ς_j` over the stages since. -/
theorem era_length (T : Tower.TowerData κ Pr) (k : ℕ) (t : ℝ) (hS : T.StateCore k)
    (hstage : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k) :
    ∀ m, 2 ≤ m → m ≤ k + 1 →
      t - T.t (m - 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j := by
  intro m hm hmk
  have hlen : ∀ j, m - 1 ≤ j → j + 1 ≤ k → T.t (j + 1) - T.t j ≤ Real.exp 0.0022 * T.varsigma j :=
    fun j hj hjk ↦ hS.lengths j (by omega) hjk
  have htele : ∀ n, m - 1 + n ≤ k →
      T.t (m - 1 + n) - T.t (m - 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (m - 1 + n),
        T.varsigma j := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      rw [show m - 1 + (n + 1) = (m - 1 + n) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), mul_add]
      have h1 := ih (by omega)
      have h2 := hlen (m - 1 + n) (by omega) (by omega)
      linarith
  have hk' : m - 1 + (k - (m - 1)) = k := by omega
  have h1 := htele (k - (m - 1)) (by omega)
  rw [hk'] at h1
  rw [Finset.sum_Ico_succ_top (show m - 1 ≤ k by omega), mul_add]
  linarith

/-- The length of stage `k` is at most the window `1.09 𝔄_{k-1}^{-1/2}` plus the manoeuvre
`e^{0.0022} 3.8 s_{k+1}⁻¹ 𝔄_k^{-1/6}`. -/
private theorem stage_elapsed (T₀ T : Tower.TowerData κ Pr) (k : ℕ) (hk : 1 ≤ k)
    (c : ControlMember flatScheme) (βnext t : ℝ)
    (Cg : ℝ → ℝ) (hrun : Tower.IsPartialRun T₀ T k c βnext t) (hS : T.State Cg k)
    (hclass : ClassFacts T k t)
    (hfine : T.manStart (k + 1) ≤ t → T.frakAman k ≤ Real.exp 0.0066 * T.frakA k) :
    t - T.t k ≤ 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
      Real.exp 0.0022 * (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) := by
  obtain ⟨hSR, _⟩ := hS
  have hA0 := T.base.A0_ge
  have hκ : 0 < κ := by
    have h := hSR.S7_base
    by_contra hn
    push Not at hn
    have : κ * T.base.A0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hn (by linarith)
    linarith
  have hposA := hSR.Aflat_pos
  have hfk1 : 0 < T.frakA (k - 1) := mul_pos hκ (hposA (k - 1) (by omega))
  have hfk : 0 < T.frakA k := mul_pos hκ (hposA k le_rfl)
  obtain ⟨fA, ρ, hG, _, _, hst⟩ := schedule_prefix T k hSR.toStateCore
  have hθpos : 0 < T.steerSched (k + 1) := by
    rw [← hst (k + 1) le_rfl]
    exact (Tower.Schedule.Lm_le_pos_aux fA ρ hG).1 (k + 1)
  have hw := hclass.window
  have hσ : T.sigmaFlat (k - 1) = Real.sqrt (T.frakA (k - 1)) := rfl
  have hwin' : min t (T.manStart (k + 1)) - T.t k ≤ 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by
    rw [hσ, Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hfk1.le] at hw
    exact hw
  set W := 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) with hW
  set M := 3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ)) with hMdef
  have hM0 : 0 ≤ M := by positivity
  have he1 : 1 ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  rcases le_or_gt t (T.manStart (k + 1)) with hle | hgt
  · rw [min_eq_left hle] at hwin'
    nlinarith
  · rw [min_eq_right hgt.le] at hwin'
    have hel := hclass.elapsed.2 hgt.le
    obtain ⟨hagree, hsteer, -, -, -, hman, -⟩ := isPartialRun_pins T₀ T k c βnext t hrun
    have haPrev : (T.P (k + 1)).aPrev = T.frakAman k := hman hgt.le
    have htimes : ∀ i, i ≤ k → T.t i = T₀.t i := fun i hi ↦ (hagree.times i hi).1
    have hmono : StrictMonoOn T₀.t {i | i ≤ k} := by
      intro a ha b hb hab
      rw [← htimes a ha, ← htimes b hb]
      exact hSR.t_mono ha hb hab
    have hss : T.steerSched (k + 1) = T₀.steerSched (k + 1) :=
      ((agrees_scalars T₀ T k hagree hmono).2.1 (k + 1) le_rfl).1
    have hψ : T.psi0 (k + 1) = T.steerSched (k + 1) * T.frakAman k ^ (-(1 / 3 : ℝ)) := by
      change (T.P (k + 1)).psi0 = _
      unfold LayerParams.psi0
      rw [hsteer, haPrev, hss]
    have hAmpos : 0 < T.frakAman k := by rw [← haPrev]; exact (T.P (k + 1)).aPrev_pos
    have hfine' := hfine hgt.le
    have hroot : Real.exp (-0.0022) * T.frakA k ^ (-(1 / 3 : ℝ)) ≤
        T.frakAman k ^ (-(1 / 3 : ℝ)) := by
      have h1 : T.frakAman k ^ (-(1 / 3 : ℝ)) ≥ (Real.exp 0.0066 * T.frakA k) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hAmpos hfine' (by norm_num)
      have h2 : (Real.exp 0.0066 * T.frakA k) ^ (-(1 / 3 : ℝ)) =
          Real.exp (-0.0022) * T.frakA k ^ (-(1 / 3 : ℝ)) := by
        rw [Real.mul_rpow (Real.exp_pos _).le hfk.le, ← Real.exp_mul]
        norm_num
      linarith
    have hσk : T.sigmaFlat k = T.frakA k ^ (1 / 2 : ℝ) := by
      change Real.sqrt (κ * T.Aflat k) = _
      rw [Real.sqrt_eq_rpow]; rfl
    have hprod : Real.exp (-0.0022) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) ≤
        T.psi0 (k + 1) * T.sigmaFlat k := by
      rw [hψ, hσk]
      have h16 : T.frakA k ^ (1 / 6 : ℝ) = T.frakA k ^ (-(1 / 3 : ℝ)) * T.frakA k ^
          (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hfk]; norm_num
      rw [h16]
      have hh := mul_le_mul_of_nonneg_left hroot
        (mul_nonneg hθpos.le (Real.rpow_nonneg hfk.le (1 / 2 : ℝ)))
      nlinarith [hh]
    have hpos2 : 0 < Real.exp (-0.0022) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ)) := by
      positivity
    have hppos : 0 < T.psi0 (k + 1) * T.sigmaFlat k := lt_of_lt_of_le hpos2 hprod
    have hman1 : t - T.manStart (k + 1) ≤ 3.8 / (T.psi0 (k + 1) * T.sigmaFlat k) := by
      rw [le_div_iff₀ hppos]; exact hel
    have hman2 : 3.8 / (T.psi0 (k + 1) * T.sigmaFlat k) ≤
        3.8 / (Real.exp (-0.0022) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ))) :=
      div_le_div_of_nonneg_left (by norm_num) hpos2 hprod
    have hman3 : 3.8 / (Real.exp (-0.0022) * (T.steerSched (k + 1) * T.frakA k ^ (1 / 6 : ℝ))) =
        Real.exp 0.0022 * M := by
      rw [hMdef, Real.rpow_neg hfk.le, Real.exp_neg]
      field_simp
    linarith

/-- Bounds on the increment of the shear when its derivative is the torque times a factor in
`[0, F]`. -/
theorem torque_increment_of_factor (T : Tower.TowerData κ Pr) (m : ℕ) (a b' F : ℝ)
    (hκ : 0 < κ) (hF : 0 ≤ F) (hψ : 0 ≤ T.psi0 (m + 1)) (hN : 0 < T.N m)
    (hcont : ContinuousOn (T.Omega m) (Icc a b'))
    (hode : ∀ u ∈ Ioo a b', ∃ f : ℝ, 0 ≤ f ∧ f ≤ F ∧
      HasDerivAt (T.Omega m) (f * (κ * (T.xi m u) 0 * T.Theta m u)) u)
    (hgeo : ∀ u ∈ Ioo a b', T.xiN m u ≠ 0 ∧ -(Real.pi / 2) < T.phiAng m u)
    (hΘ : ∀ u ∈ Ioo a b', T.Theta m u < 0)
    (hA : ∀ u ∈ Ioo a b', T.Agrad m u ≤ Real.exp 0.123 * T.Aflat m)
    (hτ : ∀ u ∈ Ioo a b', 0 ≤ T.tauTilt m u ∧ T.tauTilt m u ≤ 0.312 * T.psi0 (m + 1)) :
    ∀ u ∈ Icc a b', 0 ≤ T.Omega m u - T.Omega m a ∧
      T.Omega m u - T.Omega m a ≤
        F * (Real.exp 0.123 * 0.312 * (κ * T.Aflat m) * T.psi0 (m + 1)) * (u - a) := by
  set hi : ℝ := F * (Real.exp 0.123 * 0.312 * (κ * T.Aflat m) * T.psi0 (m + 1)) with hhi
  have hd : ∀ u ∈ Ioo a b', ∃ r, HasDerivAt (T.Omega m) r u ∧ 0 ≤ r ∧ r ≤ hi := by
    intro u hu
    obtain ⟨f, hf0, hfF, hder⟩ := hode u hu
    refine ⟨_, hder, ?_, ?_⟩
    all_goals
      obtain ⟨hne, hφ⟩ := hgeo u hu
      obtain ⟨hc, -, htilt⟩ := TowerEstimates.tilt_geometry (T.xiN m u) hne
      have hτeq : T.tauTilt m u = T.phiAng m u - Real.pi / 2 := htilt hφ
      have hcos : Real.cos (T.phiAng m u) = -Real.sin (T.tauTilt m u) := by
        rw [hτeq, ← Real.cos_add_pi_div_two]; ring_nf
      have hx0 : (T.xi m u) 0 = T.N m * (‖T.xiN m u‖ * -Real.sin (T.tauTilt m u)) := by
        rw [← hcos]
        change (T.N m • T.xiN m u) 0 = _
        rw [PiLp.smul_apply, smul_eq_mul]
        exact congrArg _ hc
      have hnorm : ‖T.xi m u‖ = T.N m * ‖T.xiN m u‖ := by
        change ‖T.N m • T.xiN m u‖ = _
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
      have hΘu := hΘ u hu
      have hAg : T.Agrad m u = -T.Theta m u * (T.N m * ‖T.xiN m u‖) := by
        unfold Tower.TowerData.Agrad; rw [hnorm, abs_of_neg hΘu]
      have hr : f * (κ * (T.xi m u) 0 * T.Theta m u) =
          f * (κ * Real.sin (T.tauTilt m u) * T.Agrad m u) := by
        grind
      obtain ⟨hτ0, hτ1⟩ := hτ u hu
      have hsin0 : 0 ≤ Real.sin (T.tauTilt m u) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hτ0 (Complex.arg_le_pi _)
      have hsin1 : Real.sin (T.tauTilt m u) ≤ T.tauTilt m u := Real.sin_le hτ0
      have hAg0 : 0 ≤ T.Agrad m u := mul_nonneg (abs_nonneg _) (norm_nonneg _)
      rw [hr]
    · positivity
    · calc f * (κ * Real.sin (T.tauTilt m u) * T.Agrad m u)
          ≤ F * (κ * (0.312 * T.psi0 (m + 1)) * (Real.exp 0.123 * T.Aflat m)) :=
            mul_le_mul hfF (mul_le_mul (mul_le_mul_of_nonneg_left (hsin1.trans hτ1) hκ.le) (hA u hu)
              hAg0 (by positivity))
              (by positivity) hF
        _ = hi := by rw [hhi]; ring
  intro u hu
  have h := TowerEstimates.increment_of_rate (T.Omega m) a b' 0 hi hcont hd u hu
  simpa [hhi] using h

/-- The torque bound: the lever clock `Ω_m` grows on `[a, b]` at most at the rate
`e^{0.123} 0.312 κ A_m ψ₀`. -/
theorem torque_increment (T : Tower.TowerData κ Pr) (m : ℕ) (a b : ℝ) (hκ : 0 < κ)
    (hψ : 0 ≤ T.psi0 (m + 1)) (hN : 0 < T.N m)
    (hcont : ContinuousOn (T.Omega m) (Icc a b))
    (hode : ∀ u ∈ Ioo a b, HasDerivAt (T.Omega m) (κ * (T.xi m u) 0 * T.Theta m u) u)
    (hgeo : ∀ u ∈ Ioo a b, T.xiN m u ≠ 0 ∧ -(Real.pi / 2) < T.phiAng m u)
    (hΘ : ∀ u ∈ Ioo a b, T.Theta m u < 0)
    (hA : ∀ u ∈ Ioo a b, T.Agrad m u ≤ Real.exp 0.123 * T.Aflat m)
    (hτ : ∀ u ∈ Ioo a b, 0 ≤ T.tauTilt m u ∧ T.tauTilt m u ≤ 0.312 * T.psi0 (m + 1)) :
    ∀ u ∈ Icc a b, 0 ≤ T.Omega m u - T.Omega m a ∧
      T.Omega m u - T.Omega m a ≤ Real.exp 0.123 * 0.312 * (κ * T.Aflat m) *
        T.psi0 (m + 1) * (u - a) := by
  simpa only [one_mul] using torque_increment_of_factor T m a b 1 hκ zero_le_one hψ hN hcont
    (fun u hu ↦ ⟨1, zero_le_one, le_rfl, by rw [one_mul]; exact hode u hu⟩) hgeo hΘ hA hτ

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- For a layer realised by a recipe, the stored flow `Φ_m` is the propagator of the site gradient
`Dlt m`. -/
theorem phi_isLinPropagator (T : Tower.TowerData κ Pr) (m : ℕ) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) :
    IsLinPropagator (fun u ↦ T.Dlt m u) (Icc (T.tIn m) τ') (T.Phi m) := by
  have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have hD : ∀ u ∈ Icc (T.tIn m) τ', (T.bg m τ').D u = T.Dlt m u := by
    intro u hu
    simp only [Tower.TowerData.Dlt, Background.D, Tower.TowerData.bg, min_self, min_eq_left hu.2]
  have hflow := R.flow
  rw [hIcc] at hflow
  refine ⟨fun s hs ↦ ?_, fun s hs t ht ↦ ?_⟩
  · rw [← hK.Phi_eq s hs s hs]; exact hflow.init s hs
  · have h := hflow.eqn s hs t ht
    simp only [hD t ht, hK.Phi_eq s hs t ht] at h
    exact h.congr_of_mem (fun y hy ↦ (hK.Phi_eq s hs y hy).symm) ht

/-- The strain of layer `m` over a stage of length at most `e^{0.0022} ς` is at most
`2.621 σ_{m-1} ς`, given the clock bounds of the older layers. -/
theorem strain_stage (T : Tower.TowerData κ Pr) (m : ℕ) (a b ς : ℝ) (hab : a ≤ b)
    (hlen : b - a ≤ Real.exp 0.0022 * ς) (hσpos : 0 ≤ T.sigmaFlat (m - 1))
    (hcont : ∀ i < m, ContinuousOn (T.Omega i) (Icc a b))
    (hclock : ∀ i < m, ∀ u ∈ Icc a b, |T.Omega i u| ≤ (2.42 + 0.0031) * T.sigmaS2 i)
    (hS2 : ∀ i < m, T.sigmaS2 i ≤ Real.exp 0.0615 * T.sigmaFlat i)
    (hsum : ∑ i ∈ Finset.range m, T.sigmaFlat i ≤ (1 + 2e-5) * T.sigmaFlat (m - 1)) :
    T.strain m a b ≤ 2.621 * T.sigmaFlat (m - 1) * ς := by
  have he1 : Real.exp 0.0615 ≤ 1.0656 := by cega
  have he2 : Real.exp 0.0022 ≤ 1.00221 := by cega
  have hς : 0 ≤ ς := by
    have h : 0 ≤ Real.exp 0.0022 * ς := by linarith
    exact (mul_nonneg_iff_of_pos_left (Real.exp_pos _)).1 h
  set σ : ℝ := T.sigmaFlat (m - 1)
  set K : ℝ := 2.4231 * 1.0656 * ((1 + 2e-5) * σ) with hK
  have hK0 : 0 ≤ K := by positivity
  have hpt : ∀ u ∈ Icc a b, (∑ i ∈ Finset.range m, |T.Omega i u|) ≤ K := by
    intro u hu
    calc (∑ i ∈ Finset.range m, |T.Omega i u|)
        ≤ ∑ i ∈ Finset.range m, 2.4231 * (Real.exp 0.0615 * T.sigmaFlat i) :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi' : i < m := Finset.mem_range.mp hi
            calc |T.Omega i u| ≤ (2.42 + 0.0031) * T.sigmaS2 i := hclock i hi' u hu
              _ ≤ (2.42 + 0.0031) * (Real.exp 0.0615 * T.sigmaFlat i) :=
                mul_le_mul_of_nonneg_left (hS2 i hi') (by norm_num)
              _ = 2.4231 * (Real.exp 0.0615 * T.sigmaFlat i) := by norm_num
      _ = 2.4231 * Real.exp 0.0615 * ∑ i ∈ Finset.range m, T.sigmaFlat i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ 2.4231 * Real.exp 0.0615 * ((1 + 2e-5) * σ) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ 2.4231 * 1.0656 * ((1 + 2e-5) * σ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he1 (by norm_num)) (by positivity)
  have hfc : ContinuousOn (fun τ ↦ ∑ i ∈ Finset.range m, |T.Omega i τ|) (Icc a b) :=
    continuousOn_finsetSum (Finset.range m)
      (fun i hi ↦ continuous_abs.comp_continuousOn (hcont i (Finset.mem_range.mp hi)))
  have hfi := hfc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hab
  change (∫ τ in a..b, ∑ i ∈ Finset.range m, |T.Omega i τ|) ≤ _
  calc (∫ τ in a..b, ∑ i ∈ Finset.range m, |T.Omega i τ|) ≤ ∫ _ in a..b, K :=
        intervalIntegral.integral_mono_on hab hfi intervalIntegrable_const hpt
    _ = (b - a) * K := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ (1.00221 * ς) * K :=
      mul_le_mul_of_nonneg_right (hlen.trans (mul_le_mul_of_nonneg_right he2 hς)) hK0
    _ = (1.00221 * (2.4231 * 1.0656 * (1 + 2e-5))) * (σ * ς) := by rw [hK]; ring
    _ ≤ 2.621 * (σ * ς) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hσpos hς)
    _ = 2.621 * σ * ς := by ring

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The durations under the Theorem R inputs: the stage length is bounded by window plus manoeuvre
and by `e^{0.0022} ς_k`, the elapsed times since earlier stages are bounded, the manoeuvre amplitude
is within `e^{0.0066}` of `𝔄_k`, the tilt sizes are at most `0.0069`, and each is at most
`4.65e-4 e^{0.05}` times the previous one. -/
theorem RInputs.durations {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    t - T.t k ≤ 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
        Real.exp 0.0022 * (3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ))) ∧
    t - T.t k ≤ Real.exp 0.0022 * T.varsigma k ∧
    (∀ m, 2 ≤ m → m ≤ k + 1 →
      t - T.t (m - 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m - 1) (k + 1), T.varsigma j) ∧
    (T.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k ∧
      T.frakAman k ≤ Real.exp 0.0066 * T.frakA k ∧
      0 < T.psi0 (k + 1) ∧ T.psi0 (k + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.psi0 k) ∧
    (∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069) ∧
    (∀ m, 1 ≤ m → m + 1 ≤ k → T.psi0 (m + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.psi0 m) := by
  have hSR := H.state.1
  have hκ : 0 < κ := hSR.toStateCore.kappa_pos
  obtain ⟨_, hLW2⟩ := H.leverWindow
  have hfine : T.manStart (k + 1) ≤ t → T.frakAman k ≤ Real.exp 0.0066 * T.frakA k :=
    fun h ↦ (hLW2 h).2
  have hA := stage_elapsed T₀ T k H.hk c βnext t Cg H.run H.state H.cls hfine
  obtain ⟨hψ, _, hratS, hk1, -, -, -, -, -, -, -⟩ := schedule_sizes T k Cg H.state
  have hposF : 0 < T.frakA (k - 1) := mul_pos hκ (hSR.Aflat_pos (k - 1) (by omega))
  have he1 : 1 ≤ Real.exp 0.0022 := Real.one_le_exp (by norm_num)
  have hW0 : 0 ≤ 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) := by positivity
  have hB : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k := by
    have hv : T.varsigma k = 1.09 * T.frakA (k - 1) ^ (-(1 / 2 : ℝ)) +
        3.8 * (T.steerSched (k + 1))⁻¹ * T.frakA k ^ (-(1 / 6 : ℝ)) := rfl
    rw [hv, mul_add]
    nlinarith
  have hC := era_length T k t hSR.toStateCore hB
  have hD : T.manStart (k + 1) ≤ t →
      Real.exp (-(1e-6 : ℝ)) * T.frakA k ≤ T.frakAman k ∧
      T.frakAman k ≤ Real.exp 0.0066 * T.frakA k ∧
      0 < T.psi0 (k + 1) ∧ T.psi0 (k + 1) ≤ 4.65e-4 * Real.exp 0.05 * T.psi0 k := by
    intro hms
    obtain ⟨hlo, hhi⟩ := hLW2 hms
    obtain ⟨hagree, hsteer, -, -, -, hman, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
    have haPrev : (T.P (k + 1)).aPrev = T.frakAman k := hman hms
    have htimes : ∀ i, i ≤ k → T.t i = T₀.t i := fun i hi ↦ (hagree.times i hi).1
    have hmono : StrictMonoOn T₀.t {i | i ≤ k} := by
      intro a ha b hb hab
      rw [← htimes a ha, ← htimes b hb]
      exact hSR.t_mono ha hb hab
    have hss : T.steerSched (k + 1) = T₀.steerSched (k + 1) :=
      ((agrees_scalars T₀ T k hagree hmono).2.1 (k + 1) le_rfl).1
    have hsteer' : (T.P (k + 1)).steer = T.steerSched (k + 1) := by rw [hsteer, hss]
    have hhi' : T.frakAman k ≤ Real.exp 0.123 * T.frakA k :=
      hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by norm_num))
        (mul_pos hκ (hSR.Aflat_pos k le_rfl)).le)
    obtain ⟨hp, _, hhi2⟩ := hk1 hsteer' haPrev hlo hhi'
    refine ⟨hlo, hhi, hp, ?_⟩
    have hk1' := H.hk
    have hrat := hratS k hk1' le_rfl
    obtain ⟨_, _, hconv, _⟩ := hψ k hk1' le_rfl
    have hSk : T.psi0Sched k ≤ Real.exp 0.042 * T.psi0 k := by
      have h := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
      exact h
    have he : Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) ≤ 4.65e-4 * Real.exp 0.05 := by cega
    have hp0 := (hψ k hk1' le_rfl).1
    calc T.psi0 (k + 1) ≤ Real.exp 4e-7 * T.psi0Sched (k + 1) := hhi2
      _ ≤ Real.exp 4e-7 * (4.65e-4 * T.psi0Sched k) :=
        mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
      _ ≤ Real.exp 4e-7 * (4.65e-4 * (Real.exp 0.042 * T.psi0 k)) := by gcongr
      _ = Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) * T.psi0 k := by ring
      _ ≤ 4.65e-4 * Real.exp 0.05 * T.psi0 k := mul_le_mul_of_nonneg_right he hp0.le
  refine ⟨hA, hB, hC, hD, fun m hm hmk ↦ ⟨(hψ m hm hmk).1, (hψ m hm hmk).2.1⟩, ?_⟩
  intro m hm hmk
  obtain ⟨_, _, hconv, _⟩ := hψ m hm (by omega)
  obtain ⟨_, _, _, hhi1⟩ := hψ (m + 1) (by omega) hmk
  have hrat := hratS m hm (by omega)
  have hSm : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
    have h := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
    rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
        Real.exp_zero, one_mul] at h
    exact h
  have he : Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) ≤ 4.65e-4 * Real.exp 0.05 := by cega
  have hp0 := (hψ m hm (by omega)).1
  calc T.psi0 (m + 1) ≤ Real.exp 4e-7 * T.psi0Sched (m + 1) := hhi1
    _ ≤ Real.exp 4e-7 * (4.65e-4 * T.psi0Sched m) :=
      mul_le_mul_of_nonneg_left hrat (Real.exp_pos _).le
    _ ≤ Real.exp 4e-7 * (4.65e-4 * (Real.exp 0.042 * T.psi0 m)) := by gcongr
    _ = Real.exp 4e-7 * (4.65e-4 * Real.exp 0.042) * T.psi0 m := by ring
    _ ≤ 4.65e-4 * Real.exp 0.05 * T.psi0 m := mul_le_mul_of_nonneg_right he hp0.le

/-- The fan of angles under the Theorem R inputs: the tilt sizes sum to at most `1.001 ψ₀`, and on
`[T.t k, t)` the wave vectors and amplitudes do not vanish, the newest tilt is small, angles are
`τ_tilt + π/2` in `(0, π)`, and older tilts lie in `[0.153 ψ₀ k, 0.314 ψ₀]`. -/
theorem RInputs.fan {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ m, m + 1 ≤ k → ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) ≤ 1.001 * T.psi0 (m + 1)) ∧
    ∀ s ∈ Ico (T.t k) t,
      (∀ i, i ≤ k → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0) ∧
      (s ≤ T.manStart (k + 1) → T.tauTilt k s = 0) ∧ |T.tauTilt k s| ≤ 7e-4 * T.psi0 k ∧
      (∀ m, m ≤ k → T.phiAng m s ∈ Ioo 0 Real.pi ∧ T.phiAng m s = T.tauTilt m s + Real.pi / 2 ∧
        T.tauTilt m s = T.tauTilt k s + ∑ j ∈ Finset.Ico m k, T.delta j s) ∧
      (∀ m, m + 1 ≤ k → 0.153 * T.psi0 k ≤ T.tauTilt m s ∧
        T.tauTilt m s ≤ 0.314 * T.psi0 (m + 1)) := by
  obtain ⟨hE, _, _, htail, hmain⟩ := H.prelim
  obtain ⟨-, -, -, hD, -, -⟩ := H.durations
  have hk := H.hk
  refine ⟨htail, fun s hs ↦ ?_⟩
  obtain ⟨hnz, hwin, hcore⟩ := hmain s hs
  have hexc := H.cls.excursion s ⟨hs.1, hs.2.le⟩
  have hψk := hE k hk le_rfl
  have hτk : |T.tauTilt k s| ≤ 7e-4 * T.psi0 k := by
    rcases le_or_gt s (T.manStart (k + 1)) with h1 | h1
    · rw [hexc.1 h1, abs_zero]; nlinarith [hψk.1]
    · have h2 := hexc.2 h1.le
      obtain ⟨-, -, -, h3⟩ := hD (h1.le.trans hs.2.le)
      have hb := Real.exp_bound (x := 0.05) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; rw [abs_le] at hb
      nlinarith [hψk.1, hb.2]
  exact ⟨hnz, hwin, hτk, (hcore hτk).1, (hcore hτk).2⟩

/-- The torque bound for an older layer `1 ≤ m < k` on `[T.t k, u]`: continuity and the growth rate
`e^{0.123} 0.312 κ A_m ψ₀` of the lever clock. -/
theorem RInputs.torque_aux_layer {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m + 1 ≤ k)
    (u : ℝ) (hu : u ∈ Icc (T.t k) t) :
    ContinuousOn (T.Omega m) (Icc (T.t k) u) ∧
    ∀ v ∈ Icc (T.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.Omega m w - T.Omega m v ∧
      T.Omega m w - T.Omega m v ≤ Real.exp 0.123 * 0.312 * (κ * T.Aflat m) *
        T.psi0 (m + 1) * (w - v) := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  have htin : T.tIn m ≤ T.t k := hle (m - 1) k (by omega) (by omega)
  have htm : T.t m ≤ T.t k := hle m k (by omega) (by omega)
  obtain ⟨R, hK, hwf, hAf1⟩ := H.prelim_aux_kinWF u hu m hm1 (by omega)
  have hAf4 : (T.bg m u).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htin.trans hu.1)]
  have hA4 : 0 < T.Aflat4 m := by rw [← hAf4]; linarith
  obtain ⟨_, hΩc, -, -, hode⟩ := amp_ode T m hm1 hκ hA4 u R hK hwf
  have hcont : ContinuousOn (T.Omega m) (Icc (T.t k) u) := hΩc.mono (Icc_subset_Icc_left htin)
  have hN : 0 < T.N m := by
    unfold Tower.TowerData.N; rw [ite_eq_right (by omega)]; exact Real.exp_pos _
  have hψ := (H.durations.2.2.2.2.1 (m + 1) (by omega) hm)
  refine ⟨hcont, fun v hv w hw ↦ ?_⟩
  have hfacts : ∀ s ∈ Ioo v w, s ∈ Ico (T.t k) t ∧ T.Theta m s < 0 ∧ T.xiN m s ≠ 0 ∧
      -(Real.pi / 2) < T.phiAng m s ∧ T.Agrad m s ≤ Real.exp 0.123 * T.Aflat m ∧
      0 ≤ T.tauTilt m s ∧ T.tauTilt m s ≤ 0.312 * T.psi0 (m + 1) := by
    intro s hs
    have hsI : s ∈ Ico (T.t k) t := ⟨hv.1.trans hs.1.le, lt_of_lt_of_le hs.2 (hw.2.trans hu.2)⟩
    obtain ⟨hAw, hτu, hτl, -, -⟩ := H.prelim_aux_carried s hsI m hm
    have hne := H.prelim_aux_theta_ne m hm s hsI
    have h0 : T.xiN m s ≠ 0 := by
      intro h; apply (hne s ⟨htm.trans hsI.1, le_rfl⟩).2
      unfold Tower.TowerData.xi; rw [h, smul_zero]
    have hτpos := hτl hm1
    have hτabs : |T.tauTilt m s| < Real.pi / 2 := by
      rw [abs_of_nonneg hτpos]
      have : T.psi0 (m + 1) ≤ 0.0069 := hψ.2
      nlinarith [Real.pi_gt_three]
    obtain ⟨R', hK', hwf', -⟩ := H.prelim_aux_kinWF s (Set.Ico_subset_Icc_self hsI) m hm1 (by omega)
    have hΘ := (theta_sign T m s (C m) (fun _ ↦ hA4) (fun _ ↦ ⟨R', hK', hwf'⟩)
      (fun _ ↦ H.H1own m hm1 (by omega)) (fun _ ↦ hSR.ramp_end m hm1 (by omega)) (htm.trans hsI.1)
      (fun u' hu' ↦ (hne u' hu').1) s ⟨htm.trans hsI.1, le_rfl⟩).1
    have hAup : T.Agrad m s ≤ Real.exp 0.123 * T.Aflat m := by
      have := hAw.2; rw [div_le_iff₀ (hSR.Aflat_pos m (by omega))] at this; linarith
    exact ⟨hsI, hΘ, h0, RInputs.prelim_aux_phi T m s h0 hτabs, hAup, hτpos, hτu⟩
  have hvw : v ≤ w := hw.1
  have hres := torque_increment T m v w hκ hψ.1.le hN
    (hcont.mono (Icc_subset_Icc hv.1 hw.2))
    (fun s hs ↦ hode s ⟨by linarith [hSR.ramp_end m hm1 (by omega), (hfacts s hs).1.1, hs.1, hv.1],
      lt_of_lt_of_le hs.2 hw.2⟩ |>.2)
    (fun s hs ↦ ⟨(hfacts s hs).2.2.1, (hfacts s hs).2.2.2.1⟩)
    (fun s hs ↦ (hfacts s hs).2.1)
    (fun s hs ↦ (hfacts s hs).2.2.2.2.1)
    (fun s hs ↦ (hfacts s hs).2.2.2.2.2)
  exact hres w ⟨hvw, le_rfl⟩

/-- The torque bound for the base layer on `[T.t k, u]`. -/
theorem RInputs.torque_aux_base {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (u : ℝ)
    (hu : u ∈ Icc (T.t k) t) :
    ContinuousOn (T.Omega 0) (Icc (T.t k) u) ∧
    ∀ v ∈ Icc (T.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.Omega 0 w - T.Omega 0 v ∧
      T.Omega 0 w - T.Omega 0 v ≤ Real.exp 0.123 * 0.312 * (κ * T.Aflat 0) *
        T.psi0 (0 + 1) * (w - v) := by
  have hSR := H.state.1
  have hk := H.hk
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  have ht0 : T.t 0 = 0 := hSR.t_zero
  have htk0 : 0 ≤ T.t k := by rw [← ht0]; exact hle 0 k (by omega) le_rfl
  obtain ⟨R, _, hwf1, -⟩ := H.prelim_aux_kinWF u hu 1 le_rfl hk
  have hψc : ContinuousOn T.ψ (Icc 0 u) := by
    have h := hwf1.smoothψ.continuousOn
    have htin : (T.bg 1 u).tIn = 0 := by cas
    have hτ : (T.bg 1 u).τ = u := rfl
    rw [htin, hτ] at h
    refine (h.congr fun s hs ↦ ?_)
    change T.ψ s = T.ψ (min s u)
    rw [min_eq_left hs.2]
  have hsinc : ContinuousOn (fun τ ↦ Real.sin (T.ψ τ)) (Icc 0 u) :=
    Real.continuous_sin.comp_continuousOn hψc
  have hΩdef : T.Omega 0 = fun s ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..s, Real.sin (T.ψ τ) := by rfl
  have hint : ∀ a b, a ∈ Icc 0 u → b ∈ Icc 0 u →
      IntervalIntegrable (fun τ ↦ Real.sin (T.ψ τ)) MeasureTheory.volume a b := fun a b ha hb ↦
    (hsinc.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have h0u : (0 : ℝ) ≤ u := htk0.trans hu.1
  have hFc : ContinuousOn (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.ψ τ)) (Icc 0 u) := by
    have h := intervalIntegral.continuousOn_primitive_interval' (μ := MeasureTheory.volume)
      (hint 0 u ⟨le_rfl, h0u⟩ ⟨h0u, le_rfl⟩) (by rw [Set.uIcc_of_le h0u]; exact ⟨le_rfl, h0u⟩)
    rwa [Set.uIcc_of_le h0u] at h
  have hcont : ContinuousOn (T.Omega 0) (Icc (T.t k) u) := by
    rw [hΩdef]
    exact (hFc.mono (Icc_subset_Icc_left htk0)).const_smul (κ * T.base.A0) |>.congr (fun s _ ↦ by
      simp [smul_eq_mul])
  have hderiv : ∀ s ∈ Ioo (T.t k) u, HasDerivAt (T.Omega 0) (κ * (T.xi 0 s) 0 * T.Theta 0 s) s := by
    intro s hs
    have hs0 : 0 < s := lt_of_le_of_lt htk0 hs.1
    have hF : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, Real.sin (T.ψ τ)) (Real.sin (T.ψ s)) s := by
      apply intervalIntegral.integral_hasDerivAt_right
          (hint 0 s ⟨le_rfl, htk0.trans hu.1⟩ ⟨hs0.le, hs.2.le⟩)
      · exact (hsinc.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter
            isOpen_Ioo _ ⟨hs0, hs.2⟩
      · exact hsinc.continuousAt (Icc_mem_nhds hs0 hs.2)
    obtain ⟨-, hΘ0, -, hx0⟩ := RInputs.prelim_aux_base_data T s
    have hN := T.base.N0_pos
    have hval : κ * (T.xi 0 s) 0 * T.Theta 0 s = κ * T.base.A0 * Real.sin (T.ψ s) := by grind
    rw [hΩdef, hval]
    exact hF.const_mul (κ * T.base.A0)
  obtain ⟨-, hfan⟩ := H.fan
  have hψ1 := H.durations.2.2.2.2.1 1 le_rfl hk
  have hN0 : 0 < T.N 0 := by unfold Tower.TowerData.N; simpa using T.base.N0_pos
  refine ⟨hcont, fun v hv w hw ↦ ?_⟩
  have hvw : v ≤ w := hw.1
  have hres := torque_increment T 0 v w hκ hψ1.1.le hN0
    (hcont.mono (Icc_subset_Icc hv.1 hw.2))
    (fun s hs ↦ hderiv s ⟨lt_of_le_of_lt hv.1 hs.1, lt_of_lt_of_le hs.2 hw.2⟩)
    (fun s hs ↦ by grind)
    (fun s _ ↦ by
      rw [(RInputs.prelim_aux_base_data T s).2.1]
      exact neg_neg_of_pos (div_pos (by linarith [T.base.A0_ge]) T.base.N0_pos))
    (fun s _ ↦ by
      rw [(RInputs.prelim_aux_base_data T s).2.2.1, ← schedule_prefix_aux_aflat0 T]
      have : (1 : ℝ) ≤ Real.exp 0.123 := Real.one_le_exp (by norm_num)
      nlinarith [hSR.Aflat_pos 0 (by omega)])
    (fun s hs ↦ by
      have hsI : s ∈ Ico (T.t k) t := ⟨hv.1.trans hs.1.le, lt_of_lt_of_le hs.2 (hw.2.trans hu.2)⟩
      obtain ⟨-, -, -, -, hτb⟩ := hfan s hsI
      obtain ⟨hlo, -⟩ := hτb 0 (by omega)
      have hcar := (H.prelim_aux_carried s hsI 0 (by omega)).2.1
      have hpk := (H.durations.2.2.2.2.1 k hk le_rfl).1
      exact ⟨by nlinarith, hcar⟩)
  exact hres w ⟨hvw, le_rfl⟩

/-- The clocks of the older layers. On `[T.t k, t]` each lever clock `Ω_m` is nondecreasing and
positive, the clock grows by at most `(1 + η) incrC m k`, and it stays in
`[clock (T.t (m + 1)), 2.42 + 0.003 (1 + 1e-5)]`. -/
theorem RInputs.torque {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.t k) t,
      (∀ v ∈ Icc (T.t k) u, T.Omega m v ≤ T.Omega m u) ∧
      T.clock m u - T.clock m (T.t k) ≤ (1 + ηrel) * T.incrC m k ∧
      T.clock m (T.t (m + 1)) ≤ T.clock m u ∧ T.clock m u ≤ 2.42 + 0.003 * (1 + 1e-5) ∧
      0 < T.Omega m u := by
  intro m hm u hu
  have hSR := H.state.1
  have hk := H.hk
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  have hrow : ContinuousOn (T.Omega m) (Icc (T.t k) u) ∧
      ∀ v ∈ Icc (T.t k) u, ∀ w ∈ Icc v u, 0 ≤ T.Omega m w - T.Omega m v ∧
        T.Omega m w - T.Omega m v ≤ Real.exp 0.123 * 0.312 * (κ * T.Aflat m) *
          T.psi0 (m + 1) * (w - v) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; exact H.torque_aux_base u hu
    · exact H.torque_aux_layer m h0 hm u hu
  obtain ⟨-, hvw⟩ := hrow
  have hmono : ∀ v ∈ Icc (T.t k) u, T.Omega m v ≤ T.Omega m u := fun v hv ↦ by
    linarith [(hvw v hv u ⟨hv.2, le_rfl⟩).1]
  have hAf := hSR.Aflat_pos m (by omega)
  have hm1k : T.t (m + 1) ≤ T.t k := hle (m + 1) k hm le_rfl
  have hS4 := hSR.S4_grad m (by omega) (T.t (m + 1)) ⟨hle m (m + 1) (by omega) hm, hm1k⟩
  have hApos : 0 < T.Agrad m (T.t (m + 1)) := by
    have := lt_of_lt_of_le (Real.exp_pos _) hS4.1
    rw [lt_div_iff₀ hAf] at this; linarith
  have hσS2pos : 0 < T.sigmaS2 m := by
    unfold Tower.TowerData.sigmaS2; exact Real.sqrt_pos.2 (mul_pos hκ hApos)
  have hσF : T.sigmaFlat m = Real.sqrt (κ * T.Aflat m) := rfl
  have hσFpos : 0 < T.sigmaFlat m := by rw [hσF]; exact Real.sqrt_pos.2 (mul_pos hκ hAf)
  have hratio : κ * T.Aflat m ≤ Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m := by
    have h1 : Real.exp (-(1e-6 : ℝ)) * (κ * T.Aflat m) ≤ κ * T.Agrad m (T.t (m + 1)) := by
      have := hS4.1; rw [le_div_iff₀ hAf] at this; nlinarith
    have h2 : Real.sqrt (Real.exp (-(1e-6 : ℝ)) * (κ * T.Aflat m)) ≤ T.sigmaS2 m := by
      unfold Tower.TowerData.sigmaS2; exact Real.sqrt_le_sqrt h1
    rw [Real.sqrt_mul (Real.exp_pos _).le, ← hσF,
      show Real.sqrt (Real.exp (-(1e-6 : ℝ))) = Real.exp (-(5e-7 : ℝ)) by
        rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; norm_num] at h2
    have h3 : κ * T.Aflat m = T.sigmaFlat m * T.sigmaFlat m := by
      rw [hσF, Real.mul_self_sqrt (mul_pos hκ hAf).le]
    have h4 : T.sigmaFlat m ≤ Real.exp 5e-7 * T.sigmaS2 m := by
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (5e-7 : ℝ)).le
      rw [← mul_assoc, ← Real.exp_add, show (5e-7 : ℝ) + -(5e-7) = 0 by norm_num,
          Real.exp_zero, one_mul] at this
      exact this
    rw [h3]; nlinarith
  have hdur := H.durations.2.1
  have hψ := (schedule_sizes T k Cg H.state).1 (m + 1) (by omega) hm
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hlast⟩ := schedule_sizes T k Cg H.state
  have hςpos := (hlast k hk le_rfl).1
  have hinc := (hvw (T.t k) ⟨le_rfl, hu.1⟩ u ⟨hu.1, le_rfl⟩).2
  have hclock_diff : T.clock m u - T.clock m (T.t k) =
      (T.Omega m u - T.Omega m (T.t k)) / T.sigmaS2 m := by
    unfold Tower.TowerData.clock; rw [sub_div]
  have hut : u - T.t k ≤ Real.exp 0.0022 * T.varsigma k := by linarith [hu.2]
  have hexp : Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7) ≤ 1.1334 := by cega
  have hsteer : T.steer (m + 1) = T.steerSched (m + 1) := (hSR.sched (m + 1) (by omega) hm).1
  have hincrC : T.incrC m k = 0.356 * (T.psi0Sched (m + 1) * T.sigmaFlat m) * T.varsigma k := by
    unfold Tower.TowerData.incrC Tower.TowerData.psi0Sched
    rw [hsteer, hσF, Nat.add_sub_cancel, Real.sqrt_eq_rpow]
    have hf : 0 < T.frakA m := mul_pos hκ hAf
    have : T.frakA m ^ (1 / 6 : ℝ) = T.frakA m ^ (-(1 / 3 : ℝ)) * T.frakA m ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hf]; norm_num
    change 0.356 * T.steerSched (m + 1) * T.frakA m ^ (1 / 6 : ℝ) * T.varsigma k =
      0.356 * (T.steerSched (m + 1) * T.frakA m ^ (-(1 / 3 : ℝ)) * (κ * T.Aflat m) ^ (1 / 2 : ℝ)) *
        T.varsigma k
    rw [this]; unfold Tower.TowerData.frakA; ring
  have hSpos : 0 < T.psi0Sched (m + 1) :=
    ((schedule_sizes T k Cg H.state).2.1 (m + 1) (by omega) (by omega)).1
  have hΔ : T.clock m u - T.clock m (T.t k) ≤ (1 + ηrel) * T.incrC m k := by
    rw [hclock_diff, div_le_iff₀ hσS2pos, hincrC]
    have h1 : T.Omega m u - T.Omega m (T.t k) ≤
        Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
          (Real.exp 4e-7 * T.psi0Sched (m + 1)) * (Real.exp 0.0022 * T.varsigma k) := by
      refine hinc.trans ?_
      have ha : 0 ≤ Real.exp 0.123 * 0.312 := by positivity
      have hd0 : 0 ≤ u - T.t k := by linarith [hu.1]
      have hψ0 : 0 ≤ T.psi0 (m + 1) := hψ.1.le
      have hX0 : 0 ≤ Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m := by positivity
      have s1 : Real.exp 0.123 * 0.312 * (κ * T.Aflat m) * T.psi0 (m + 1) * (u - T.t k) ≤
          Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
            T.psi0 (m + 1) * (u - T.t k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio ha) hψ0) hd0
      have s2 : Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
          T.psi0 (m + 1) * (u - T.t k) ≤
          Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
            (Real.exp 4e-7 * T.psi0Sched (m + 1)) * (u - T.t k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ.2.2.2 (mul_nonneg ha hX0)) hd0
      have s3 : Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
            (Real.exp 4e-7 * T.psi0Sched (m + 1)) * (u - T.t k) ≤
          Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
            (Real.exp 4e-7 * T.psi0Sched (m + 1)) * (Real.exp 0.0022 * T.varsigma k) :=
        mul_le_mul_of_nonneg_left hut (by positivity)
      linarith
    have h2 : Real.exp 0.123 * 0.312 * (Real.exp 5e-7 * T.sigmaFlat m * T.sigmaS2 m) *
          (Real.exp 4e-7 * T.psi0Sched (m + 1)) * (Real.exp 0.0022 * T.varsigma k) =
        (Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7) * 0.312) *
          (T.psi0Sched (m + 1) * T.sigmaFlat m * T.varsigma k) * T.sigmaS2 m := by
      rw [Real.exp_add, Real.exp_add, Real.exp_add]; ring
    rw [h2] at h1
    refine h1.trans ?_
    have hP : 0 ≤ T.psi0Sched (m + 1) * T.sigmaFlat m * T.varsigma k * T.sigmaS2 m := by positivity
    have : Real.exp (0.123 + 5e-7 + 0.0022 + 4e-7) * 0.312 ≤ (1 + ηrel) * 0.356 := by
      unfold Tower.TowerData.ηrel; nlinarith
    nlinarith
  have hm_lt : m < k := by omega
  have hland := hSR.S2_land m hm_lt
  have hpast := hSR.S2_incr m hm_lt (T.t k) ⟨hm1k, le_rfl⟩
  have hc_tk : T.clock m (T.t k) ≤ T.clock m u := by
    unfold Tower.TowerData.clock
    exact div_le_div_of_nonneg_right (hmono (T.t k) ⟨le_rfl, hu.1⟩) hσS2pos.le
  have htotal := (schedule_sizes T k Cg H.state).2.2.2.2.1 m hm
  have hsplit : ∑ k' ∈ Finset.Ico (m + 1) (k + 1), T.incrC m k' =
      (∑ k' ∈ Finset.Ico (m + 1) k, T.incrC m k') + T.incrC m k := Finset.sum_Ico_succ_top hm _
  have hcu : T.clock m u ≤ 2.42 + 0.003 * (1 + 1e-5) := by
    have e1 : T.clock m u = T.clock m (T.t (m + 1)) +
        (T.clock m (T.t k) - T.clock m (T.t (m + 1))) +
        (T.clock m u - T.clock m (T.t k)) := by ring
    rw [e1]
    have := hland.2
    have := hpast.2
    rw [hsplit, mul_add] at htotal
    linarith
  refine ⟨hmono, hΔ, by linarith [hpast.1], hcu, ?_⟩
  have hc : 2.12 ≤ T.clock m u := by linarith [hland.1, hpast.1]
  unfold Tower.TowerData.clock at hc
  rw [le_div_iff₀ hσS2pos] at hc
  nlinarith

/-- The amplitudes of the layers below `m` sum to at most `(1 + 2e-10) A_{m-1}`. -/
theorem RInputs.feed_aux_sumA {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, 1 ≤ m → m ≤ k → ∑ i ∈ Finset.range m, T.Aflat i ≤ (1 + 2e-10) * T.Aflat (m - 1) := by
  have hSR := H.state.1
  obtain ⟨hchain, -, -⟩ := aflat_chain T k hSR.toStateCore
  intro m hm hmk
  induction m, hm using Nat.le_induction with
  | base => simp; linarith [hSR.Aflat_pos 0 (by omega)]
  | succ m hm ih =>
    rw [Finset.sum_range_succ, Nat.add_sub_cancel]
    have h1 := ih (by omega)
    have h2 := hchain (m - 1) m (by omega) (by omega)
    rw [show m - (m - 1) = 1 by omega, pow_one] at h2
    have h0 := hSR.Aflat_pos m (by omega)
    nlinarith

/-- Between its own stage and stage `k`, the gradient amplitude of layer `i` is within the factors
`e^{-1e-6}` and `e^{0.123}` of its flat value. -/
theorem RInputs.feed_aux_Apast {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ i, i ≤ k → ∀ s ∈ Icc (T.t i) (T.t k),
      Real.exp (-(1e-6 : ℝ)) * T.Aflat i ≤ T.Agrad i s ∧
      T.Agrad i s ≤ Real.exp 0.123 * T.Aflat i := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  intro i hi s hs
  obtain ⟨hlo, hhi⟩ := hSR.S4_grad i hi s hs
  have hAf := hSR.Aflat_pos i hi
  rw [le_div_iff₀ hAf] at hlo
  rw [div_le_iff₀ hAf] at hhi
  refine ⟨by linarith, hhi.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hAf.le)⟩
  obtain ⟨_, _, _, _, _, hA, -, -, -, -, hlast⟩ := schedule_sizes T k Cg H.state
  rcases Nat.eq_zero_or_pos i with h0 | h1
  · subst h0
    have : ∑ k' ∈ Finset.Ico 0 k, T.incrA 0 k' = 0 :=
      Finset.sum_eq_zero (fun k' _ ↦ by unfold Tower.TowerData.incrA; simp)
    rw [this]; unfold Tower.TowerData.ηabs Tower.TowerData.ηrel; norm_num
  · have htot := hA i h1 hi
    obtain ⟨fA, ρ, hG, -, -, hst⟩ := schedule_prefix T k hSR.toStateCore
    have hnn : ∀ k' ∈ Finset.Ico i (k + 1), 0 ≤ T.incrA i k' := by
      intro k' hk'
      have hk'' := Finset.mem_Ico.1 hk'
      unfold Tower.TowerData.incrA
      rw [ite_eq_right (by omega)]
      have hst' : 0 < T.steer i := by
        change 0 < (T.P i).steer
        rw [(hSR.sched i h1 hi).1, ← hst i (by omega)]
        exact (Tower.Schedule.Lm_le_pos_aux fA ρ hG).1 i
      have hς := (hlast k' (by omega) (by omega)).1
      have hf : 0 ≤ T.frakA (i - 1) ^ (1 / 6 : ℝ) :=
        Real.rpow_nonneg (mul_pos hκ (hSR.Aflat_pos (i - 1) (by omega))).le _
      positivity
    have hsub : ∑ k' ∈ Finset.Ico i k, T.incrA i k' ≤ ∑ k' ∈ Finset.Ico i (k + 1), T.incrA i k' :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun k' hk' _ ↦ hnn k' hk')
    unfold Tower.TowerData.ηabs
    have hη : (0 : ℝ) ≤ 1 + ηrel := by unfold Tower.TowerData.ηrel; norm_num
    nlinarith [mul_le_mul_of_nonneg_left hsub hη]

/-- The life of layer `m` in units of `σ_m`: `σ_m (t - T.t m) ≤ e^{0.0022} (1.2 ρ_m^{1/2} + 1.21)`.
-/
theorem RInputsCore.feed_aux_life {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hstage : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.sigmaFlat m * (t - T.t m) ≤ Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21) := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  obtain ⟨-, -, _, -⟩ := H.prelim_aux_times
  obtain ⟨hchain, _, -⟩ := aflat_chain T k hSR
  have hlast := H.varsigma
  intro m hm hmk
  have hera := era_length T k t hSR hstage (m + 1) (by omega) (by omega)
  rw [Nat.add_sub_cancel] at hera
  have hσ0 : 0 ≤ T.sigmaFlat m := Real.sqrt_nonneg _
  have hσstep : ∀ i j, i ≤ j → j ≤ k → T.sigmaFlat i * (1e5 : ℝ) ^ (j - i) ≤ T.sigmaFlat j := by
    intro i j hij hjk
    have h := hchain i j hij hjk
    unfold Tower.TowerData.sigmaFlat
    rw [show ((1e5 : ℝ)) ^ (j - i) = Real.sqrt ((1e10 : ℝ) ^ (j - i)) by
      rw [show (1e10 : ℝ) = (1e5) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul,
          Real.sqrt_sq (by positivity)],
      ← Real.sqrt_mul (mul_nonneg hκ.le (hSR.Aflat_pos i (by omega)).le)]
    exact Real.sqrt_le_sqrt (by nlinarith [hκ])
  have hterm : ∀ j ∈ Finset.Ico (m + 1) (k + 1),
      T.sigmaFlat m * T.varsigma j ≤ 1.2 * ((1e-5 : ℝ)) ^ (j - 1 - m) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.1 hj
    obtain ⟨hςpos, h12, -⟩ := hlast j (by omega) (by omega)
    have hs := hσstep m (j - 1) (by omega) (by omega)
    have hp : (0 : ℝ) < (1e5 : ℝ) ^ (j - 1 - m) := by positivity
    have hinv : ((1e-5 : ℝ)) ^ (j - 1 - m) = ((1e5 : ℝ) ^ (j - 1 - m))⁻¹ := by cas
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hp]
    calc T.sigmaFlat m * T.varsigma j * (1e5 : ℝ) ^ (j - 1 - m)
        = (T.sigmaFlat m * (1e5 : ℝ) ^ (j - 1 - m)) * T.varsigma j := by ring
      _ ≤ T.sigmaFlat (j - 1) * T.varsigma j := mul_le_mul_of_nonneg_right hs hςpos.le
      _ ≤ 1.2 := h12
  have hgeom : ∑ j ∈ Finset.Ico (m + 1) (k + 1), (1.2 : ℝ) * (1e-5 : ℝ) ^ (j - 1 - m) ≤ 1.21 := by
    rw [← Finset.mul_sum]
    have h1 : ∑ j ∈ Finset.Ico (m + 1) (k + 1), ((1e-5 : ℝ)) ^ (j - 1 - m) =
        ∑ d ∈ Finset.range (k - m), ((1e-5 : ℝ)) ^ d := by
      rw [Finset.range_eq_Ico]
      apply Finset.sum_bij (fun j _ ↦ j - 1 - m)
      · intro j hj; simp only [Finset.mem_Ico] at hj ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Ico] at ha hb; omega
      · intro d hd; refine ⟨d + 1 + m, ?_, by omega⟩; simp only [Finset.mem_Ico] at hd ⊢; omega
      · intro j _; rfl
    rw [h1]
    have h2 := geom_sum_Ico_le_of_lt_one (m := 0)
        (n := k - m) (show (0 : ℝ) ≤ 1e-5 by norm_num) (by norm_num)
    rw [← Finset.range_eq_Ico, pow_zero] at h2
    nlinarith
  have hsum : T.sigmaFlat m * ∑ j ∈ Finset.Ico m (k + 1), T.varsigma j ≤
      1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21 := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), mul_add, Finset.mul_sum]
    have h0 := (hlast m hm hmk).2.2
    have h1 : ∑ j ∈ Finset.Ico (m + 1) (k + 1), T.sigmaFlat m * T.varsigma j ≤ 1.21 :=
      (Finset.sum_le_sum hterm).trans hgeom
    linarith
  calc T.sigmaFlat m * (t - T.t m) ≤
        T.sigmaFlat m * (Real.exp 0.0022 * ∑ j ∈ Finset.Ico m (k + 1), T.varsigma j) :=
        mul_le_mul_of_nonneg_left hera hσ0
    _ = Real.exp 0.0022 * (T.sigmaFlat m * ∑ j ∈ Finset.Ico m (k + 1), T.varsigma j) := by ring
    _ ≤ Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21) :=
        mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le

/-- `RInputsCore.feed_aux_life` for the full Theorem R inputs. -/
theorem RInputs.feed_aux_life {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, 1 ≤ m → m ≤ k →
      T.sigmaFlat m * (t - T.t m) ≤ Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21) :=
  H.toCore.feed_aux_life H.durations.2.1

/-- The determinant of two unit vectors is at most `1` in absolute value. -/
theorem RInputs.feed_aux_det (a b : R2) : |det2 (unitVec a) (unitVec b)| ≤ 1 := by
  have hu : ∀ x : R2, ‖unitVec x‖ ≤ 1 := by
    intro x
    by_cases hx : x = 0
    · subst hx; simp [unitVec]
    · rw [Tower.frame2D_facts_aux_unit_norm x hx]
  rw [← Tower.frame2D_facts_aux_inner_perp_left]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Tower.frame2D_facts_aux_norm_perp]
  have h1 := hu a; have h2 := hu b
  nlinarith [norm_nonneg (unitVec a), norm_nonneg (unitVec b)]

/-- After `T.t m` the reduced rate of the temperature amplitude of layer `m`, divided by the
amplitude, is at most `3.74 σ_m (A_{m-1} / A_m)` in absolute value. -/
theorem RInputs.feed_aux_rate {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    ∀ s ∈ Ioo (T.t m) t, T.Theta m s ≠ 0 ∧ T.xi m s ≠ 0 ∧
      |(-(inner ℝ (perp (T.xi m s)) (T.Glt m s)) / ‖T.xi m s‖ ^ 2 * T.Omega m s) / T.Theta m s| ≤
        3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) := by
  intro s hs
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  obtain ⟨hchain, -, -⟩ := aflat_chain T k hSR.toStateCore
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htin : T.tIn m ≤ s := (hle (m - 1) m (by omega) hmk).trans hs.1.le
  have hwin : Real.exp (-(1e-6 : ℝ)) * T.Aflat m ≤ T.Agrad m s ∧
      |T.Omega m s| ≤ 3.3 * T.sigmaFlat m ∧
      ∀ i < m, T.Agrad i s ≤ Real.exp 0.123 * T.Aflat i := by
    rcases lt_or_ge s (T.t k) with hsk | hsk
    · refine ⟨(H.feed_aux_Apast m hmk s ⟨hs.1.le, hsk.le⟩).1,
        (H.state.2.L m hm1 hmk).Omega_le s ⟨htin, hsk.le⟩ hs.1.le, fun i hi ↦ ?_⟩
      exact (H.feed_aux_Apast i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hsk.le⟩).2
    · have hsI : s ∈ Ico (T.t k) t := ⟨hsk, hs.2⟩
      obtain ⟨-, -, hL, -, hAk, -⟩ := H.weak s hsI
      refine ⟨?_, (hL m hm1 hmk).1.Omega_le s ⟨htin, le_rfl⟩ hs.1.le, fun i hi ↦ ?_⟩
      · rcases Nat.lt_or_ge m k with hmk' | hmk'
        · have := (H.prelim_aux_carried s hsI m hmk').1.1
          rwa [le_div_iff₀ hAf] at this
        · have hmk2 : m = k := le_antisymm hmk hmk'
          subst hmk2
          have := (hAk s ⟨by rw [← ht m le_rfl]; exact hsk, le_rfl⟩).1
          rwa [le_div_iff₀ hAf] at this
      · have := (H.prelim_aux_carried s hsI i (by omega)).1.2
        rw [div_le_iff₀ (hSR.Aflat_pos i (by omega))] at this; linarith
  obtain ⟨hAlo, hΩ, hAi⟩ := hwin
  have hσ0 : 0 ≤ T.sigmaFlat m := Real.sqrt_nonneg _
  have hq0 : 0 ≤ T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) :=
    mul_nonneg hσ0 (div_nonneg hAf1.le hAf.le)
  have hApos : 0 < T.Agrad m s := lt_of_lt_of_le (mul_pos (Real.exp_pos _) hAf) hAlo
  have hne : T.Theta m s ≠ 0 ∧ T.xi m s ≠ 0 := by
    unfold Tower.TowerData.Agrad at hApos
    exact ⟨fun h0 ↦ by rw [h0, abs_zero, zero_mul] at hApos; exact lt_irrefl _ hApos,
      fun h0 ↦ by rw [h0, norm_zero, mul_zero] at hApos; exact lt_irrefl _ hApos⟩
  refine ⟨hne.1, hne.2, ?_⟩
  have hjets : ∀ i < m, Tower.SiteJetBounds T (T.epsJ Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i m hi.le hmk).trans hs.1.le, hs.2.le⟩
  have heps : ∀ i < m, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  obtain ⟨hε0, hε1, hε2⟩ := epsUpTo_le (T.epsJ Cε) _ (k + 1) H.abs m (by omega)
  set Λ := Real.exp 0.123 * T.Aflat (m - 1) with hΛ
  have hmono : ∀ i < m, T.Aflat i ≤ T.Aflat (m - 1) := by
    intro i hi
    have h := hchain i (m - 1) (by omega) (by omega)
    have h1 : (1 : ℝ) ≤ (1e10 : ℝ) ^ (m - 1 - i) := one_le_pow₀ (by norm_num)
    nlinarith [hSR.Aflat_pos i (by omega)]
  have hAΛ : ∀ i < m, T.Agrad i s ≤ Λ := fun i hi ↦
    (hAi i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le)
  have hrate := logTheta_rate_bound T m (T.epsJ Cε) s Λ hne.1 hne.2 hjets heps hAΛ
  refine hrate.trans ?_
  have hsum : ∑ i ∈ Finset.range m, T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))| ≤
      Real.exp 0.123 * ((1 + 2e-10) * T.Aflat (m - 1)) := by
    calc ∑ i ∈ Finset.range m, T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))|
        ≤ ∑ i ∈ Finset.range m, Real.exp 0.123 * T.Aflat i := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi' := Finset.mem_range.1 hi
          have hA0 : 0 ≤ T.Agrad i s := by unfold Tower.TowerData.Agrad; positivity
          calc T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))| ≤ T.Agrad i s * 1 :=
                mul_le_mul_of_nonneg_left (RInputs.feed_aux_det _ _) hA0
            _ ≤ Real.exp 0.123 * T.Aflat i := by rw [mul_one]; exact hAi i hi'
      _ = Real.exp 0.123 * ∑ i ∈ Finset.range m, T.Aflat i := by rw [Finset.mul_sum]
      _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.Aflat (m - 1)) :=
          mul_le_mul_of_nonneg_left (H.feed_aux_sumA m hm1 hmk) (Real.exp_pos _).le
  have hbr : (∑ i ∈ Finset.range m,
      T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))|) +
      1.84 * epsUpTo (T.epsJ Cε) m * Λ ≤ Real.exp 0.123 * (1 + 2e-10 + 1.84e-8) *
        T.Aflat (m - 1) := by
    have : 1.84 * epsUpTo (T.epsJ Cε) m * Λ ≤ 1.84 * 1e-8 * Λ := by
      have hΛ0 : 0 ≤ Λ := by positivity
      nlinarith
    rw [hΛ] at this ⊢; nlinarith [Real.exp_pos (0.123 : ℝ)]
  have hΩA : |T.Omega m s| / T.Agrad m s ≤
      3.3 * T.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.Aflat m) := by
    rw [div_le_div_iff₀ hApos (mul_pos (Real.exp_pos _) hAf)]
    have hσ0 : 0 ≤ T.sigmaFlat m := Real.sqrt_nonneg _
    calc |T.Omega m s| * (Real.exp (-(1e-6 : ℝ)) * T.Aflat m) ≤
          (3.3 * T.sigmaFlat m) * (Real.exp (-(1e-6 : ℝ)) * T.Aflat m) :=
          mul_le_mul_of_nonneg_right hΩ (by positivity)
      _ ≤ 3.3 * T.sigmaFlat m * T.Agrad m s := mul_le_mul_of_nonneg_left hAlo (by positivity)
  have hexp : Real.exp 0.123 / Real.exp (-(1e-6 : ℝ)) ≤ 1.1309 := by cega
  have hbr0 : 0 ≤ (∑ i ∈ Finset.range m,
      T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))|) +
      1.84 * epsUpTo (T.epsJ Cε) m * Λ := by
    apply add_nonneg
    · exact Finset.sum_nonneg fun i _ ↦
          mul_nonneg (by unfold Tower.TowerData.Agrad; positivity) (abs_nonneg _)
    · positivity
  calc |T.Omega m s| / T.Agrad m s *
        ((∑ i ∈ Finset.range m, T.Agrad i s * |det2 (unitVec (T.xi m s)) (unitVec (T.xi i s))|) +
          1.84 * epsUpTo (T.epsJ Cε) m * Λ)
      ≤ (3.3 * T.sigmaFlat m / (Real.exp (-(1e-6 : ℝ)) * T.Aflat m)) *
          (Real.exp 0.123 * (1 + 2e-10 + 1.84e-8) * T.Aflat (m - 1)) :=
        mul_le_mul hΩA hbr hbr0 (div_nonneg (mul_nonneg (by norm_num) hσ0)
          (mul_pos (Real.exp_pos _) hAf).le)
    _ = (3.3 * (1 + 2e-10 + 1.84e-8)) * (Real.exp 0.123 / Real.exp (-(1e-6 : ℝ))) *
          T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) := by ring
    _ ≤ (3.3 * (1 + 2e-10 + 1.84e-8)) * 1.1309 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) := by
        have := mul_le_mul_of_nonneg_left hexp (show (0 : ℝ) ≤
            3.3 * (1 + 2e-10 + 1.84e-8) by norm_num)
        nlinarith
    _ ≤ 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) := by linarith

/-- On `[T.t m, t]` the temperature amplitude of layer `m` does not vanish and changes by at most
the factor `e^{1e-8}`. -/
private theorem RInputs.feed_aux_layer {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    ∀ u ∈ Icc (T.t m) t, T.Theta m u ≠ 0 ∧
      Real.exp (-(1e-8 : ℝ)) * |T.Theta m (T.t m)| ≤ |T.Theta m u| ∧
      |T.Theta m u| ≤ Real.exp 1e-8 * |T.Theta m (T.t m)| := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have hΘ0 := hSR.Theta_ne m hmk
  obtain ⟨R, hK, hwf, hAfl⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm1 hmk
  have hAf4 : (T.bg m t).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htin.trans htm)]
  have hA4 : 0 < T.Aflat4 m := by rw [← hAf4]; linarith
  obtain ⟨hΘc, -, -, -, hode⟩ := amp_ode T m hm1 hκ hA4 t R hK hwf
  have hramp := hSR.ramp_end m hm1 hmk
  set Kr := 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) with hKr
  have hKr0 : 0 ≤ Kr := by
    rw [hKr]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (div_nonneg hAf1.le hAf.le)
  have htotal : Kr * (t - T.t m) ≤ 1e-8 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hρ, -⟩ := schedule_sizes T k Cg H.state
    have hρm := hρ m hm1 hmk
    have hlife := H.feed_aux_life m hm1 hmk
    have hrho : T.Aflat (m - 1) / T.Aflat m = (T.rho m)⁻¹ := by
      unfold Tower.TowerData.rho; rw [inv_div]
    have hρpos : 0 < T.rho m := by linarith
    have hsq : (5.2e11 : ℝ) ≤ T.rho m ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
    have hy : 0 < T.rho m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
    have hysq : T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (1 / 2 : ℝ) = T.rho m := by cas
    have he : Real.exp 0.0022 ≤ 1.0023 := by cega
    have e1 : Kr * (t - T.t m) = 3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ := by
      rw [hKr, hrho]; ring
    rw [e1]
    have h1 : 3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ ≤
        3.74 * (Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21)) * (T.rho m)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlife (by norm_num))
        (inv_pos.2 hρpos).le
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hρpos]
    nlinarith [mul_le_mul hsq hsq (by norm_num) hy.le, hysq, he, Real.exp_pos (0.0022 : ℝ)]
  have hbefore : ∀ u' ∈ Ico (T.t m) t,
      |Real.log (T.Theta m u') - Real.log (T.Theta m (T.t m))| ≤ 1e-8 := by
    intro u' hu'
    have hne : ∀ s ∈ Icc (T.t m) u', T.Theta m s ≠ 0 := by
      intro s hs
      rcases eq_or_lt_of_le hs.1 with h | h
      · rw [← h]; exact hΘ0
      · exact (H.feed_aux_rate m hm1 hmk s ⟨h, lt_of_le_of_lt hs.2 hu'.2⟩).1
    have hcont : ContinuousOn (fun s ↦ Real.log (T.Theta m s)) (Icc (T.t m) u') :=
      (hΘc.mono (Icc_subset_Icc htin hu'.2.le)).log hne
    have hinc := increment_of_rate (fun s ↦ Real.log (T.Theta m s)) (T.t m) u' (-Kr) Kr hcont
      (fun s hs ↦ by
        obtain ⟨hΘs, -, hr⟩ := H.feed_aux_rate m hm1 hmk s ⟨hs.1, lt_of_lt_of_le hs.2 hu'.2.le⟩
        have hd := (hode s ⟨by linarith [hs.1], lt_of_lt_of_le hs.2 hu'.2.le⟩).1.log hΘs
        exact ⟨_, hd, (abs_le.1 hr).1, (abs_le.1 hr).2⟩)
      u' ⟨hu'.1, le_rfl⟩
    have hlen : Kr * (u' - T.t m) ≤ 1e-8 :=
      (mul_le_mul_of_nonneg_left (by linarith [hu'.2]) hKr0).trans htotal
    rw [abs_le]; constructor <;> nlinarith [hinc.1, hinc.2]
  have hratio : ∀ u' ∈ Ico (T.t m) t, T.Theta m u' ≠ 0 ∧
      Real.exp (-(1e-8 : ℝ)) * |T.Theta m (T.t m)| ≤ |T.Theta m u'| ∧
      |T.Theta m u'| ≤ Real.exp 1e-8 * |T.Theta m (T.t m)| := by
    intro u' hu'
    have hne : T.Theta m u' ≠ 0 := by
      rcases eq_or_lt_of_le hu'.1 with h | h
      · rw [← h]; exact hΘ0
      · exact (H.feed_aux_rate m hm1 hmk u' ⟨h, hu'.2⟩).1
    have hb := abs_le.1 (hbefore u' hu')
    have e1 : |T.Theta m u'| = Real.exp (Real.log (T.Theta m u') - Real.log (T.Theta m (T.t m))) *
        |T.Theta m (T.t m)| := by
      rw [Real.exp_sub, Real.exp_log_eq_abs hne, Real.exp_log_eq_abs hΘ0]
      field_simp
    refine ⟨hne, ?_, ?_⟩
    · rw [e1]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb.1) (abs_nonneg _)
    · rw [e1]; exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hb.2) (abs_nonneg _)
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hut | hut
  · exact hratio u ⟨hu.1, hut⟩
  · subst hut
    rcases eq_or_lt_of_le hu.1 with h0 | h0
    · rw [← h0]
      refine ⟨hΘ0, ?_, ?_⟩
      · have : Real.exp (-(1e-8 : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        nlinarith [abs_nonneg (T.Theta m (T.t m))]
      · have : (1 : ℝ) ≤ Real.exp 1e-8 := Real.one_le_exp (by norm_num)
        nlinarith [abs_nonneg (T.Theta m (T.t m))]
    · have hcw : ContinuousWithinAt (fun s ↦ |T.Theta m s|) (Ico (T.t m) u) u :=
        ((continuous_abs.comp_continuousOn hΘc) u ⟨htin.trans hu.1, le_rfl⟩).mono
          (fun s hs ↦ ⟨htin.trans hs.1, hs.2.le⟩)
      have : (nhdsWithin u (Ico (T.t m) u)).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h0.ne]; exact ⟨hu.1, le_rfl⟩
      have hev : ∀ᶠ s in nhdsWithin u (Ico (T.t m) u),
          Real.exp (-(1e-8 : ℝ)) * |T.Theta m (T.t m)| ≤ |T.Theta m s| ∧
            |T.Theta m s| ≤ Real.exp 1e-8 * |T.Theta m (T.t m)| :=
        eventually_nhdsWithin_of_forall fun s hs ↦ (hratio s hs).2
      have hlo := ge_of_tendsto hcw (hev.mono fun s hs ↦ hs.1)
      have hhi := le_of_tendsto hcw (hev.mono fun s hs ↦ hs.2)
      have hpos : 0 < |T.Theta m u| := lt_of_lt_of_le (mul_pos (Real.exp_pos _) (abs_pos.2 hΘ0)) hlo
      exact ⟨abs_pos.1 hpos, hlo, hhi⟩

/-- The feed bound. For every layer `m ≤ k` the temperature amplitude stays negative on `[T.t m, t]`
and within the factor `e^{1e-8 (1 + 1e-5)}` of its value at `T.t m`. -/
theorem RInputs.feed {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, m ≤ k → ∀ u ∈ Icc (T.t m) t, T.Theta m u < 0 ∧
      Real.exp (-(1e-8 * (1 + 1e-5))) ≤ |T.Theta m u| / |T.Theta m (T.t m)| ∧
      |T.Theta m u| / |T.Theta m (T.t m)| ≤ Real.exp (1e-8 * (1 + 1e-5)) := by
  intro m hm u hu
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hB0 : Real.exp (-(1e-8 * (1 + 1e-5))) ≤ Real.exp (-(1e-8 : ℝ)) :=
    Real.exp_le_exp.2 (by norm_num)
  have hB1 : Real.exp (1e-8 : ℝ) ≤ Real.exp (1e-8 * (1 + 1e-5)) := Real.exp_le_exp.2 (by norm_num)
  rcases Nat.eq_zero_or_pos m with h0 | hm1
  · subst h0
    obtain ⟨-, hΘu, -, -⟩ := RInputs.prelim_aux_base_data T u
    obtain ⟨-, hΘ0, -, -⟩ := RInputs.prelim_aux_base_data T (T.t 0)
    have hneg : T.Theta 0 u < 0 := by
      rw [hΘu]; exact neg_neg_of_pos (div_pos (by linarith [T.base.A0_ge]) T.base.N0_pos)
    have hr : |T.Theta 0 u| / |T.Theta 0 (T.t 0)| = 1 := by grind
    refine ⟨hneg, ?_, ?_⟩
    · rw [hr]; exact Real.exp_le_one_iff.2 (by norm_num)
    · rw [hr]; exact Real.one_le_exp (by norm_num)
  · have hlay := H.feed_aux_layer m hm1 hm
    obtain ⟨_, hlo, hhi⟩ := hlay u hu
    have hΘ0 := hSR.Theta_ne m hm
    have hpos := abs_pos.2 hΘ0
    have htm : T.t m ≤ t := (hle m k hm le_rfl).trans htk
    have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hm
    obtain ⟨R, hK, hwf, hAfl⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm1 hm
    have hAf4 : (T.bg m t).Aflat = T.Aflat4 m := by
      simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
          Tower.TowerData.bg,
        min_self, min_eq_left (htin.trans htm)]
    have hA4 : 0 < T.Aflat4 m := by rw [← hAf4]; linarith
    have hsign := (theta_sign T m t (C m) (fun _ ↦ hA4) (fun _ ↦ ⟨R, hK, hwf⟩)
      (fun _ ↦ H.H1own m hm1 hm) (fun _ ↦ hSR.ramp_end m hm1 hm) htm
        (fun u' hu' ↦ (hlay u' hu').1) u hu).1
    refine ⟨hsign, ?_, ?_⟩
    · rw [le_div_iff₀ hpos]; linarith [mul_le_mul_of_nonneg_right hB0 hpos.le]
    · rw [div_le_iff₀ hpos]; linarith [mul_le_mul_of_nonneg_right hB1 hpos.le]

/-- Every time in `[T.t m, T.t k)` lies in some stage `[T.t j, T.t (j + 1))` with `m ≤ j < k`. -/
theorem RInputs.past_aux_stageIdx (T : Tower.TowerData κ Pr) (k m : ℕ) (hm : m ≤ k) (s : ℝ)
    (hs : s ∈ Ico (T.t m) (T.t k)) :
    ∃ j, m ≤ j ∧ j + 1 ≤ k ∧ s ∈ Ico (T.t j) (T.t (j + 1)) := by
  have key : ∀ n, m + n ≤ k → s < T.t (m + n) → ∃ j, m ≤ j ∧ j + 1 ≤ k ∧
      s ∈ Ico (T.t j) (T.t (j + 1)) := by
    intro n
    induction n with
    | zero => intro _ h; exact absurd h (not_lt.mpr (by simpa using hs.1))
    | succ n ih =>
      intro hn hlt
      by_cases h : s < T.t (m + n)
      · exact ih (by omega) h
      · push Not at h
        refine ⟨m + n, by omega, by omega, h, ?_⟩
        rwa [show m + n + 1 = m + (n + 1) by ring]
  obtain ⟨n, hn⟩ : ∃ n, k = m + n := ⟨k - m, by omega⟩
  exact key n (by omega) (by rw [← hn]; exact hs.2)

end TowerData
end TowerEstimates
end BoussinesqBlowup
