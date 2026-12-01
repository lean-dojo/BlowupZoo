/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Propagator
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import CAS.CEGA

/-!
# Durations, the torque and the feed

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `agrees_scalars`: Towers that agree up to stage `k`, with strictly increasing stage times, have
  the same stage times, manoeuvre starts, layer parameters, frequencies, amplitudes, `σ`, `ς` and
  base for layers up to `k`.
* `era_length`: If stage `k` lasts at most `e^{0.0022} ς_k`, then the time since `T.t (m - 1)` is at
  most `e^{0.0022}` times the sum of `ς_j` over the stages since.
* `torque_increment_of_factor`: Bounds on the increment of the shear when its derivative is the
  torque times a factor in `[0, F]`.
* `strain_stage`: The strain of layer `m` over a stage of length at most `e^{0.0022} ς` is at most
  `2.621 σ_{m-1} ς`, given the clock bounds of the older layers.
* `RInputsCore.feed_aux_life`: The life of layer `m` in units of `σ_m`: `σ_m (t - T.t m) ≤
  e^{0.0022} (1.2 ρ_m^{1/2} + 1.21)`.
* `RInputs.feed_aux_det`: The determinant of two unit vectors is at most `1` in absolute value.
* `RInputs.past_aux_stageIdx`: Every time in `[T.t m, T.t k)` lies in some stage `[T.t j, T.t (j +
  1))` with `m ≤ j < k`.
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

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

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
