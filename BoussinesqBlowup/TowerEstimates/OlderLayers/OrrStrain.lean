/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

/-!
# The Orr bound and the strain

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `RInputsCore.past_aux_fan`: The older layers keep their fan shape between consecutive landing
  times.
* `RInputsCore.orr_aux_varpi`: `∑_{i<m} σ_i ψ₀(i + 1) ≤ 1.0446 σ_{m-1} ψ₀ m`.
* `RInputs.orr_aux_closure`: Bounds on `[a, t)` pass to `t` for a function continuous from the left
  at `t`.
* `RInputsCore.orr_aux_totals`: The totals of the Orr bound for layer `m`: the feed term and the jet
  error term times the life of the layer are at most `1e-8` and `2.22e-8`, the shear term is at most
  `0.8427 ∑ incrA`, and the increments `incrA` sum to a nonnegative number.
* `RInputs.strainH2_aux_opnorm`: The class `M` gradient with rate `a` and unit vectors has operator
  norm at most `|a| + ∑ |Ωᵢ|`.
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

/-- The older layers keep their fan shape between consecutive landing times. -/
theorem RInputsCore.past_aux_fan {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hδ : ∀ i, i + 1 ≤ k → ∀ s ∈ Icc (T.t (i + 1)) (T.t k),
      0.1735 * T.psi0 (i + 1) ≤ T.delta i s ∧ T.delta i s ≤ 0.3111 * T.psi0 (i + 1)) :
    ∀ j, j + 1 ≤ k → ∀ s ∈ Ico (T.t j) (T.t (j + 1)),
      (∀ i, i ≤ j → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0) ∧
      |T.tauTilt j s| ≤ 1.35 * T.psi0 (j + 1) ∧
      (∀ i, i ≤ j → T.phiAng i s ∈ Ioo 0 Real.pi ∧ T.phiAng i s = T.tauTilt i s + Real.pi / 2 ∧
        T.tauTilt i s = T.tauTilt j s + ∑ l ∈ Finset.Ico i j, T.delta l s) ∧
      (∀ i, i < j → 0.17 * T.psi0 j ≤ T.tauTilt i s) := by
  have hSR := H.state
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, hψratio, -, hψtail, -⟩ := H.prelim
  intro j hj s hs
  have hsk : s ≤ T.t k := hs.2.le.trans (hle (j + 1) k hj le_rfl)
  have hnz : ∀ i, i ≤ j → T.xiN i s ≠ 0 ∧ T.xi i s ≠ 0 ∧ T.Theta i s ≠ 0 := by
    intro i hij
    have hik : i ≤ k := by omega
    have hsi : s ∈ Icc (T.t i) (T.t k) := ⟨(hle i j hij (by omega)).trans hs.1, hsk⟩
    have hpos : 0 < T.Agrad i s := by
      have := lt_of_lt_of_le (Real.exp_pos _) (H.gradLow i hik s hsi)
      rw [lt_div_iff₀ (hSR.Aflat_pos i hik)] at this; linarith
    unfold Tower.TowerData.Agrad at hpos
    have hΘ : T.Theta i s ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero, zero_mul] at hpos; exact lt_irrefl _ hpos
    have hx : T.xi i s ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, mul_zero] at hpos; exact lt_irrefl _ hpos
    have hxN : T.xiN i s ≠ 0 := fun h0 ↦ by apply hx; unfold Tower.TowerData.xi; rw [h0, smul_zero]
    exact ⟨hxN, hx, hΘ⟩
  have hψj1 := hψ (j + 1) (by omega) hj
  have hτj : |T.tauTilt j s| ≤ 1.35 * T.psi0 (j + 1) := by
    obtain ⟨h0, h1⟩ := hSR.lever_tilt j hj s ⟨hs.1, hs.2.le⟩
    rcases le_or_gt s (T.manStart (j + 1)) with hle' | hgt
    · rw [h0 hle', abs_zero]; nlinarith [hψj1.1]
    · exact h1 hgt.le
  have hδstage : ∀ l, l < j →
      0 < T.delta l s ∧ T.delta l s ≤ 0.3111 * T.psi0 (l + 1) := by
    intro l hl
    have hlk : l + 1 ≤ k := by omega
    have hsl : s ∈ Icc (T.t (l + 1)) (T.t k) :=
      ⟨(hle (l + 1) j (by omega) (by omega)).trans hs.1, hsk⟩
    obtain ⟨hlo, hup⟩ := hδ l hlk s hsl
    exact ⟨(mul_pos (by norm_num : (0 : ℝ) < 0.1735)
      (hψ (l + 1) (by omega) hlk).1).trans_le hlo, hup⟩
  have hbook := fan_bookkeeping T j s (fun l ↦ 0.3111 * T.psi0 (l + 1)) (fun i hij ↦ (hnz i hij).1)
    (hτj.trans (by nlinarith [hψj1.2])) hδstage
    (fun m' hm' ↦ by
      have hsub : Finset.Ico m' j ⊆ Finset.Ico m' k := Finset.Ico_subset_Ico_right (by omega)
      have h1 : ∑ l ∈ Finset.Ico m' j, 0.3111 * T.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico m' k,
          0.3111 * T.psi0 (l + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun l hl _ ↦ by
          have hlk : l + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_Ico.1 hl).2
          exact mul_nonneg (by norm_num) (hψ (l + 1) (by omega) hlk).1.le
      have h2 := hψtail m' (by omega)
      have h3 := (hψ (m' + 1) (by omega) (by omega)).2
      rw [← Finset.mul_sum, ← Finset.mul_sum] at h1
      rw [← Finset.mul_sum]
      nlinarith)
  refine ⟨hnz, hτj, fun i hij ↦ ?_, fun i hij ↦ ?_⟩
  · obtain ⟨hφ, -, hτ, hφτ⟩ := hbook i hij
    exact ⟨hφ, hφτ, hτ⟩
  · obtain ⟨-, -, hτ, -⟩ := hbook i hij.le
    have hj1 : 1 ≤ j := by omega
    have hψj := hψ j hj1 (by omega)
    have hδpos : ∀ l ∈ Finset.Ico i j, 0 ≤ T.delta l s := by
      intro l hl
      exact (hδstage l (Finset.mem_Ico.1 hl).2).1.le
    have hmem : j - 1 ∈ Finset.Ico i j := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have hge : T.delta (j - 1) s ≤ ∑ l ∈ Finset.Ico i j, T.delta l s :=
      Finset.single_le_sum hδpos hmem
    have hsl : s ∈ Icc (T.t (j - 1 + 1)) (T.t k) := by grind
    obtain ⟨hlo, -⟩ := hδ (j - 1) (by omega) s hsl
    rw [Nat.sub_add_cancel hj1] at hlo
    have hrat := hψratio j hj1 hj
    have hτabs := abs_le.1 hτj
    rw [hτ]
    linarith [hτabs.1, hψj.1, hge, hlo, hrat]

/-- `∑_{i<m} σ_i ψ₀(i + 1) ≤ 1.0446 σ_{m-1} ψ₀ m`. -/
theorem RInputsCore.orr_aux_varpi {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    ∀ m, 1 ≤ m → m ≤ k →
      ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤
        1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  have hψ := H.psi0
  obtain ⟨fA, ρ, hG, hfA, _, hst⟩ := schedule_prefix T k hSR
  set vp : ℕ → ℝ := Tower.Schedule.varpiR fA (Tower.Schedule.steerR fA ρ) with hvp
  have hvpT : ∀ n, n ≤ k → vp n = T.psi0Sched (n + 1) * T.sigmaFlat n := by
    intro n hn
    have hf : 0 < T.frakA n := mul_pos hκ (hSR.Aflat_pos n hn)
    rw [hvp]; unfold Tower.Schedule.varpiR Tower.TowerData.psi0Sched
    rw [hst (n + 1) (by omega), hfA n hn, Nat.add_sub_cancel]
    change T.steerSched (n + 1) * T.frakA n ^ (1 / 6 : ℝ) =
      T.steerSched (n + 1) * T.frakA n ^ (-(1 / 3 : ℝ)) * Real.sqrt (κ * T.Aflat n)
    rw [show κ * T.Aflat n = T.frakA n from rfl, Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hf]
    norm_num
  have hvpos : ∀ n, 0 < vp n := (Tower.Schedule.Lm_le_pos_aux fA ρ hG).2
  have hrat : ∀ n, 1 ≤ n → vp (n - 1) ≤ 1.9e-4 * vp n := by
    intro n hn
    have h := Tower.Schedule.varpi_ratio fA ρ hG n hn
    rw [div_le_iff₀ (hvpos n)] at h; exact h
  have hgeo : ∀ m, 1 ≤ m → ∑ i ∈ Finset.range m, vp i ≤ 1.0002 * vp (m - 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp; linarith [hvpos 0]
    | succ m hm ih =>
      rw [Finset.sum_range_succ, Nat.add_sub_cancel]
      have h1 := hrat m hm
      have h0 := hvpos m
      nlinarith
  intro m hm hmk
  have hterm : ∀ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤ Real.exp 4e-7 * vp i := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    rw [hvpT i (by omega)]
    have h := (hψ (i + 1) (by omega) (by omega)).2.2.2
    have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
    nlinarith
  have hlast : vp (m - 1) ≤ Real.exp 0.042 * (T.sigmaFlat (m - 1) * T.psi0 m) := by
    rw [hvpT (m - 1) (by omega), show m - 1 + 1 = m by omega]
    have h := (hψ m hm hmk).2.2.1
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
    have h2 : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
      have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h'
      exact h'
    nlinarith
  have he : Real.exp 4e-7 * 1.0002 * Real.exp 0.042 ≤ 1.0446 := by cega
  have hP : 0 ≤ T.sigmaFlat (m - 1) * T.psi0 m := mul_nonneg (Real.sqrt_nonneg _) (hψ m hm hmk).1.le
  calc ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) ≤ ∑ i ∈ Finset.range m,
        Real.exp 4e-7 * vp i :=
        Finset.sum_le_sum hterm
    _ = Real.exp 4e-7 * ∑ i ∈ Finset.range m, vp i := by rw [Finset.mul_sum]
    _ ≤ Real.exp 4e-7 * (1.0002 * vp (m - 1)) :=
      mul_le_mul_of_nonneg_left (hgeo m hm) (Real.exp_pos _).le
    _ ≤ Real.exp 4e-7 * (1.0002 * (Real.exp 0.042 * (T.sigmaFlat (m - 1) * T.psi0 m))) := by gcongr
    _ = (Real.exp 4e-7 * 1.0002 * Real.exp 0.042) * (T.sigmaFlat (m - 1) * T.psi0 m) := by ring
    _ ≤ 1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m) := mul_le_mul_of_nonneg_right he hP

/-- Bounds on `[a, t)` pass to `t` for a function continuous from the left at `t`. -/
theorem RInputs.orr_aux_closure (f : ℝ → ℝ) (a t lo hi : ℝ) (hat : a < t)
    (hf : ContinuousWithinAt f (Ico a t) t) (h : ∀ u ∈ Ico a t, lo ≤ f u ∧ f u ≤ hi) :
      lo ≤ f t ∧ f t ≤ hi := by
  have : (nhdsWithin t (Ico a t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
  have hev : ∀ᶠ s in nhdsWithin t (Ico a t), lo ≤ f s ∧ f s ≤ hi :=
    eventually_nhdsWithin_of_forall h
  exact ⟨ge_of_tendsto hf (hev.mono fun s hs ↦ hs.1), le_of_tendsto hf (hev.mono fun s hs ↦ hs.2)⟩

/-- The totals of the Orr bound for layer `m`: the feed term and the jet error term times the life
of the layer are at most `1e-8` and `2.22e-8`, the shear term is at most `0.8427 ∑ incrA`, and the
increments `incrA` sum to a nonnegative number. -/
theorem RInputsCore.orr_aux_totals {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hstage : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) * (t - T.t m) ≤ 1e-8 ∧
    1.84e-8 * T.sigmaFlat (m - 1) * (t - T.t m) ≤ 2.22e-8 ∧
    0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) * (t - T.t m) ≤
      0.8427 * ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' ∧
    0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf := hSR.Aflat_pos m hmk
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have hψ := H.psi0
  have hρ := H.rho
  have hlast := H.varsigma
  have hρm := hρ m hm1 hmk
  have hlife := H.feed_aux_life hstage m hm1 hmk
  have hrho : T.Aflat (m - 1) / T.Aflat m = (T.rho m)⁻¹ := by
    unfold Tower.TowerData.rho; rw [inv_div]
  have hρpos : 0 < T.rho m := by linarith
  have hsq : (5.2e11 : ℝ) ≤ T.rho m ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
  have hy : 0 < T.rho m ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
  have hysq : T.rho m ^ (1 / 2 : ℝ) * T.rho m ^ (1 / 2 : ℝ) = T.rho m := by cas
  have he : Real.exp 0.0022 ≤ 1.0023 := by cega
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e1 : 3.74 * T.sigmaFlat m * (T.Aflat (m - 1) / T.Aflat m) * (t - T.t m) =
        3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ := by rw [hrho]; ring
    rw [e1]
    have h1 : 3.74 * (T.sigmaFlat m * (t - T.t m)) * (T.rho m)⁻¹ ≤
        3.74 * (Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21)) * (T.rho m)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlife (by norm_num))
        (inv_pos.2 hρpos).le
    refine h1.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hρpos]
    nlinarith [mul_le_mul hsq hsq (by norm_num) hy.le, hysq, he, Real.exp_pos (0.0022 : ℝ)]
  · have hσrel : T.sigmaFlat (m - 1) * T.rho m ^ (1 / 2 : ℝ) = T.sigmaFlat m := by
      unfold Tower.TowerData.sigmaFlat
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (mul_nonneg hκ.le hAf1.le)]
      congr 1
      unfold Tower.TowerData.rho; field_simp
    have h1 : T.sigmaFlat (m - 1) * (t - T.t m) * T.rho m ^ (1 / 2 : ℝ) ≤
        Real.exp 0.0022 * (1.2 * T.rho m ^ (1 / 2 : ℝ) + 1.21) := by nlinarith
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) * (t - T.t m) :=
      mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have h2 : T.sigmaFlat (m - 1) * (t - T.t m) ≤ Real.exp 0.0022 * (1.2 + 1.21 / 5.2e11) := by
      by_contra hc
      push Not at hc
      have : Real.exp 0.0022 * (1.2 + 1.21 / 5.2e11) * T.rho m ^ (1 / 2 : ℝ) <
          T.sigmaFlat (m - 1) * (t - T.t m) * T.rho m ^ (1 / 2 : ℝ) := mul_lt_mul_of_pos_right hc hy
      nlinarith [Real.exp_pos (0.0022 : ℝ)]
    nlinarith [Real.exp_pos (0.0022 : ℝ)]
  · have hera := era_length T k t hSR hstage (m + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hera
    have hsteer : T.steer m = T.steerSched m := (hSR.sched m hm1 hmk).1
    have hf : 0 < T.frakA (m - 1) := mul_pos hκ hAf1
    have hinc : ∑ k' ∈ Finset.Ico m (k + 1), T.incrA m k' =
        0.945 * (T.psi0Sched m * T.sigmaFlat (m - 1)) * ∑ k' ∈ Finset.Ico m (k + 1),
          T.varsigma k' := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      unfold Tower.TowerData.incrA Tower.TowerData.psi0Sched
      rw [ite_eq_right (by omega), hsteer]
      change 0.945 * T.steerSched m * T.frakA (m - 1) ^ (1 / 6 : ℝ) * T.varsigma k' =
        0.945 * (T.steerSched m * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) *
          Real.sqrt (κ * T.Aflat (m - 1))) * T.varsigma k'
      have h16 : T.frakA (m - 1) ^ (1 / 6 : ℝ) =
          T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) * T.frakA (m - 1) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hf]; norm_num
      rw [show κ * T.Aflat (m - 1) = T.frakA (m - 1) from rfl, Real.sqrt_eq_rpow, h16]
      ring
    have hψm := hψ m hm1 hmk
    have hSpos : 0 < T.psi0Sched m := by
      have := hψm.2.2.2; have := hψm.1; nlinarith [Real.exp_pos (4e-7 : ℝ)]
    have hςsum : 0 ≤ ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k' :=
      Finset.sum_nonneg fun k' hk' ↦ (hlast k' (by have := (Finset.mem_Ico.1 hk').1; omega)
        (by have := (Finset.mem_Ico.1 hk').2; omega)).1.le
    have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
    have he2 : 0.7944 * Real.exp 4e-7 * Real.exp 0.0022 ≤ 0.8427 * 0.945 := by cega
    rw [hinc]
    calc 0.7944 * (T.sigmaFlat (m - 1) * T.psi0 m) * (t - T.t m)
        ≤ 0.7944 * (T.sigmaFlat (m - 1) * (Real.exp 4e-7 * T.psi0Sched m)) *
            (Real.exp 0.0022 * ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by
          apply mul_le_mul _ hera (by linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψm.2.2.2 hσ0) (by norm_num)
      _ = (0.7944 * Real.exp 4e-7 * Real.exp 0.0022) *
            ((T.psi0Sched m * T.sigmaFlat (m - 1)) *
              ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by ring
      _ ≤ (0.8427 * 0.945) * ((T.psi0Sched m * T.sigmaFlat (m - 1)) *
          ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') :=
          mul_le_mul_of_nonneg_right he2 (by positivity)
      _ = 0.8427 * (0.945 * (T.psi0Sched m * T.sigmaFlat (m - 1)) *
          ∑ k' ∈ Finset.Ico m (k + 1), T.varsigma k') := by
          linarith
  · refine Finset.sum_nonneg fun k' hk' ↦ ?_
    have hk'' := Finset.mem_Ico.1 hk'
    have hsteer : T.steer m = T.steerSched m := (hSR.sched m hm1 hmk).1
    unfold Tower.TowerData.incrA
    rw [ite_eq_right (by omega), hsteer]
    obtain ⟨fA, ρ', hG, -, -, hst⟩ := schedule_prefix T k hSR
    have hst' : 0 < T.steerSched m := by
      rw [← hst m (by omega)]; exact (Tower.Schedule.Lm_le_pos_aux fA ρ' hG).1 m
    have hς := (hlast k' (by omega) (by omega)).1
    have hfr : 0 ≤ T.frakA (m - 1) ^ (1 / 6 : ℝ) := Real.rpow_nonneg (mul_pos hκ hAf1).le _
    positivity

/-- The class `M` gradient with rate `a` and unit vectors has operator norm at most `|a| + ∑ |Ωᵢ|`.
-/
theorem RInputs.strainH2_aux_opnorm (a : ℝ) (Ωv : ℕ → ℝ) (v : ℕ → R2) (m : ℕ)
    (hv : ∀ i < m, ‖v i‖ = 1) :
    ‖classMGradient a Ωv v m‖ ≤ |a| + ∑ i ∈ Finset.range m, |Ωv i| := by
  unfold classMGradient
  have hJ : ‖Jop‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [classM_rates_J_aux, Tower.frame2D_facts_aux_norm_perp, one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hJ
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    have hi' := Finset.mem_range.1 hi
    rw [norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm,
      Tower.frame2D_facts_aux_norm_perp, hv i hi', mul_one, mul_one]

end TowerData
end TowerEstimates
end BoussinesqBlowup
