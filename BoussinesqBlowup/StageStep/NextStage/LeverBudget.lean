/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.StageLaws.LocalStepCore
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.StageStep.NextStage.StageHyps
import CAS.CEGA
public import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates

/-!
# The inputs of Theorem R and the lever budget

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `stageCond_at_park_aux_exp`: Numerical bounds on exponentials used at the parking time.
* `psi0Sched_succ_mul_rho_le`: Consecutive scheduled steering angles drop at least by the cube root
  of the stage ratio.
* `sum_inv_sigmaFlat_le`: The reciprocal shear rates from layer `n` on sum to a geometric multiple
  of the first.
* `rinputs_linH2_aux_arith`: A numerical step of the lever budget.
* `rinputs_of_records_aux_agree`: Towers that agree up to stage `k` have the same layers and
  readings up to `t k`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace Tower

open Layer

/-- Numerical bounds on exponentials used at the parking time. -/
theorem stageCond_at_park_aux_exp : Real.exp (0.008 * (1 + 1e-5) + 1e-6) ≤ Real.exp 0.123 ∧
    (0.9919 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5)) - 1e-6) ∧
    Real.exp 4e-7 * Real.exp 0.042 ≤ 1.044 := by
  cega

/-- Consecutive scheduled steering angles drop at least by the cube root of the stage ratio. -/
theorem psi0Sched_succ_mul_rho_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hS : T.StateCore k)
    :
    ∀ n, 1 ≤ n → n + 1 ≤ k → T.psi0Sched (n + 1) * T.rho n ^ (1 / 3 : ℝ) ≤ T.psi0Sched n := by
  have hκ : 0 < κ := hS.kappa_pos
  intro n hn hnk
  obtain ⟨fA, ρ, hG, hfA, hρ, hθ⟩ := TowerEstimates.TowerData.schedule_prefix T k hS
  obtain ⟨_, -⟩ := Schedule.Lm_le_pos_aux fA ρ hG
  obtain ⟨-, hmono, -⟩ := Schedule.steer_small fA ρ hG
  have hθle : Schedule.steerR fA ρ (n + 1) ≤ Schedule.steerR fA ρ n := by
    rcases Nat.lt_or_ge n 2 with hn1 | hn2
    · obtain rfl : n = 1 := by omega
      unfold Schedule.steerR; simp
    · have := hmono (n - 1) (by omega)
      rwa [show n - 1 + 2 = n + 1 by omega, Nat.sub_add_cancel hn] at this
  have hx : 0 < fA (n - 1) := hG.frakA_pos _
  have hρpos : 0 < ρ n := lt_of_lt_of_le (by norm_num) (hG.rho_floor n hn)
  unfold TowerData.psi0Sched
  rw [Nat.add_sub_cancel, ← hθ (n + 1) (by omega), ← hθ n (by omega), ← hfA n (by omega),
      ← hfA (n - 1) (by omega),
    ← hρ n hn (by omega), hG.mult n hn, Real.mul_rpow hx.le hρpos.le]
  have hcancel : ρ n ^ (-(1 / 3 : ℝ)) * ρ n ^ (1 / 3 : ℝ) = 1 := by cas
  have hx0 : 0 ≤ fA (n - 1) ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hx.le _
  calc Schedule.steerR fA ρ (n + 1) * (fA (n - 1) ^ (-(1 / 3 : ℝ)) * ρ n ^ (-(1 / 3 : ℝ))) *
        ρ n ^ (1 / 3 : ℝ)
      = Schedule.steerR fA ρ (n + 1) * fA (n - 1) ^ (-(1 / 3 : ℝ)) *
        (ρ n ^ (-(1 / 3 : ℝ)) * ρ n ^ (1 / 3 : ℝ)) := by ring
    _ = Schedule.steerR fA ρ (n + 1) * fA (n - 1) ^ (-(1 / 3 : ℝ)) := by rw [hcancel, mul_one]
    _ ≤ Schedule.steerR fA ρ n * fA (n - 1) ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_right hθle hx0

/-- The reciprocal shear rates from layer `n` on sum to a geometric multiple of the first. -/
theorem sum_inv_sigmaFlat_le {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (k : ℕ)
    (hSR : T.StateCore k)
    (n : ℕ) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ ≤ (T.sigmaFlat n)⁻¹ / (1 - 1e-5) := by
  have hκ : 0 < κ := hSR.kappa_pos
  obtain ⟨hmono, -, -⟩ := TowerEstimates.TowerData.aflat_chain T k hSR
  have hσpos : ∀ i, i ≤ k → 0 < T.sigmaFlat i :=
    fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hSR.Aflat_pos i hi))
  have hstep : ∀ i, i + 1 ≤ k → (T.sigmaFlat (i + 1))⁻¹ ≤ 1e-5 * (T.sigmaFlat i)⁻¹ := by
    intro i hi
    have h := hmono i (i + 1) (by omega) hi
    simp only [Nat.add_sub_cancel_left, pow_one] at h
    have hσ : T.sigmaFlat i * 1e5 ≤ T.sigmaFlat (i + 1) := by
      unfold Tower.TowerData.sigmaFlat
      rw [show (1e5 : ℝ) = Real.sqrt
          1e10 by rw [show (1e10 : ℝ) = 1e5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        ← Real.sqrt_mul (mul_pos hκ (hSR.Aflat_pos i (by omega))).le]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have hi0 := hσpos i (by omega); have hi1 := hσpos (i + 1) hi
    rw [inv_le_comm₀ hi1 (by positivity), mul_inv, inv_inv]
    rw [show (1e-5 : ℝ)⁻¹ * T.sigmaFlat i = T.sigmaFlat i * 1e5 by norm_num; ring]; exact hσ
  set W := ∑ i ∈ Finset.Ico n k, (T.sigmaFlat i)⁻¹ with hW
  rcases Nat.lt_or_ge n k with hnk' | hnk'
  · have h1 : W = (T.sigmaFlat n)⁻¹ + ∑ i ∈ Finset.Ico (n + 1) k, (T.sigmaFlat i)⁻¹ := by
      rw [hW, Finset.sum_eq_sum_Ico_succ_bot hnk']
    have h2 : ∑ i ∈ Finset.Ico (n + 1) k, (T.sigmaFlat i)⁻¹ ≤ 1e-5 * ∑ i ∈ Finset.Ico n (k - 1),
        (T.sigmaFlat i)⁻¹ := by
      rw [Finset.mul_sum]
      have : Finset.Ico (n + 1) k = (Finset.Ico n (k - 1)).image (· + 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
        · intro h; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [this, Finset.sum_image (fun x _ y _ h ↦ by simpa using h)]
      exact Finset.sum_le_sum fun i hi ↦ hstep i (by have := Finset.mem_Ico.1 hi; omega)
    have h3 : ∑ i ∈ Finset.Ico n (k - 1), (T.sigmaFlat i)⁻¹ ≤ W :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
        (fun i hi _ ↦ inv_nonneg.2 (hσpos i (by have := Finset.mem_Ico.1 hi; omega)).le)
    rw [le_div_iff₀ (by norm_num)]; nlinarith
  · have : W = 0 := by rw [hW, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    rw [this]; exact div_nonneg (inv_nonneg.2 (hσpos n hnk).le) (by norm_num)

/-- A numerical step of the lever budget: `ε σ (c S) (2 + 3 (c S) (1 + 6.7 σ)) ≤ 2e-3` when
`σ ≥ 316`, `σ S ≤ 1.2 r + 1.20002`, `r ≥ 5.29e11`, `1 ≤ c ≤ 1.0023` and `ε r² ≤ 0.57e-6`. -/
theorem rinputs_linH2_aux_arith (ε σ S r c : ℝ) (hε : 0 ≤ ε) (hσ : 316 ≤ σ) (hS : 0 ≤ S)
    (hσS : σ * S ≤ 1.2 * r + 1.20002) (hr : 5.29e11 ≤ r) (hc1 : 1 ≤ c) (hc2 : c ≤ 1.0023)
    (hερ : ε * r ^ 2 ≤ 0.57e-6) :
    ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ 2e-3 := by
  set X := c * σ * S with hX
  have hX0 : 0 ≤ X := by positivity
  have hXle : X ≤ 1.2031 * r := by nlinarith
  have hbr : 3 * (c * S) * (1 + 6.7 * σ) ≤ 20.11 * X := by nlinarith
  have hmain : ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ ε * (X * (2 + 20.11 * X)) := by
    have h1 : ε * σ * (c * S) = ε * X := by rw [hX]; ring
    rw [h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hX0) hε
  have hXr : X * (2 + 20.11 * X) ≤ 29.13 * r ^ 2 := by nlinarith
  calc ε * σ * (c * S) * (2 + 3 * (c * S) * (1 + 6.7 * σ)) ≤ ε * (X * (2 + 20.11 * X)) := hmain
    _ ≤ ε * (29.13 * r ^ 2) := mul_le_mul_of_nonneg_left hXr hε
    _ = 29.13 * (ε * r ^ 2) := by ring
    _ ≤ 2e-3 := by nlinarith

/-- Towers that agree up to stage `k` have the same layers and readings up to `t k`. -/
theorem rinputs_of_records_aux_agree {κ : ℝ} {Pr : Profiles} (T T' : TowerData κ Pr) (k : ℕ)
    (hA : T.AgreesUpTo T' k)
    (hmono : StrictMonoOn T.t {i | i ≤ k}) :
    ∀ i, i ≤ k → ∀ s, 0 ≤ s → s ≤ T.t k →
      T'.θL i s = T.θL i s ∧ T'.uL i s = T.uL i s ∧ T'.omL i s = T.omL i s ∧
      T'.Theta i s = T.Theta i s ∧ T'.xi i s = T.xi i s ∧ T'.Agrad i s = T.Agrad i s ∧
      T'.Omega i s = T.Omega i s ∧ T'.sigmaFlat i = T.sigmaFlat i := by
  intro i hi s hs0 hsk
  have hb : T'.base = T.base := hA.base
  have hP : ∀ j, j ≤ k → T'.P j = T.P j := fun j hj ↦ (hA.params j hj).1
  have ht : ∀ j, j ≤ k → T'.t j = T.t j := fun j hj ↦ (hA.times j hj).1
  have htle : ∀ j, j ≤ k → T.t j ≤ T.t k :=
    fun j hj ↦ hmono.monotoneOn (by simpa using hj) (by simp) hj
  have hN : ∀ j, j ≤ k → T'.N j = T.N j := fun j hj ↦ by unfold Tower.TowerData.N; rw [hb, hP j hj]
  have htIn : ∀ j, j ≤ k → T'.tIn j = T.tIn j := fun j hj ↦ by
    unfold Tower.TowerData.tIn; exact ht (j - 1) (by omega)
  have htInle : ∀ j, j ≤ k → T.tIn j ≤ T.t k := fun j hj ↦ by
    unfold Tower.TowerData.tIn; exact htle (j - 1) (by omega)
  obtain ⟨hθ, hω, hu, _⟩ := hA.fields i hi s hsk
  have hTheta : ∀ u, u ≤ T.t k → T'.Theta i u = T.Theta i u := by
    intro u hu
    unfold Tower.TowerData.Theta
    rw [hb, hP i hi]
    by_cases hi0 : i = 0
    · simp [hi0]
    · simp only [hi0, ite_false]
      unfold Tower.TowerData.ramp Tower.TowerData.growth
      rw [hN (i - 1) (by omega), htIn i hi, (hA.kin i hi (T.tIn i) (htInle i hi) u hu).2]
  have hxiN : ∀ u, u ≤ T.t k → T'.xiN i u = T.xiN i u := by
    intro u hu
    unfold Tower.TowerData.xiN
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]; rw [hA.control u hu]
    · simp only [hi0, ite_false]; rw [(hA.fields i hi u hu).2.2.2]
  have hxi : ∀ u, u ≤ T.t k → T'.xi i u = T.xi i u := fun u hu ↦ by
    unfold Tower.TowerData.xi; rw [hN i hi, hxiN u hu]
  have hAgrad : ∀ u, u ≤ T.t k → T'.Agrad i u = T.Agrad i u := fun u hu ↦ by
    unfold Tower.TowerData.Agrad; rw [hTheta u hu, hxi u hu]
  have hAflat : T'.Aflat i = T.Aflat i := by
    unfold Tower.TowerData.Aflat; rw [ht i hi]; exact hAgrad _ (htle i hi)
  have hσ : T'.sigmaFlat i = T.sigmaFlat i := by unfold Tower.TowerData.sigmaFlat; rw [hAflat]
  have hThlt : ∀ u, u ≤ T.t k → T'.Thlt i u = T.Thlt i u := by
    intro u hu
    funext x
    unfold Tower.TowerData.Thlt
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [(hA.fields j (by have := Finset.mem_range.1 hj; omega) u hu).1]
  have hAflat4 : T'.Aflat4 i = T.Aflat4 i := by
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Tower.TowerData.bg Background.G
    simp only [min_self]
    rw [htIn i hi, hThlt _ (htInle i hi)]
  have hOmega : T'.Omega i s = T.Omega i s := by
    unfold Tower.TowerData.Omega
    by_cases hi0 : i = 0
    · simp only [hi0, ite_true]
      unfold Tower.TowerData.Om0
      rw [hb]
      congr 1
      apply intervalIntegral.integral_congr
      intro τ hτ
      rw [uIcc_of_le hs0] at hτ
      simp only
      rw [hA.control τ (hτ.2.trans hsk)]
    · simp only [hi0, ite_false]
      unfold Tower.TowerData.nu Tower.TowerData.ramp Tower.TowerData.whatD
      rw [hN i hi, hAflat4, hN (i - 1) (by omega), htIn i hi, hP i hi,
        (hA.kin i hi (T.tIn i) (htInle i hi) s hsk).2]
  exact ⟨hθ, hu, hω, hTheta s hsk, hxi s hsk, hAgrad s hsk, hOmega, hσ⟩

end Tower
end BoussinesqBlowup
