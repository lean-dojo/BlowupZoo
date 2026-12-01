/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Layer.Propagator

public import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain
import CAS.CEGA

/-!
# Hypothesis H1 of Lemma 6.5

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `RInputs.abs_sub_le_of_volterra`: The two-component Volterra estimate behind Lemma 6.5.
* `RInputs.norm_propagator_ampGen_le`: A propagator of `σ ampGen(a, b)` with `σ ∫|b| ≤ k₁`, `σ ∫|a|
  ≤ k₂` and `k₁ k₂ < 1` has norm at most `1 + 2 (k₁ + k₂ + 2 k₁ k₂) / (1 - k₁ k₂)`.
* `RInputs.integral_abs_le_mul_of_abs_le`: A continuous function bounded by `B` on `[p, q]` before
  `t` has `0 ≤ ∫_p^q |f| ≤ B (q - p)` and is integrable there.
* `RInputsCore.sigmaFlat_rho_bounds`: The scalar facts used in the integrals of Lemma 6.5, for a
  stage of length at most `e^{0.0022} ς_k`: `σ_m > 0`, `σ_{m-1} = σ_m ρ_m^{-1/2}` with `ρ_m^{-1/2} ≤
  8.8e-6 ψ₀`, and `σ_{m-1} (t - T.t m) ≤ 1.2066`, with a sharper bound after `T.t (m + 1)`.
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

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The two-component Volterra estimate behind Lemma 6.5. If `Θ` and `W` are driven by each other
through coefficients `b` and `a` with integrals `σ ∫|b| ≤ k₁`, `σ ∫|a| ≤ k₂` and `k₁ k₂ < 1`, then
their changes on `[s, t]` are bounded through `(1 - k₁ k₂)⁻¹`. -/
theorem RInputs.abs_sub_le_of_volterra (Θ W a b : ℝ → ℝ) (σ s t : ℝ) (hst : s ≤ t) (hσ : 0 ≤ σ)
    (hΘ : ContinuousOn Θ (Icc s t)) (hW : ContinuousOn W (Icc s t))
    (ha : ContinuousOn a (Icc s t)) (hb : ContinuousOn b (Icc s t))
    (hVΘ : ∀ u ∈ Icc s t, Θ u = Θ s + σ * ∫ τ in s..u, a τ * W τ)
    (hVW : ∀ u ∈ Icc s t, W u = W s + σ * ∫ τ in s..u, b τ * Θ τ)
    (k₁ k₂ : ℝ) (hk₁ : σ * ∫ τ in s..t, |b τ| ≤ k₁) (hk₂ : σ * ∫ τ in s..t, |a τ| ≤ k₂)
    (hk : k₁ * k₂ < 1) :
    ∀ u ∈ Icc s t,
      |Θ u - Θ s| ≤ k₂ * ((|W s| + k₁ * |Θ s|) / (1 - k₁ * k₂)) ∧
      |W u - W s| ≤ k₁ * ((|Θ s| + k₂ * |W s|) / (1 - k₁ * k₂)) := by
  have hsmem : s ∈ Icc s t := left_mem_Icc.mpr hst
  have hne : (Icc s t).Nonempty := ⟨s, hsmem⟩
  obtain ⟨u₁, hu₁, hmax₁⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp_continuousOn hΘ)
  obtain ⟨u₂, hu₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn hne (continuous_abs.comp_continuousOn hW)
  have hMΘ : ∀ u ∈ Icc s t, |Θ u| ≤ |Θ u₁| := fun u hu ↦ (isMaxOn_iff.mp hmax₁) u hu
  have hMW : ∀ u ∈ Icc s t, |W u| ≤ |W u₂| := fun u hu ↦ (isMaxOn_iff.mp hmax₂) u hu
  have hk1_0 : 0 ≤ k₁ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₁
  have hk2_0 : 0 ≤ k₂ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₂
  have hdΘ : ∀ u ∈ Icc s t, |Θ u - Θ s| ≤ k₂ * |W u₂| := by
    intro u hu
    have h := Tower.volterra_sup_diff_aux Θ W a σ s t |W u₂| hst hσ hW ha hMW hVΘ u hu
    exact le_trans h (mul_le_mul_of_nonneg_right hk₂ (abs_nonneg _))
  have hdW : ∀ u ∈ Icc s t, |W u - W s| ≤ k₁ * |Θ u₁| := by
    intro u hu
    have h := Tower.volterra_sup_diff_aux W Θ b σ s t |Θ u₁| hst hσ hΘ hb hMΘ hVW u hu
    exact le_trans h (mul_le_mul_of_nonneg_right hk₁ (abs_nonneg _))
  have hΘ1 : |Θ u₁| ≤ |Θ s| + k₂ * |W u₂| := by grind
  have hW1 : |W u₂| ≤ |W s| + k₁ * |Θ u₁| := by grind
  have hden : 0 < 1 - k₁ * k₂ := by linarith
  have hBΘ : |Θ u₁| ≤ (|Θ s| + k₂ * |W s|) / (1 - k₁ * k₂) := by
    rw [le_div_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hW1 hk2_0]
  have hBW : |W u₂| ≤ (|W s| + k₁ * |Θ s|) / (1 - k₁ * k₂) := by
    rw [le_div_iff₀ hden]; nlinarith [mul_le_mul_of_nonneg_left hΘ1 hk1_0]
  intro u hu
  exact ⟨le_trans (hdΘ u hu) (mul_le_mul_of_nonneg_left hBW hk2_0),
    le_trans (hdW u hu) (mul_le_mul_of_nonneg_left hBΘ hk1_0)⟩

/-- A propagator of `σ ampGen(a, b)` with `σ ∫|b| ≤ k₁`, `σ ∫|a| ≤ k₂` and `k₁ k₂ < 1` has norm at
most `1 + 2 (k₁ + k₂ + 2 k₁ k₂) / (1 - k₁ k₂)`. -/
theorem RInputs.norm_propagator_ampGen_le (a b : ℝ → ℝ) (σ t₀ t₁ : ℝ) (hσ : 0 ≤ σ)
    (ha : ContinuousOn a (Icc t₀ t₁)) (hb : ContinuousOn b (Icc t₀ t₁))
    (Rh : ℝ → ℝ → (R2 →L[ℝ] R2))
    (hR : IsLinPropagator (fun τ ↦ σ • ampGen (a τ) (b τ)) (Icc t₀ t₁) Rh)
    (s : ℝ) (hs : s ∈ Icc t₀ t₁) (t : ℝ) (ht : t ∈ Icc t₀ t₁) (hst : s ≤ t)
    (k₁ k₂ : ℝ) (hk₁ : σ * ∫ τ in s..t, |b τ| ≤ k₁) (hk₂ : σ * ∫ τ in s..t, |a τ| ≤ k₂)
    (hk : k₁ * k₂ < 1) :
    ‖Rh t s‖ ≤ 1 + 2 * ((k₁ + k₂ + 2 * (k₁ * k₂)) / (1 - k₁ * k₂)) := by
  set J := Icc t₀ t₁
  have hsub : Icc s t ⊆ J := Icc_subset_Icc hs.1 ht.2
  have hk1_0 : 0 ≤ k₁ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₁
  have hk2_0 : 0 ≤ k₂ :=
    le_trans (mul_nonneg hσ (intervalIntegral.integral_nonneg hst (fun u _ ↦ abs_nonneg _))) hk₂
  have hcol : ∀ y₀ : R2, |Rh t s y₀ 0 - y₀ 0| ≤ k₂ * ((|y₀ 1| + k₁ * |y₀ 0|) / (1 - k₁ * k₂)) ∧
      |Rh t s y₀ 1 - y₀ 1| ≤ k₁ * ((|y₀ 0| + k₂ * |y₀ 1|) / (1 - k₁ * k₂)) := by
    intro y₀
    have hy : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀)
        ((σ • ampGen (a u) (b u)) (Rh u s y₀)) J u := by
      intro u hu
      have h1 := (hR.eqn s hs u hu).clm_apply (hasDerivWithinAt_const u J y₀)
      simpa using h1
    have hgen : ∀ u (v : R2), (σ • ampGen (a u) (b u)) v 0 = σ * (a u * v 1) ∧
        (σ • ampGen (a u) (b u)) v 1 = σ * (b u * v 0) := by
      intro u v
      constructor <;> simp [ampGen, e, mul_comm]
    have hΘ' : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀ 0) (σ * (a u * Rh u s y₀ 1)) J u := by
      intro u hu
      have h1 := Tower.hasDerivWithinAt_apply_coord (hy u hu) 0
      rw [(hgen u _).1] at h1
      exact h1
    have hW' : ∀ u ∈ J, HasDerivWithinAt (fun u ↦ Rh u s y₀ 1) (σ * (b u * Rh u s y₀ 0)) J u := by
      intro u hu
      have h1 := Tower.hasDerivWithinAt_apply_coord (hy u hu) 1
      rw [(hgen u _).2] at h1
      exact h1
    have hΘc : ContinuousOn (fun u ↦ Rh u s y₀ 0) (Icc s t) :=
      fun u hu ↦ ((hΘ' u (hsub hu)).continuousWithinAt).mono hsub
    have hWc : ContinuousOn (fun u ↦ Rh u s y₀ 1) (Icc s t) :=
      fun u hu ↦ ((hW' u (hsub hu)).continuousWithinAt).mono hsub
    have ha' : ContinuousOn a (Icc s t) := ha.mono hsub
    have hb' : ContinuousOn b (Icc s t) := hb.mono hsub
    have hVΘ : ∀ u ∈ Icc s t, Rh u s y₀ 0 = Rh s s y₀ 0 + σ * ∫ τ in s..u, a τ * Rh τ s y₀ 1 := by
      intro u hu
      have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hΘc.mono hsu)
        (fun τ hτ ↦ (hΘ' τ (hsub (hsu (Ioo_subset_Icc_self hτ)))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 (le_trans hu.2 ht.2))))
        (((continuousOn_const.mul (ha'.mul hWc)).mono hsu).intervalIntegrable_of_Icc hu.1)
      rw [intervalIntegral.integral_const_mul] at hftc
      linarith
    have hVW : ∀ u ∈ Icc s t, Rh u s y₀ 1 = Rh s s y₀ 1 + σ * ∫ τ in s..u, b τ * Rh τ s y₀ 0 := by
      intro u hu
      have hsu : Icc s u ⊆ Icc s t := Icc_subset_Icc le_rfl hu.2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 (hWc.mono hsu)
        (fun τ hτ ↦ (hW' τ (hsub (hsu (Ioo_subset_Icc_self hτ)))).hasDerivAt
          (Icc_mem_nhds (lt_of_le_of_lt hs.1 hτ.1) (lt_of_lt_of_le hτ.2 (le_trans hu.2 ht.2))))
        (((continuousOn_const.mul (hb'.mul hΘc)).mono hsu).intervalIntegrable_of_Icc hu.1)
      rw [intervalIntegral.integral_const_mul] at hftc
      linarith
    have hvol := RInputs.abs_sub_le_of_volterra (fun u ↦ Rh u s y₀ 0) (fun u ↦ Rh u s y₀ 1)
        a b σ s t hst hσ
      hΘc hWc ha' hb' hVΘ hVW k₁ k₂ hk₁ hk₂ hk t (right_mem_Icc.mpr hst)
    have hinit : Rh s s y₀ = y₀ := by rw [hR.init s hs, ContinuousLinearMap.id_apply]
    simp only [hinit] at hvol
    exact hvol
  obtain ⟨h00, h10⟩ := hcol (e 0)
  obtain ⟨h01, h11⟩ := hcol (e 1)
  have he : (e 0 : R2) 0 = 1 ∧ (e 0 : R2) 1 = 0 ∧ (e 1 : R2) 0 = 0 ∧ (e 1 : R2) 1 = 1 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e]
  rw [he.1, he.2.1] at h00 h10
  rw [he.2.2.1, he.2.2.2] at h01 h11
  simp only [abs_zero, abs_one, mul_zero, mul_one, add_zero, zero_add, sub_zero] at h00 h10 h01 h11
  have hent : ∀ i j : Fin 2, Tower.entry (Rh t s - ContinuousLinearMap.id ℝ R2) i j =
      Rh t s (e j) i - (e j) i := by
    intro i j
    unfold Tower.entry
    rw [sub_apply, ContinuousLinearMap.id_apply, PiLp.sub_apply]
  have hN := (Tower.opNorm_le_entries (Rh t s - ContinuousLinearMap.id ℝ R2)).1
  rw [hent, hent, hent, hent, he.1, he.2.1, he.2.2.1, he.2.2.2, sub_zero, sub_zero] at hN
  have hsum : |Rh t s (e 0) 0 - 1| + |Rh t s (e 1) 0| + |Rh t s (e 0) 1| + |Rh t s (e 1) 1 - 1| ≤
      2 * ((k₁ + k₂ + 2 * (k₁ * k₂)) / (1 - k₁ * k₂)) := by
    have e1 : k₂ * (k₁ / (1 - k₁ * k₂)) + k₂ * (1 / (1 - k₁ * k₂)) + k₁ * (1 / (1 - k₁ * k₂)) +
        k₁ * (k₂ / (1 - k₁ * k₂)) = (k₁ + k₂ + 2 * (k₁ * k₂)) / (1 - k₁ * k₂) := by ring
    have hnn : 0 ≤ (k₁ + k₂ + 2 * (k₁ * k₂)) / (1 - k₁ * k₂) := by positivity
    linarith
  have htri : ‖Rh t s‖ ≤ ‖Rh t s - ContinuousLinearMap.id ℝ R2‖ +
      ‖ContinuousLinearMap.id ℝ R2‖ := by
    have := norm_add_le (Rh t s - ContinuousLinearMap.id ℝ R2) (ContinuousLinearMap.id ℝ R2)
    rwa [sub_add_cancel] at this
  have hid : ‖ContinuousLinearMap.id ℝ R2‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  linarith

/-- Under the core inputs `ρ_m^{-1/2} ≤ 8.8e-6 ψ₀ m` for every layer `1 ≤ m ≤ k`. -/
private theorem RInputsCore.lemma65H1_aux_x {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t) :
    ∀ m, 1 ≤ m → m ≤ k → T.rho m ^ (-(1 / 2 : ℝ)) ≤ 8.8e-6 * T.psi0 m := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  have hψ := H.psi0
  have hratS := H.psi0Sched_ratio
  have hρ := H.rho
  obtain ⟨fA, ρ', hG, hfA, hρ', hst⟩ := schedule_prefix T k hSR
  obtain ⟨-, -, hform, -, -, -⟩ := Tower.Schedule.steer_small_facts_aux fA ρ' hG
  intro m hm hmk
  have hρpos : 0 < T.rho m := by linarith [hρ m hm hmk]
  have hconv := (hψ m hm hmk).2.2.1
  have hψpos := (hψ m hm hmk).1
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · have hm1' : m = 1 := by omega
    subst hm1'
    have hA0 : T.frakA 0 = κ * T.base.A0 := by
      unfold Tower.TowerData.frakA; rw [schedule_prefix_aux_aflat0]
    have hbase : (1e5 : ℝ) ≤ T.frakA 0 := by rw [hA0]; exact hSR.S7_base
    have hf0 : 0 < T.frakA 0 := by linarith
    have hρ1 : (2.8e23 : ℝ) * (T.frakA 0 / 1e5) ^ 2 ≤ T.rho 1 := by rw [hA0]; exact hSR.S7_rho1
    have hy : T.rho 1 ^ (-(1 / 2 : ℝ)) ≤ (1e5 / T.frakA 0) / 5.2e11 := by
      have h2 : (5.2e11 * (T.frakA 0 / 1e5)) ^ 2 ≤ T.rho 1 := by nlinarith
      have h3 : 5.2e11 * (T.frakA 0 / 1e5) ≤ Real.sqrt (T.rho 1) :=
        (Real.le_sqrt (by positivity) hρpos.le).2 h2
      have hpos3 : 0 < 5.2e11 * (T.frakA 0 / 1e5) := by positivity
      rw [Real.rpow_neg hρpos.le, ← Real.sqrt_eq_rpow]
      calc (Real.sqrt (T.rho 1))⁻¹ ≤ (5.2e11 * (T.frakA 0 / 1e5))⁻¹ := by
            rw [inv_le_inv₀ (Real.sqrt_pos.2 hρpos) hpos3]; exact h3
        _ = (1e5 / T.frakA 0) / 5.2e11 := by field_simp
    have h13 : (T.frakA 0)⁻¹ ≤ T.frakA 0 ^ (-(1 / 3 : ℝ)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hS1 : T.psi0Sched 1 = 0.45 / Real.sqrt 2 * T.frakA 0 ^ (-(1 / 3 : ℝ)) := by rfl
    have hc : (0.318 : ℝ) ≤ 0.45 / Real.sqrt 2 := by cega
    have hr0 : 0 ≤ T.frakA 0 ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hf0.le _
    have hSlo : 0.318 * T.frakA 0 ^ (-(1 / 3 : ℝ)) ≤ T.psi0Sched 1 := by nlinarith
    have hexp : (0.958 : ℝ) ≤ Real.exp (-0.042) := by cega
    have hψlo : 0.958 * (0.318 * T.frakA 0 ^ (-(1 / 3 : ℝ))) ≤ T.psi0 1 := by nlinarith
    calc T.rho 1 ^ (-(1 / 2 : ℝ)) ≤ (1e5 / T.frakA 0) / 5.2e11 := hy
      _ = (1e5 / 5.2e11) * (T.frakA 0)⁻¹ := by ring
      _ ≤ (1e5 / 5.2e11) * T.frakA 0 ^ (-(1 / 3 : ℝ)) := mul_le_mul_of_nonneg_left h13 (by norm_num)
      _ ≤ 8.8e-6 * (0.958 * (0.318 * T.frakA 0 ^ (-(1 / 3 : ℝ)))) := by nlinarith
      _ ≤ 8.8e-6 * T.psi0 1 := mul_le_mul_of_nonneg_left hψlo (by norm_num)
  · have hS : T.psi0Sched (m + 1) = 55.2 * T.rho m ^ (-(1 / 2 : ℝ)) := by
      have hf1 : 0 < T.frakA (m - 1) := mul_pos hκ (hSR.Aflat_pos (m - 1) (by omega))
      unfold Tower.TowerData.psi0Sched
      rw [Nat.add_sub_cancel, ← hst (m + 1) (by omega), hform m hm2,
          hfA (m - 1) (by omega), hρ' m hm hmk]
      have hmul : T.frakA m = T.frakA (m - 1) * T.rho m := by
        unfold Tower.TowerData.frakA Tower.TowerData.rho
        have := hSR.Aflat_pos (m - 1) (by omega); field_simp
      rw [hmul, Real.mul_rpow hf1.le hρpos.le]
      have e1 : T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) = 1 := by cas
      have e2 : T.rho m ^ (-(1 / 6 : ℝ)) * T.rho m ^ (-(1 / 3 : ℝ)) = T.rho m ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hρpos]; norm_num
      calc 55.2 * T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.rho m ^ (-(1 / 6 : ℝ)) *
            (T.frakA (m - 1) ^ (-(1 / 3 : ℝ)) * T.rho m ^ (-(1 / 3 : ℝ)))
          = 55.2 * (T.frakA (m - 1) ^ (1 / 3 : ℝ) * T.frakA (m - 1) ^ (-(1 / 3 : ℝ))) *
              (T.rho m ^ (-(1 / 6 : ℝ)) * T.rho m ^ (-(1 / 3 : ℝ))) := by ring
        _ = 55.2 * T.rho m ^ (-(1 / 2 : ℝ)) := by rw [e1, e2, mul_one]
    have hrat := hratS m hm hmk
    have hSm : T.psi0Sched m ≤ Real.exp 0.042 * T.psi0 m := by
      have h' := mul_le_mul_of_nonneg_left hconv (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h'
      exact h'
    have he : (4.65e-4 : ℝ) * Real.exp 0.042 ≤ 55.2 * 8.8e-6 := by cega
    rw [hS] at hrat
    nlinarith [hψpos]

/-- A bound for `τ < t` extends to `τ = t` on `[p, q]` for a continuous function. -/
private theorem RInputs.lemma65H1_aux_ext (f : ℝ → ℝ) (p q t B : ℝ) (hpq : p < q) (hqt : q ≤ t)
    (hf : ContinuousOn f (Icc p q)) (h : ∀ τ ∈ Icc p q, τ < t → |f τ| ≤ B) :
      ∀ τ ∈ Icc p q, |f τ| ≤ B := by
  intro τ hτ
  rcases lt_or_ge τ t with hlt | hge
  · exact h τ hτ hlt
  · have hτq : τ = q := le_antisymm hτ.2 (hqt.trans hge)
    subst hτq
    have hcw : ContinuousWithinAt (fun x ↦ |f x|) (Ico p τ) τ :=
      ((continuous_abs.comp_continuousOn hf) τ ⟨hpq.le, le_rfl⟩).mono (fun x hx ↦ ⟨hx.1, hx.2.le⟩)
    exact (RInputs.orr_aux_closure (fun x ↦ |f x|) p τ (-1 : ℝ) B hpq hcw
      (fun x hx ↦ ⟨by linarith [abs_nonneg (f x)],
        h x ⟨hx.1, hx.2.le⟩ (lt_of_lt_of_le hx.2 hqt)⟩)).2

/-- A continuous function bounded by `B` on `[p, q]` before `t` has `0 ≤ ∫_p^q |f| ≤ B (q - p)` and
is integrable there. -/
theorem RInputs.integral_abs_le_mul_of_abs_le (f : ℝ → ℝ) (lo hi p q t B : ℝ)
    (hf : ContinuousOn f (Icc lo hi))
    (hlp : lo ≤ p) (hpq : p ≤ q) (hqh : q ≤ hi) (hqt : q ≤ t)
    (h : ∀ τ ∈ Icc p q, τ < t → |f τ| ≤ B) :
    ∫ τ in p..q, |f τ| ≤ B * (q - p) ∧ 0 ≤ ∫ τ in p..q, |f τ| ∧
      IntervalIntegrable (fun τ ↦ |f τ|) MeasureTheory.volume p q := by
  have hc : ContinuousOn (fun τ ↦ |f τ|) (Icc p q) :=
    continuous_abs.comp_continuousOn (hf.mono (Icc_subset_Icc hlp hqh))
  have hi := hc.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hpq
  refine ⟨?_, intervalIntegral.integral_nonneg hpq (fun τ _ ↦ abs_nonneg _), hi⟩
  rcases eq_or_lt_of_le hpq with heq | hlt
  · subst heq; rw [intervalIntegral.integral_same]; simp
  · have hall := RInputs.lemma65H1_aux_ext f p q t B hlt hqt (hf.mono (Icc_subset_Icc hlp hqh)) h
    calc ∫ τ in p..q, |f τ| ≤ ∫ _ in p..q,
          B := intervalIntegral.integral_mono_on hpq hi (by simp) hall
      _ = B * (q - p) := by rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- The scalar facts used in the integrals of Lemma 6.5, for a stage of length at most
`e^{0.0022} ς_k`: `σ_m > 0`, `σ_{m-1} = σ_m ρ_m^{-1/2}` with `ρ_m^{-1/2} ≤ 8.8e-6 ψ₀`, and
`σ_{m-1} (t - T.t m) ≤ 1.2066`, with a sharper bound after `T.t (m + 1)`. -/
theorem RInputsCore.sigmaFlat_rho_bounds {T₀ T : Tower.TowerData κ Pr} {k : ℕ} {t : ℝ}
    (H : RInputsCore T₀ T k t)
    (hstage : t - T.t k ≤ Real.exp 0.0022 * T.varsigma k) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) :
    0 < T.sigmaFlat m ∧ 0 ≤ T.sigmaFlat (m - 1) ∧
    T.sigmaFlat (m - 1) = T.sigmaFlat m * T.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.rho m ^ (-(1 / 2 : ℝ)) ≤ 8.8e-6 * T.psi0 m ∧ 0 ≤ T.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.sigmaFlat (m - 1) * (t - T.t m) ≤ 1.2066 ∧
    (m + 1 ≤ k → T.sigmaFlat (m - 1) * (t - T.t (m + 1)) ≤ 1.203 * T.rho m ^ (-(1 / 2 : ℝ))) := by
  have hSR := H.state
  have hκ := H.prelim_aux_kpos
  have hAf := hSR.Aflat_pos m hmk
  have hρ := H.rho
  have hρpos : 0 < T.rho m := by linarith [hρ m hm1 hmk]
  have hσm : 0 < T.sigmaFlat m := Real.sqrt_pos.2 (mul_pos hκ hAf)
  have hσ1 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
  have hσrel : ∀ i, 1 ≤ i → i ≤ k → T.sigmaFlat (i - 1) =
      T.sigmaFlat i * T.rho i ^ (-(1 / 2 : ℝ)) := by
    intro i hi hik
    have hρi : 0 < T.rho i := by linarith [hρ i hi hik]
    have hAi1 := hSR.Aflat_pos (i - 1) (by omega)
    have h1 : T.sigmaFlat (i - 1) * T.rho i ^ (1 / 2 : ℝ) = T.sigmaFlat i := by
      unfold Tower.TowerData.sigmaFlat
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (mul_nonneg hκ.le hAi1.le)]
      congr 1
      unfold Tower.TowerData.rho; field_simp
    rw [← h1, mul_assoc, ← Real.rpow_add hρi]; norm_num
  have hlife : T.sigmaFlat (m - 1) * (t - T.t m) ≤ 1.2066 := by
    have := (H.orr_aux_totals hstage m hm1 hmk).2.1; nlinarith
  refine ⟨hσm, hσ1, hσrel m hm1 hmk, H.lemma65H1_aux_x m hm1 hmk,
      Real.rpow_nonneg hρpos.le _, hlife, fun hm2 ↦ ?_⟩
  have hl2 := H.feed_aux_life hstage (m + 1) (by omega) hm2
  have hρ2pos : 0 < T.rho (m + 1) := by linarith [hρ (m + 1) (by omega) hm2]
  have hsq : (5.2e11 : ℝ) ≤ T.rho (m + 1) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) hρ2pos.le]
    nlinarith [hρ (m + 1) (by omega) hm2]
  have hy2 : 0 < T.rho (m + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ2pos _
  have hinv : T.rho (m + 1) ^ (-(1 / 2 : ℝ)) * T.rho (m + 1) ^ (1 / 2 : ℝ) = 1 := by cas
  have he : Real.exp 0.0022 ≤ 1.0023 := by cega
  have hσmrel := hσrel (m + 1) (by omega) hm2
  simp only [Nat.add_sub_cancel] at hσmrel
  have h3 : T.sigmaFlat m * (t - T.t (m + 1)) ≤ 1.203 := by
    rw [hσmrel]
    have h4 : T.sigmaFlat (m + 1) * T.rho (m + 1) ^ (-(1 / 2 : ℝ)) * (t - T.t (m + 1)) *
        T.rho (m + 1) ^ (1 / 2 : ℝ)
        = T.sigmaFlat (m + 1) * (t - T.t (m + 1)) := by grind
    by_contra hc
    push Not at hc
    have h5 : 1.203 * T.rho (m + 1) ^ (1 / 2 : ℝ) <
        T.sigmaFlat (m + 1) * T.rho (m + 1) ^ (-(1 / 2 : ℝ)) * (t - T.t (m + 1)) *
          T.rho (m + 1) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hc hy2
    rw [h4] at h5
    nlinarith [Real.exp_pos (0.0022 : ℝ)]
  rw [hσrel m hm1 hmk]
  have hr0 : 0 ≤ T.rho m ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hρpos.le _
  calc T.sigmaFlat m * T.rho m ^ (-(1 / 2 : ℝ)) * (t - T.t (m + 1))
      = (T.sigmaFlat m * (t - T.t (m + 1))) * T.rho m ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ 1.203 * T.rho m ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_right h3 hr0

end TowerData
end TowerEstimates
end BoussinesqBlowup
