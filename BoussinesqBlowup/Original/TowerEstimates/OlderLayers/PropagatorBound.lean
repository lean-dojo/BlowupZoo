/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Original.Layer.RecipeKinExists

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain
import CAS.CEGA

/-!
# Hypothesis H1 of Lemma 6.5

Under the inputs of Theorem R the kinematic coefficients of every layer stay small in time integral,
and hypothesis `H1m` of Lemma 6.5 holds with the constant `1.05 * C m` (`RInputs.h1m_of_isKinOn`).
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

/-- The site gradients differ from the model ones by at most `1.84 epsUpTo eps i σ_{i-1}` and
`1.84 epsUpTo eps i Λ`, when the older errors are nonnegative and `σ` and `A` are bounded by the
last ones. -/
private theorem siteErr_le (T : Tower.TowerData κ Pr) (eps : ℕ → ℝ) (i : ℕ) (t' Λ : ℝ)
    (h : ∀ i' < i, Tower.SiteJetBounds T eps i' t') (heps : ∀ i' < i, 0 ≤ eps i')
    (hσ : ∀ i' < i, T.sigmaFlat i' ≤ T.sigmaFlat (i - 1)) (hA : ∀ i' < i, T.Agrad i' t' ≤ Λ) :
    ‖T.Dlt i t' - DM T i t'‖ ≤ 1.84 * epsUpTo eps i * T.sigmaFlat (i - 1) ∧
      ‖T.Glt i t' - GM T i t'‖ ≤ 1.84 * epsUpTo eps i * Λ := by
  obtain ⟨hD, hG⟩ := site_coefficients_perturbed T eps i t' h
  have hsum : ∑ i' ∈ Finset.range i, eps i' = 1.84 * epsUpTo eps i := by
    unfold epsUpTo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    field_simp
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' h ↦ Finset.mem_range.1 h
  constructor
  · refine hD.trans ?_
    calc ∑ i' ∈ Finset.range i, eps i' * T.sigmaFlat i'
        ≤ ∑ i' ∈ Finset.range i, eps i' * T.sigmaFlat (i - 1) :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_left (hσ i' (hmem i' hi')) (heps i' (hmem i' hi'))
      _ = 1.84 * epsUpTo eps i * T.sigmaFlat (i - 1) := by rw [← Finset.sum_mul, hsum]
  · refine hG.trans ?_
    calc ∑ i' ∈ Finset.range i, eps i' * T.Agrad i' t'
        ≤ ∑ i' ∈ Finset.range i, eps i' * Λ :=
          Finset.sum_le_sum fun i' hi' ↦
            mul_le_mul_of_nonneg_left (hA i' (hmem i' hi')) (heps i' (hmem i' hi'))
      _ = 1.84 * epsUpTo eps i * Λ := by rw [← Finset.sum_mul, hsum]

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

/-- The background amplitude `Aflat4 m` is within a factor `1 ± 2.1e-8` of `Aflat (m - 1)`, the
background `σ` lies in `[0, 1.0000001 σ_{m-1}]`, and the background's `Aflat` is `Aflat4 m`. -/
theorem RInputs.bg_aflat_sigma_bounds {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    (1 - 2.1e-8) * T.Aflat (m - 1) ≤ T.Aflat4 m ∧ T.Aflat4 m ≤ (1 + 2.1e-8) * T.Aflat (m - 1) ∧
    0 ≤ (T.bg m t).sigma κ ∧ (T.bg m t).sigma κ ≤ 1.0000001 * T.sigmaFlat (m - 1) ∧
    (T.bg m t).Aflat = T.Aflat4 m := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have hAf4 : (T.bg m t).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htin.trans htm)]
  set s := T.t (m - 1)
  have hsI : ∀ i, i < m → s ∈ Icc (T.t i) t :=
    fun i hi ↦ ⟨hle i (m - 1) (by omega) (by omega), (hle (m-1) k (by omega) (by omega)).trans htk⟩
  have hjets : ∀ i < m, Tower.SiteJetBounds T (T.epsJ Cε) i s :=
    fun i hi ↦ H.jets i (by omega) s (hsI i hi)
  have heps : ∀ i < m, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  obtain ⟨_, hε1, hε2⟩ := epsUpTo_le (T.epsJ Cε) _ (k + 1) H.abs m (by omega)
  obtain ⟨hchain, hσmono, -⟩ := aflat_chain T k hSR.toStateCore
  have hApast : ∀ i, i < m → T.Agrad i s ≤ Real.exp 0.123 * T.Aflat i := fun i hi ↦
    (H.feed_aux_Apast i (by omega) s ⟨hle i (m-1) (by omega) (by omega),
      hle (m-1) k (by omega) (by omega)⟩).2
  have hmono : ∀ i, i < m → T.Aflat i ≤ T.Aflat (m - 1) := fun i hi ↦ by
    have h := hchain i (m - 1) (by omega) (by omega)
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := m - 1 - i),
        hSR.Aflat_pos i (by omega)]
  obtain ⟨-, hG⟩ := siteErr_le T (T.epsJ Cε) m s (Real.exp 0.123 * T.Aflat (m - 1)) hjets heps
    (fun i hi ↦ hσmono i (m - 1) (by omega) (by omega))
    (fun i hi ↦ (hApast i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le))
  have hGMdef : GM T m s = ∑ i ∈ Finset.range m, T.Theta i s • T.xi i s := rfl
  have hmain : T.Theta (m - 1) s • T.xi (m - 1) s = GM T m s - ∑ i ∈ Finset.range (m - 1),
      T.Theta i s • T.xi i s := by
    rw [hGMdef, show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]; abel
  have hnormA : ∀ i, ‖T.Theta i s • T.xi i s‖ = T.Agrad i s := fun i ↦ by
    unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  have hAm1 : T.Agrad (m - 1) s = T.Aflat (m - 1) := rfl
  have holder : ‖∑ i ∈ Finset.range (m - 1), T.Theta i s • T.xi i s‖ ≤
      1.2e-10 * T.Aflat (m - 1) := by
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m - 1 = 0 := by omega
      rw [this, Finset.sum_range_zero, norm_zero]
      exact mul_nonneg (by norm_num) (hSR.Aflat_pos _ (by omega)).le
    · calc ‖∑ i ∈ Finset.range (m - 1), T.Theta i s • T.xi i s‖ ≤ ∑ i ∈ Finset.range (m - 1),
            ‖T.Theta i s • T.xi i s‖ :=
            norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range (m - 1), Real.exp 0.123 * T.Aflat i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [hnormA]; exact hApast i (by have := Finset.mem_range.1 hi; omega)
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range (m - 1), T.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.Aflat (m - 1 - 1)) :=
            mul_le_mul_of_nonneg_left (H.feed_aux_sumA (m - 1) (by omega) (by omega))
              (Real.exp_pos _).le
        _ ≤ 1.2e-10 * T.Aflat (m - 1) := by
            have h := hchain (m - 1 - 1) (m - 1) (by omega) (by omega)
            rw [show m - 1 - (m - 1 - 1) = 1 by omega, pow_one] at h
            have he : Real.exp 0.123 ≤ 1.1310 := by cega
            nlinarith [hSR.Aflat_pos (m - 1 - 1) (by omega), Real.exp_pos (0.123 : ℝ)]
  have herr : ‖T.Glt m s - GM T m s‖ ≤ 2.085e-8 * T.Aflat (m - 1) := by
    refine hG.trans ?_
    have he : Real.exp 0.123 ≤ 1.1310 := by cega
    have h1 : 1.84 * epsUpTo (T.epsJ Cε) m * (Real.exp 0.123 * T.Aflat (m - 1)) ≤
        1.84 * 1e-8 * (1.1310 * T.Aflat (m - 1)) :=
      mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right he hAf1.le)
        (by positivity) (by norm_num)
    nlinarith
  have hA4def : T.Aflat4 m = ‖T.Glt m s‖ := by unfold Tower.TowerData.Aflat4; rfl
  have hup : T.Aflat4 m ≤ (1 + 2.1e-8) * T.Aflat (m - 1) := by
    rw [hA4def]
    calc ‖T.Glt m s‖ ≤ ‖GM T m s‖ + ‖T.Glt m s - GM T m s‖ := by
          have := norm_add_le (GM T m s) (T.Glt m s - GM T m s); rwa [add_sub_cancel] at this
      _ ≤ (‖T.Theta (m - 1) s • T.xi (m - 1) s‖ + ‖∑ i ∈ Finset.range (m - 1),
          T.Theta i s • T.xi i s‖) +
            ‖T.Glt m s - GM T m s‖ := by
          gcongr
          rw [hGMdef, show m = (m - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
          calc ‖∑ x ∈ Finset.range (m - 1), T.Theta x s • T.xi x s + T.Theta (m - 1) s •
                T.xi (m - 1) s‖
              ≤ ‖∑ x ∈ Finset.range (m - 1), T.Theta x s • T.xi x s‖ + ‖T.Theta (m - 1) s •
                T.xi (m - 1) s‖ :=
                norm_add_le _ _
            _ = _ := add_comm _ _
      _ ≤ T.Aflat (m - 1) + 1.2e-10 * T.Aflat (m - 1) + 2.085e-8 * T.Aflat (m - 1) := by grind
      _ ≤ (1 + 2.1e-8) * T.Aflat (m - 1) := by nlinarith [hAf1]
  have hlo : (1 - 2.1e-8) * T.Aflat (m - 1) ≤ T.Aflat4 m := by
    rw [hA4def]
    have h1 : ‖T.Theta (m - 1) s • T.xi (m - 1) s‖ ≤ ‖T.Glt m s‖ +
        ‖∑ i ∈ Finset.range (m - 1), T.Theta i s • T.xi i s‖ + ‖T.Glt m s - GM T m s‖ := by
      rw [hmain]
      calc ‖GM T m s - ∑ i ∈ Finset.range (m - 1), T.Theta i s • T.xi i s‖
          ≤ ‖GM T m s‖ + ‖∑ i ∈ Finset.range (m - 1), T.Theta i s • T.xi i s‖ := norm_sub_le _ _
        _ ≤ (‖T.Glt m s‖ + ‖T.Glt m s - GM T m s‖) + ‖∑ i ∈ Finset.range (m - 1),
            T.Theta i s • T.xi i s‖ := by
            gcongr
            have := norm_sub_le (T.Glt m s) (T.Glt m s - GM T m s); rwa [sub_sub_cancel] at this
        _ = _ := by ring
    rw [hnormA, hAm1] at h1
    nlinarith [hAf1]
  have hσ0 : 0 ≤ (T.bg m t).sigma κ := Real.sqrt_nonneg _
  refine ⟨hlo, hup, hσ0, ?_, hAf4⟩
  change Real.sqrt (κ * (T.bg m t).Aflat) ≤ 1.0000001 * Real.sqrt (κ * T.Aflat (m - 1))
  rw [hAf4, show (1.0000001 : ℝ) = Real.sqrt (1.0000001 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hup hκ.le]

/-- The kinematic coefficients of layer `m` after `T.t m`: `|b| ≤ (6.45 / ψ₀) |τ_tilt|` and
`|a| ≤ 5.5e-6`. -/
theorem RInputs.abs_kin_coef_le {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : RecipeKin κ (T.P m).M (T.bg m t)) (hK : T.IsKinOn m t R) :
    ∀ τ ∈ Ico (T.t m) t, |R.b τ| ≤ (6.45 / T.psi0 m) * |T.tauTilt m τ| ∧ |R.a τ| ≤ 5.5e-6 := by
  intro τ hτ
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have hAf1 := hSR.Aflat_pos (m - 1) (by omega)
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have hτI : τ ∈ Icc (T.tIn m) t := ⟨htin.trans hτ.1, hτ.2.le⟩
  obtain ⟨hA4lo, hA4up, -, -, -⟩ := H.bg_aflat_sigma_bounds m hm1 hmk
  have hA4 : 0 < T.Aflat4 m := lt_of_lt_of_le (by nlinarith) hA4lo
  obtain ⟨hchain, hσmono, -⟩ := aflat_chain T k hSR.toStateCore
  obtain ⟨hψm0, hψm1⟩ := H.prelim.1 m hm1 hmk
  obtain ⟨h0, hφm, hang⟩ := H.orr_aux_angles m hmk τ hτ
  have hN : ∀ i, 0 < T.N i := fun i ↦ amp_ode_aux_N_pos T i
  have hΘneg : ∀ i < m, T.Theta i τ < 0 := fun i hi ↦
    (H.feed i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, hτ.2.le⟩).1
  obtain ⟨hb, ha⟩ := kin_coef_pointwise T m hm1 t R hK τ hτI h0
      (by linarith [hφm.1, Real.pi_pos]) hA4 hΘneg
  obtain ⟨-, hpair⟩ := H.orr m hmk
  obtain ⟨hlow, hupp⟩ := hpair (T.t m) ⟨le_rfl, htm⟩ τ ⟨hτ.1, hτ.2.le⟩
  have hW3 := hSR.W3_stretch m hm1 hmk
  have hxidef : ∀ u, ‖T.xi m u‖ = T.N m * ‖T.xiN m u‖ := fun u ↦ by
    unfold Tower.TowerData.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hN m)]
  rw [hxidef, hxidef] at hlow hupp
  have hNm := hN m
  have he1 : Real.exp 0.1231 ≤ 1.1311 := by cega
  have he2 : (0.999999 : ℝ) ≤ Real.exp (-(1e-6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1e-6 : ℝ))]
  have hXup : ‖T.xiN m τ‖ * T.psi0 m ≤ 6.45 := by
    have h1 : ‖T.xiN m τ‖ ≤ Real.exp 0.1231 * ‖T.xiN m (T.t m)‖ := by nlinarith
    nlinarith [hW3.2, norm_nonneg (T.xiN m (T.t m)), Real.exp_pos (0.1231 : ℝ)]
  have hXlo : 3.2 * 0.999999 ≤ ‖T.xiN m τ‖ * T.psi0 m := by
    have h1 : Real.exp (-(1e-6 : ℝ)) * ‖T.xiN m (T.t m)‖ ≤ ‖T.xiN m τ‖ := by
      have h2 : ‖T.xiN m (T.t m)‖ ≤ Real.exp 1e-6 * ‖T.xiN m τ‖ := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (-(1e-6 : ℝ))).le
      rw [← mul_assoc, ← Real.exp_add, show (-(1e-6 : ℝ)) + 1e-6 = 0 by norm_num,
          Real.exp_zero, one_mul] at this
      exact this
    nlinarith [hW3.1, norm_nonneg (T.xiN m (T.t m)), Real.exp_pos (-(1e-6 : ℝ))]
  have hX0 : 0 < ‖T.xiN m τ‖ := norm_pos_iff.2 h0
  refine ⟨hb.trans ?_, ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hψm0]
    nlinarith [abs_nonneg (T.tauTilt m τ)]
  · have hden : 0 < ‖T.xiN m τ‖ * T.Aflat4 m := mul_pos hX0 hA4
    have hAi : ∀ i, i < m → T.Agrad i τ ≤ Real.exp 0.123 * T.Aflat i := by
      intro i hi
      rcases lt_or_ge τ (T.t k) with h1 | h1
      · exact (H.feed_aux_Apast i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, h1.le⟩).2
      · have := (H.prelim_aux_carried τ ⟨h1, hτ.2⟩ i (by omega)).1.2
        rw [div_le_iff₀ (hSR.Aflat_pos i (by omega))] at this; linarith
    have hmono : ∀ i, i < m → T.Aflat i ≤ T.Aflat (m - 1) := fun i hi ↦ by
      have h := hchain i (m - 1) (by omega) (by omega)
      nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := m - 1 - i),
          hSR.Aflat_pos i (by omega)]
    have hdet : ∀ i, i < m → |det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))| ≤
        0.3124 * T.psi0 (i + 1) := by
      intro i hi
      obtain ⟨hi0, hφi, hord, hdiff⟩ := hang i hi
      have hu : unitVec (T.xiN m τ) = unitVec (T.xi m τ) := by
        unfold Tower.TowerData.xi; rw [logAgrad_hasDeriv_aux_unitVec_smul _ (hN m)]
      rw [hu, (logAgrad_rate_bounds_aux_frame T i m τ hi0 h0 hφi hφm).1]
      exact (Real.abs_sin_le_abs).trans (by rw [abs_of_nonneg (by linarith)]; exact hdiff)
    have hsumA : ∑ i ∈ Finset.range m, T.Aflat i * T.psi0 (i + 1) ≤
        1.0446 * (T.Aflat (m - 1) * T.psi0 m) := by
      have hv := H.orr_aux_varpi m hm1 hmk
      have hσsq : ∀ i, i ≤ k → T.sigmaFlat i * T.sigmaFlat i = κ * T.Aflat i := fun i hi ↦ by
        unfold Tower.TowerData.sigmaFlat
        exact Real.mul_self_sqrt (mul_nonneg hκ.le (hSR.Aflat_pos i hi).le)
      have h1 : κ * ∑ i ∈ Finset.range m, T.Aflat i * T.psi0 (i + 1) ≤
          T.sigmaFlat (m - 1) * ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi' := Finset.mem_range.1 hi
        have hp := (H.prelim.1 (i + 1) (by omega) (by omega)).1.le
        have hs := hσmono i (m - 1) (by omega) (by omega)
        have hs0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
        calc κ * (T.Aflat i * T.psi0 (i + 1)) =
              (T.sigmaFlat i * T.sigmaFlat i) * T.psi0 (i + 1) := by
              grind
          _ ≤ (T.sigmaFlat (m - 1) * T.sigmaFlat i) * T.psi0 (i + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hs0) hp
          _ = T.sigmaFlat (m - 1) * (T.sigmaFlat i * T.psi0 (i + 1)) := by ring
      have hσ0 : 0 ≤ T.sigmaFlat (m - 1) := Real.sqrt_nonneg _
      have h2 := mul_le_mul_of_nonneg_left hv hσ0
      have h3 : T.sigmaFlat (m - 1) * (1.0446 * (T.sigmaFlat (m - 1) * T.psi0 m)) =
          κ * (1.0446 * (T.Aflat (m - 1) * T.psi0 m)) := by grind
      have h4 : κ * ∑ i ∈ Finset.range m, T.Aflat i * T.psi0 (i + 1) ≤
          κ * (1.0446 * (T.Aflat (m - 1) * T.psi0 m)) := by
        linarith
      exact le_of_mul_le_mul_left h4 hκ
    have hM : |∑ i ∈ Finset.range m,
        T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))| ≤
        Real.exp 0.123 * 0.3124 * (1.0446 * (T.Aflat (m - 1) * T.psi0 m)) := by
      calc |∑ i ∈ Finset.range m, T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))|
          ≤ ∑ i ∈ Finset.range m, |T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.range m, Real.exp 0.123 * 0.3124 * (T.Aflat i * T.psi0 (i + 1)) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' := Finset.mem_range.1 hi
            rw [abs_mul, abs_of_nonneg (by unfold Tower.TowerData.Agrad; positivity)]
            calc T.Agrad i τ * |det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))|
                ≤ (Real.exp 0.123 * T.Aflat i) * (0.3124 * T.psi0 (i + 1)) :=
                  mul_le_mul (hAi i hi') (hdet i hi') (abs_nonneg _)
                    (mul_nonneg (Real.exp_pos _).le (hSR.Aflat_pos i (by omega)).le)
              _ = Real.exp 0.123 * 0.3124 * (T.Aflat i * T.psi0 (i + 1)) := by ring
        _ = Real.exp 0.123 * 0.3124 * ∑ i ∈ Finset.range m, T.Aflat i * T.psi0 (i + 1) := by
          rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * 0.3124 * (1.0446 * (T.Aflat (m - 1) * T.psi0 m)) :=
            mul_le_mul_of_nonneg_left hsumA (by positivity)
    have hjets : ∀ i < m, Tower.SiteJetBounds T (T.epsJ Cε) i τ := fun i hi ↦
      H.jets i (by omega) τ ⟨(hle i m hi.le hmk).trans hτ.1, hτ.2.le⟩
    have heps : ∀ i < m, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
    obtain ⟨_, hε1, hε2⟩ := epsUpTo_le (T.epsJ Cε) _ (k + 1) H.abs m (by omega)
    obtain ⟨-, hG⟩ := siteErr_le T (T.epsJ Cε) m τ (Real.exp 0.123 * T.Aflat (m - 1)) hjets heps
      (fun i hi ↦ hσmono i (m - 1) (by omega) (by omega))
      (fun i hi ↦ (hAi i hi).trans (mul_le_mul_of_nonneg_left (hmono i hi) (Real.exp_pos _).le))
    have hE : ‖T.Glt m τ - GM T m τ‖ ≤ Real.exp 0.123 * (1.84e-8 * T.Aflat (m - 1)) := by
      refine hG.trans ?_
      have : 1.84 * epsUpTo (T.epsJ Cε) m ≤ 1.84e-8 := by nlinarith
      have h := mul_le_mul_of_nonneg_right this (mul_nonneg (Real.exp_pos (0.123 : ℝ)).le hAf1.le)
      calc 1.84 * epsUpTo (T.epsJ Cε) m * (Real.exp 0.123 * T.Aflat (m - 1)) ≤
            1.84e-8 * (Real.exp 0.123 * T.Aflat (m - 1)) := h
        _ = Real.exp 0.123 * (1.84e-8 * T.Aflat (m - 1)) := mul_left_comm _ _ _
    have h1 : |R.a τ| * (‖T.xiN m τ‖ * T.Aflat4 m) ≤ ‖T.Glt m τ - GM T m τ‖ +
        |∑ i ∈ Finset.range m, T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))| := by
      set M := ∑ i ∈ Finset.range m, T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))
      set den := ‖T.xiN m τ‖ * T.Aflat4 m
      have h2 : |R.a τ| ≤ |M / den| + ‖T.Glt m τ - GM T m τ‖ / den := by
        have := abs_sub_abs_le_abs_sub (R.a τ) (M / den); linarith
      rw [abs_div, abs_of_pos hden] at h2
      have := mul_le_mul_of_nonneg_right h2 hden.le
      rw [add_mul, div_mul_cancel₀ _ hden.ne', div_mul_cancel₀ _ hden.ne'] at this
      linarith
    have he3 : Real.exp 0.123 ≤ 1.1310 := by cega
    have hdenlo : 3.2 * 0.999999 * ((1 - 2.1e-8) * T.Aflat (m - 1)) ≤
        (‖T.xiN m τ‖ * T.Aflat4 m) * T.psi0 m := by
      have := mul_le_mul hXlo hA4lo (mul_nonneg (by norm_num) hAf1.le)
          (mul_nonneg (norm_nonneg _) hψm0.le)
      calc 3.2 * 0.999999 * ((1 - 2.1e-8) * T.Aflat (m - 1)) ≤
            ‖T.xiN m τ‖ * T.psi0 m * T.Aflat4 m := this
        _ = (‖T.xiN m τ‖ * T.Aflat4 m) * T.psi0 m := by ring
    have ha0 := abs_nonneg (R.a τ)
    have hAψ : 0 ≤ T.Aflat (m - 1) * (1.84e-8 + 0.3124 * 1.0446 * T.psi0 m) := by positivity
    have hnum : ‖T.Glt m τ - GM T m τ‖ +
        |∑ i ∈ Finset.range m, T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))| ≤
        1.1310 * (T.Aflat (m - 1) * (1.84e-8 + 0.3124 * 1.0446 * T.psi0 m)) := by
      have h := add_le_add hE hM
      have heq : Real.exp 0.123 * (1.84e-8 * T.Aflat (m - 1)) +
          Real.exp 0.123 * 0.3124 * (1.0446 * (T.Aflat (m - 1) * T.psi0 m)) =
          Real.exp 0.123 * (T.Aflat (m - 1) * (1.84e-8 + 0.3124 * 1.0446 * T.psi0 m)) := by ring
      rw [heq] at h
      exact h.trans (mul_le_mul_of_nonneg_right he3 hAψ)
    set X := ‖T.xiN m τ‖ * T.Aflat4 m
    set NUM := ‖T.Glt m τ - GM T m τ‖ +
        |∑ i ∈ Finset.range m, T.Agrad i τ * det2 (unitVec (T.xiN m τ)) (unitVec (T.xi i τ))|
    set A := T.Aflat (m - 1)
    set P := T.psi0 m
    set D := 3.2 * 0.999999 * ((1 - 2.1e-8) * A) with hDdef
    have hf1 : |R.a τ| * D ≤ |R.a τ| * (X * P) := mul_le_mul_of_nonneg_left hdenlo ha0
    have hf3 : (|R.a τ| * X) * P ≤ NUM * P := mul_le_mul_of_nonneg_right h1 hψm0.le
    have hf4 : NUM * P ≤ (1.1310 * (A * (1.84e-8 + 0.3124 * 1.0446 * P))) * P :=
      mul_le_mul_of_nonneg_right hnum hψm0.le
    have hfin : |R.a τ| * D ≤ (1.1310 * (A * (1.84e-8 + 0.3124 * 1.0446 * P))) * P := by linarith
    by_contra hc
    push Not at hc
    have hpos : 0 < D := by rw [hDdef]; nlinarith only [hAf1]
    have h5 : 5.5e-6 * D < |R.a τ| * D := mul_lt_mul_of_pos_right hc hpos
    have hAψ1 : A * P ≤ A * 0.0069 := mul_le_mul_of_nonneg_left hψm1 hAf1.le
    have hAψ2 : A * P * P ≤ A * P * 0.0069 :=
      mul_le_mul_of_nonneg_left hψm1 (mul_nonneg hAf1.le hψm0.le)
    have h6 : 5.5e-6 * D < (1.1310 * (A * (1.84e-8 + 0.3124 * 1.0446 * P))) * P := h5.trans_le hfin
    rw [hDdef] at h6
    nlinarith only [h6, hAψ1, hAψ2, hAf1, hψm0]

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

/-- `RInputsCore.sigmaFlat_rho_bounds` for the full Theorem R inputs. -/
theorem RInputs.sigmaFlat_rho_bounds {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    0 < T.sigmaFlat m ∧ 0 ≤ T.sigmaFlat (m - 1) ∧
    T.sigmaFlat (m - 1) = T.sigmaFlat m * T.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.rho m ^ (-(1 / 2 : ℝ)) ≤ 8.8e-6 * T.psi0 m ∧ 0 ≤ T.rho m ^ (-(1 / 2 : ℝ)) ∧
    T.sigmaFlat (m - 1) * (t - T.t m) ≤ 1.2066 ∧
    (m + 1 ≤ k → T.sigmaFlat (m - 1) * (t - T.t (m + 1)) ≤ 1.203 * T.rho m ^ (-(1 / 2 : ℝ))) :=
  H.toCore.sigmaFlat_rho_bounds H.durations.2.1 m hm1 hmk

/-- The coefficient `b` of a recipe of layer `1 ≤ m ≤ k` is continuous on `[T.tIn m, t]`. -/
private theorem RInputs.continuousOn_b {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) (R : RecipeKin κ (T.P m).M (T.bg m t)) :
    ContinuousOn R.b (Icc (T.tIn m) t) := by
  have hIcc : Icc (T.bg m t).tIn (T.bg m t).τ = Icc (T.tIn m) t := rfl
  have h := Layer.xiN_continuousOn_of_transported (T.bg m t) (H.wfAt m hm1 hmk).1 (T.P m).M R.Xt
    R.phase
  rw [hIcc] at h
  have hfun : R.b = fun s ↦ Layer.xiN R.Xt s 0 := rfl
  rw [hfun]; exact (PiLp.continuous_apply 2 _ 0).comp_continuousOn h

/-- The integral of the coefficient `a` of layer `m` from `T.t m` to `t` is small:
`σ ∫|a| ≤ 1.81e-4`. -/
theorem RInputs.sigma_integral_abs_a_le {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ)
    (hm1 : 1 ≤ m) (hmk : m ≤ k)
    (R : RecipeKin κ (T.P m).M (T.bg m t)) (hK : T.IsKinOn m t R)
    (hac : ContinuousOn R.a (Icc (T.tIn m) t)) :
    (T.bg m t).sigma κ * ∫ τ in (T.t m)..t, |R.a τ| ≤ 1.81e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.a τ|) MeasureTheory.volume (T.t m) t := by
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  obtain ⟨-, -, _, hσup, -⟩ := H.bg_aflat_sigma_bounds m hm1 hmk
  obtain ⟨-, hσ1, -, -, -, hlife, -⟩ := H.sigmaFlat_rho_bounds m hm1 hmk
  have hcoef := H.abs_kin_coef_le m hm1 hmk R hK
  obtain ⟨hI, h0, hii⟩ := RInputs.integral_abs_le_mul_of_abs_le R.a (T.tIn m) t (T.t m) t t
      5.5e-6 hac htin
      htm le_rfl le_rfl
    (fun τ hτ hτt ↦ (hcoef τ ⟨hτ.1, hτt⟩).2)
  refine ⟨?_, hii⟩
  calc (T.bg m t).sigma κ * ∫ τ in (T.t m)..t, |R.a τ| ≤
        (1.0000001 * T.sigmaFlat (m - 1)) * (5.5e-6 * (t - T.t m)) :=
        mul_le_mul hσup hI h0 (by positivity)
    _ = 1.0000001 * 5.5e-6 * (T.sigmaFlat (m - 1) * (t - T.t m)) := by ring
    _ ≤ 1.81e-4 := by nlinarith

/-- The integral of the coefficient `b` of the newest layer from `T.t k` to `t` is small:
`σ ∫|b| ≤ 5e-4`. -/
theorem RInputs.sigma_integral_abs_b_le_newest {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C)
    (R : RecipeKin κ (T.P k).M (T.bg k t)) (hK : T.IsKinOn k t R)
    :
    (T.bg k t).sigma κ * ∫ τ in (T.t k)..t, |R.b τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.b τ|) MeasureTheory.volume (T.t k) t := by
  have hbc : ContinuousOn R.b (Icc (T.tIn k) t) := H.continuousOn_b k H.hk le_rfl R
  have hk := H.hk
  obtain ⟨ht, hle, htk, _⟩ := H.prelim_aux_times
  have htin : T.tIn k ≤ T.t k := hle (k - 1) k (by omega) le_rfl
  obtain ⟨-, -, _, hσup, -⟩ := H.bg_aflat_sigma_bounds k hk le_rfl
  obtain ⟨hσk, _, hσrel, hx, hr0, -, -⟩ := H.sigmaFlat_rho_bounds k hk le_rfl
  obtain ⟨hψk0, _⟩ := H.prelim.1 k hk le_rfl
  have hcoef := H.abs_kin_coef_le k hk le_rfl R hK
  obtain ⟨-, -, -, -, hmain⟩ := H.prelim
  set ms := T.manStart (k + 1)
  have hms : T.t k < ms := by
    have := (isPartialRun_pins T₀ T k c βnext t H.run).2.2.2.1
    rw [← ht k le_rfl] at this
    exact this
  have hzero : ∀ τ ∈ Icc (T.t k) t, τ < t → τ ≤ ms → |R.b τ| ≤ 0 := by
    intro τ hτ hτt hτms
    obtain ⟨-, hwin, -⟩ := hmain τ ⟨hτ.1, hτt⟩
    have := (hcoef τ ⟨hτ.1, hτt⟩).1
    rw [hwin hτms, abs_zero, mul_zero] at this
    exact this
  have hσ'B : (T.bg k t).sigma κ ≤ 1.0000001 * (T.sigmaFlat k * T.rho k ^ (-(1 / 2 : ℝ))) := by
    rw [← hσrel]; exact hσup
  rcases lt_or_ge t ms with htms | htms
  · obtain ⟨hI, h0, hii⟩ :=
      RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn k) t (T.t k) t t 0 hbc htin htk le_rfl le_rfl
      (fun τ hτ hτt ↦ hzero τ hτ hτt (hτ.2.trans htms.le))
    refine ⟨?_, hii⟩
    have : ∫ τ in (T.t k)..t, |R.b τ| = 0 := le_antisymm (by linarith) h0
    rw [this, mul_zero]; norm_num
  · obtain ⟨-, -, -, hD, -, -⟩ := H.durations
    obtain ⟨-, -, hψ1pos, -⟩ := hD htms
    set B1 := 6.45 / T.psi0 k * (1.35 * T.psi0 (k + 1)) with hB1
    obtain ⟨hI1, h01, hii1⟩ :=
      RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn k) t (T.t k) ms t 0 hbc htin hms.le htms htms
      (fun τ hτ hτt ↦ hzero τ ⟨hτ.1, hτ.2.trans htms⟩ hτt hτ.2)
    obtain ⟨hI2, h02, hii2⟩ :=
      RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn k) t ms t t B1 hbc
        (htin.trans hms.le) htms le_rfl
      le_rfl (fun τ hτ hτt ↦ by
        have h1 := (hcoef τ ⟨hms.le.trans hτ.1, hτt⟩).1
        have h2 := (H.cls.excursion τ ⟨hms.le.trans hτ.1, hτ.2⟩).2 hτ.1
        rw [hB1]
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
    have hsplit : ∫ τ in (T.t k)..t, |R.b τ| = (∫ τ in (T.t k)..ms, |R.b τ|) +
        ∫ τ in ms..t, |R.b τ| :=
      (intervalIntegral.integral_add_adjacent_intervals hii1 hii2).symm
    refine ⟨?_, hii1.trans hii2⟩
    rw [hsplit]
    have hlen : T.psi0 (k + 1) * T.sigmaFlat k * (t - ms) ≤ 3.8 := by
      have := H.cls.elapsed.2 htms; nlinarith
    have hrψ : T.rho k ^ (-(1 / 2 : ℝ)) / T.psi0 k ≤ 8.8e-6 := by
      rw [div_le_iff₀ hψk0]; exact hx
    have hint : (∫ τ in (T.t k)..ms, |R.b τ|) + ∫ τ in ms..t, |R.b τ| ≤ B1 * (t - ms) := by
      nlinarith
    have hint0 : 0 ≤ (∫ τ in (T.t k)..ms, |R.b τ|) + ∫ τ in ms..t, |R.b τ| := by linarith
    calc (T.bg k t).sigma κ * ((∫ τ in (T.t k)..ms, |R.b τ|) + ∫ τ in ms..t, |R.b τ|)
        ≤ (1.0000001 * (T.sigmaFlat k * T.rho k ^ (-(1 / 2 : ℝ)))) * (B1 * (t - ms)) :=
          mul_le_mul hσ'B hint hint0 (by positivity)
      _ = 1.0000001 * 6.45 * 1.35 * (T.rho k ^ (-(1 / 2 : ℝ)) / T.psi0 k) *
            (T.psi0 (k + 1) * T.sigmaFlat k * (t - ms)) := by ring
      _ ≤ 1.0000001 * 6.45 * 1.35 * 8.8e-6 * 3.8 := by
          have h1 : 0 ≤ T.psi0 (k + 1) * T.sigmaFlat k * (t - ms) := by positivity
          calc _ ≤ 1.0000001 * 6.45 * 1.35 * 8.8e-6 * (T.psi0 (k + 1) * T.sigmaFlat k * (t - ms)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrψ (by norm_num)) h1
            _ ≤ _ := mul_le_mul_of_nonneg_left hlen (by norm_num)
      _ ≤ 5e-4 := by norm_num

/-- The integral of the coefficient `b` of an older layer `m < k` from `T.t m` to `t` is small:
`σ ∫|b| ≤ 5e-4`. -/
theorem RInputs.sigma_integral_abs_b_le_older {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hm2 : m + 1 ≤ k)
    (R : RecipeKin κ (T.P m).M (T.bg m t)) (hK : T.IsKinOn m t R)
    :
    (T.bg m t).sigma κ * ∫ τ in (T.t m)..t, |R.b τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.b τ|) MeasureTheory.volume (T.t m) t := by
  have hbc : ContinuousOn R.b (Icc (T.tIn m) t) := H.continuousOn_b m hm1 (by omega) R
  have hSR := H.state.1
  have hmk : m ≤ k := by omega
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm1 : T.t (m + 1) ≤ t := (hle (m + 1) k hm2 le_rfl).trans htk
  obtain ⟨-, -, _, hσup, -⟩ := H.bg_aflat_sigma_bounds m hm1 hmk
  obtain ⟨hσm, hσ1, hσrel, hx, hr0, -, htail⟩ := H.sigmaFlat_rho_bounds m hm1 hmk
  obtain ⟨hE, hF, hdec, htails, _⟩ := H.prelim
  obtain ⟨hψm0, hψm1⟩ := hE m hm1 hmk
  obtain ⟨hψ10, hψ11⟩ := hE (m + 1) (by omega) hm2
  have hcoef := H.abs_kin_coef_le m hm1 hmk R hK
  set ms := T.manStart (m + 1)
  obtain ⟨hms1, hms2⟩ := hSR.man_mem (m + 1) (by omega) hm2
  simp only [Nat.add_sub_cancel] at hms1
  have hLT := hSR.lever_tilt m hm2
  have habd : ∀ τ, T.t (m + 1) ≤ τ → τ < t → |T.tauTilt m τ| ≤ 0.3121 * T.psi0 (m + 1) := by
    intro τ h1 h2
    rcases lt_or_ge τ (T.t k) with hτk | hτk
    · obtain ⟨hidx, -, hpast, hfanP⟩ := H.past
      obtain ⟨j, hj1, hj2, hsj⟩ := hidx (m + 1) τ hm2 ⟨h1, hτk⟩
      obtain ⟨-, hτj, hang, hlow⟩ := hfanP j hj2 τ hsj
      obtain ⟨-, -, hsum⟩ := hang m (by omega)
      have hpos : 0 ≤ T.tauTilt m τ := by
        have := hlow m (by omega); have := (hE j (by omega) (by omega)).1; nlinarith
      rw [abs_of_nonneg hpos, hsum]
      have hτj' := (abs_le.1 hτj).2
      have hδ : ∑ l ∈ Finset.Ico m j, T.delta l τ ≤ 0.3111 * ∑ l ∈ Finset.Ico m j,
          T.psi0 (l + 1) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun l hl ↦ ?_
        obtain ⟨_, hl2⟩ := Finset.mem_Ico.1 hl
        exact (hpast l (by omega) τ
            ⟨(hle (l + 1) j (by omega) (by omega)).trans hsj.1, hτk.le⟩).2.2.2.2.2
      have hsub : ∑ l ∈ Finset.Ico m j, T.psi0 (l + 1) ≤ ∑ l ∈ Finset.Ico m k, T.psi0 (l + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico le_rfl (by omega))
          (fun l hl _ ↦ (hE (l + 1) (by omega) (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le)
      have ht1 := htails m hm2
      have hj3 : T.psi0 (j + 1) ≤ 4.9e-4 * T.psi0 (m + 1) := by
        have := hF j (by omega) hj2
        have := hdec (m + 1) j (by omega) hj1 (by omega)
        nlinarith [(hE j (by omega) (by omega)).1]
      nlinarith
    · obtain ⟨-, htu, htl, -, -⟩ := H.prelim_aux_carried τ ⟨hτk, h2⟩ m hm2
      rw [abs_of_nonneg (htl hm1)]; nlinarith
  set B1 := 6.45 / T.psi0 m * (1.35 * T.psi0 (m + 1)) with hB1
  set B2 := 6.45 / T.psi0 m * (0.3121 * T.psi0 (m + 1)) with hB2
  obtain ⟨hI1, h01, hii1⟩ :=
    RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn m) t (T.t m) ms t 0 hbc htin hms1.le
    (hms2.le.trans htm1) (hms2.le.trans htm1) (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨hτ.1, hτt⟩).1
      rw [(hLT τ ⟨hτ.1, hτ.2.trans hms2.le⟩).1 hτ.2, abs_zero, mul_zero] at h1
      exact h1)
  obtain ⟨hI2, h02, hii2⟩ :=
    RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn m) t ms (T.t (m + 1)) t B1 hbc
      (htin.trans hms1.le)
    hms2.le htm1 htm1 (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨hms1.le.trans hτ.1, hτt⟩).1
      have h2 := (hLT τ ⟨hms1.le.trans hτ.1, hτ.2⟩).2 hτ.1
      rw [hB1]; exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity)))
  obtain ⟨hI3, h03, hii3⟩ :=
    RInputs.integral_abs_le_mul_of_abs_le R.b (T.tIn m) t (T.t (m + 1)) t t B2 hbc
    (htin.trans (hms1.le.trans hms2.le)) htm1 le_rfl le_rfl (fun τ hτ hτt ↦ by
      have h1 := (hcoef τ ⟨(hms1.le.trans hms2.le).trans hτ.1, hτt⟩).1
      rw [hB2]; exact h1.trans (mul_le_mul_of_nonneg_left (habd τ hτ.1 hτt) (by positivity)))
  have hsplit : ∫ τ in (T.t m)..t, |R.b τ| =
      (∫ τ in (T.t m)..ms, |R.b τ|) + (∫ τ in ms..(T.t (m + 1)), |R.b τ|) +
        ∫ τ in (T.t (m + 1))..t, |R.b τ| := by
    rw [intervalIntegral.integral_add_adjacent_intervals hii1 hii2,
      intervalIntegral.integral_add_adjacent_intervals (hii1.trans hii2) hii3]
  refine ⟨?_, (hii1.trans hii2).trans hii3⟩
  rw [hsplit]
  have hlen2 : T.psi0 (m + 1) * T.sigmaFlat m * (T.t (m + 1) - ms) ≤ 3.8 := by
    have h := hSR.man_dur m hm1 hm2
    have hp : 0 < T.psi0 (m + 1) * T.sigmaFlat m := mul_pos hψ10 hσm
    rw [le_div_iff₀ hp] at h; linarith
  have hlen3 := htail hm2
  have hrψ : T.rho m ^ (-(1 / 2 : ℝ)) / T.psi0 m ≤ 8.8e-6 := by rw [div_le_iff₀ hψm0]; exact hx
  have hσ'B : (T.bg m t).sigma κ ≤ 1.0000001 * (T.sigmaFlat m * T.rho m ^ (-(1 / 2 : ℝ))) := by
    rw [← hσrel]; exact hσup
  have hP2 : (T.bg m t).sigma κ * ∫ τ in ms..(T.t (m + 1)), |R.b τ| ≤
      1.0000001 * 6.45 * 1.35 * 8.8e-6 * 3.8 := by
    calc (T.bg m t).sigma κ * ∫ τ in ms..(T.t (m + 1)), |R.b τ|
        ≤ (1.0000001 * (T.sigmaFlat m * T.rho m ^ (-(1 / 2 : ℝ)))) * (B1 * (T.t (m + 1) - ms)) :=
          mul_le_mul hσ'B hI2 h02 (by positivity)
      _ = 1.0000001 * 6.45 * 1.35 * (T.rho m ^ (-(1 / 2 : ℝ)) / T.psi0 m) *
            (T.psi0 (m + 1) * T.sigmaFlat m * (T.t (m + 1) - ms)) := by rw [hB1]; field_simp
      _ ≤ 1.0000001 * 6.45 * 1.35 * 8.8e-6 * 3.8 := by
          have h1 : 0 ≤ T.psi0 (m + 1) * T.sigmaFlat m * (T.t (m + 1) - ms) :=
            mul_nonneg (mul_nonneg hψ10.le hσm.le) (by linarith)
          calc _ ≤ 1.0000001 * 6.45 * 1.35 * 8.8e-6 *
                (T.psi0 (m + 1) * T.sigmaFlat m * (T.t (m + 1) - ms)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrψ (by norm_num)) h1
            _ ≤ _ := mul_le_mul_of_nonneg_left hlen2 (by norm_num)
  have hP3 : (T.bg m t).sigma κ * ∫ τ in (T.t (m + 1))..t, |R.b τ| ≤
      1.0000001 * 6.45 * 0.3121 * 0.0069 * 1.203 * 8.8e-6 := by
    have hσ'' : (T.bg m t).sigma κ ≤ 1.0000001 * T.sigmaFlat (m - 1) := hσup
    calc (T.bg m t).sigma κ * ∫ τ in (T.t (m + 1))..t, |R.b τ|
        ≤ (1.0000001 * T.sigmaFlat (m - 1)) * (B2 * (t - T.t (m + 1))) :=
          mul_le_mul hσ'' hI3 h03 (by positivity)
      _ = 1.0000001 * 6.45 * 0.3121 * T.psi0 (m + 1) *
          ((T.sigmaFlat (m - 1) * (t - T.t (m + 1))) / T.psi0 m) := by
          ring
      _ ≤ 1.0000001 * 6.45 * 0.3121 * 0.0069 * (1.203 * 8.8e-6) := by
          have h1 : (T.sigmaFlat (m - 1) * (t - T.t (m + 1))) / T.psi0 m ≤ 1.203 * 8.8e-6 := by
            rw [div_le_iff₀ hψm0]
            calc T.sigmaFlat (m - 1) * (t - T.t (m + 1)) ≤ 1.203 * T.rho m ^ (-(1 / 2 : ℝ)) := hlen3
              _ ≤ 1.203 * (8.8e-6 * T.psi0 m) := mul_le_mul_of_nonneg_left hx (by norm_num)
              _ = _ := by ring
          have h2 : 0 ≤ (T.sigmaFlat (m - 1) * (t - T.t (m + 1))) / T.psi0 m :=
            div_nonneg (mul_nonneg hσ1 (by linarith)) hψm0.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hψ11 (by norm_num)) h1 h2 (by norm_num)
      _ = _ := by ring
  have hP1 : (T.bg m t).sigma κ * ∫ τ in (T.t m)..ms, |R.b τ| ≤ 0 := by
    have : ∫ τ in (T.t m)..ms, |R.b τ| = 0 := le_antisymm (by linarith) h01
    rw [this, mul_zero]
  have : (T.bg m t).sigma κ * ((∫ τ in (T.t m)..ms, |R.b τ|) + (∫ τ in ms..(T.t (m + 1)), |R.b τ|) +
      ∫ τ in (T.t (m + 1))..t, |R.b τ|) = (T.bg m t).sigma κ * (∫ τ in (T.t m)..ms, |R.b τ|) +
      (T.bg m t).sigma κ * (∫ τ in ms..(T.t (m + 1)), |R.b τ|) + (T.bg m t).sigma κ *
        ∫ τ in (T.t (m + 1))..t, |R.b τ| := by
    linarith
  rw [this]
  linarith

/-- Hypothesis H1 of Lemma 6.5 holds. Under the Theorem R inputs, every layer `1 ≤ m ≤ k` realised
by a recipe satisfies `T.H1m m (1.05 C m) t`. -/
theorem RInputs.h1m_of_isKinOn {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ m, 1 ≤ m → m ≤ k → ∀ R : RecipeKin κ (T.P m).M (T.bg m t), T.IsKinOn m t R →
      (T.bg m t).sigma κ * (∫ τ in (T.t m)..t, |R.b τ|) ≤ 5e-4 ∧
      (T.bg m t).sigma κ * (∫ τ in (T.t m)..t, R.a τ) ≤ 1.81e-4 ∧
      T.H1m m (1.05 * C m) t := by
  intro m hm1 hmk R hK
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  obtain ⟨hA4lo, -, hσ0, _, _⟩ := H.bg_aflat_sigma_bounds m hm1 hmk
  have hA4 : 0 < T.Aflat4 m :=
    lt_of_lt_of_le (by nlinarith [hSR.Aflat_pos (m - 1) (by omega)]) hA4lo
  obtain ⟨R', _, hwf, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm1 hmk
  obtain ⟨_, -, hac, hbc, -⟩ := amp_ode T m hm1 hκ hA4 t R hK hwf
  have hkb : (T.bg m t).sigma κ * ∫ τ in (T.t m)..t, |R.b τ| ≤ 5e-4 ∧
      IntervalIntegrable (fun τ ↦ |R.b τ|) MeasureTheory.volume (T.t m) t := by
    rcases Nat.lt_or_ge m k with hmk' | hmk'
    · exact H.sigma_integral_abs_b_le_older m hm1 hmk' R hK
    · have : m = k := le_antisymm hmk hmk'
      subst this
      exact H.sigma_integral_abs_b_le_newest R hK
  obtain ⟨hk1, hib⟩ := hkb
  obtain ⟨hk2, hia⟩ := H.sigma_integral_abs_a_le m hm1 hmk R hK hac
  have hib0 : ∀ p q, T.t m ≤ p → p ≤ q → q ≤ t → 0 ≤ ∫ τ in p..q, |R.b τ| ∧
      ∫ τ in p..q, |R.b τ| ≤ ∫ τ in (T.t m)..t, |R.b τ| := fun p q h1 h2 h3 ↦
    ⟨intervalIntegral.integral_nonneg h2 (fun τ _ ↦ abs_nonneg _),
      intervalIntegral.integral_mono_interval h1 h2 h3
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hib⟩
  have hia0 : ∀ p q, T.t m ≤ p → p ≤ q → q ≤ t → 0 ≤ ∫ τ in p..q, |R.a τ| ∧
      ∫ τ in p..q, |R.a τ| ≤ ∫ τ in (T.t m)..t, |R.a τ| := fun p q h1 h2 h3 ↦
    ⟨intervalIntegral.integral_nonneg h2 (fun τ _ ↦ abs_nonneg _),
      intervalIntegral.integral_mono_interval h1 h2 h3
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) hia⟩
  refine ⟨hk1, ?_, ?_⟩
  · have hmono : ∫ τ in (T.t m)..t, R.a τ ≤ ∫ τ in (T.t m)..t, |R.a τ| :=
      intervalIntegral.integral_mono_on htm
        ((hac.mono (Icc_subset_Icc_left htin)).intervalIntegrable_of_Icc htm)
        hia (fun τ _ ↦ le_abs_self _)
    exact (mul_le_mul_of_nonneg_left hmono hσ0).trans hk2
  · have hprop := R.prop
    have hgen : ContinuousOn (fun u ↦ (T.bg m t).sigma κ • ampGen (R.a u) (R.b u))
        (Icc (T.tIn m) t) := by
      have h1 : ContinuousOn (fun u ↦ ampGen (R.a u) (R.b u)) (Icc (T.tIn m) t) := by
        unfold ampGen
        apply ContinuousOn.add
        · exact ((ContinuousLinearMap.smulRightL ℝ R2 R2
              (EuclideanSpace.proj (1 : Fin 2))).continuous.comp_continuousOn
            (hac.smul continuousOn_const))
        · exact ((ContinuousLinearMap.smulRightL ℝ R2 R2
              (EuclideanSpace.proj (0 : Fin 2))).continuous.comp_continuousOn
            (hbc.smul continuousOn_const))
      exact h1.const_smul ((T.bg m t).sigma κ)
    have hnorm : ∀ p q, T.t m ≤ p → p ≤ q → q ≤ t → ‖T.Rhat m q p‖ ≤ 1.0014 := by
      intro p q h1 h2 h3
      have hpJ : p ∈ Icc (T.tIn m) t := ⟨htin.trans h1, h2.trans h3⟩
      have hqJ : q ∈ Icc (T.tIn m) t := ⟨htin.trans (h1.trans h2), h3⟩
      obtain ⟨_, hbm⟩ := hib0 p q h1 h2 h3
      obtain ⟨_, ham⟩ := hia0 p q h1 h2 h3
      have hk1' : (T.bg m t).sigma κ * ∫ τ in p..q, |R.b τ| ≤ 5e-4 :=
        (mul_le_mul_of_nonneg_left hbm hσ0).trans hk1
      have hk2' : (T.bg m t).sigma κ * ∫ τ in p..q, |R.a τ| ≤ 1.81e-4 :=
        (mul_le_mul_of_nonneg_left ham hσ0).trans hk2
      have hN := RInputs.norm_propagator_ampGen_le R.a R.b ((T.bg m t).sigma κ) (T.tIn m) t hσ0 hac
          hbc R.Rhat hprop
        p hpJ q hqJ h2 5e-4 1.81e-4 hk1' hk2' (by norm_num)
      rw [← hK.Rhat_eq p hpJ q hqJ]
      refine hN.trans ?_
      norm_num
    obtain ⟨R'', hK'', hamp, -⟩ := H.state.2.kin m hm1 hmk
    have hg_past : ∀ u ∈ Icc (T.tIn m) (T.t m), 0 ≤ T.growth m u := by
      intro u hu
      have huk : u ∈ Icc (T.tIn m) (T.t k) := ⟨hu.1, hu.2.trans (hle m k hmk le_rfl)⟩
      have h1 := (hamp u huk).1
      have heq : T.growth m u = R''.growth u := by
        unfold Tower.TowerData.growth RecipeKin.growth
        rw [← hK''.Rhat_eq (T.tIn m) ⟨le_rfl, hle (m-1) k (by omega) (by omega)⟩ u huk]; rfl
      rw [heq]; exact h1
    have hsign := theta_sign T m t (C m) (fun _ ↦ hA4) (fun _ ↦ ⟨R, hK, hwf⟩)
        (fun _ ↦ H.H1own m hm1 hmk)
      (fun _ ↦ hSR.ramp_end m hm1 hmk) htm (fun u hu ↦ (H.feed m hmk u hu).2.1 |> fun h ↦ by
        intro h0; rw [h0, abs_zero, zero_div] at h; linarith [Real.exp_pos (-(1e-8 * (1 + 1e-5)))])
    have hΘG : ∀ u ∈ Icc (T.t m) t, |T.Theta m u| = (T.P m).thetaSeed * T.growth m u ∧
        0 < T.growth m u := by
      intro u hu
      obtain ⟨-, hgr⟩ := hsign u hu
      obtain ⟨hgpos, hramp⟩ := hgr hm1
      refine ⟨?_, hgpos⟩
      have hseed : 0 < (T.P m).thetaSeed := by
        unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
      unfold Tower.TowerData.Theta Tower.TowerData.sgnAmp
      rw [ite_eq_right (by omega), hramp]
      rw [abs_mul, abs_neg, abs_one, one_mul, one_mul, abs_mul, abs_of_pos hseed, abs_of_pos hgpos]
    have hratio : ∀ u ∈ Icc (T.t m) t, T.growth m (T.t m) ≤
        Real.exp (1e-8 * (1 + 1e-5)) * T.growth m u ∧
        T.growth m u ≤ Real.exp (1e-8 * (1 + 1e-5)) * T.growth m (T.t m) := by
      intro u hu
      obtain ⟨-, hlo, hhi⟩ := H.feed m hmk u hu
      obtain ⟨hΘu, hgu⟩ := hΘG u hu
      obtain ⟨hΘ0, hg0⟩ := hΘG (T.t m) ⟨le_rfl, htm⟩
      have hseed : 0 < (T.P m).thetaSeed := by
        unfold LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (Real.exp_pos _) _
      rw [hΘu, hΘ0, mul_div_mul_left _ _ hseed.ne'] at hlo hhi
      rw [le_div_iff₀ hg0] at hlo
      rw [div_le_iff₀ hg0] at hhi
      constructor
      · have := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (1e-8 * (1 + 1e-5))).le
        rw [← mul_assoc, ← Real.exp_add, show (1e-8 * (1 + 1e-5) : ℝ) +
            -(1e-8 * (1 + 1e-5)) = 0 by ring,
          Real.exp_zero, one_mul] at this
        exact this
      · exact hhi
    have heB : Real.exp (1e-8 * (1 + 1e-5)) ≤ 1.0001 := by cega
    have hC1 : 1 ≤ C m := by
      have h := H.H1own m hm1 hmk (T.tIn m) ⟨le_rfl, htin⟩ (T.tIn m) ⟨le_rfl, htin⟩
      have hinit : T.Rhat m (T.tIn m) (T.tIn m) = ContinuousLinearMap.id ℝ R2 := by
        rw [← hK.Rhat_eq (T.tIn m) ⟨le_rfl, htin.trans htm⟩ (T.tIn m) ⟨le_rfl, htin.trans htm⟩]
        exact hprop.init (T.tIn m) ⟨le_rfl, htin.trans htm⟩
      have hg1 : T.growth m (T.tIn m) = 1 := by
        unfold Tower.TowerData.growth; rw [hinit]; simp [e]
      rw [hinit, hg1, mul_one, mul_one, ContinuousLinearMap.norm_id] at h
      exact h
    intro s hs u hu
    rcases le_or_gt u (T.t m) with hum | hum
    · have h := H.H1own m hm1 hmk s ⟨hs.1, hu.1.trans hum⟩ u ⟨hu.1, hum⟩
      have hg := hg_past u ⟨hs.1.trans hu.1, hum⟩
      nlinarith [hC1]
    · rcases le_or_gt s (T.t m) with hsm | hsm
      · have hsJ : s ∈ Icc (T.tIn m) t := ⟨hs.1, hs.2⟩
        have hmJ : T.t m ∈ Icc (T.tIn m) t := ⟨htin, htm⟩
        have huJ : u ∈ Icc (T.tIn m) t := ⟨hs.1.trans hu.1, hu.2⟩
        have hcoc := linPropagator_cocycle (fun u ↦ (T.bg m t).sigma κ • ampGen (R.a u) (R.b u))
          (T.tIn m) t hgen R.Rhat hprop s hsJ (T.t m) hmJ u huJ
        rw [hK.Rhat_eq s hsJ (T.t m) hmJ, hK.Rhat_eq (T.t m) hmJ u huJ,
            hK.Rhat_eq s hsJ u huJ] at hcoc
        have hn1 : ‖T.Rhat m u s‖ ≤ ‖T.Rhat m u (T.t m)‖ * ‖T.Rhat m (T.t m) s‖ := by
          rw [← hcoc]; exact ContinuousLinearMap.opNorm_comp_le _ _
        have hn2 := hnorm (T.t m) u le_rfl hum.le hu.2
        have h1 := H.H1own m hm1 hmk s ⟨hs.1, hsm⟩ (T.t m) ⟨hsm, le_rfl⟩
        have hgs := hg_past s ⟨hs.1, hsm⟩
        obtain ⟨hr1, -⟩ := hratio u ⟨hum.le, hu.2⟩
        have hgu := (hΘG u ⟨hum.le, hu.2⟩).2
        calc ‖T.Rhat m u s‖ * T.growth m s ≤ (‖T.Rhat m u (T.t m)‖ * ‖T.Rhat m (T.t m) s‖) *
              T.growth m s :=
              mul_le_mul_of_nonneg_right hn1 hgs
          _ ≤ (1.0014 * ‖T.Rhat m (T.t m) s‖) * T.growth m s :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _)) hgs
          _ = 1.0014 * (‖T.Rhat m (T.t m) s‖ * T.growth m s) := by ring
          _ ≤ 1.0014 * (C m * T.growth m (T.t m)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
          _ ≤ 1.0014 * (C m * (Real.exp (1e-8 * (1 + 1e-5)) * T.growth m u)) := by
              gcongr
          _ ≤ 1.0014 * (C m * (1.0001 * T.growth m u)) := by gcongr
          _ ≤ 1.05 * C m * T.growth m u := by nlinarith [mul_pos (by linarith : (0 : ℝ) < C m) hgu]
      · have hn := hnorm s u hsm.le hu.1 hu.2
        obtain ⟨-, hr2⟩ := hratio s ⟨hsm.le, hs.2⟩
        obtain ⟨hr1, -⟩ := hratio u ⟨hsm.le.trans hu.1, hu.2⟩
        have hgu := (hΘG u ⟨hsm.le.trans hu.1, hu.2⟩).2
        have hgs := (hΘG s ⟨hsm.le, hs.2⟩).2
        calc ‖T.Rhat m u s‖ * T.growth m s ≤
              1.0014 * T.growth m s := mul_le_mul_of_nonneg_right hn hgs.le
          _ ≤ 1.0014 * (Real.exp (1e-8 * (1 + 1e-5)) *
              (Real.exp (1e-8 * (1 + 1e-5)) * T.growth m u)) := by
              gcongr; exact hr2.trans (mul_le_mul_of_nonneg_left hr1 (Real.exp_pos _).le)
          _ ≤ 1.0014 * (1.0001 * (1.0001 * T.growth m u)) := by gcongr
          _ ≤ 1.05 * C m * T.growth m u := by
            nlinarith [mul_pos (by linarith : (0 : ℝ) < C m) hgu, hgu]

end TowerData
end TowerEstimates
end BoussinesqBlowup
