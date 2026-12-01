/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.ReducedSystem.Dressed.Parking
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import BoussinesqBlowup.Tower.Gluing.Prefixes

/-!
# Theorem K: the infinite tower

The declarations of this module that the libraries `AffineCore` and `EulerBlowup` use:

* `glue_pins`: Two towers that agree up to stage `K` have the same stirrer, wave vectors,
  amplitudes, gradient sizes, angles, clocks and rates for every layer and time up to `t K`.
* `stageCond_transport`: The stage conditions of a stage pass to every tower that agrees one stage
  further.
* `stageDrive_transport`: The drive records of a stage pass to every tower that agrees one stage
  further.
* `slotbox_transport`: The bounds on the realised dressing errors pass to every tower that agrees
  one stage further.
* `dress_transport`: A dressed reduced equation solved by one tower is solved by every tower that
  agrees with it one stage further.
* `propN_aux_sum`: When each flat value is at least `1e10` times the previous one, the older flat
  values sum to at most `2e-10 Aflat j'`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff
namespace BoussinesqBlowup
namespace Tower
open Layer

/-- Two towers that agree up to stage `K` have the same stirrer, wave vectors, amplitudes, gradient
sizes, angles, clocks and rates for every layer and time up to `t K`. -/
theorem glue_pins {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (K : ℕ)
    (h : S.AgreesUpTo T K) (hmono : StrictMonoOn S.t {i | i ≤ K}) (h0 : 0 ≤ S.t 0) :
    (∀ t', t' ≤ S.t K → T.ψ t' = S.ψ t' ∧ deriv T.ψ t' = deriv S.ψ t') ∧
    (∀ m, m ≤ K → ∀ t', t' ≤ S.t K →
      T.xiN m t' = S.xiN m t' ∧ T.xi m t' = S.xi m t' ∧ T.growth m t' = S.growth m t' ∧
      T.whatD m t' = S.whatD m t' ∧ T.Theta m t' = S.Theta m t' ∧ T.Omega m t' = S.Omega m t' ∧
      T.Agrad m t' = S.Agrad m t' ∧ T.zc m t' = S.zc m t' ∧ T.tauTilt m t' = S.tauTilt m t') ∧
    (∀ m, m + 1 ≤ K → T.sigmaS2 m = S.sigmaS2 m ∧
      ∀ t', t' ≤ S.t K → T.clock m t' = S.clock m t' ∧ T.delta m t' = S.delta m t') ∧
    (∀ m, m ≤ K + 1 → S.tIn m ≤ S.t K → ∀ τ', τ' ≤ S.t K → T.bg m τ' = S.bg m τ') ∧
    (∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Strue m t' = S.Strue m t') ∧
    (∀ k, k + 1 ≤ K → (∀ t', t' ≤ S.t K → T.childC k t' = S.childC k t') ∧
      (S.manStart (k + 1) ≤ S.t K → T.varpiS k = S.varpiS k ∧ (∀ s, T.ofSlow k s = S.ofSlow k s) ∧
        ∀ t', T.slow k t' = S.slow k t')) := by
  have htle : ∀ i, i ≤ K → S.t i ≤ S.t K := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  obtain ⟨hsc, -, -, hb⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T K h hmono
  have hψ : ∀ t', t' ≤ S.t K → T.ψ t' = S.ψ t' := h.control
  have hder : ∀ t', t' ≤ S.t K → deriv T.ψ t' = deriv S.ψ t' := by
    intro s hs
    rcases eq_or_lt_of_le hs with h' | h'
    · rw [h']; exact h.control_deriv
    · apply Filter.EventuallyEq.deriv_eq
      filter_upwards [Iio_mem_nhds h'] with u hu
      exact h.control u (le_of_lt hu)
  have hP : ∀ m, m ≤ K → T.P m = S.P m := fun m hm ↦ (h.params m hm).1
  have hN : ∀ m, m ≤ K → T.N m = S.N m := fun m hm ↦ (hsc m hm).2.2.2.1
  have ht : ∀ m, m ≤ K → T.t m = S.t m := fun m hm ↦ (h.times m hm).1
  have hms : ∀ m, m ≤ K → T.manStart m = S.manStart m := fun m hm ↦ (h.times m hm).2
  have hpsi0 : ∀ m, m ≤ K → T.psi0 m = S.psi0 m := fun m hm ↦ (hsc m hm).2.2.2.2.2.2.2.2
  have htIn : ∀ m, m ≤ K + 1 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ K → S.tIn m ≤ S.t K := fun m hm ↦ by
    unfold TowerData.tIn; exact htle (m - 1) (by omega)
  have hxiN : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.xiN m t' = S.xiN m t' := by
    intro m hm t' ht'
    unfold TowerData.xiN
    by_cases hm0 : m = 0
    · simp only [hm0, ite_true]; rw [hψ t' ht']
    · simp only [hm0, ite_false]; rw [(h.fields m hm t' ht').2.2.2]
  have hxi : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.xi m t' = S.xi m t' := by
    intro m hm t' ht'; unfold TowerData.xi; rw [hN m hm, hxiN m hm t' ht']
  have hR0 : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Rhat m t' (T.tIn m) = S.Rhat m t' (S.tIn m) := by
    intro m hm t' ht'
    rw [htIn m (by omega)]
    exact (h.kin m hm (S.tIn m) (htInle m hm) t' ht').2
  have hgrowth : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.growth m t' = S.growth m t' := by
    intro m hm t' ht'; unfold TowerData.growth; rw [hR0 m hm t' ht']
  have hwhatD : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.whatD m t' = S.whatD m t' := by
    intro m hm t' ht'; unfold TowerData.whatD; rw [hR0 m hm t' ht']
  have hramp : ∀ m, m ≤ K → ∀ t', T.ramp m t' = S.ramp m t' := by
    intro m hm t'; unfold TowerData.ramp; rw [hN (m - 1) (by omega), htIn m (by omega)]
  have hTheta : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Theta m t' = S.Theta m t' := by
    intro m hm t' ht'; unfold TowerData.Theta
    rw [hb, hP m hm, hramp m hm t', hgrowth m hm t' ht']
  have hbg : ∀ m, m ≤ K + 1 → S.tIn m ≤ S.t K → ∀ τ', τ' ≤ S.t K → T.bg m τ' = S.bg m τ' :=
    fun m hm hin τ' hτ ↦ bg_eq_of_agrees S T K h m hm hin τ' hτ
  have hOm0 : ∀ t', t' ≤ S.t K → T.Om0 t' = S.Om0 t' := by
    intro t' ht'
    unfold TowerData.Om0
    rw [hb]
    congr 1
    apply intervalIntegral.integral_congr
    intro τ hτ
    change Real.sin (T.ψ τ) = Real.sin (S.ψ τ)
    rw [hψ τ ?_]
    rcases le_total 0 t' with h0t | h0t
    · rw [uIcc_of_le h0t] at hτ; exact hτ.2.trans ht'
    · rw [uIcc_of_ge h0t] at hτ; exact hτ.2.trans (h0.trans (htle 0 (Nat.zero_le _)))
  have hOmega : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Omega m t' = S.Omega m t' := by
    intro m hm t' ht'; unfold TowerData.Omega
    by_cases hm0 : m = 0
    · simp only [hm0, ite_true]; exact hOm0 t' ht'
    · simp only [hm0, ite_false]
      unfold TowerData.nu TowerData.Aflat4 TowerData.Glt
      rw [hN m hm, htIn m (by omega), hbg m (by omega) (htInle m hm) _ (htInle m hm),
          hramp m hm t', hP m hm,
        hwhatD m hm t' ht']
  have hAgrad : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Agrad m t' = S.Agrad m t' := by
    intro m hm t' ht'; unfold TowerData.Agrad; rw [hTheta m hm t' ht', hxi m hm t' ht']
  have hzc : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.zc m t' = S.zc m t' := by
    intro m hm t' ht'; unfold TowerData.zc; rw [hxiN m hm t' ht']
  have htau : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.tauTilt m t' = S.tauTilt m t' := by
    intro m hm t' ht'; unfold TowerData.tauTilt; rw [hzc m hm t' ht']
  have hS2 : ∀ m, m + 1 ≤ K → T.sigmaS2 m = S.sigmaS2 m := by
    intro m hm
    unfold TowerData.sigmaS2
    rw [ht (m + 1) hm, hAgrad m (by omega) _ (htle (m + 1) hm)]
  have hStrue : ∀ m, m ≤ K → ∀ t', t' ≤ S.t K → T.Strue m t' = S.Strue m t' := by
    intro m hm t' ht'; unfold TowerData.Strue TowerData.Dlt
    rw [hxiN m hm t' ht', hder t' ht', hbg m (by omega) (htInle m hm) t' ht']
  refine ⟨fun t' ht' ↦ ⟨hψ t' ht', hder t' ht'⟩, fun m hm t' ht' ↦
      ⟨hxiN m hm t' ht', hxi m hm t' ht',
    hgrowth m hm t' ht', hwhatD m hm t' ht', hTheta m hm t' ht', hOmega m hm t' ht',
      hAgrad m hm t' ht',
    hzc m hm t' ht', htau m hm t' ht'⟩, fun m hm ↦ ⟨hS2 m hm, fun t' ht' ↦ ⟨?_, ?_⟩⟩, hbg, hStrue,
    fun k hk ↦ ⟨fun t' ht' ↦ ?_, fun hle ↦ ?_⟩⟩
  · unfold TowerData.clock; rw [hOmega m (by omega) t' ht', hS2 m hm]
  · unfold TowerData.delta; rw [hzc m (by omega) t' ht', hzc (m + 1) hm t' ht']
  · unfold TowerData.childC; rw [hpsi0 (k + 1) hk, hxiN (k + 1) hk t' ht', hxiN k (by omega) t' ht']
  · have hv : T.varpiS k = S.varpiS k := by
      unfold TowerData.varpiS; rw [hpsi0 (k + 1) hk, hms (k + 1) hk, hAgrad k (by omega) _ hle]
    refine ⟨hv, fun s ↦ ?_, fun t' ↦ ?_⟩
    · unfold TowerData.ofSlow; rw [hms (k + 1) hk, hv]
    · unfold TowerData.slow; rw [hpsi0 (k + 1) hk, hms (k + 1) hk, hAgrad k (by omega) _ hle]

/-- The stage conditions of a stage pass to every tower that agrees one stage further. -/
theorem stageCond_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (t' : ℝ) (ht' : t' ∈ Icc (S.t k) (S.t (k + 1))) (hc : StageCond S S k t') :
    StageCond T T k t' := by
  obtain ⟨hψd, hpt, hcl, -, -, -⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, hss, -, -⟩ :=
    BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have htIn : ∀ m, m ≤ k + 2 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have hP : ∀ i, i ≤ k + 1 → T.P i = S.P i := fun i hi ↦ (hsc i hi).2.2.1
  have hN : ∀ i, i ≤ k + 1 → T.N i = S.N i := fun i hi ↦ (hsc i hi).2.2.2.1
  have hAflat : ∀ i, i ≤ k + 1 → T.Aflat i = S.Aflat i := fun i hi ↦ (hsc i hi).2.2.2.2.1
  have hrho : ∀ i, i ≤ k + 1 → T.rho i = S.rho i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.1
  have hσ : ∀ i, i ≤ k + 1 → T.sigmaFlat i = S.sigmaFlat i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.1
  have hψ0 : ∀ i, i ≤ k + 1 → T.psi0 i = S.psi0 i := fun i hi ↦ (hsc i hi).2.2.2.2.2.2.2.2
  have hle : t' ≤ S.t (k + 1) := ht'.2
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.xi m u = S.xi m u :=
    fun m hm u hu ↦ (hpt m hm u (hu.trans hle)).2.1
  have hΩ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.Omega m u = S.Omega m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.1
  have hA : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.Agrad m u = S.Agrad m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.2.1
  have hτ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → T.tauTilt m u = S.tauTilt m u := fun m hm u hu ↦
    (hpt m hm u (hu.trans hle)).2.2.2.2.2.2.2.2
  have hck : ∀ m, m ≤ k → ∀ u, u ≤ t' → T.clock m u = S.clock m u := fun m hm u hu ↦
    ((hcl m (by omega)).2 u (hu.trans hle)).1
  have hδ : ∀ m, m ≤ k → ∀ u, u ≤ t' → T.delta m u = S.delta m u := fun m hm u hu ↦
    ((hcl m (by omega)).2 u (hu.trans hle)).2
  have hΦ : ∀ m, m ≤ k + 1 → ∀ u, u ≤ t' → ∀ v, v ≤ t' → T.Phi m u v = S.Phi m u v :=
    fun m hm u hu v hv ↦
    (h.kin m hm v (hv.trans hle) u (hu.trans hle)).1
  have hcore : ∀ m, m + 1 ≤ k → S.WindowsBcore m (S.tIn m) t' → T.WindowsBcore m (T.tIn m) t' := by
    intro m hm hW
    rw [htIn m (by omega)]
    refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu v hv ↦ ?_, fun u hu hg ↦
        ?_, fun u hu hg ↦ ?_,
      fun h1 u hu v hv hg ↦ ?_⟩
    · rw [ht (m + 1) (by omega)] at hg; rw [hck m (by omega) u hu.2]; exact hW.clock u hu hg
    · rw [ht (m + 1) (by omega)] at hg; rw [hδ m (by omega) u hu.2,
          hψ0 (m + 1) (by omega)]; exact hW.angle u hu hg
    · rw [ht (m + 1) (by omega)] at hv
      rw [hδ m (by omega) u hu.2, hδ m (by omega) v (hv.2.trans hu.2), hψ0 (m + 1) (by omega)]
      exact hW.angle_mono u hu v hv
    · rw [ht m (by omega)] at hg; rw [hA m (by omega) u
          hu.2, hAflat m (by omega)]; exact hW.grad u hu hg
    · rw [ht (m + 1) (by omega)] at hg; rw [hτ m (by omega) u hu.2,
          hψ0 (m + 1) (by omega)]; exact hW.tilt u hu hg
    · rw [htIn m (by omega)] at hg
      rw [hΦ m (by omega) u hu.2 v hv.2, hψ0 m (by omega)]; exact hW.deform h1 u hu v hv hg
  obtain ⟨hWB, hWc, hL, hΩk, hAk, hsup⟩ := hc
  refine ⟨fun m hm2 ↦ ?_, fun m hm1 ↦ hcore m (by omega) (hWc m hm1), fun m h1 hm ↦
      ⟨?_, fun hm1 ↦ ?_⟩,
    fun u hu ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
  · refine ⟨hcore m (by omega) (hWB m hm2).toWindowsBcore, fun u hu hg ↦ ?_⟩
    rw [htIn m (by omega)] at hu
    rw [ht (m + 2) (by omega)] at hg
    rw [hrho (m + 1) (by omega), hδ m (by omega) u hu.2, hδ (m + 1) (by omega) u hu.2]
    exact (hWB m hm2).ratio u hu hg
  · have hI := (hL m h1 hm).1
    rw [htIn m (by omega)]
    refine ⟨fun u hu hg ↦ ?_, fun u hu hg ↦ ?_, fun u hu ↦ ?_, fun u hu v hv ↦ ?_⟩
    · rw [ht m (by omega)] at hg; rw [hAflat m (by omega),
          hA m (by omega) u hu.2]; exact hI.A_window u hu hg
    · rw [ht m (by omega)] at hg; rw [hΩ m (by omega) u
          hu.2, hσ m (by omega)]; exact hI.Omega_le u hu hg
    · rw [hxi m (by omega) u hu.2, hP m (by omega), hN m (by omega)]; exact hI.stretch u hu
    · rw [hΦ m (by omega) v hv.2 u hu.2, hP m (by omega)]; exact hI.deform u hu v hv
  · have hAb := (hL m h1 hm).2 hm1
    rw [ht (m + 1) (by omega)]
    refine ⟨fun u hu ↦ ?_⟩
    rw [hτ m (by omega) u hu.2, hψ0 (m + 1) (by omega)]; exact hAb.tilt u hu
  · rw [ht k (by omega)] at hu
    rw [hσ k (by omega), hΩ k (by omega) u hu.2]; exact hΩk u hu
  · rw [ht k (by omega)] at hu
    rw [hA k (by omega) u hu.2, hAflat k (by omega)]; exact hAk u hu
  · rw [ht k (by omega)] at hu
    rw [(hψd u (hu.2.trans hle)).1, Finset.sum_congr rfl fun j hj ↦ by
      rw [(hss j (by have := (Finset.mem_Icc.1 hj).2; omega)).2]]
    exact hsup u hu

/-- After the manoeuvre has started, every slow time up to `slow k t` corresponds to a time at most
`t`. -/
private theorem stageDrive_transport_aux_ofSlow {κ : ℝ} {Pr : Profiles} (S : TowerData κ Pr)
    (k : ℕ) {t' s' : ℝ}
    (hms : S.manStart (k + 1) ≤ t') (hs' : s' ∈ Icc 0 (S.slow k t')) : S.ofSlow k s' ≤ t' := by
  have hsl : S.slow k t' = S.varpiS k * (t' - S.manStart (k + 1)) := by rfl
  unfold TowerData.ofSlow
  rw [hsl] at hs'
  rcases lt_or_ge 0 (S.varpiS k) with hpos | hnp
  · have h1 : s' / S.varpiS k ≤ t' - S.manStart (k + 1) := by
      rw [div_le_iff₀ hpos]; linarith [hs'.2]
    linarith
  · have h1 : S.varpiS k * (t' - S.manStart (k + 1)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hnp (by linarith)
    have h0 : s' = 0 := le_antisymm (hs'.2.trans h1) hs'.1
    rw [h0, zero_div, add_zero]; exact hms

/-- The drive records of a stage pass to every tower that agrees one stage further. -/
theorem stageDrive_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (t' : ℝ) (ht' : t' ∈ Icc (S.t k) (S.t (k + 1))) (hd : StageDrive S S k t') :
    StageDrive T T k t' := by
  obtain ⟨hψd, hpt, -, -, -, hch⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T
      (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have hms : T.manStart (k + 1) = S.manStart (k + 1) := (h.times (k + 1) le_rfl).2
  have hψ0 : T.psi0 (k + 1) = S.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have hσ : T.sigmaFlat (k - 1) = S.sigmaFlat (k - 1) := (hsc (k - 1) (by omega)).2.2.2.2.2.2.2.1
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ S.t (k + 1) → T.xiN m u = S.xiN m u :=
    fun m hm u hu ↦ (hpt m hm u hu).1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := hd
  refine ⟨fun hk hlt ↦ ?_, fun hmst hall ↦ ?_, fun hmst hex ↦ ?_, ?_, fun hmst ↦
      ?_, fun hk hmst ↦ ?_,
    fun u hu ↦ ?_, fun u hu hmsu hsl ↦ ?_, fun u hu ↦ ?_⟩
  · rw [ht k (by omega), hσ]; rw [hms] at hlt; exact d1 hk hlt
  · rw [hms] at hmst
    obtain ⟨-, hof, hsl⟩ := hslow (hmst.trans ht'.2)
    rw [hsl]
    refine d2 hmst fun s' hs' ↦ ?_
    have h1 := hall s' (by rw [hsl]; exact hs')
    have hle : S.ofSlow k s' ≤ S.t (k + 1) :=
      (stageDrive_transport_aux_ofSlow S k hmst hs').trans ht'.2
    rw [hψ0, hof, hchC _ hle] at h1
    exact h1
  · rw [hms] at hmst
    obtain ⟨-, hof, hsl⟩ := hslow (hmst.trans ht'.2)
    rw [hψ0, hchC t' ht'.2]
    refine d3 hmst ?_
    obtain ⟨s', hs', he⟩ := hex
    rw [hsl] at hs'
    have hle : S.ofSlow k s' ≤ S.t (k + 1) :=
      (stageDrive_transport_aux_ofSlow S k hmst hs').trans ht'.2
    rw [hψ0, hof, hchC _ hle] at he
    exact ⟨s', hs', he⟩
  · rw [hxi (k + 1) le_rfl t' ht'.2, hxi k (by omega) t' ht'.2]; exact d4
  · rw [hms] at hmst; rw [hchC t' ht'.2]; exact d5 hmst
  · rw [hms] at hmst ⊢; rw [ht k (by omega), hσ]; exact d6 hk hmst
  · rw [ht k (by omega)] at hu
    rw [hchC u (hu.2.trans ht'.2), hms, hψ0]; exact d7 u hu
  · rw [ht k (by omega)] at hu
    rw [hms] at hmsu
    obtain ⟨-, -, hsl'⟩ := hslow (hmsu.trans (hu.2.trans ht'.2))
    rw [hsl'] at hsl
    rw [hchC u (hu.2.trans ht'.2)]; exact d8 u hu hmsu hsl
  · rw [ht k (by omega)] at hu
    rw [(hψd u (hu.2.trans ht'.2)).2]; exact d9 u hu

/-- Towers that agree one stage further have the same tilt, slow clock, times, level factor and the
same parent and child readings up to the end of the stage. -/
private theorem slotbox_transport_aux_dict {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) :
    T.psi0 (k + 1) = S.psi0 (k + 1) ∧ T.varpiS k = S.varpiS k ∧ (∀ s, T.ofSlow k s = S.ofSlow k s) ∧
    (∀ t', T.slow k t' = S.slow k t') ∧ T.manStart (k + 1) = S.manStart (k + 1) ∧
    T.t (k + 1) = S.t (k + 1) ∧
    T.Aflat4 (k + 1) = S.Aflat4 (k + 1) ∧ T.levelScale k = S.levelScale k ∧
    ∀ u, u ≤ S.t (k + 1) → T.xiN k u = S.xiN k u ∧ T.xiN (k + 1) u = S.xiN (k + 1) u ∧
    T.Agrad k u = S.Agrad k u ∧
      T.Omega k u = S.Omega k u ∧ T.childC k u = S.childC k u ∧ T.Glt (k + 1) u = S.Glt (k + 1) u ∧
      T.Dlt k u = S.Dlt k u ∧ T.Dlt (k + 1) u = S.Dlt (k + 1) u ∧ T.growth (k + 1) u =
        S.growth (k + 1) u ∧
      T.whatD (k + 1) u = S.whatD (k + 1) u ∧ T.tauTilt k u = S.tauTilt k u := by
  obtain ⟨-, hpt, -, hbg, -, hch⟩ := glue_pins S T (k + 1) h hmono h0
  obtain ⟨hsc, -, -, -⟩ := BoussinesqBlowup.TowerEstimates.TowerData.agrees_scalars S T
      (k + 1) h hmono
  have ht : ∀ i, i ≤ k + 1 → T.t i = S.t i := fun i hi ↦ (h.times i hi).1
  have hmsE : T.manStart (k + 1) = S.manStart (k + 1) := (h.times (k + 1) le_rfl).2
  have hψ0 : T.psi0 (k + 1) = S.psi0 (k + 1) := (hsc (k + 1) le_rfl).2.2.2.2.2.2.2.2
  have htle : ∀ i, i ≤ k + 1 → S.t i ≤ S.t (k + 1) := fun i hi ↦
    hmono.monotoneOn (by simpa using hi) (by simp) hi
  have htIn : ∀ m, m ≤ k + 2 → T.tIn m = S.tIn m := fun m hm ↦ by
    unfold TowerData.tIn; exact ht (m - 1) (by omega)
  have htInle : ∀ m, m ≤ k + 2 → S.tIn m ≤ S.t (k + 1) := fun m hm ↦ by
    unfold TowerData.tIn; exact htle (m - 1) (by omega)
  obtain ⟨hchC, hslow⟩ := hch k le_rfl
  obtain ⟨hϖ, hof, hsl⟩ := hslow hms
  have hG : ∀ m, m ≤ k + 2 → ∀ u, u ≤ S.t (k + 1) → T.Glt m u = S.Glt m u := fun m hm u hu ↦ by
    unfold TowerData.Glt; rw [hbg m hm (htInle m hm) u hu]
  have hD : ∀ m, m ≤ k + 2 → ∀ u, u ≤ S.t (k + 1) → T.Dlt m u = S.Dlt m u := fun m hm u hu ↦ by
    unfold TowerData.Dlt; rw [hbg m hm (htInle m hm) u hu]
  have hA4 : T.Aflat4 (k + 1) = S.Aflat4 (k + 1) := by
    unfold TowerData.Aflat4
    rw [htIn (k + 1) (by omega), hG (k + 1) (by omega) _ (htInle (k + 1) (by omega))]
  have hxi : ∀ m, m ≤ k + 1 → ∀ u, u ≤ S.t (k + 1) → T.xiN m u = S.xiN m u :=
    fun m hm u hu ↦ (hpt m hm u hu).1
  have hlam : T.levelScale k = S.levelScale k := by
    unfold TowerData.levelScale
    rw [hmsE, (hpt k (by omega) _ hms).2.2.2.2.2.2.1, hA4, hxi (k + 1) le_rfl _ hms,
        hxi k (by omega) _ hms]
  refine ⟨hψ0, hϖ, hof, hsl, hmsE, ht (k + 1) le_rfl, hA4, hlam, fun u hu ↦ ?_⟩
  obtain ⟨hx0, -, -, -, -, hΩ0, hA0, -, hτ0⟩ := hpt k (by omega) u hu
  obtain ⟨hx1, -, hg1, hw1, -, -, -, -, -⟩ := hpt (k + 1) le_rfl u hu
  exact ⟨hx0, hx1, hA0, hΩ0, hchC u hu, hG (k + 1) (by omega) u hu, hD k (by omega) u hu,
      hD (k + 1) (by omega) u hu,
    hg1, hw1, hτ0⟩

/-- Towers that agree one stage further have the same realised dressing errors, reduced state and
tilt at every slow time of the manoeuvre. -/
private theorem slotbox_transport_aux_slots {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) (s : ℝ) (hs : s ∈ Icc 0 (S.slow k (S.t (k + 1)))) :
    T.realEps1 k s = S.realEps1 k s ∧ T.realEps2 k s = S.realEps2 k s ∧
    T.realEps3 k s = S.realEps3 k s ∧
    T.realLam k s = S.realLam k s ∧ T.realEta k s = S.realEta k s ∧ T.zOf k s = S.zOf k s ∧
    T.tauTilt k (T.ofSlow k s) = S.tauTilt k (S.ofSlow k s) := by
  obtain ⟨hψ0, hϖ, hof, _, hmsE, -, hA4, hlam, hpt⟩ :=
    slotbox_transport_aux_dict S T k h hmono h0 hms
  have hu : S.ofSlow k s ≤ S.t (k + 1) := stageDrive_transport_aux_ofSlow S k hms hs
  obtain ⟨hx0, hx1, hA, hΩ, hC, hG, hD0, hD1, hg, hw, hτ⟩ := hpt _ hu
  obtain ⟨-, -, hAm, hΩm, -, -, -, -, -, -, -⟩ := hpt _ hms
  have e1 : T.realEps1 k s = S.realEps1 k s := by
    unfold TowerData.realEps1; rw [hof, hA, hmsE, hAm]
  have e2 : T.realEps2 k s = S.realEps2 k s := by
    unfold TowerData.realEps2; rw [hof, hA4, hx1, hG, hψ0, hC, hlam, hϖ]
  have e3 : T.realEps3 k s = S.realEps3 k s := by
    unfold TowerData.realEps3; rw [hof, hψ0, hlam, hA4, hx1, hx0, hϖ]
  have e4 : T.realLam k s = S.realLam k s := by
    unfold TowerData.realLam; rw [hof, hx0, hD0, hD1, hϖ]
  have eR : T.realRaw k s = S.realRaw k s := by
    unfold TowerData.realRaw; rw [hof, hx0, hx1, hD0, hD1]
  have e5 : T.realEta k s = S.realEta k s := by
    unfold TowerData.realEta; rw [eR, e4, hψ0, hϖ, hof, hΩ, hmsE, hΩm, hAm, hC]
  have ez : T.zOf k s = S.zOf k s := by
    unfold TowerData.zOf; rw [hof, hC, hΩ, hmsE, hΩm, hAm, hg, hψ0, hlam, hw]
  exact ⟨e1, e2, e3, e4, e5, ez, by rw [hof, hτ]⟩

/-- The bounds on the realised dressing errors pass to every tower that agrees one stage further. -/
theorem slotbox_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1))
    (hb : ∀ s ∈ Icc 0 (S.slow k (S.t (k + 1))),
      |S.realEps1 k s| ≤ 0.0015 ∧ |S.realEps2 k s| ≤ 0.0015 ∧ |S.realEps3 k s| ≤ 0.0015 ∧
          |S.realLam k s| ≤ 3.2e-4 ∧
        |S.realEta k s| ≤ 1e-10) :
    ∀ s ∈ Icc 0 (T.slow k (T.t (k + 1))),
      |T.realEps1 k s| ≤ 0.0015 ∧ |T.realEps2 k s| ≤ 0.0015 ∧ |T.realEps3 k s| ≤ 0.0015 ∧
          |T.realLam k s| ≤ 3.2e-4 ∧
        |T.realEta k s| ≤ 1e-10 := by
  obtain ⟨-, -, -, hsl, -, ht, -⟩ := slotbox_transport_aux_dict S T k h hmono h0 hms
  intro s hs
  rw [hsl, ht] at hs
  obtain ⟨e1, e2, e3, e4, e5, -, -⟩ := slotbox_transport_aux_slots S T k h hmono h0 hms s hs
  rw [e1, e2, e3, e4, e5]
  exact hb s hs

/-- A dressed reduced equation solved by one tower is solved by every tower that agrees with it one
stage further. -/
theorem dress_transport {κ : ℝ} {Pr : Profiles} (S T : TowerData κ Pr) (k : ℕ)
    (h : S.AgreesUpTo T (k + 1)) (hmono : StrictMonoOn S.t {i | i ≤ k + 1}) (h0 : 0 ≤ S.t 0)
    (hms : S.manStart (k + 1) ≤ S.t (k + 1)) (d : ReducedSystem.Dressing)
    (hd : ReducedSystem.SolvesDressedRs (S.psi0 (k + 1)) d (fun s ↦
      S.tauTilt k (S.ofSlow k s) / S.psi0 (k + 1)) (S.zOf k) 0
      (S.slow k (S.t (k + 1)))) :
    ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
      T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
      (T.slow k (T.t (k + 1))) := by
  obtain ⟨hψ0, -, -, hsl, -, ht, -⟩ := slotbox_transport_aux_dict S T k h hmono h0 hms
  rw [hsl, ht, hψ0]
  have heq : ∀ s ∈ Icc 0 (S.slow k (S.t (k + 1))), T.zOf k s = S.zOf k s ∧
      T.tauTilt k (T.ofSlow k s) = S.tauTilt k (S.ofSlow k s) := fun s hs ↦
    (slotbox_transport_aux_slots S T k h hmono h0 hms s hs).2.2.2.2.2
  obtain ⟨hcont, hder⟩ := hd
  refine ⟨hcont.congr fun s hs ↦ (heq s hs).1, fun s hs ↦ ?_⟩
  have hsI : s ∈ Icc 0 (S.slow k (S.t (k + 1))) := ⟨hs.1.le, hs.2.le⟩
  have hev : T.zOf k =ᶠ[𝓝 s] S.zOf k :=
    Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun s' hs' ↦ (heq s' hs').1
  have h1 := (hder s hs).congr_of_eventuallyEq hev
  simp only [(heq s hsI).1, (heq s hsI).2]
  exact h1

/-- When each flat value is at least `1e10` times the previous one, the older flat values sum to at
most `2e-10 Aflat j'`. -/
theorem propN_aux_sum {κ : ℝ} {Pr : Profiles} (T : TowerData κ Pr) (j : ℕ)
    (hpos : ∀ i, i ≤ j → 0 < T.Aflat i) (hρ : ∀ i, 1 ≤ i → i ≤ j → (1e10 : ℝ) ≤ T.rho i) :
    ∀ j', 1 ≤ j' → j' ≤ j → ∑ i ∈ Finset.range j', T.Aflat i ≤ 2e-10 * T.Aflat j' := by
  intro j' hj1 hj
  have h :=
    (WindowKit.geometric_ladder_sums (fun i ↦ T.Aflat i) j' hj1 (fun i hi ↦ hpos i (hi.trans hj))
    fun i hi1 hi2 ↦ by
      have h := hρ i hi1 (hi2.trans hj)
      unfold TowerData.rho at h
      rwa [le_div_iff₀ (hpos (i - 1) (by omega))] at h).1
  linarith [hpos j' hj]

end Tower
end BoussinesqBlowup
