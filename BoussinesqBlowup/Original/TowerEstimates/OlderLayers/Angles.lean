/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Real.Pi.Bounds

public import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.OrrStrain
import PDE.Analysis.ODE.Flow.Estimates

/-!
# Angles and the closed stage condition

Bounds the relative angles `delta` and the tilts `tauTilt` of the layers along the run
(`RInputs.angles`) and proves that the stage condition holds on the whole interval
(`RInputs.closed`).
-/

public section

noncomputable section
open Real Set MeasureTheory Finset

namespace BoussinesqBlowup
namespace TowerEstimates

open Layer Tower

/-- The Gronwall bound is continuous in its initial value and its time. -/
private theorem scalar_comparison_aux_gb_cont (K c : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ gronwallBound p.1 K c p.2) := by
  by_cases hK : K = 0
  · subst hK
    simp only [gronwallBound_K0]
    fun_prop
  · simp only [gronwallBound_of_K_ne_0 hK]
    fun_prop

/-- Gronwall's inequality on `[a, b]`: if `f' ≤ K f + c` on `(a, b)`, then `f` stays below the
Gronwall bound started at `f a`. -/
private theorem scalar_comparison_aux_core (f : ℝ → ℝ) (a b K c : ℝ)
    (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u)
    (hbound : ∀ u ∈ Ioo a b, deriv f u ≤ K * f u + c) :
    ∀ u ∈ Icc a b, f u ≤ gronwallBound (f a) K c (u - a) := by
  intro u hu
  rcases eq_or_lt_of_le hu.1 with hau | hau
  · subst hau; rw [sub_self, gronwallBound_x0]
  have hstep : ∀ a' ∈ Ioo a u, f u ≤ gronwallBound (f a') K c (u - a') := by
    intro a' ha'
    have hsub : Icc a' u ⊆ Icc a b := Icc_subset_Icc ha'.1.le hu.2
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := deriv f)
        (hcont.mono hsub) ?_ le_rfl ?_ u
      ⟨ha'.2.le, le_rfl⟩
    · intro x hx r hr
      have hxo : x ∈ Ioo a b := ⟨ha'.1.trans_le hx.1, hx.2.trans_le hu.2⟩
      have hd : HasDerivWithinAt f (deriv f x) (Ici x) x :=
        (hdiff x hxo).hasDerivAt.hasDerivWithinAt
      exact hd.liminf_right_slope_le hr
    · intro x hx
      exact hbound x ⟨ha'.1.trans_le hx.1, hx.2.trans_le hu.2⟩
  have : (nhdsWithin a (Ioo a u)).NeBot := left_nhdsWithin_Ioo_neBot hau
  have hfa : Filter.Tendsto f (nhdsWithin a (Ioo a u)) (nhds (f a)) :=
    (hcont a ⟨le_rfl, hu.1.trans hu.2⟩).mono_left
      (nhdsWithin_mono a (fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hu.2⟩))
  have hxa : Filter.Tendsto (fun a' : ℝ ↦ u - a') (nhdsWithin a (Ioo a u)) (nhds (u - a)) :=
    ((continuous_const.sub continuous_id).tendsto a).mono_left nhdsWithin_le_nhds
  have hT : Filter.Tendsto (fun a' ↦ gronwallBound (f a') K c (u - a')) (nhdsWithin a (Ioo a u))
      (nhds (gronwallBound (f a) K c (u - a))) :=
    ((scalar_comparison_aux_gb_cont K c).continuousAt.tendsto).comp (hfa.prodMk_nhds hxa)
  exact ge_of_tendsto hT (eventually_nhdsWithin_of_forall hstep)

/-- Scalar comparison on `[a, b]` for a continuous `f` differentiable inside. An upper rate bound
`f' ≤ K f + c` with `f ≥ 0` gives the Gronwall upper bound, and a lower rate bound gives
`f a e^{-L(u - a)} - c (u - a) ≤ f u`. -/
theorem scalar_comparison (f : ℝ → ℝ) (a b : ℝ) (hcont : ContinuousOn f (Icc a b))
    (hdiff : ∀ u ∈ Ioo a b, DifferentiableAt ℝ f u) :
    (∀ K c : ℝ, 0 ≤ K → 0 ≤ c → (∀ u ∈ Icc a b, 0 ≤ f u) →
      (∀ u ∈ Ioo a b, deriv f u ≤ K * f u + c) →
      ∀ u ∈ Icc a b, f u ≤ (f a + c * (u - a)) * Real.exp (K * (u - a))) ∧
    (∀ L c : ℝ, 0 ≤ L → 0 ≤ c → (∀ u ∈ Ioo a b, -(L * f u) - c ≤ deriv f u) →
      ∀ u ∈ Icc a b, f a * Real.exp (-(L * (u - a))) - c * (u - a) ≤ f u) := by
  constructor
  · intro K c hK hc _ hbound u hu
    have h := scalar_comparison_aux_core f a b K c hcont hdiff hbound u hu
    refine h.trans ?_
    set x := u - a with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith [hu.1]
    rcases eq_or_lt_of_le hK with hK0 | hKpos
    · rw [← hK0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]
    · rw [gronwallBound_of_K_ne_0 hKpos.ne']
      dsimp only
      have he := PDE.Analysis.ODE.exp_sub_one_le_mul_exp (K * x)
      have h1 : c / K * (Real.exp (K * x) - 1) ≤ c * x * Real.exp (K * x) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
        nlinarith
      nlinarith
  · intro L c hL hc hbound u hu
    have hdiff' : ∀ u ∈ Ioo a b, DifferentiableAt ℝ (fun y ↦ -f y) u := fun u hu ↦ (hdiff u hu).neg
    have hbound' : ∀ u ∈ Ioo a b, deriv (fun y ↦ -f y) u ≤ (-L) * (-f u) + c := by
      intro u hu; rw [show (fun y ↦ -f y) = -f from rfl, deriv.neg]; have := hbound u hu; linarith
    have h := scalar_comparison_aux_core (fun y ↦ -f y) a b (-L) c hcont.neg hdiff' hbound' u hu
    set x := u - a with hx
    have hx0 : 0 ≤ x := by rw [hx]; linarith [hu.1]
    rcases eq_or_lt_of_le hL with hL0 | hLpos
    · rw [← hL0, neg_zero, gronwallBound_K0] at h
      dsimp only at h
      rw [← hL0, zero_mul, neg_zero, Real.exp_zero, mul_one]
      linarith
    · rw [gronwallBound_of_K_ne_0 (neg_ne_zero.2 hLpos.ne')] at h
      dsimp only at h
      simp only [neg_mul] at h
      have h2 : 1 - Real.exp (-(L * x)) ≤ L * x := by linarith [Real.add_one_le_exp (-(L * x))]
      have h1 : c / -L * (Real.exp (-(L * x)) - 1) ≤ c * x := by
        rw [div_neg, neg_mul, ← mul_neg, neg_sub, div_mul_eq_mul_div, div_le_iff₀ hLpos]
        nlinarith [mul_le_mul_of_nonneg_left h2 hc]
      linarith

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- The complex wave vector `zc m` is continuous where the wave vector `xiN m` is. -/
theorem angle_continuity_aux_zc (T : Tower.TowerData κ Pr) (m : ℕ) (J : Set ℝ)
    (hc : ContinuousOn (T.xiN m) J) :
    ContinuousOn (T.zc m) J := by
  have hfun : T.zc m = fun u ↦ ((T.xiN m u 0 : ℝ) : ℂ) + ((T.xiN m u 1 : ℝ) : ℂ) * Complex.I := by
    funext u; exact Complex.mk_eq_add_mul_I _ _
  rw [hfun]
  have h0 : ContinuousOn (fun u ↦ T.xiN m u 0) J :=
    (PiLp.continuous_apply 2 _ 0).comp_continuousOn hc
  have h1 : ContinuousOn (fun u ↦ T.xiN m u 1) J :=
    (PiLp.continuous_apply 2 _ 1).comp_continuousOn hc
  exact (Complex.continuous_ofReal.comp_continuousOn h0).add
    ((Complex.continuous_ofReal.comp_continuousOn h1).mul continuousOn_const)

end TowerData

namespace TowerData
open Tower.TowerData

variable {κ : ℝ} {Pr : Profiles}

/-- For `0 ≤ x`, `0 ≤ d` and `x + d ≤ π/2`: `sin(x + d)^2 - sin x^2 ≤ 2 (x + d) d` and
`sin d^2 ≤ d^2`. -/
theorem RInputs.angles_aux_trig (x d : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (hxd : x + d ≤ Real.pi / 2) :
    Real.sin (x + d) ^ 2 - Real.sin x ^ 2 ≤ 2 * (x + d) * d ∧ Real.sin d ^ 2 ≤ d * d := by
  have hpi : -(Real.pi / 2) ≤ x := by linarith [Real.pi_pos]
  have hmono : Real.sin x ≤ Real.sin (x + d) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two hpi hxd (by linarith)
  have hlip : Real.sin (x + d) - Real.sin x ≤ d := by
    have h := Real.abs_sin_sub_sin_le (x + d) x
    rw [show x + d - x = d by ring, abs_of_nonneg hd] at h
    exact (le_abs_self _).trans h
  have hs0 : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos])
  have hs1 : Real.sin (x + d) ≤ x + d := Real.sin_le (by linarith)
  have hsd : Real.sin d ≤ d := Real.sin_le hd
  have hsd0 : 0 ≤ Real.sin d := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith [Real.pi_pos])
  constructor
  · have e1 : Real.sin (x + d) ^ 2 - Real.sin x ^ 2
        = (Real.sin (x + d) - Real.sin x) * (Real.sin (x + d) + Real.sin x) := by ring
    rw [e1]
    have h2 : Real.sin (x + d) + Real.sin x ≤ 2 * (x + d) := by linarith
    calc (Real.sin (x + d) - Real.sin x) * (Real.sin (x + d) + Real.sin x)
        ≤ d * (2 * (x + d)) := mul_le_mul hlip h2 (by linarith) hd
      _ = 2 * (x + d) * d := by ring
  · rw [sq]; exact mul_le_mul hsd hsd hsd0 hd

/-- The facts read from the Theorem R inputs after `T.t (m + 1)`: the wave vectors up to layer
`m + 1` are nonzero with angles in `(0, π)`, angle differences are sums of the relative angles
`delta`, each `delta j` lies in `(0, 0.312 ψ₀]`, and the lever clocks lie in `[0, 2.467 σ]`. -/
theorem RInputs.angles_aux_facts {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k) :
    ∀ s ∈ Ico (T.t (m + 1)) t,
      (∀ i, i ≤ m + 1 → T.xiN i s ≠ 0 ∧ T.phiAng i s ∈ Ioo 0 Real.pi) ∧
      (∀ i j, i ≤ j → j ≤ m + 1 → T.phiAng i s - T.phiAng j s = ∑ l ∈ Finset.Ico i j, T.delta l s) ∧
      (∀ j, j ≤ m → 0 < T.delta j s ∧ T.delta j s ≤ 0.312 * T.psi0 (j + 1)) ∧
      (∀ i, i ≤ m → 0 ≤ T.Omega i s ∧ T.Omega i s ≤ 2.467 * T.sigmaS2 i) := by
  intro s hs
  obtain ⟨_, hle, _, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  obtain ⟨hidx, hσ, hwin, hfanP⟩ := H.past
  rcases lt_or_ge s (T.t k) with hsk | hsk
  · obtain ⟨j, hmj, hjk, hsj⟩ := hidx (m + 1) s hm ⟨hs.1, hsk⟩
    obtain ⟨hnz, -, hbook, -⟩ := hfanP j hjk s hsj
    have hsk' : s ≤ T.t k := hsk.le
    refine ⟨fun i hi ↦ ⟨(hnz i (by omega)).1, (hbook i (by omega)).1⟩, fun i i' hii' hi' ↦ ?_,
      fun l hl ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨-, hφi, hτi⟩ := hbook i (by omega)
      obtain ⟨-, hφi', hτi'⟩ := hbook i' (by omega)
      have e3 := Finset.sum_Ico_consecutive (fun l ↦ T.delta l s) hii' (show i' ≤ j by omega)
      linarith
    · have hsl : s ∈ Icc (T.t (l + 1))
          (T.t k) := ⟨(hle (l + 1) (m + 1) (by omega) hm).trans hs.1, hsk'⟩
      obtain ⟨-, -, -, -, hlo, hhi⟩ := hwin l (by omega) s hsl
      have := (hψ (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith, by nlinarith⟩
    · have hsi : s ∈ Icc (T.t (i + 1))
          (T.t k) := ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1, hsk'⟩
      obtain ⟨hclo, hchi, hΩpos, -, -, -⟩ := hwin i (by omega) s hsi
      obtain ⟨-, hσpos⟩ := hσ i (by omega)
      have hΩeq : T.Omega i s = T.clock i s * T.sigmaS2 i := by
        unfold Tower.TowerData.clock; field_simp
      refine ⟨hΩpos.le, ?_⟩
      rw [hΩeq]; nlinarith
  · have hsI : s ∈ Ico (T.t k) t := ⟨hsk, hs.2⟩
    obtain ⟨-, hfan⟩ := H.fan
    obtain ⟨hnz, -, -, hbook, -⟩ := hfan s hsI
    refine ⟨fun i hi ↦ ⟨(hnz i (by omega)).1, (hbook i (by omega)).1⟩, fun i i' hii' hi' ↦ ?_,
      fun l hl ↦ ?_, fun i hi ↦ ?_⟩
    · obtain ⟨-, hφi, hτi⟩ := hbook i (by omega)
      obtain ⟨-, hφi', hτi'⟩ := hbook i' (by omega)
      have e3 := Finset.sum_Ico_consecutive (fun l ↦ T.delta l s) hii' (show i' ≤ k by omega)
      linarith
    · obtain ⟨-, -, -, -, hδ⟩ := H.prelim_aux_carried s hsI l (by omega)
      have := (hψ (l + 1) (by omega) (by omega)).1
      exact ⟨by nlinarith [hδ.1], hδ.2⟩
    · obtain ⟨-, -, -, hclock, -⟩ := H.prelim_aux_carried s hsI i (by omega)
      obtain ⟨-, hσpos⟩ := hσ i (by omega)
      have hΩeq : T.Omega i s = T.clock i s * T.sigmaS2 i := by
        unfold Tower.TowerData.clock; field_simp
      rw [hΩeq]
      exact ⟨by nlinarith [hclock.1], by nlinarith [hclock.2]⟩

/-- The relative angle `delta m` is differentiable after `T.t (m + 1)`, and its rate `r` satisfies
`-(K δ) - ε σ ≤ r ≤ 2 (1.84 epsUpTo σ_{m-1}) δ + ε σ`, where `K` collects the shear of the older
layers and the jet errors. -/
theorem RInputs.angles_aux_rate {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k) :
    ∀ s ∈ Ioo (T.t (m + 1)) t, ∃ r : ℝ, HasDerivAt (T.delta m) r s ∧
      r ≤ 2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1)) * T.delta m s +
        T.epsJ Cε m * T.sigmaFlat m ∧
      -((2 * (∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) +
            2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) +
            2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1))) * T.delta m s) -
          T.epsJ Cε m * T.sigmaFlat m ≤ r := by
  intro s hs
  have hSR := H.state.1
  have hk := H.hk
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, hlt⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, _, -⟩ := H.prelim
  have hsI : s ∈ Ico (T.t (m + 1)) t := ⟨hs.1.le, hs.2⟩
  have hst : s ≤ t := hs.2.le
  have ht0 : T.t 0 = 0 := hSR.t_zero
  have htin : ∀ j, j ≤ k → T.tIn j ≤ T.t (m + 1) → T.tIn j < s :=
    fun j _ hj ↦ lt_of_le_of_lt hj hs.1
  obtain ⟨hφ, hdiff, hδ, -⟩ := H.angles_aux_facts m hm s hsI
  obtain ⟨-, -, hang⟩ := H.orr_aux_angles (m + 1) hm s hsI
  have hdm : T.phiAng m s - T.phiAng (m + 1) s = T.delta m s := by cas
  obtain ⟨hδpos, hδle⟩ := hδ m le_rfl
  have htrans : ∀ j, j ≤ m + 1 →
      HasDerivWithinAt (T.xiN j) (-(ContinuousLinearMap.adjoint (T.Dlt j s) (T.xiN j s)))
        (Ioo (T.t (m + 1)) t) s := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
      have h0s : 0 < s := by
        have := hlt 0 (m + 1) (by omega) hm; rw [ht0] at this; linarith [hs.1]
      have hψd : DifferentiableAt ℝ T.ψ s :=
        (hcd.differentiableOn (by simp)).differentiableAt (Icc_mem_nhds h0s hs.2)
      obtain ⟨hder, hadj, -⟩ :=
        xiN_base_hasDeriv T (hψd.hasDerivAt.hasDerivWithinAt (s := Ioo (T.t (m + 1)) t))
      have hU0 : T.Ult 0 s = T.uSt s := by funext x; simp [Tower.TowerData.Ult]
      have hDlt0 : T.Dlt 0 s = fderiv ℝ (T.Ult 0 s) 0 := by
        have h : T.Dlt 0 s = fderiv ℝ (fun x ↦ T.Ult 0 (min s s) x) 0 := rfl
        rw [h, min_self]
      have hD0 : T.Dlt 0 s = deriv T.ψ s • Jop := by
        rw [hDlt0, hU0]; exact steering_site_gradient T s
      refine hder.congr_deriv ?_
      rw [hadj, hD0]
    · obtain ⟨R, hK, hwf, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ j hj1 (by omega)
      obtain ⟨htr, -, -⟩ := xiN_transport T j hj1 t R hK hwf
      have htinj : T.tIn j < s := by
        change T.t (j - 1) < s
        exact lt_of_le_of_lt (hle (j - 1) (m + 1) (by omega) hm) hs.1
      have hd := (htr s ⟨htinj.le, hst⟩).hasDerivAt (Icc_mem_nhds htinj hs.2)
      exact hd.hasDerivWithinAt
  have hsplit : T.Dlt (m + 1) s = T.Dlt m s + fderiv ℝ (T.uL m s) 0 := by
    obtain ⟨Rm, hKm, hwfm1, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ (m + 1) (by omega) hm
    have hbase : m + 1 = 1 → T.BaseOK ∧ ContinuousOn (deriv T.ψ) (Icc (T.tIn (m + 1)) t) ∧
        ∀ u ∈ Icc (T.tIn (m + 1)) t, DifferentiableAt ℝ (T.uL 0 u) 0 := by
      intro h1
      have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨R1, _, hwf1, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ 1 le_rfl hk
      obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
      have htk0 : 0 ≤ T.t k := by rw [← ht0]; exact hle 0 k (by omega) le_rfl
      have hint : ∀ u ∈ Ioo (T.t k) t, DifferentiableAt ℝ T.ψ u := fun u hu ↦
        (hcd.differentiableOn (by simp)).differentiableAt
          (Icc_mem_nhds (lt_of_le_of_lt htk0 hu.1) hu.2)
      obtain ⟨-, hcontd, -, -⟩ := steering_facts T k t Cg H.state H.base hwf1 H.cls htk
        H.cls.steerDiff.2
      have htin1 : T.tIn 1 = 0 := by change T.t (1 - 1) = 0; simpa using ht0
      refine ⟨H.base, by rw [htin1]; exact hcontd, fun u hu ↦ ?_⟩
      rw [htin1] at hu
      exact (H.jets 0 (by omega) u ⟨by rw [ht0]; exact hu.1, hu.2⟩).diffu
    have hres := (site_gradients_traceless T (m + 1) (by omega) t hwfm1
      (fun h2 ↦ by
        obtain ⟨Rm', _, hwfm, -⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m (by omega) (by omega)
        simpa using hwfm)
      (fun h2 ↦ by
        change T.t (m + 1 - 1 - 1) ≤ T.t (m + 1 - 1)
        exact hle _ _ (by omega) (by omega))
      hbase).2.1 s ⟨by
        change T.t (m + 1 - 1) ≤ s
        simpa using (hle m (m + 1) (by omega) hm).trans hs.1.le, hst⟩
    have h1 := hres.1
    simp only [Nat.add_sub_cancel] at h1
    rw [h1]; abel
  have hjets : ∀ i ≤ m, Tower.SiteJetBounds T (T.epsJ Cε) i s := fun i hi ↦
    H.jets i (by omega) s ⟨(hle i (m + 1) (by omega) hm).trans hs.1.le, hst⟩
  have heps : ∀ i ≤ m, 0 ≤ T.epsJ Cε i := fun i hi ↦ (H.abs.2.1 i (by omega)).1
  obtain ⟨-, hσmono, -⟩ := aflat_chain T k hSR.toStateCore
  have hσ : ∀ i < m, T.sigmaFlat i ≤ T.sigmaFlat (m - 1) :=
    fun i hi ↦ hσmono i (m - 1) (by omega) (by omega)
  have hord : T.phiAng (m + 1) s ≤ T.phiAng m s ∧
      ∀ i < m, T.phiAng m s ≤ T.phiAng i s ∧ T.phiAng i s - T.phiAng (m + 1) s ≤ Real.pi / 2 := by
    refine ⟨by linarith, fun i hi ↦ ⟨?_, ?_⟩⟩
    · rw [← sub_nonneg, hdiff i m hi.le (by omega)]
      exact Finset.sum_nonneg fun l hl ↦ (hδ l (by have := (Finset.mem_Ico.1 hl).2; omega)).1.le
    · have h1 := (hang i (by omega)).2.2.2
      have h2 := (hψ (i + 1) (by omega) (by omega)).2
      nlinarith [Real.pi_gt_three]
  have hΩ : ∀ i ≤ m, 0 ≤ T.Omega i s := fun i hi ↦
    (H.orr_aux_Omega i (by omega) s ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1.le, hs.2⟩).1.le
  obtain ⟨r, M, Cc, O, hder, hrMCO, hMdef, hM0, hC, hO⟩ := delta_rate_bounds T m (T.epsJ Cε)
    (htrans m (by omega)) (htrans (m + 1) le_rfl) hsplit hjets heps hσ hφ hord hΩ
  have hderAt : HasDerivAt (T.delta m) r s := hder.hasDerivAt (Ioo_mem_nhds hs.1 hs.2)
  rw [hdm] at hC
  have hCabs := abs_le.1 hC
  have hOabs := abs_le.1 hO
  refine ⟨r, hderAt, by linarith, ?_⟩
  have hd0 : 0 ≤ T.delta m s := hδpos.le
  have hterm : ∀ i ∈ Finset.range m,
      -(2 * (2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) * T.delta m s) ≤
        T.Omega i s * (Real.sin (T.phiAng i s - T.phiAng m s) ^ 2 -
          Real.sin (T.phiAng i s - T.phiAng (m + 1) s) ^ 2) := by
    intro i hi
    have him : i < m := Finset.mem_range.1 hi
    have hx : 0 ≤ T.phiAng i s - T.phiAng m s := by linarith [(hord.2 i him).1]
    have hxd : T.phiAng i s - T.phiAng m s + T.delta m s ≤ Real.pi / 2 := by
      linarith [(hord.2 i him).2]
    have e : T.phiAng i s - T.phiAng (m + 1) s = (T.phiAng i s - T.phiAng m s) + T.delta m s := by
      linarith
    obtain ⟨htrig, -⟩ := RInputs.angles_aux_trig (T.phiAng i s - T.phiAng m s)
        (T.delta m s) hx hd0 hxd
    rw [e]
    have hΩi :=
      H.orr_aux_Omega i (by omega) s ⟨(hle (i + 1) (m + 1) (by omega) hm).trans hs.1.le, hs.2⟩
    have hB : T.phiAng i s - T.phiAng m s + T.delta m s ≤ 0.3124 * T.psi0 (i + 1) := by
      linarith [(hang i (by omega)).2.2.2]
    have h1 : T.Omega i s * (Real.sin (T.phiAng i s - T.phiAng m s + T.delta m s) ^ 2 -
        Real.sin (T.phiAng i s - T.phiAng m s) ^ 2) ≤
        T.Omega i s * (2 * (T.phiAng i s - T.phiAng m s + T.delta m s) * T.delta m s) :=
      mul_le_mul_of_nonneg_left htrig hΩi.1.le
    have h2 : T.Omega i s * (2 * (T.phiAng i s - T.phiAng m s + T.delta m s) * T.delta m s) ≤
        (2.4343 * T.sigmaFlat i) * (2 * (0.3124 * T.psi0 (i + 1)) * T.delta m s) :=
      mul_le_mul hΩi.2 (mul_le_mul_of_nonneg_right (by linarith) hd0) (by positivity)
        (by linarith [hΩi.1])
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  have e1 : ∑ i ∈ Finset.range m,
      -(2 * (2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) * T.delta m s) =
      -(2 * (∑ i ∈ Finset.range m,
        2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) * T.delta m s) := by
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [e1] at hsum
  have hown : T.Omega m s * Real.sin (T.phiAng m s - T.phiAng (m + 1) s) ^ 2 ≤
      2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) * T.delta m s := by
    rw [hdm]
    obtain ⟨-, hsq⟩ := RInputs.angles_aux_trig 0 (T.delta m s) le_rfl hd0 (by
      have := (hψ (m + 1) (by omega) hm).2; nlinarith [Real.pi_gt_three])
    have hΩm := H.orr_aux_Omega m hm s hsI
    calc T.Omega m s * Real.sin (T.delta m s) ^ 2 ≤ T.Omega m s * (T.delta m s * T.delta m s) :=
          mul_le_mul_of_nonneg_left hsq hΩm.1.le
      _ ≤ (2.4343 * T.sigmaFlat m) * ((0.312 * T.psi0 (m + 1)) * T.delta m s) :=
          mul_le_mul hΩm.2 (mul_le_mul_of_nonneg_right hδle hd0) (by positivity)
            (by linarith [hΩm.1])
      _ = 2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) * T.delta m s := by ac_rfl
  rw [hMdef] at hrMCO
  nlinarith [hsum, hown, hCabs.1, hOabs.1]

set_option maxHeartbeats 800000 in
-- 279031 heartbeats: 33 `omega`, 6 `nlinarith`, 5 `grind`; 234-line proof, 12-line statement
/-- The budget of the angle comparison on `[T.t (m + 1), t]`: the rate constants are nonnegative,
the total rate times the elapsed time is at most `0.008 (1 + 1e-5)`, the error term at most
`2.2e-6 ψ₀`, and the jet error part at most `4.5e-8`. -/
theorem RInputs.angles_aux_budget {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k) :
    0 ≤ 2 * (∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) +
        2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) ∧
    0 ≤ 2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1)) ∧ 0 ≤ T.epsJ Cε m * T.sigmaFlat m ∧
    (2 * (∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) +
        2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) +
        2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1))) * (t - T.t (m + 1)) ≤
          0.008 * (1 + 1e-5) ∧
    T.epsJ Cε m * T.sigmaFlat m * (t - T.t (m + 1)) ≤ 2.2e-6 * T.psi0 (m + 1) ∧
    2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1)) * (t - T.t (m + 1)) ≤ 4.5e-8 := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨ht, hle, htk, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  obtain ⟨hψS, hψS2, -, -, -, -, hdeltaTot, -, -, hρ, hlast⟩ := schedule_sizes T k Cg H.state
  have hAf : ∀ i, i ≤ k → 0 < T.Aflat i := hSR.Aflat_pos
  have hfrakA : ∀ i, i ≤ k → 0 < T.frakA i := fun i hi ↦ mul_pos hκ (hAf i hi)
  have hσpos : ∀ i, i ≤ k → 0 < T.sigmaFlat i := fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hAf i hi))
  have hσrpow : ∀ i, i ≤ k → T.sigmaFlat i = T.frakA i ^ (1 / 2 : ℝ) := fun i _ ↦ by
    change Real.sqrt (κ * T.Aflat i) = (κ * T.Aflat i) ^ (1 / 2 : ℝ); rw [Real.sqrt_eq_rpow]
  obtain ⟨-, hσmono, -⟩ := aflat_chain T k hSR.toStateCore
  have hta : 0 ≤ t - T.t (m + 1) := by linarith [hle (m + 1) k hm le_rfl]
  have hψm := hψ (m + 1) (by omega) hm
  have hsteer0 : ∀ j, 1 ≤ j → j ≤ k → 0 ≤ T.steer j := by
    intro j hj1 hjk
    have h := (hSR.sched j hj1 hjk).1
    change 0 ≤ (T.P j).steer
    rw [h]
    unfold Tower.TowerData.steerSched Schedule.steerR
    split_ifs
    · positivity
    · have h1 : 0 ≤ T.frakA (j - 1) := (hfrakA (j - 1) (by omega)).le
      have h2 : 0 ≤ T.rho (j - 1) := by
        have hρj := hρ (j - 1) (by omega) (by omega)
        linarith only [hρj]
      exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg h1 _)) (Real.rpow_nonneg h2 _)
  have hexp22 : Real.exp (0.0022 + 4e-7) ≤ 1.002205 := by cega
  have hexp22' : Real.exp 0.0022 ≤ 1.0023 := by cega
  have hexp058 : Real.exp (-0.1 + 0.042) ≤ 0.944 := by cega
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q =
      2 * (∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) +
    2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1)) :=
    ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = T.epsJ Cε m * T.sigmaFlat m := ⟨_, rfl⟩
  rw [← hQ, ← hKc, ← hc0]
  obtain ⟨hε0, hεle, hεtot⟩ :=
    epsUpTo_le (T.epsJ Cε) (fun j ↦ Real.exp (-0.05) * T₀.psi0Sched j) (k + 1) H.abs m
    (by omega)
  obtain ⟨hem0, hem⟩ := H.abs.2.1 m (by omega)
  have hQ0 : 0 ≤ Q := by
    rw [hQ]
    refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi ↦ ?_)) ?_
    · have him := Finset.mem_range.1 hi
      have := (hψ (i + 1) (by omega) (by omega)).1
      have := hσpos i (by omega)
      positivity
    · have := hσpos m (by omega); have := hψm.1; positivity
  have hKc0 : 0 ≤ Kc := by rw [hKc]; have := hσpos (m - 1) (by omega); positivity
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact mul_nonneg hem0 (hσpos m (by omega)).le
  have hlife : T.sigmaFlat m * (t - T.t (m + 1)) ≤ 1.203 := by
    have hl := H.feed_aux_life (m + 1) (by omega) hm
    have hρm := hρ (m + 1) (by omega) hm
    have hρpos : 0 < T.rho (m + 1) := by linarith
    have hy : 0 < T.rho (m + 1) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρpos _
    have hsq : (5.2e11 : ℝ) ≤ T.rho (m + 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num)] <;> nlinarith
    have hσσ : T.sigmaFlat (m + 1) = T.sigmaFlat m * T.rho (m + 1) ^ (1 / 2 : ℝ) := by
      have hA0 := hAf m (by omega)
      have hA1 := hAf (m + 1) hm
      have e1 : κ * T.Aflat (m + 1) = (κ * T.Aflat m) * T.rho (m + 1) := by
        unfold Tower.TowerData.rho; simp only [Nat.add_sub_cancel]; field_simp
      change Real.sqrt (κ * T.Aflat (m + 1)) =
          Real.sqrt (κ * T.Aflat m) * T.rho (m + 1) ^ (1 / 2 : ℝ)
      rw [e1, Real.sqrt_mul (mul_pos hκ hA0).le, Real.sqrt_eq_rpow (T.rho (m + 1))]
    rw [hσσ] at hl
    have h1 : T.sigmaFlat m * (t - T.t (m + 1)) * T.rho (m + 1) ^ (1 / 2 : ℝ) ≤
        Real.exp 0.0022 * (1.2 * T.rho (m + 1) ^ (1 / 2 : ℝ) + 1.21) := by nlinarith
    by_contra hcon
    push Not at hcon
    have h2 : 1.203 * T.rho (m + 1) ^ (1 / 2 : ℝ) <
        T.sigmaFlat m * (t - T.t (m + 1)) * T.rho (m + 1) ^ (1 / 2 : ℝ) :=
      mul_lt_mul_of_pos_right hcon hy
    nlinarith [Real.exp_pos (0.0022 : ℝ)]
  have hKc_le : Kc ≤ 3.68e-8 * T.sigmaFlat m := by
    rw [hKc]
    have h1 : 1.84 * epsUpTo (T.epsJ Cε) m ≤ 1.84e-8 := by linarith
    have h2 : T.sigmaFlat (m - 1) ≤ T.sigmaFlat m := hσmono (m - 1) m (by omega) (by omega)
    have h3 := hσpos (m - 1) (by omega)
    nlinarith
  have hKc_era : Kc * (t - T.t (m + 1)) ≤ 4.5e-8 := by
    calc Kc * (t - T.t (m + 1)) ≤ 3.68e-8 * T.sigmaFlat m * (t - T.t (m + 1)) :=
          mul_le_mul_of_nonneg_right hKc_le hta
      _ = 3.68e-8 * (T.sigmaFlat m * (t - T.t (m + 1))) := by rw [mul_assoc]
      _ ≤ 3.68e-8 * 1.203 := by nlinarith
      _ ≤ 4.5e-8 := by norm_num
  have hc0_era : c0 * (t - T.t (m + 1)) ≤ 2.2e-6 * T.psi0 (m + 1) := by
    have hSm := hψS2 (m + 1) (by omega) (by omega)
    have hcmp := hψS (m + 1) (by omega) hm
    have hS_le : T.psi0Sched (m + 1) ≤ Real.exp 0.042 * T.psi0 (m + 1) := by
      have h := mul_le_mul_of_nonneg_left hcmp.2.2.1 (Real.exp_pos 0.042).le
      rw [← mul_assoc, ← Real.exp_add, show (0.042 : ℝ) + -0.042 = 0 by norm_num,
          Real.exp_zero, one_mul] at h
      exact h
    obtain ⟨hagree, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
    have hmono₀ : StrictMonoOn T₀.t {i | i ≤ k} := by
      intro a ha b hb hab; rw [← ht a ha, ← ht b hb]; exact hSR.t_mono ha hb hab
    have hT0 : T.psi0Sched (m + 1) = T₀.psi0Sched (m + 1) :=
      ((agrees_scalars T₀ T k hagree hmono₀).2.1 (m + 1) (by omega)).2
    beta_reduce at hem
    rw [← hT0] at hem
    have hS0 := hSm.1
    have hsq : T.psi0Sched (m + 1) ^ 2 ≤ 0.0069 * (Real.exp 0.042 * T.psi0 (m + 1)) := by
      rw [sq]; exact mul_le_mul hSm.2 hS_le hS0.le (by norm_num)
    have hee : Real.exp (-0.05) ^ 2 * Real.exp 0.042 = Real.exp (-0.1 + 0.042) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
    have heps : T.epsJ Cε m ≤ 2.7e-4 * (0.0069 * 0.944) * T.psi0 (m + 1) := by
      rw [mul_pow] at hem
      have h1 : 2.7e-4 * (Real.exp (-0.05) ^ 2 * T.psi0Sched (m + 1) ^ 2) ≤
          2.7e-4 * (Real.exp (-0.05) ^ 2 * (0.0069 * (Real.exp 0.042 * T.psi0 (m + 1)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity)) (by norm_num)
      have h2 : Real.exp (-0.05) ^ 2 * (0.0069 * (Real.exp 0.042 * T.psi0 (m + 1))) =
          0.0069 * (Real.exp (-0.05) ^ 2 * Real.exp 0.042) * T.psi0 (m + 1) := by ring
      rw [h2, hee] at h1
      have h3 : 0.0069 * Real.exp (-0.1 + 0.042) * T.psi0 (m + 1) ≤
          0.0069 * 0.944 * T.psi0 (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp058 (by norm_num)) hψm.1.le
      linarith [hem, h1, h3]
    calc c0 * (t - T.t (m + 1)) =
          T.epsJ Cε m * (T.sigmaFlat m * (t - T.t (m + 1))) := by rw [hc0, mul_assoc]
      _ ≤ T.epsJ Cε m * 1.203 := mul_le_mul_of_nonneg_left hlife hem0
      _ ≤ 2.7e-4 * (0.0069 * 0.944) * T.psi0 (m + 1) * 1.203 :=
        mul_le_mul_of_nonneg_right heps (by norm_num)
      _ ≤ 2.2e-6 * T.psi0 (m + 1) := by linarith [hψm.1]
  have hera : t - T.t (m + 1) ≤ Real.exp 0.0022 * ∑ j ∈ Finset.Ico (m + 1) (k + 1),
      T.varsigma j := by
    have h := H.durations.2.2.1 (m + 2) (by omega) (by omega)
    simpa using h
  obtain ⟨Sς, hSς⟩ : ∃ S : ℝ, S = ∑ j ∈ Finset.Ico (m + 1) (k + 1), T.varsigma j := ⟨_, rfl⟩
  rw [← hSς] at hera
  have hSς0 : 0 ≤ Sς := hSς ▸ Finset.sum_nonneg fun j hj ↦ by grind
  have hδtot : (1 + 1e-5) * (T.qIncr m * Sς) ≤ 0.008 * (1 + 1e-5) := by
    have h := hdeltaTot m hm
    simp only [Tower.TowerData.incrDelta] at h
    rw [← Finset.mul_sum, ← hSς] at h
    unfold Tower.TowerData.ηrel at h
    exact h
  have hunit : ∀ n, n + 1 ≤ k →
      T.sigmaFlat n * T.psi0 (n + 1) ≤
        Real.exp 4e-7 * (T.steer (n + 1) * T.frakA n ^ (1 / 6 : ℝ)) := by
    intro n hn
    have hcmp := (hψS (n + 1) (by omega) hn).2.2.2
    have hsched := (hSR.sched (n + 1) (by omega) hn).1
    have hfA := hfrakA n (by omega)
    have hS : T.psi0Sched (n + 1) = T.steer (n + 1) * T.frakA n ^ (-(1 / 3 : ℝ)) := by
      unfold Tower.TowerData.psi0Sched
      rw [show T.steer (n + 1) = T.steerSched (n + 1) from hsched, Nat.add_sub_cancel]
    have hprod : T.sigmaFlat n * (T.steer (n + 1) * T.frakA n ^ (-(1 / 3 : ℝ))) =
        T.steer (n + 1) * T.frakA n ^ (1 / 6 : ℝ) := by
      rw [hσrpow n (by omega)]
      have : T.frakA n ^ (1 / 6 : ℝ) = T.frakA n ^ (1 / 2 : ℝ) * T.frakA n ^ (-(1 / 3 : ℝ)) := by
        rw [← Real.rpow_add hfA]; norm_num
      rw [this]; ring
    calc T.sigmaFlat n * T.psi0 (n + 1) ≤ T.sigmaFlat n * (Real.exp 4e-7 * T.psi0Sched (n + 1)) :=
          mul_le_mul_of_nonneg_left hcmp (hσpos n (by omega)).le
      _ = Real.exp 4e-7 * (T.sigmaFlat n * (T.steer (n + 1) * T.frakA n ^ (-(1 / 3 : ℝ)))) := by
        rw [hS]; ring
      _ = Real.exp 4e-7 * (T.steer (n + 1) * T.frakA n ^ (1 / 6 : ℝ)) := by rw [hprod]
  have hA0 : 0 ≤ T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ) :=
    mul_nonneg (hsteer0 (m + 1) (by omega) hm) (Real.rpow_nonneg (hfrakA m (by omega)).le _)
  have hQ_era : Q * (t - T.t (m + 1)) ≤ 0.00673 := by
    have hstep1 : Q * (t - T.t (m + 1)) ≤ Q * (Real.exp 0.0022 * Sς) :=
      mul_le_mul_of_nonneg_left hera hQ0
    refine hstep1.trans ?_
    rcases Nat.eq_zero_or_pos m with hm0 | hm1
    · have hsum0 : ∑ i ∈ Finset.range m,
          2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1)) = 0 := by
        cas
      have hQe : Q = 2.4343 * 0.312 * (T.sigmaFlat m * T.psi0 (m + 1)) := by grind
      have hq : T.qIncr m = 0.93 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) := by
        unfold Tower.TowerData.qIncr; rw [ite_eq_left hm0, add_zero]; ac_rfl
      have hu := hunit m hm
      rw [hq] at hδtot
      rw [hQe]
      have h1 : 2.4343 * 0.312 * (T.sigmaFlat m * T.psi0 (m + 1)) * (Real.exp 0.0022 * Sς) ≤
          2.4343 * 0.312 * (Real.exp 4e-7 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) *
            (Real.exp 0.0022 * Sς) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (by norm_num)) (by positivity)
      refine h1.trans ?_
      have h2 : 2.4343 * 0.312 * (Real.exp 4e-7 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) *
          (Real.exp 0.0022 * Sς) =
          2.4343 * 0.312 * Real.exp (0.0022 + 4e-7) *
            ((T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) * Sς) := by
        rw [Real.exp_add]; ac_rfl
      rw [h2]
      have hP : 0 ≤ (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hA0 hSς0
      have h3 := mul_le_mul_of_nonneg_right hexp22 hP
      linarith
    · have hvarpi := H.orr_aux_varpi m hm1 (by omega)
      have hum := hunit m hm
      have hum1 : T.sigmaFlat (m - 1) * T.psi0 m ≤
          Real.exp 4e-7 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) := by
        grind
      have hB0 : 0 ≤ T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ) :=
        mul_nonneg (hsteer0 m hm1 (by omega)) (Real.rpow_nonneg (hfrakA (m - 1) (by omega)).le _)
      have hq : T.qIncr m = 0.93 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) +
          1.91 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) := by
        unfold Tower.TowerData.qIncr; rw [ite_eq_right (by omega)]; ac_rfl
      rw [hq] at hδtot
      have hs : ∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1)) =
          (2.4343 * 0.3124) * ∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ mul_mul_mul_comm _ _ _ _
      have hQe :
          Q = 2 * ((2.4343 * 0.3124) * (∑ i ∈ Finset.range m, T.sigmaFlat i * T.psi0 (i + 1))) +
          2.4343 * 0.312 * (T.sigmaFlat m * T.psi0 (m + 1)) := by grind
      have hQle : Q ≤ Real.exp 4e-7 * (1.5888 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) +
          0.7596 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) := by
        rw [hQe]
        have e0 : 0 < Real.exp 4e-7 := Real.exp_pos _
        have hEA : 0 ≤ Real.exp 4e-7 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) :=
          mul_nonneg e0.le hA0
        linarith
      have h1 : Q * (Real.exp 0.0022 * Sς) ≤
          Real.exp 4e-7 * (1.5888 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) +
          0.7596 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) * (Real.exp 0.0022 * Sς) :=
        mul_le_mul_of_nonneg_right hQle (by positivity)
      refine h1.trans ?_
      have h2 : Real.exp 4e-7 * (1.5888 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) * (Real.exp 0.0022 * Sς) =
          Real.exp (0.0022 + 4e-7) * ((1.5888 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) * Sς) := by
        rw [Real.exp_add]; ac_rfl
      rw [h2]
      have hPA : 0 ≤ (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hA0 hSς0
      have hPB : 0 ≤ (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) * Sς := mul_nonneg hB0 hSς0
      have hP : 0 ≤ (1.5888 * (T.steer m * T.frakA (m - 1) ^ (1 / 6 : ℝ)) +
            0.7596 * (T.steer (m + 1) * T.frakA m ^ (1 / 6 : ℝ))) * Sς := by nlinarith
      have h3 := mul_le_mul_of_nonneg_right hexp22 hP
      linarith
  refine ⟨hQ0, hKc0, hc00, ?_, hc0_era, hKc_era⟩
  have : (Q + Kc) * (t - T.t (m + 1)) = Q * (t - T.t (m + 1)) + Kc * (t - T.t (m + 1)) :=
    add_mul _ _ _
  rw [this]
  linarith

/-- Under the Theorem R inputs the relative angle `delta m` is continuous after `T.t (m + 1)` and
the wave vectors do not vanish after their stage starts. -/
theorem RInputs.angles_aux_cont {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k) :
    ContinuousOn (T.delta m) (Icc (T.t (m + 1)) t) ∧ ∀ j, j ≤ k → ∀ u ∈ Icc (T.t j) t,
      T.xiN j u ≠ 0 := by
  have hSR := H.state.1
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have hat : T.t (m + 1) ≤ t := (hle (m + 1) k hm le_rfl).trans htk
  have hlay : ∀ j, j ≤ k → ContinuousOn (T.xiN j) (Icc (T.t j) t) ∧ ∀ u ∈ Icc (T.t j) t,
      T.xiN j u ≠ 0 := by
    intro j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj1
    · subst hj0
      obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
      have hψc : ContinuousOn T.ψ (Icc 0 t) := hcd.continuousOn
      have hfr : Continuous frameE2 := by
        change Continuous fun b ↦ (-(Real.sin b)) • e 0 + (Real.cos b) • e 1
        exact (Real.continuous_sin.neg.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      have hξfun : T.xiN 0 = fun u ↦ frameE2 (T.ψ u) := by funext u; simp [Tower.TowerData.xiN]
      refine ⟨?_, fun u _ ↦ ?_⟩
      · rw [hξfun, hSR.t_zero]; exact hfr.comp_continuousOn hψc
      · have h1 := (RInputs.prelim_aux_base_data T u).1
        intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    · obtain ⟨R, hK, hwf, hAfl⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ j hj1 hj
      have htin : T.tIn j ≤ T.t j := hle (j - 1) j (by omega) hj
      have htj : T.t j ≤ t := (hle j k hj le_rfl).trans htk
      have hAf4 : (T.bg j t).Aflat = T.Aflat4 j := by
        simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
            Tower.TowerData.bg,
          min_self, min_eq_left (htin.trans htj)]
      have hA4 : 0 < T.Aflat4 j := by rw [← hAf4]; linarith
      obtain ⟨hc, -⟩ := reduced_continuity T j hj1 hκ hA4 t R hK hwf
      obtain ⟨-, -, hnz⟩ := xiN_transport T j hj1 t R hK hwf
      exact ⟨hc.mono (Icc_subset_Icc_left htin), fun u hu ↦ hnz u ⟨htin.trans hu.1, hu.2⟩⟩
  refine ⟨?_, fun j hj ↦ (hlay j hj).2⟩
  have hsubm : Icc (T.t (m + 1)) t ⊆ Icc (T.t m) t :=
    Icc_subset_Icc_left (hle m (m + 1) (by omega) hm)
  obtain ⟨hcm, hnm⟩ := hlay m (by omega)
  obtain ⟨hcm1, hnm1⟩ := hlay (m + 1) hm
  have hz := angle_continuity_aux_zc T m _ (hcm.mono hsubm)
  have hz' := angle_continuity_aux_zc T (m + 1) _ hcm1
  have hp : ContinuousOn (fun u ↦ T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u))
      (Icc (T.t (m + 1)) t) :=
    hz.mul (Complex.continuous_conj.comp_continuousOn hz')
  have hzne : ∀ u ∈ Icc (T.t (m + 1)) t, T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u) ≠
      0 := fun u hu ↦
    mul_ne_zero (angle_rates_aux_zc_ne T m u (hnm u (hsubm hu)))
      ((map_ne_zero _).2 (angle_rates_aux_zc_ne T (m + 1) u (hnm1 u hu)))
  have harg_small : ∀ u ∈ Icc (T.t (m + 1)) t, u < t →
      0 < T.delta m u ∧ T.delta m u ≤ 0.0022 := by
    intro u hu hut
    obtain ⟨-, -, hδ, -⟩ := H.angles_aux_facts m hm u ⟨hu.1, hut⟩
    obtain ⟨h0, h1⟩ := hδ m le_rfl
    have := (hψ (m + 1) (by omega) hm).2
    exact ⟨h0, by nlinarith⟩
  have hslit : ∀ u ∈ Icc (T.t (m + 1)) t, T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u) ∈
      Complex.slitPlane := by
    intro u hu
    have hzu := hzne u hu
    have hoff : ∀ v ∈ Icc (T.t (m + 1)) t, 0 < T.delta m v → T.delta m v ≤ 0.0022 →
        T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v) ∈ Complex.slitPlane := by
      intro v hv h0 h1
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨?_, hzne v hv⟩
      change T.delta m v ≠ Real.pi
      linarith [Real.pi_gt_three]
    rcases lt_or_eq_of_le hu.2 with hut | hut
    · obtain ⟨h0, h1⟩ := harg_small u hu hut
      exact hoff u hu h0 h1
    · subst hut
      rcases lt_or_eq_of_le hat with hat' | hat'
      · set g : ℝ → ℝ := fun v ↦ (T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v)).re -
          (1 / 2) * ‖T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v)‖ with hg
        have hgc : ContinuousOn g (Icc (T.t (m + 1)) u) := by
          rw [hg]
          exact (Complex.continuous_re.comp_continuousOn hp).sub
              (hp.norm.const_smul (1 / 2 : ℝ) |>.congr
            (fun v _ ↦ by simp [smul_eq_mul]))
        have hgpos : ∀ v ∈ Ico (T.t (m + 1)) u, 0 ≤ g v := by
          intro v hv
          obtain ⟨h0, h1⟩ := harg_small v ⟨hv.1, hv.2.le⟩ hv.2
          have hcos : (1 / 2 : ℝ) ≤ Real.cos (T.delta m v) := by cas
          have hre := Complex.norm_mul_cos_arg (T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v))
          have hn : 0 ≤ ‖T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v)‖ := norm_nonneg _
          change 0 ≤ (T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v)).re -
            (1 / 2) * ‖T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v)‖
          have hcos' : (1 / 2 : ℝ) ≤
              Real.cos (Complex.arg (T.zc m v * (starRingEnd ℂ) (T.zc (m + 1) v))) := hcos
          nlinarith
        have : (nhdsWithin u (Ico (T.t (m + 1)) u)).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat'.ne]; exact ⟨hat'.le, le_rfl⟩
        have hgu : 0 ≤ g u := ge_of_tendsto ((hgc u ⟨hat, le_rfl⟩).mono Ico_subset_Icc_self)
          (eventually_nhdsWithin_of_forall hgpos)
        have hnorm : 0 < ‖T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u)‖ := norm_pos_iff.2 hzu
        rw [Complex.mem_slitPlane_iff]
        left
        show 0 < (T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u)).re
        have : 0 ≤ (T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u)).re -
            (1 / 2) * ‖T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u)‖ := hgu
        linarith
      · rw [← hat']
        have hl := hSR.S3_land m (by omega)
        have hp0 := (hψ (m + 1) (by omega) hm).1
        have hp1 := (hψ (m + 1) (by omega) hm).2
        exact hoff (T.t (m + 1)) ⟨le_rfl, hat⟩ (by nlinarith [hl.1]) (by nlinarith [hl.2])
  intro u hu
  unfold Tower.TowerData.delta
  exact ContinuousAt.comp_continuousWithinAt (f := fun u ↦
      T.zc m u * (starRingEnd ℂ) (T.zc (m + 1) u))
    (Complex.continuousAt_arg (hslit u hu)) (hp u hu)

/-- The relative angle `delta m` stays in
`[(0.175 e^{-0.008(1 + 1e-5)} - 0.9725e-4) ψ₀, (0.311 + 0.9725e-4) ψ₀]` after `T.t (m + 1)`, and it
never rises more than `1e-4 ψ₀` above an earlier value. -/
theorem RInputs.angles_aux_row {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm : m + 1 ≤ k) :
    ∀ u ∈ Icc (T.t (m + 1)) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 (m + 1) ≤ T.delta m u ∧
      T.delta m u ≤ (0.311 + 0.9725e-4) * T.psi0 (m + 1) ∧ 0 < T.delta m u ∧
      ∀ v ∈ Icc (T.t (m + 1)) u, T.delta m u ≤ T.delta m v + 1e-4 * T.psi0 (m + 1) := by
  have hSR := H.state.1
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have hψm := hψ (m + 1) (by omega) hm
  have hat : T.t (m + 1) ≤ t := (hle (m + 1) k hm le_rfl).trans htk
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q =
      2 * (∑ i ∈ Finset.range m, 2.4343 * T.sigmaFlat i * (0.3124 * T.psi0 (i + 1))) +
    2.4343 * T.sigmaFlat m * (0.312 * T.psi0 (m + 1)) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = 2 * (1.84 * epsUpTo (T.epsJ Cε) m * T.sigmaFlat (m - 1)) :=
    ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = T.epsJ Cε m * T.sigmaFlat m := ⟨_, rfl⟩
  obtain ⟨hQ0, hKc0, hc00, hLera, hcera, hKera⟩ := H.angles_aux_budget m hm
  rw [← hQ, ← hKc] at hLera
  rw [← hQ] at hQ0
  rw [← hKc] at hKc0 hKera
  rw [← hc0] at hc00 hcera
  obtain ⟨hcont, -⟩ := H.angles_aux_cont m hm
  have hland := hSR.S3_land m (by omega)
  have hder : ∀ s ∈ Ioo (T.t (m + 1)) t, ∃ r : ℝ, HasDerivAt (T.delta m) r s ∧
      r ≤ Kc * T.delta m s + c0 ∧ -((Q + Kc) * T.delta m s) - c0 ≤ r := by
    intro s hs
    obtain ⟨r, hd, hup, hlo⟩ := H.angles_aux_rate m hm s hs
    rw [← hKc, ← hc0] at hup
    rw [← hQ, ← hKc, ← hc0] at hlo
    exact ⟨r, hd, hup, hlo⟩
  have hdiff : ∀ s ∈ Ioo (T.t (m + 1)) t, DifferentiableAt ℝ (T.delta m) s := fun s hs ↦ by
    obtain ⟨r, hd, -, -⟩ := hder s hs; exact hd.differentiableAt
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
  have hexpK : Real.exp 4.5e-8 ≤ 1 + 1e-7 := by cega
  obtain ⟨-, hlow⟩ := scalar_comparison (T.delta m) (T.t (m + 1)) t hcont hdiff
  have hL0 : 0 ≤ Q + Kc := add_nonneg hQ0 hKc0
  have hfloor : ∀ u ∈ Icc (T.t (m + 1)) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 (m + 1) ≤ T.delta m u := by
    intro u hu
    have h := hlow (Q + Kc) c0 hL0 hc00 (fun s hs ↦ by
      obtain ⟨r, hd, -, hlo⟩ := hder s hs
      rw [hd.deriv]; exact hlo) u hu
    have hua : u - T.t (m + 1) ≤ t - T.t (m + 1) := by linarith [hu.2]
    have h1 : Real.exp (-(0.008 * (1 + 1e-5))) ≤ Real.exp (-((Q + Kc) * (u - T.t (m + 1)))) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hua hL0])
    have h2 : c0 * (u - T.t (m + 1)) ≤ 2.2e-6 * T.psi0 (m + 1) :=
      (mul_le_mul_of_nonneg_left hua hc00).trans hcera
    have h3 : 0.175 * T.psi0 (m + 1) * Real.exp (-(0.008 * (1 + 1e-5))) ≤
        T.delta m (T.t (m + 1)) * Real.exp (-((Q + Kc) * (u - T.t (m + 1)))) :=
      mul_le_mul hland.1 h1 (Real.exp_pos _).le (le_trans (by nlinarith [hψm.1]) hland.1)
    nlinarith [hψm.1]
  have hpos : ∀ u ∈ Icc (T.t (m + 1)) t, 0 < T.delta m u := fun u hu ↦ by
    have := hfloor u hu; nlinarith [hψm.1]
  have hupper : ∀ v ∈ Icc (T.t (m + 1)) t, ∀ u ∈ Icc v t,
      T.delta m u ≤ (T.delta m v + 2.2e-6 * T.psi0 (m + 1)) * (1 + 1e-7) := by
    intro v hv u hu
    have hsub : Icc v t ⊆ Icc (T.t (m + 1)) t := Icc_subset_Icc_left hv.1
    obtain ⟨hup, -⟩ := scalar_comparison (T.delta m) v t (hcont.mono hsub)
      (fun s hs ↦ hdiff s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩)
    have h := hup Kc c0 hKc0 hc00 (fun w hw ↦ (hpos w (hsub hw)).le) (fun s hs ↦ by
      obtain ⟨r, hd, hhi, -⟩ := hder s ⟨lt_of_le_of_lt hv.1 hs.1, hs.2⟩
      rw [hd.deriv]; exact hhi) u hu
    have huv : u - v ≤ t - T.t (m + 1) := by linarith [hu.2, hv.1]
    have h1 : c0 * (u - v) ≤ 2.2e-6 * T.psi0 (m + 1) :=
      (mul_le_mul_of_nonneg_left huv hc00).trans hcera
    have h2 : Real.exp (Kc * (u - v)) ≤ 1 + 1e-7 :=
      (Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_left huv hKc0).trans hKera)).trans hexpK
    have hδv := (hpos v hv).le
    calc T.delta m u ≤ (T.delta m v + c0 * (u - v)) * Real.exp (Kc * (u - v)) := h
      _ ≤ (T.delta m v + 2.2e-6 * T.psi0 (m + 1)) * (1 + 1e-7) :=
          mul_le_mul (by linarith) h2 (Real.exp_pos _).le (by nlinarith [hψm.1])
  have hcap : ∀ u ∈ Icc (T.t (m + 1)) t, T.delta m u ≤ (0.311 + 0.9725e-4) * T.psi0 (m + 1) := by
    intro u hu
    have hup := hupper (T.t (m + 1)) ⟨le_rfl, hat⟩ u hu
    linarith only [hup, hland.2, hψm.1]
  intro u hu
  refine ⟨hfloor u hu, hcap u hu, hpos u hu, fun v hv ↦ ?_⟩
  have hvI : v ∈ Icc (T.t (m + 1)) t := ⟨hv.1, hv.2.trans hu.2⟩
  have h := hupper v hvI u ⟨hv.2, hu.2⟩
  have hcv := hcap v hvI
  nlinarith [hψm.1, (hpos v hvI).le]

/-- On `[T.t k, t]` the wave vectors are nonzero, the newest tilt is at most `7e-4 ψ₀ k`, the angles
are in `(0, π)`, and each older tilt is the newest one plus the relative angles in between. -/
theorem RInputs.angles_aux_fanU {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ u ∈ Icc (T.t k) t, (∀ i, i ≤ k → T.xiN i u ≠ 0) ∧ |T.tauTilt k u| ≤ 7e-4 * T.psi0 k ∧
      ∀ m, m ≤ k → T.phiAng m u ∈ Ioo 0 Real.pi ∧
        T.tauTilt m u = T.tauTilt k u + ∑ j ∈ Finset.Ico m k, T.delta j u := by
  intro u hu
  have hk := H.hk
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, hψtail, -⟩ := H.prelim
  obtain ⟨-, hnzall⟩ := H.angles_aux_cont 0 hk
  have hnz : ∀ i, i ≤ k → T.xiN i u ≠ 0 := fun i hi ↦
    hnzall i hi u ⟨(hle i k hi le_rfl).trans hu.1, hu.2⟩
  have hψk := hψ k hk le_rfl
  have hexc := H.cls.excursion u hu
  have hτk : |T.tauTilt k u| ≤ 7e-4 * T.psi0 k := by
    rcases le_or_gt u (T.manStart (k + 1)) with h1 | h1
    · rw [hexc.1 h1, abs_zero]; nlinarith [hψk.1]
    · have h2 := hexc.2 h1.le
      obtain ⟨-, -, -, h3⟩ := H.durations.2.2.2.1 (h1.le.trans hu.2)
      have hb := Real.exp_bound (x := 0.05) (by norm_num) (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
      norm_num at hb; rw [abs_le] at hb
      nlinarith [hψk.1, hb.2]
  have hbook := fan_bookkeeping T k u (fun j ↦ (0.311 + 0.9725e-4) * T.psi0 (j + 1)) hnz
    (hτk.trans (by nlinarith [hψk.2]))
    (fun j hj ↦ by
      obtain ⟨-, hcap, hpos, -⟩ :=
        H.angles_aux_row j (by omega) u ⟨(hle (j + 1) k (by omega) le_rfl).trans hu.1, hu.2⟩
      exact ⟨hpos, hcap⟩)
    (fun m' hm' ↦ by
      rcases lt_or_eq_of_le hm' with hlt' | heq
      · have h2 := hψtail m' (by omega)
        have h3 := (hψ (m' + 1) (by omega) (by omega)).2
        rw [← Finset.mul_sum]
        nlinarith
      · subst heq; norm_num)
  exact ⟨hnz, hτk, fun m' hm' ↦ ⟨(hbook m' hm').1, (hbook m' hm').2.2.1⟩⟩

/-- The angles of Theorem R. On `[T.t k, t]` every older relative angle `delta m` lies in its band
with a positive lower bound, never rises much above earlier values, has positive tilt bounded by
`(0.3118 + 0.9725e-4) ψ₀`, and consecutive angles have ratio at least `0.493 ρ^{1/3}`. Every wave
vector is nonzero with angle in `(0, π)`. -/
theorem RInputs.angles {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    (∀ m, m + 1 ≤ k → ∀ u ∈ Icc (T.t k) t,
      (0.175 * Real.exp (-(0.008 * (1 + 1e-5))) - 0.9725e-4) * T.psi0 (m + 1) ≤ T.delta m u ∧
      T.delta m u ≤ (0.311 + 0.9725e-4) * T.psi0 (m + 1) ∧ 0 < T.delta m u ∧
      (∀ v ∈ Icc (T.t (m + 1)) u, T.delta m u ≤ T.delta m v + 1e-4 * T.psi0 (m + 1)) ∧
      0 < T.tauTilt m u ∧ T.tauTilt m u ≤ (0.3118 + 0.9725e-4) * T.psi0 (m + 1) ∧
      (m + 2 ≤ k → 0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) ≤ T.delta m u / T.delta (m + 1) u)) ∧
    (∀ m, m ≤ k → ∀ u ∈ Icc (T.t k) t, T.xiN m u ≠ 0 ∧ T.phiAng m u ∈ Ioo 0 Real.pi) := by
  have hSR := H.state.1
  have hk := H.hk
  have hκ := H.prelim_aux_kpos
  obtain ⟨ht, hle, htk, hlt⟩ := H.prelim_aux_times
  obtain ⟨hψ, hψratio, hψanti, hψtail, -⟩ := H.prelim
  refine ⟨fun m hm u hu ↦ ?_, fun m hm u hu ↦ ?_⟩
  · have huI : u ∈ Icc (T.t (m + 1)) t := ⟨(hle (m + 1) k hm le_rfl).trans hu.1, hu.2⟩
    obtain ⟨hfl, hcap, hpos, hmono⟩ := H.angles_aux_row m hm u huI
    obtain ⟨hnz, hτk, hbook⟩ := H.angles_aux_fanU u hu
    obtain ⟨-, hτm⟩ := hbook m (by omega)
    have hψm := hψ (m + 1) (by omega) hm
    have hψk := hψ k hk le_rfl
    have hτabs := abs_le.1 hτk
    have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
    have hflnum : 0.1735 * T.psi0 (m + 1) ≤ T.delta m u := by nlinarith
    have hδj : ∀ j ∈ Finset.Ico m k, 0 < T.delta j u ∧
        T.delta j u ≤ (0.311 + 0.9725e-4) * T.psi0 (j + 1) := by
      intro j hj
      have hj' := (Finset.mem_Ico.1 hj).2
      obtain ⟨-, hc, hp, -⟩ :=
        H.angles_aux_row j (by omega) u ⟨(hle (j + 1) k (by omega) le_rfl).trans hu.1, hu.2⟩
      exact ⟨hp, hc⟩
    have hsum_ge : T.delta m u ≤ ∑ j ∈ Finset.Ico m k, T.delta j u :=
      Finset.single_le_sum (fun j hj ↦ (hδj j hj).1.le) (Finset.mem_Ico.2 ⟨le_rfl, by omega⟩)
    have hanti : T.psi0 k ≤ T.psi0 (m + 1) := hψanti (m + 1) k (by omega) hm le_rfl
    refine ⟨hfl, hcap, hpos, hmono, ?_, ?_, ?_⟩
    · rw [hτm]; nlinarith [hτabs.1, hψk.1]
    · rw [hτm]
      have hsum_le : ∑ j ∈ Finset.Ico m k, T.delta j u ≤ ∑ j ∈ Finset.Ico m k,
          (0.311 + 0.9725e-4) * T.psi0 (j + 1) :=
        Finset.sum_le_sum fun j hj ↦ (hδj j hj).2
      rw [← Finset.mul_sum] at hsum_le
      rcases Nat.lt_or_ge (m + 1) k with hm2 | hm1
      · have hsplit : ∑ j ∈ Finset.Ico m k, T.psi0 (j + 1) =
            T.psi0 (m + 1) + ∑ j ∈ Finset.Ico (m + 1) k, T.psi0 (j + 1) :=
              Finset.sum_eq_sum_Ico_succ_bot (by omega) _
        have htail := hψtail (m + 1) hm2
        have hrat := hψratio (m + 1) (by omega) hm2
        have hanti2 : T.psi0 k ≤ T.psi0 (m + 2) := hψanti (m + 2) k (by omega) hm2 le_rfl
        rw [hsplit] at hsum_le
        nlinarith [hτabs.2, hψk.1, hψm.1]
      · have hkm : k = m + 1 := by omega
        subst hkm
        simp only [Nat.Ico_succ_singleton, Finset.sum_singleton] at hsum_le ⊢
        nlinarith [hτabs.2, hψm.1]
    · intro hm2
      obtain ⟨-, hcap1, hpos1, -⟩ :=
        H.angles_aux_row (m + 1) hm2 u ⟨(hle (m + 2) k hm2 le_rfl).trans hu.1, hu.2⟩
      rw [le_div_iff₀ hpos1]
      obtain ⟨hψS, -, -, -, -, -, -, -, -, hρ, -⟩ := schedule_sizes T k Cg H.state
      obtain ⟨fA, ρ', hG, _, _, hθ⟩ := schedule_prefix T k hSR.toStateCore
      have hAf : ∀ i, i ≤ k → 0 < T.Aflat i := hSR.Aflat_pos
      have hfm : 0 < T.frakA m := mul_pos hκ (hAf m (by omega))
      have hρm : 0 < T.rho (m + 1) := by have := hρ (m + 1) (by omega) (by omega); linarith
      have hsteer1 : T.steer (m + 1) = T.steerSched (m + 1) :=
        (hSR.sched (m + 1) (by omega) (by omega)).1
      have hsteer2 : T.steer (m + 2) = T.steerSched (m + 2) := (hSR.sched (m + 2) (by omega) hm2).1
      have hθle : T.steerSched (m + 2) ≤ T.steerSched (m + 1) := by
        rw [← hθ (m + 2) (by omega), ← hθ (m + 1) (by omega)]
        rcases Nat.eq_zero_or_pos m with hm0 | hm1
        · subst hm0
          unfold Schedule.steerR; simp
        · exact (Schedule.steer_small fA ρ' hG).2.1 m hm1
      have hθpos : 0 ≤ T.steerSched (m + 2) := by
        rw [← hθ (m + 2) (by omega)]; exact ((Schedule.Lm_le_pos_aux fA ρ' hG).1 (m + 2)).le
      have hS1 : T.psi0Sched (m + 1) = T.steerSched (m + 1) * T.frakA m ^ (-(1 / 3 : ℝ)) := by rfl
      have hfA2 : T.frakA (m + 1) = T.frakA m * T.rho (m + 1) := by
        unfold Tower.TowerData.frakA Tower.TowerData.rho
        have := hAf m (by omega)
        simp only [Nat.add_sub_cancel]; field_simp
      have hS2 : T.psi0Sched (m + 2) =
          T.steerSched (m + 2) * (T.frakA m ^ (-(1 / 3 : ℝ)) * T.rho (m + 1) ^ (-(1 / 3 : ℝ))) := by
        unfold Tower.TowerData.psi0Sched
        rw [show m + 2 - 1 = m + 1 by omega, hfA2, Real.mul_rpow hfm.le hρm.le]
      have hlo := (hψS (m + 1) (by omega) (by omega)).2.2.1
      have hhi := (hψS (m + 2) (by omega) hm2).2.2.2
      rw [hS1] at hlo
      rw [hS2] at hhi
      set X := T.frakA m ^ (-(1 / 3 : ℝ))
      have hX0 : 0 < X := Real.rpow_pos_of_pos hfm _
      have hrr : T.rho (m + 1) ^ (1 / 3 : ℝ) * T.rho (m + 1) ^ (-(1 / 3 : ℝ)) = 1 := by cas
      have he1 : (0.9588 : ℝ) ≤ Real.exp (-0.042) := by cega
      have he2 : Real.exp 4e-7 ≤ 1.000001 := by cega
      have hup : 0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) * T.delta (m + 1) u ≤
          0.493 * (0.311 + 0.9725e-4) * 1.000001 * (T.steerSched (m + 2) * X) := by
        have h1 : T.delta (m + 1) u ≤ (0.311 + 0.9725e-4) * (Real.exp 4e-7 *
            (T.steerSched (m + 2) * (X * T.rho (m + 1) ^ (-(1 / 3 : ℝ))))) :=
          hcap1.trans (mul_le_mul_of_nonneg_left hhi (by norm_num))
        have h2 : 0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) * T.delta (m + 1) u ≤
            0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) * ((0.311 + 0.9725e-4) * (Real.exp 4e-7 *
              (T.steerSched (m + 2) * (X * T.rho (m + 1) ^ (-(1 / 3 : ℝ)))))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : 0.493 * T.rho (m + 1) ^ (1 / 3 : ℝ) * ((0.311 + 0.9725e-4) * (Real.exp 4e-7 *
              (T.steerSched (m + 2) * (X * T.rho (m + 1) ^ (-(1 / 3 : ℝ)))))) =
            0.493 * (0.311 + 0.9725e-4) * Real.exp 4e-7 * (T.steerSched (m + 2) * X) *
              (T.rho (m + 1) ^ (1 / 3 : ℝ) * T.rho (m + 1) ^ (-(1 / 3 : ℝ))) := by ac_rfl
        rw [h3, hrr, mul_one] at h2
        have hP : 0 ≤ T.steerSched (m + 2) * X := mul_nonneg hθpos hX0.le
        nlinarith [mul_le_mul_of_nonneg_right he2 hP]
      have hlow : 0.1735 * 0.9588 * (T.steerSched (m + 1) * X) ≤ T.delta m u := by
        refine le_trans ?_ hflnum
        have hP : 0 ≤ T.steerSched (m + 1) * X := mul_nonneg (hθpos.trans hθle) hX0.le
        nlinarith [mul_le_mul_of_nonneg_right he1 hP]
      have hθX : T.steerSched (m + 2) * X ≤ T.steerSched (m + 1) * X :=
        mul_le_mul_of_nonneg_right hθle hX0.le
      linarith [mul_nonneg (hθpos.trans hθle) hX0.le]
  · obtain ⟨hnz, -, hbook⟩ := H.angles_aux_fanU u hu
    exact ⟨hnz m hm, (hbook m hm).1⟩

/-- An upper bound on `[a, t)` passes to `t` for a function continuous from the left at `t`. -/
theorem RInputs.closed_aux_limle (f : ℝ → ℝ) (a t hi : ℝ) (hat : a < t)
    (hf : ContinuousWithinAt f (Ico a t) t) (h : ∀ u ∈ Ico a t, f u ≤ hi) : f t ≤ hi := by
  have : (nhdsWithin t (Ico a t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hat.ne]; exact ⟨hat.le, le_rfl⟩
  exact le_of_tendsto hf (eventually_nhdsWithin_of_forall h)

/-- Under the Theorem R inputs the quantities in the stage condition are continuous up to `t`: wave
vector norms, propagator norms and the stirrer angle. -/
theorem RInputs.closed_aux_cont {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (m : ℕ) (hm1 : 1 ≤ m)
    (hmk : m ≤ k) :
    ContinuousOn (fun u ↦ ‖T.xi m u‖) (Icc (T.tIn m) t) ∧
    (∀ v ∈ Icc (T.tIn m) t, ContinuousOn (fun u ↦ ‖T.Phi m u v‖) (Icc (T.tIn m) t) ∧
      ContinuousOn (fun u ↦ ‖T.Phi m v u‖) (Icc (T.tIn m) t)) ∧
    ContinuousOn (fun u ↦ ‖T.Phi m u u‖) (Icc (T.tIn m) t) ∧ ContinuousOn T.ψ (Icc 0 t) := by
  have hκ := H.prelim_aux_kpos
  obtain ⟨_, hle, htk, _⟩ := H.prelim_aux_times
  obtain ⟨R, hK, hwf, hAfl⟩ := H.prelim_aux_kinWF t ⟨htk, le_rfl⟩ m hm1 hmk
  have htin : T.tIn m ≤ T.t m := hle (m - 1) m (by omega) hmk
  have htm : T.t m ≤ t := (hle m k hmk le_rfl).trans htk
  have hAf4 : (T.bg m t).Aflat = T.Aflat4 m := by
    simp only [Tower.TowerData.Aflat4, Tower.TowerData.Glt, Background.Aflat, Background.G,
        Tower.TowerData.bg,
      min_self, min_eq_left (htin.trans htm)]
  have hA4 : 0 < T.Aflat4 m := by rw [← hAf4]; linarith
  obtain ⟨-, hxi, -, -, -, hΦ⟩ := reduced_continuity T m hm1 hκ hA4 t R hK hwf
  have hΦn : ContinuousOn (fun p : ℝ × ℝ ↦ ‖T.Phi m p.1 p.2‖)
      (Icc (T.tIn m) t ×ˢ Icc (T.tIn m) t) := hΦ.norm
  obtain ⟨-, -, -, -, ⟨hcd, -, -⟩, -⟩ := isPartialRun_pins T₀ T k c βnext t H.run
  refine ⟨hxi, fun v hv ↦ ⟨?_, ?_⟩, ?_, hcd.continuousOn⟩
  · have hp : ContinuousOn (fun u : ℝ ↦ (u, v)) (Icc (T.tIn m) t) := continuousOn_id.prodMk
        continuousOn_const
    have h := hΦn.comp hp (fun u hu ↦ ⟨hu, hv⟩)
    exact h
  · have hp : ContinuousOn (fun u : ℝ ↦ (v, u)) (Icc (T.tIn m) t) := continuousOn_const.prodMk
        continuousOn_id
    have h := hΦn.comp hp (fun u hu ↦ ⟨hv, hu⟩)
    exact h
  · have hp : ContinuousOn (fun u : ℝ ↦ (u, u)) (Icc (T.tIn m) t) := continuousOn_id.prodMk
        continuousOn_id
    have h := hΦn.comp hp (fun u hu ↦ ⟨hu, hu⟩)
    exact h

/-- The stage condition holds at the end time `t > T.t k`, by passing the bounds on `[T.t k, t)` to
the limit. -/
theorem RInputs.closed_aux_end {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) (htk : T.t k < t) :
    Tower.StageCond T₀ T k t := by
  have hSR := H.state.1
  have hk := H.hk
  obtain ⟨ht, hle, -, hlt⟩ := H.prelim_aux_times
  obtain ⟨hψ, -, -, -, -⟩ := H.prelim
  have htk0 : T₀.t k = T.t k := (ht k le_rfl).symm
  have htt : t ∈ Icc (T.t k) t := ⟨htk.le, le_rfl⟩
  have pick : ∀ u', u' < t → max u' (T.t k) ∈ Ico (T.t k) t ∧ u' ≤ max u' (T.t k) := fun u' hu' ↦
    ⟨⟨le_max_right _ _, max_lt hu' htk⟩, le_max_left _ _⟩
  have hexplo : (0.99199 : ℝ) ≤ Real.exp (-(0.008 * (1 + 1e-5))) := by cega
  have hexp81 : Real.exp (0.008 * (1 + 1e-5) + 1e-6) ≤ 1.01 := by cega
  have hexp46 : Real.exp 0.0046 ≤ 1.00462 := by cega
  have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(0.9725e-6)) := by cega
  have hWcore : ∀ m, m + 1 ≤ k → ∀ s ∈ Ico (T.t k) t, T.WindowsBcore m (T.tIn m) s := by
    intro m hm s hs
    obtain ⟨hWB, hWc, -, -, -, -⟩ := H.weak s hs
    rcases Nat.lt_or_ge (m + 1) k with h2 | h2
    · exact (hWB m h2).toWindowsBcore
    · exact hWc m (by omega)
  have core : ∀ m, m + 1 ≤ k → T.WindowsBcore m (T.tIn m) t := by
    intro m hm
    have hψm := hψ (m + 1) (by omega) hm
    have htink : T.tIn m ≤ T.t k := hle (m - 1) k (by omega) le_rfl
    obtain ⟨hfl, hcap, hpos, hmono, _, hτle, -⟩ := H.angles.1 m hm t htt
    obtain ⟨-, -, hclo, hchi, -⟩ := H.torque m hm t htt
    have hland := hSR.S2_land m (by omega)
    obtain ⟨hAlo, hAhi, -⟩ := (H.orr m (by omega)).1 t htt
    refine ⟨fun u' hu' hg ↦ ?_, fun u' hu' hg ↦ ?_, fun u' hu' v hv ↦ ?_, fun u' hu' hg ↦ ?_,
      fun u' hu' hg ↦ ?_, fun hm1 u' hu' v hv hg ↦ ?_⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).clock u' ⟨hu'.1, hle'⟩ hg
      · rw [he]; exact ⟨by linarith [hland.1], by linarith⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).angle u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        refine ⟨le_trans ?_ hfl, hcap.trans ?_⟩
        · nlinarith [hψm.1]
        · nlinarith [hψm.1]
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).angle_mono u' ⟨hu'.1, hle'⟩ v hv
      · rw [he] at hv ⊢; exact hmono v hv
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).grad u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        exact ⟨(Real.exp_le_exp.2 (by norm_num)).trans hAlo,
            hAhi.trans (Real.exp_le_exp.2 (by norm_num))⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hWcore m hm _ hs).tilt u' ⟨hu'.1, hle'⟩ hg
      · rw [he]; nlinarith [hψm.1]
    · obtain ⟨-, hΦc, hΦd, -⟩ := H.closed_aux_cont m hm1 (by omega)
      rcases lt_or_eq_of_le hu'.2 with hlu | heu
      · rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, hle'⟩ := pick (max u' v) (max_lt hlu hlv)
          exact (hWcore m hm _ hs).deform hm1 u' ⟨hu'.1, (le_max_left _ _).trans hle'⟩
            v ⟨hv.1, (le_max_right _ _).trans hle'⟩ hg
        · rw [hev]
          obtain ⟨hs, -⟩ := pick u' hlu
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m u' w‖) (Ico (max u' (T.t k)) t) t :=
            ((hΦc u' hu').2 t ⟨hu'.1.trans hu'.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hu'.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m u' w‖) _ t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have huw : u' ≤ w := (le_max_left _ _).trans hw.1
          exact (hWcore m hm w hwI).deform hm1 u' ⟨hu'.1, huw⟩ w ⟨hu'.1.trans huw, le_rfl⟩
              (hu'.1.trans huw)
      · rw [heu]
        rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, -⟩ := pick v hlv
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m w v‖) (Ico (max v (T.t k)) t) t :=
            ((hΦc v hv).1 t ⟨hv.1.trans hv.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hv.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m w v‖) _ t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have hvw : v ≤ w := (le_max_left _ _).trans hw.1
          exact (hWcore m hm w hwI).deform hm1 w ⟨hv.1.trans hvw, le_rfl⟩ v ⟨hv.1, hvw⟩ hg
        · rw [hev]
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m w w‖) (Ico (T.t k) t) t :=
            (hΦd t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m w w‖) _ t _ htk hcw fun w hw ↦ ?_
          have htinw : T.tIn m ≤ w := htink.trans hw.1
          exact (hWcore m hm w hw).deform hm1 w ⟨htinw, le_rfl⟩ w ⟨htinw, le_rfl⟩ htinw
  unfold Tower.StageCond
  refine ⟨fun m hm2 ↦ ⟨core m (by omega), fun u' hu' hg ↦ ?_⟩, fun m hmk ↦ core m (by omega),
    fun m hm1 hmk ↦ ⟨?_, fun hm ↦ ?_⟩, fun u' hu' ↦ ?_, fun u' hu' ↦ ?_, fun u' hu' ↦ ?_⟩
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      obtain ⟨hWB, -, -, -, -, -⟩ := H.weak _ hs
      exact (hWB m hm2).ratio u' ⟨hu'.1, hle'⟩ hg
    · rw [he]
      have h := (H.angles.1 m (by omega) t htt).2.2.2.2.2.2 hm2
      have hρpos : 0 < T.rho (m + 1) := by
        unfold Tower.TowerData.rho
        exact div_pos (hSR.Aflat_pos (m + 1) (by omega)) (hSR.Aflat_pos _ (by omega))
      have hρ0 : 0 ≤ T.rho (m + 1) ^ (1 / 3 : ℝ) := (Real.rpow_pos_of_pos hρpos _).le
      nlinarith
  · have hLs : ∀ s ∈ Ico (T.t k) t, T.IntervalL m (T.tIn m) s := fun s hs ↦
        ((H.weak s hs).2.2.1 m hm1 hmk).1
    obtain ⟨hxic, hΦc, hΦd, -⟩ := H.closed_aux_cont m hm1 hmk
    have htink : T.tIn m ≤ T.t k := hle (m - 1) k (by omega) le_rfl
    have hAf := hSR.Aflat_pos m hmk
    refine ⟨fun u' hu' hg ↦ ?_, fun u' hu' hg ↦ ?_, fun u' hu' ↦ ?_, fun u' hu' v hv ↦ ?_⟩
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).A_window u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        obtain ⟨hAlo, hAhi, -⟩ := (H.orr m hmk).1 t htt
        rw [le_div_iff₀ hAf] at hAlo
        rw [div_le_iff₀ hAf] at hAhi
        constructor
        · nlinarith [mul_le_mul_of_nonneg_right hhalf hAf.le]
        · nlinarith [mul_le_mul_of_nonneg_right hexp81 hAf.le]
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).Omega_le u' ⟨hu'.1, hle'⟩ hg
      · rw [he]
        rcases Nat.lt_or_ge m k with hmk' | hmk'
        · obtain ⟨-, -, -, hchi, hΩpos⟩ := H.torque m (by omega) t htt
          obtain ⟨hσle, hσpos⟩ := H.past.2.1 m (by omega)
          have hσF0 : 0 ≤ T.sigmaFlat m := Real.sqrt_nonneg _
          have hΩeq : T.Omega m t = T.clock m t * T.sigmaS2 m := by
            unfold Tower.TowerData.clock; field_simp
          rw [abs_of_pos hΩpos, hΩeq]
          calc T.clock m t * T.sigmaS2 m ≤
                (2.42 + 0.003 * (1 + 1e-5)) * (Real.exp 0.0046 * T.sigmaFlat m) :=
                mul_le_mul hchi hσle hσpos.le (by norm_num)
            _ ≤ 3.3 * T.sigmaFlat m := by nlinarith
        · have hmk2 : m = k := le_antisymm hmk hmk'
          subst hmk2
          obtain ⟨h0, h1⟩ := H.cls.leverClock t htt
          rw [abs_of_nonneg h0]; linarith
    · rcases lt_or_eq_of_le hu'.2 with hl | he
      · obtain ⟨hs, hle'⟩ := pick u' hl
        exact (hLs _ hs).stretch u' ⟨hu'.1, hle'⟩
      · rw [he]
        have hcw : ContinuousWithinAt (fun w ↦ ‖T.xi m w‖) (Ico (T.t k) t) t :=
          (hxic t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
        exact RInputs.closed_aux_limle (fun w ↦ ‖T.xi m w‖) _ t _ htk hcw fun w hw ↦
          (hLs w hw).stretch w ⟨htink.trans hw.1, le_rfl⟩
    · rcases lt_or_eq_of_le hu'.2 with hlu | heu
      · rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, hle'⟩ := pick (max u' v) (max_lt hlu hlv)
          exact (hLs _ hs).deform u' ⟨hu'.1, (le_max_left _ _).trans hle'⟩ v ⟨hv.1,
              (le_max_right _ _).trans hle'⟩
        · rw [hev]
          obtain ⟨hs, -⟩ := pick u' hlu
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m w u'‖) (Ico (max u' (T.t k)) t) t :=
            ((hΦc u' hu').1 t ⟨hu'.1.trans hu'.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hu'.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m w u'‖) _ t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have huw : u' ≤ w := (le_max_left _ _).trans hw.1
          exact (hLs w hwI).deform u' ⟨hu'.1, huw⟩ w ⟨hu'.1.trans huw, le_rfl⟩
      · rw [heu]
        rcases lt_or_eq_of_le hv.2 with hlv | hev
        · obtain ⟨hs, -⟩ := pick v hlv
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m v w‖) (Ico (max v (T.t k)) t) t :=
            ((hΦc v hv).2 t ⟨hv.1.trans hv.2, le_rfl⟩).mono
              fun w hw ↦ ⟨hv.1.trans ((le_max_left _ _).trans hw.1), hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m v w‖) _ t _ hs.2 hcw fun w hw ↦ ?_
          have hwI : w ∈ Ico (T.t k) t := ⟨(le_max_right _ _).trans hw.1, hw.2⟩
          have hvw : v ≤ w := (le_max_left _ _).trans hw.1
          exact (hLs w hwI).deform w ⟨hv.1.trans hvw, le_rfl⟩ v ⟨hv.1, hvw⟩
        · rw [hev]
          have hcw : ContinuousWithinAt (fun w ↦ ‖T.Phi m w w‖) (Ico (T.t k) t) t :=
            (hΦd t ⟨htink.trans htk.le, le_rfl⟩).mono fun w hw ↦ ⟨htink.trans hw.1, hw.2.le⟩
          refine RInputs.closed_aux_limle (fun w ↦ ‖T.Phi m w w‖) _ t _ htk hcw fun w hw ↦ ?_
          have htinw : T.tIn m ≤ w := htink.trans hw.1
          exact (hLs w hw).deform w ⟨htinw, le_rfl⟩ w ⟨htinw, le_rfl⟩
  · have hψm := hψ (m + 1) (by omega) hm
    refine ⟨fun u' hu' ↦ ?_⟩
    rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (((H.weak _ hs).2.2.1 m hm1 hmk).2 hm).tilt u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨-, -, -, -, hτpos, hτle, -⟩ := H.angles.1 m hm t htt
      exact ⟨hτpos.le, by nlinarith [hψm.1]⟩
  · rw [htk0] at hu'
    have h0 := (H.cls.leverClock u' hu').1
    have hσ : 0 ≤ 1e-6 * T₀.sigmaFlat k := by unfold Tower.TowerData.sigmaFlat; positivity
    linarith
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (H.weak _ hs).2.2.2.2.1 u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨hAlo, hAhi, -⟩ := (H.orr k le_rfl).1 t htt
      exact ⟨(Real.exp_le_exp.2 (by norm_num)).trans hAlo,
          hAhi.trans (Real.exp_le_exp.2 (by norm_num))⟩
  · rcases lt_or_eq_of_le hu'.2 with hl | he
    · obtain ⟨hs, hle'⟩ := pick u' hl
      exact (H.weak _ hs).2.2.2.2.2 u' ⟨hu'.1, hle'⟩
    · rw [he]
      obtain ⟨-, -, -, hψc⟩ := H.closed_aux_cont 1 le_rfl hk
      have h0k : 0 ≤ T.t k := by rw [← hSR.t_zero]; exact hle 0 k (by omega) le_rfl
      have hcw : ContinuousWithinAt (fun w ↦ |T.ψ w|) (Ico (T.t k) t) t :=
        ((continuous_abs.comp_continuousOn hψc) t ⟨h0k.trans htk.le, le_rfl⟩).mono
          fun w hw ↦ ⟨h0k.trans hw.1, hw.2.le⟩
      exact RInputs.closed_aux_limle (fun w ↦ |T.ψ w|) _ t _ htk hcw fun w hw ↦
        (H.weak w hw).2.2.2.2.2 w ⟨by rw [htk0]; exact hw.1, le_rfl⟩

/-- The stage condition `Tower.StageCond T₀ T k u` holds on the whole closed interval
`[T.t k, t]`. -/
theorem RInputs.closed {T₀ T : Tower.TowerData κ Pr} {k : ℕ}
    {c : ControlMember flatScheme} {βnext t : ℝ}
    {Cg Cε : ℝ → ℝ} {C : ℕ → ℝ} (H : RInputs T₀ T k c βnext t Cg Cε C) :
    ∀ u ∈ Icc (T.t k) t, Tower.StageCond T₀ T k u := by
  intro u hu
  rcases lt_or_eq_of_le hu.2 with hut | hut
  · exact H.weak u ⟨hu.1, hut⟩
  · rw [hut]
    rcases lt_or_eq_of_le (show T.t k ≤ t from hu.1.trans hu.2) with hlt' | heq'
    · exact H.closed_aux_end hlt'
    · have hp := H.park
      rwa [heq'] at hp

end TowerData
end TowerEstimates
end BoussinesqBlowup
