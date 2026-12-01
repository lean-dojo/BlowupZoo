/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.CovectorRates
import EulerBlowup.Evolution.PDE.Interface
import EulerBlowup.Layer.Stage.LayerForce
import EulerBlowup.Layer.Stage.NodeLip
import EulerBlowup.Tower.BaseRun.Reduced.DressedEquation
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import EulerBlowup.TowerData.CentreWeight
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.SiteJets
import CAS.CEGA
import EulerBlowup.Tower.BaseRun.Drive.BaseDrive

/-!
# The excursion of the base run

After the start of the manoeuvre the steering angle of the base run stays in `[0, 1.35 ψ₀(1)]`,
under the smallness budgets of the base stage (`base_excursion_ring`). A propagator of a perturbed
rotation plus shear stays below `10/ψ₀` by a two-sided Grönwall bound
(`base_growing_Phi_ring_s_root_1_aux_flowpert`), and the integral of `Ω₀` equals the change of
`⟪e₂(ψ), ξ₁⟫` up to a small error (`base_growing_Phi_ring_s_root_1_aux_clock`). Along a base run
the drive chain holds, the free window is quiet, the growth of layer 1 increases up to slow time
`8/5`, and the node background of layer 1 has `σ = √(κ_c A₀)`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- Excursion bound of the base steering: under the budgets of the base stage, after the manoeuvre
start the steering angle stays in `[0, 1.35 ψ₀]`. -/
private theorem base_excursion_ring_s_asm_1_aux_excursion {g : RingGeom}
    {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁) (hB' : T'.BaseOKRing Cg b)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hreg : T'.RunRegular 0 t₁)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (μbar κbar : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hε : 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ 0.0008)
    (hηs : 24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002) :
    ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧ T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1 := by
  intro s hs hmss
  have hDterm : 0 ≤ 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) := by positivity
  obtain ⟨hψeq, hϖeq, -, -, hmsL, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψ₀pos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ₀le : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact Tower.base_drive_aux_psi0_small
  have hϖ : 0 < T'.pl.varpiS 0 := by rw [hϖeq]; positivity
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := hag.1.2.2.2 (Or.inl le_rfl)
  have hms' : T'.pl.manStart 1 ≤ t₁ := by rw [← hmsEq]; exact hms
  have hslow : ∀ t, T'.pl.slow 0 t = T'.pl.varpiS 0 * (t - T'.pl.manStart 1) := fun t ↦ rfl
  have hofSlow : ∀ σ, T'.pl.ofSlow 0 σ = T'.pl.manStart 1 + σ / T'.pl.varpiS 0 := fun σ ↦ rfl
  have hofs : ∀ t, T'.pl.ofSlow 0 (T'.pl.slow 0 t) = t := fun t ↦ by cas
  set S : ℝ := T'.pl.slow 0 t₁ with hSdef
  set σ : ℝ := T'.pl.slow 0 s with hσdef
  have hσ0 : 0 ≤ σ := by rw [hσdef, hslow]; exact mul_nonneg hϖ.le (by linarith)
  have hσS : σ ≤ S := by
    rw [hσdef, hSdef, hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith [hs.2]) hϖ.le
  obtain ⟨dR, hdR, hbox, hsol, hinit⟩ :=
    base_reduced_ring Cg b K hK χ₀ hχ η T₀ T' c t₁ hrun hB' hms hag hreg
    εD Bξ εL hεD hBξ hεL hεL2 hE hξ hlev κδ hκδ hGnode
    μbar κbar (4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ) (24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) *
      εD / Real.sqrt (b.kapC * T'.pl.base.A0))
    hμ hκr hκC1 le_rfl (by linarith) (le_of_eq (by ring))
  have heps : ∀ r, |dR.ε₁ r| ≤ 0.0015 ∧ |dR.ε₂ r| ≤ 0.0015 ∧ |dR.ε₃ r| ≤ 0.0015 := fun r ↦
    ⟨(hbox.eps1 r).trans (by linarith), (hbox.eps2 r).trans (by linarith),
      (hbox.eps3 r).trans (by linarith)⟩
  have hΛ : ∀ r, |dR.Λ r| ≤ 0.00032 := fun r ↦ by rw [hbox.lam r, abs_zero]; norm_num
  have hηd : ∀ r, |dR.ηadd r| ≤ 0.002 := fun r ↦ (hbox.eta r).trans (by linarith)
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hmsL]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth _ ⟨hms0, le_rfl⟩).1]; exact Real.cosh_pos _
  have hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv := by
    intro sv hsv hbef hat hle
    have hw := base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag hϖ hψ₀pos hψ₀le
        dR hdR _ _ hbox
      (by linarith) (by linarith) hsol hinit sv ⟨hsv, hbef, hat⟩ hle
    linarith [hw.1.1]
  obtain ⟨sv, σv, hsv, hctl, -, _, -, -, hpost⟩ :=
    base_prefix_is_preCrossing_ring Cg b K hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
    hϖ hψ₀pos hΘ₀ hsvc (by linarith) t₁ ⟨hms', le_rfl⟩ dR hdR hsol
  have hψs : T'.pl.ψ s = (T'.pl.psi0 1) * ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv
      c.D sv (fun s' ↦
      T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ := by
    have h := hctl σ ⟨hσ0, hσS⟩
    rw [hσdef, hofs] at h
    rw [hσdef, ← h, mul_div_cancel₀ _ hψ₀pos.ne']
  by_cases hcase : σ ≤ sv
  · have hfc : ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ = flatControl σ := by
      unfold ReducedSystem.flatRealizedControl; rw [ite_eq_left hcase]
    obtain ⟨h0, h1⟩ := ReducedSystem.flatRealizedControl_smooth_step_aux σ
    rw [hψs, hfc]
    unfold flatControl
    exact ⟨mul_nonneg hψ₀pos.le h0, by nlinarith⟩
  · push Not at hcase
    have hsvS : sv ≤ S := hcase.le.trans hσS
    obtain ⟨hbef, hat, -, _, hσveq, -, -, -⟩ := hpost hsvS
    have hsvt : T'.pl.ofSlow 0 sv ≤ t₁ := by
      have : sv / T'.pl.varpiS 0 ≤ t₁ - T'.pl.manStart 1 := by
        rw [div_le_iff₀ hϖ]; have := hsvS; rw [hSdef, hslow] at this; linarith
      rw [hofSlow]; linarith
    obtain ⟨_, hσvI, -, -, -, hCsv, -, -, hΦsv⟩ :=
      base_sv_window_ring Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag
      hϖ hψ₀pos hψ₀le dR hdR _ _ hbox (by linarith) (by linarith) hsol hinit sv
        ⟨hsv, hbef, hat⟩ hsvt
    have hσv : 0 ≤ σv ∧ σv ≤ 1.4112 := by rw [hσveq]; exact ⟨by linarith [hσvI.1], hσvI.2⟩
    have hD : 0 < c.D ∧ c.D ≤ 1.60 := ⟨c.pos, by have := c.le; simpa [Tower.flatScheme] using this⟩
    have htanpos : 0 < Real.tan (T'.pl.psi0 1) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψ₀pos (by linarith [Real.pi_gt_three])
    have hCv0 : 0 < (T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1) := div_pos hψ₀pos htanpos
    have hCv1 : (T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1) ≤ 1 := by
      rw [div_le_one htanpos]
      have : Real.tan (T'.pl.psi0 1) ≥ (T'.pl.psi0 1) := by
        have := Real.lt_tan (x := (T'.pl.psi0 1)) hψ₀pos (by linarith [Real.pi_gt_three]); linarith
      linarith
    have hCfun : ∀ r ∈ Icc sv S, (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r =
        (T'.pl.zOf 0 r).C := fun r _ ↦ rfl
    have hyd : ∀ r ∈ Ioo sv S, HasDerivAt (T'.pl.zOf 0)
        (ReducedSystem.dressedRsField (T'.pl.psi0 1) dR r
          (ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
            T'.pl.childC 0 (T'.pl.ofSlow 0 s')) r) (T'.pl.zOf 0 r)) r := by
      intro r hr
      have h := hsol.2 r ⟨hsv.trans hr.1, hr.2⟩
      simp only [hctl r ⟨(hsv.trans hr.1).le, hr.2.le⟩] at h
      exact h
    have hmono : ∀ r ∈ Icc sv S, (T'.pl.zOf 0 sv).C ≤ (T'.pl.zOf 0 r).C := by
      rcases eq_or_lt_of_le hsvS with hEq | _
      · intro r hr; have : r = sv := le_antisymm (hEq ▸ hr.2) hr.1; rw [this]
      · intro r hr
        exact (Tower.dressed_post_monotone (T'.pl.psi0 1) σv c.D sv S hψ₀pos (by linarith) hσv.1 dR
            heps hΛ hηd (T'.pl.zOf 0 sv)
          (by rw [hCsv]; exact hCv0) (by rw [hCsv]; exact hCv1) hΦsv (T'.pl.zOf 0) rfl
            (hsol.1.mono (Icc_subset_Icc hsv.le le_rfl))
          (fun s' ↦ T'.pl.childC 0 (T'.pl.ofSlow 0 s')) hCfun hyd r hr).1
    set Cext : ℝ → ℝ := fun r ↦
        if r ≤ S then
        T'.pl.childC 0 (T'.pl.ofSlow 0 r) else (T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1) with hCext
    have hfloor : ∀ r, sv ≤ r → (T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1) ≤ Cext r := by
      intro r hr
      by_cases hrS : r ≤ S
      · rw [hCext]; simp only [ite_eq_left hrS]; rw [← hCsv]; exact hmono r ⟨hr, hrS⟩
      · rw [hCext]; simp only [ite_eq_right hrS]; exact le_rfl
    have hext : ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv (fun s' ↦
        T'.pl.childC 0 (T'.pl.ofSlow 0 s')) σ =
        ReducedSystem.flatRealizedControl (T'.pl.psi0 1) σv c.D sv Cext σ := by
      unfold ReducedSystem.flatRealizedControl; rw [hCext]; simp only [ite_eq_left hσS]
    have hres := Tower.excursion_le (T'.pl.psi0 1) c.D sv σv hψ₀pos (by linarith) hD Cext
        hσv hfloor σ hσ0
    rw [hψs, hext]
    exact hres

/-- The excursion of the base run: after the start of the manoeuvre the steering angle stays in
`[0, 1.35 ψ₀(1)]`, under the smallness budgets of the base stage. -/
theorem base_excursion_ring {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (K : (R2 → ℝ) → R2 → R2) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr K hK χ₀ hχ η b) K T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (μbar κbar εD : ℝ) (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
      |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (Bξ εL : ℝ) (hBξ : 1 ≤ Bξ) (hεL : 0 ≤ εL) (hεL2 : εL ≤ 1 / 2)
    (hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL)
    (κδ : ℝ) (hκδ : 0 ≤ κδ)
    (hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ ≤ 0.0008 ∧
      24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3) :
    ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧ T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1 := by
  exact base_excursion_ring_s_asm_1_aux_excursion Cg b K hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hms hag
      hreg εD Bξ εL hsmall.2.2.1 hBξ hεL hεL2 hE hξ hlev κδ hκδ hGnode
    μbar κbar hμ hκr hκC1 hsmall.2.2.2.1 hsmall.2.2.2.2.1

/-- Two-sided Grönwall: `‖f'‖ ≤ K ‖f‖` gives `‖f(t)‖ ≤ ‖f(s)‖ e^(K|t - s|)`. -/
private theorem norm_le_mul_exp_abs_of_norm_deriv_le {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    {f f' : ℝ → E'} {K a b s : ℝ} (hs : s ∈ Icc a b) (hf : ContinuousOn f (Icc a b))
    (hf' : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (bound : ∀ x ∈ Icc a b, ‖f' x‖ ≤ K * ‖f x‖) :
    ∀ t ∈ Icc a b, ‖f t‖ ≤ ‖f s‖ * Real.exp (K * |t - s|) := by
  intro t ht
  rcases le_total s t with hst | hts
  · have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := f) (f' := f') (δ := ‖f s‖)
        (K := K) (ε := 0)
      (a := s) (b := b) (hf.mono (Icc_subset_Icc hs.1 le_rfl))
      (fun x hx ↦ (hf' x ⟨hs.1.trans hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset (Icc_mem_nhdsGE hx.2) (Icc_subset_Icc (hs.1.trans hx.1) le_rfl)))
      le_rfl (fun x hx ↦ by rw [add_zero]; exact bound x ⟨hs.1.trans hx.1, hx.2.le⟩) t ⟨hst, ht.2⟩
    rw [gronwallBound_ε0] at h
    rwa [abs_of_nonneg (sub_nonneg.2 hst)]
  · set g : ℝ → E' := fun x ↦ f (2 * s - x) with hg
    have hmap : ∀ x ∈ Icc s (2 * s - a), 2 * s - x ∈ Icc a b := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1, hs.2]⟩
    have hgc : ContinuousOn g (Icc s (2 * s - a)) :=
      hf.comp (continuousOn_const.sub continuousOn_id) hmap
    have hg' : ∀ x ∈ Ico s (2 * s - a),
        HasDerivWithinAt g ((-1 : ℝ) • f' (2 * s - x)) (Ici x) x := by
      intro x hx
      have hy : 2 * s - x ∈ Icc a b := hmap x ⟨hx.1, hx.2.le⟩
      have hya : a < 2 * s - x := by linarith [hx.2]
      have h1 : HasDerivWithinAt f (f' (2 * s - x)) (Iic (2 * s - x)) (2 * s - x) :=
        (hf' _ hy).mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (Icc_mem_nhdsLE hya) (Icc_subset_Icc le_rfl hy.2))
      have h2 : HasDerivWithinAt (fun x : ℝ ↦ 2 * s - x) (-1) (Ici x) x := by cas
      exact h1.scomp x h2 (fun z hz ↦ by grind)
    have hts' : 2 * s - t ∈ Icc s (2 * s - a) := ⟨by linarith, by linarith [ht.1]⟩
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (δ := ‖f s‖) (K := K) (ε := 0) hgc hg'
      (by change ‖f (2 * s - s)‖ ≤ ‖f s‖; rw [show 2 * s - s = s by ring])
      (fun x hx ↦ by
        rw [neg_one_smul, norm_neg, add_zero]
        exact bound _ (hmap x ⟨hx.1, hx.2.le⟩)) (2 * s - t) hts'
    rw [gronwallBound_ε0] at h
    have hgt : g (2 * s - t) = f t := by simp only [hg]; congr 1; ring
    rw [hgt] at h
    rwa [abs_of_nonpos (sub_nonpos.2 hts), neg_sub, show s - t = 2 * s - t - s by ring]

/-- Flow of a perturbed rotation plus shear: a propagator of `ψ' J + Ω e₂^⊥⟨e₂, ·⟩ + E` stays below
`(2 + |∫ Ω|) exp(2ε(1 + F_m)²(b - a))`. -/
theorem base_growing_Phi_ring_s_root_1_aux_flowpert {a b : ℝ} {ψ Ω : ℝ → ℝ}
    {Er Φ : ℝ → (R2 →L[ℝ] R2)} (Jr : R2 →L[ℝ] R2)
    (hJr : ∀ v, Jr v = perp v) (s : ℝ) (hs : s ∈ Icc a b)
    (hψ : ∀ t ∈ Icc a b, DifferentiableAt ℝ ψ t) (hΩ : ContinuousOn Ω (Icc a b))
    (hinit : Φ s = ContinuousLinearMap.id ℝ R2) (ε Fm : ℝ) (hε : 0 ≤ ε) (hFm : 0 ≤ Fm)
    (hEr : ∀ t ∈ Icc a b, ‖Er t‖ ≤ ε) (hF : ∀ t ∈ Icc a b, |∫ τ in s..t, Ω τ| ≤ Fm)
    (heqn : ∀ t ∈ Icc a b, HasDerivWithinAt Φ
      (((deriv ψ t) • Jr + (Ω t) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (ψ t)))
        (perp (frameE2 (ψ t))) + Er t).comp (Φ t)) (Icc a b) t) :
    ∀ t ∈ Icc a b, ‖Φ t‖ ≤ (2 + |∫ τ in s..t, Ω τ|) *
      Real.exp (2 * ε * (1 + Fm) ^ 2 * (b - a)) := by
  intro t ht
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  set w : ℝ → R2 := fun τ ↦ Φ τ v with hw
  set ev : ℝ → R2 := fun τ ↦ frameE2 (ψ τ) with hev
  set α : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (w τ) with hα
  set β : ℝ → ℝ := fun τ ↦ inner ℝ (perp (ev τ)) (w τ) with hβ
  set F : ℝ → ℝ := fun τ ↦ ∫ x in s..τ, Ω x with hF'
  set G : ℝ → ℝ := fun τ ↦ β τ - α τ * F τ with hG
  set e1 : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (Er τ (w τ)) with he1
  set e2 : ℝ → ℝ := fun τ ↦ inner ℝ (perp (ev τ)) (Er τ (w τ)) with he2
  have hwd : ∀ τ ∈ Icc a b, HasDerivWithinAt w
      (deriv ψ τ • perp (w τ) + (Ω τ * inner ℝ (ev τ) (w τ)) • perp (ev τ) + Er τ (w τ))
        (Icc a b) τ := by
    intro τ hτ
    have h := (heqn τ hτ).clm_apply (hasDerivWithinAt_const τ (Icc a b) v)
    refine h.congr_deriv ?_
    simp only [map_zero, add_zero, ContinuousLinearMap.comp_apply, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hJr, smul_smul]
    rfl
  have hevd : ∀ τ ∈ Icc a b, HasDerivWithinAt ev (deriv ψ τ • perp (ev τ)) (Icc a b) τ := fun τ hτ ↦
    (base_drive_level_aux_frameE2_hasDerivAt (hψ τ hτ).hasDerivAt).hasDerivWithinAt
  have hpevd : ∀ τ ∈ Icc a b,
      HasDerivWithinAt (fun τ ↦ perp (ev τ)) (deriv ψ τ • perp (perp (ev τ))) (Icc a b) τ := by
    intro τ hτ
    have h2 : HasDerivWithinAt (fun τ ↦ Tower.Jop (ev τ))
        (Tower.Jop (deriv ψ τ • perp (ev τ))) (Icc a b) τ :=
      (Tower.Jop.hasFDerivAt.comp_hasDerivWithinAt τ (hevd τ hτ))
    have hfun : (fun τ ↦ perp (ev τ)) = fun τ ↦ Tower.Jop (ev τ) :=
      funext fun τ ↦ (BoussinesqBlowup.TowerEstimates.classM_rates_J_aux _).symm
    rw [hfun]
    refine h2.congr_deriv ?_
    rw [map_smul, BoussinesqBlowup.TowerEstimates.classM_rates_J_aux]
  have hαd : ∀ τ ∈ Icc a b, HasDerivWithinAt α (e1 τ) (Icc a b) τ := by
    intro τ hτ
    have h := (hevd τ hτ).inner ℝ (hwd τ hτ)
    refine h.congr_deriv ?_
    rw [inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right,
      inner_perp_left (ev τ) (w τ), frame2D_facts_aux_inner_self_perp]
    simp only [he1]
    ring
  have hβd : ∀ τ ∈ Icc a b, HasDerivWithinAt β (Ω τ * α τ + e2 τ) (Icc a b) τ := by
    intro τ hτ
    have h := (hpevd τ hτ).inner ℝ (hwd τ hτ)
    refine h.congr_deriv ?_
    rw [inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right,
      reduced_dressed_prefix_aux_eps23_pp, reduced_dressed_prefix_aux_eps23_pp, hev,
        Tower.flow_shear_aux_frameE2_sq,
      inner_perp_left (perp (frameE2 (ψ τ))) (w τ),
        reduced_dressed_prefix_aux_eps23_pp]
    simp only [hα, he2, hev]
    ring
  have hFd : ∀ τ ∈ Icc a b, HasDerivWithinAt F (Ω τ) (Icc a b) τ := by
    intro τ hτ
    have : Fact (τ ∈ Icc a b) := ⟨hτ⟩
    have hint : IntervalIntegrable Ω volume s τ :=
      (hΩ.mono (uIcc_subset_Icc hs hτ)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter Ω (nhdsWithin τ (Icc a b)) volume :=
      hΩ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc τ
    have hc : ContinuousWithinAt Ω (Icc a b) τ := hΩ τ hτ
    simpa using intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hc
  have hGd : ∀ τ ∈ Icc a b, HasDerivWithinAt G (e2 τ - e1 τ * F τ) (Icc a b) τ := by
    intro τ hτ
    have h := (hβd τ hτ).sub ((hαd τ hτ).mul (hFd τ hτ))
    refine h.congr_deriv ?_; ring
  set y : ℝ → ℝ × ℝ := fun τ ↦ (α τ, G τ)
  have hyd : ∀ τ ∈ Icc a b, HasDerivWithinAt y (e1 τ, e2 τ - e1 τ * F τ) (Icc a b) τ :=
    fun τ hτ ↦ (hαd τ hτ).prodMk (hGd τ hτ)
  have hyc : ContinuousOn y (Icc a b) := fun τ hτ ↦ (hyd τ hτ).continuousWithinAt
  have hevn : ∀ τ, ‖ev τ‖ = 1 :=
    fun τ ↦ BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
  have hpevn : ∀ τ, ‖perp (ev τ)‖ = 1 := fun τ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
        reduced_dressed_prefix_aux_eps23_pp, hev,
      Tower.flow_shear_aux_frameE2_sq, Real.sqrt_one]
  have hwn : ∀ τ ∈ Icc a b, ‖w τ‖ ≤ (1 + Fm) * (|α τ| + |G τ|) := by
    intro τ hτ
    have h2 := Tower.flow_shear_aux_norm_sq (w τ) (ψ τ)
    have hβG : β τ = G τ + α τ * F τ := by simp only [hG]; ring
    have hn : ‖w τ‖ ≤ |α τ| + |β τ| := by
      have h0 : 0 ≤ |α τ| + |β τ| := by positivity
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
      rw [h2]; simp only [hα, hβ, hev]
      nlinarith [abs_nonneg (inner ℝ (frameE2 (ψ τ)) (w τ)),
          abs_nonneg (inner ℝ (perp (frameE2 (ψ τ))) (w τ)),
        sq_abs (inner ℝ (frameE2 (ψ τ)) (w τ)), sq_abs (inner ℝ (perp (frameE2 (ψ τ))) (w τ))]
    have hFτ := hF τ hτ
    calc ‖w τ‖ ≤ |α τ| + |β τ| := hn
      _ = |α τ| + |G τ + α τ * F τ| := by rw [hβG]
      _ ≤ |α τ| + (|G τ| + |α τ| * |F τ|) := by
        gcongr; simpa [abs_mul] using abs_add_le (G τ) (α τ * F τ)
      _ ≤ |α τ| + (|G τ| + |α τ| * Fm) := by gcongr
      _ ≤ (1 + Fm) * (|α τ| + |G τ|) := by nlinarith [abs_nonneg (α τ), abs_nonneg (G τ)]
  have hen : ∀ τ ∈ Icc a b, |e1 τ| ≤ ε * ‖w τ‖ ∧ |e2 τ| ≤ ε * ‖w τ‖ := by
    intro τ hτ
    have hEw : ‖Er τ (w τ)‖ ≤ ε * ‖w τ‖ := (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hEr τ hτ) (norm_nonneg _))
    constructor
    · have h :=
        abs_real_inner_le_norm (ev τ) (Er τ (w τ)); rw [hevn, one_mul] at h; exact h.trans hEw
    · have h :=
        abs_real_inner_le_norm (perp (ev τ))
            (Er τ (w τ)); rw [hpevn, one_mul] at h; exact h.trans hEw
  have hbound : ∀ τ ∈ Icc a b, ‖((e1 τ, e2 τ - e1 τ * F τ) : ℝ × ℝ)‖ ≤
      2 * ε * (1 + Fm) ^ 2 * ‖y τ‖ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hen τ hτ
    have hw := hwn τ hτ
    have hFτ := hF τ hτ
    have hyn : |α τ| ≤ ‖y τ‖ ∧ |G τ| ≤ ‖y τ‖ := by
      constructor
      · exact (Real.norm_eq_abs _).symm.le.trans (norm_fst_le (y τ))
      · exact (Real.norm_eq_abs _).symm.le.trans (norm_snd_le (y τ))
    have hy0 : 0 ≤ ‖y τ‖ := norm_nonneg _
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · calc |e1 τ| ≤ ε * ‖w τ‖ := h1
        _ ≤ ε * ((1 + Fm) * (|α τ| + |G τ|)) := by gcongr
        _ ≤ 2 * ε * (1 + Fm) ^ 2 * ‖y τ‖ := by
            nlinarith [hyn.1, hyn.2, mul_nonneg hε hFm, mul_nonneg (mul_nonneg hε hFm) hFm]
    · calc |e2 τ - e1 τ * F τ| ≤ |e2 τ| + |e1 τ| * |F τ| := by
            simpa [abs_mul] using abs_sub (e2 τ) (e1 τ * F τ)
        _ ≤ ε * ‖w τ‖ + ε * ‖w τ‖ * Fm := by gcongr
        _ = ε * (1 + Fm) * ‖w τ‖ := by ring
        _ ≤ ε * (1 + Fm) * ((1 + Fm) * (|α τ| + |G τ|)) := by gcongr
        _ ≤ 2 * ε * (1 + Fm) ^ 2 * ‖y τ‖ := by
            nlinarith [hyn.1, hyn.2, mul_nonneg hε hFm, mul_nonneg (mul_nonneg hε hFm) hFm]
  have hgron := norm_le_mul_exp_abs_of_norm_deriv_le hs hyc hyd hbound t ht
  have hws : w s = v := by simp [hw, hinit]
  have hFs : F s = 0 := by simp [hF']
  have hys : ‖y s‖ ≤ ‖v‖ := by
    have h1 : |α s| ≤ ‖v‖ := by
      calc |α s| = |inner ℝ (ev s) (w s)| := rfl
        _ ≤ ‖ev s‖ * ‖w s‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ := by rw [hevn, one_mul, hws]
    have h2 : |G s| ≤ ‖v‖ := by
      have hGs : G s = β s := by simp only [hG, hFs, mul_zero, sub_zero]
      calc |G s| = |inner ℝ (perp (ev s)) (w s)| := by rw [hGs]
        _ ≤ ‖perp (ev s)‖ * ‖w s‖ := abs_real_inner_le_norm _ _
        _ = ‖v‖ := by rw [hpevn, one_mul, hws]
    calc ‖y s‖ = max ‖α s‖ ‖G s‖ := Prod.norm_def _
      _ ≤ ‖v‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact max_le h1 h2
  have hKT : 2 * ε * (1 + Fm) ^ 2 * |t - s| ≤ 2 * ε * (1 + Fm) ^ 2 * (b - a) := by
    have : |t - s| ≤ b - a := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    gcongr
  have hyt : ‖y t‖ ≤ ‖v‖ * Real.exp (2 * ε * (1 + Fm) ^ 2 * (b - a)) :=
    hgron.trans (mul_le_mul hys (Real.exp_le_exp.2 hKT) (Real.exp_pos _).le (norm_nonneg _))
  have hynt : |α t| ≤ ‖y t‖ ∧ |G t| ≤ ‖y t‖ :=
    ⟨(Real.norm_eq_abs _).symm.le.trans (norm_fst_le (y t)),
      (Real.norm_eq_abs _).symm.le.trans (norm_snd_le (y t))⟩
  have hβG : β t = G t + α t * F t := by simp only [hG]; ring
  have hn : ‖w t‖ ≤ |α t| + |β t| := by
    have h2 := Tower.flow_shear_aux_norm_sq (w t) (ψ t)
    have h0 : 0 ≤ |α t| + |β t| := by positivity
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) h0 two_ne_zero).1 ?_
    rw [h2]; simp only [hα, hβ, hev]
    nlinarith [abs_nonneg (inner ℝ (frameE2 (ψ t)) (w t)),
        abs_nonneg (inner ℝ (perp (frameE2 (ψ t))) (w t)),
      sq_abs (inner ℝ (frameE2 (ψ t)) (w t)), sq_abs (inner ℝ (perp (frameE2 (ψ t))) (w t))]
  calc ‖Φ t v‖ = ‖w t‖ := rfl
    _ ≤ |α t| + |β t| := hn
    _ = |α t| + |G t + α t * F t| := by rw [hβG]
    _ ≤ |α t| + (|G t| + |α t| * |F t|) := by
      gcongr; simpa [abs_mul] using abs_add_le (G t) (α t * F t)
    _ ≤ ‖y t‖ + (‖y t‖ + ‖y t‖ * |F t|) := by gcongr <;> [exact hynt.1; exact hynt.2; exact hynt.1]
    _ = (2 + |F t|) * ‖y t‖ := by ring
    _ ≤ (2 + |F t|) * (‖v‖ * Real.exp (2 * ε * (1 + Fm) ^ 2 * (b - a))) := by gcongr
    _ = (2 + |∫ τ in s..t, Ω τ|) * Real.exp (2 * ε * (1 + Fm) ^ 2 * (b - a)) * ‖v‖ := by
      simp only [hF']; ring

/-- Arithmetic of the flow perturbation budgets on the base stage, from
`ε_D t₁ (1 + σ t₁) ≤ 10⁻⁶ ψ₀²`. -/
theorem base_growing_Phi_ring_s_root_1_aux_small (εD t1 σ ψ0 : ℝ) (hεD : 0 ≤ εD)
    (ht1 : 0 ≤ t1) (hσ : 0 ≤ σ)
    (hψpos : 0 < ψ0) (hψsmall : ψ0 ≤ 1 / 100)
    (hX : εD * t1 * (1 + σ * t1) ≤ ψ0 ^ 2 * 1e-6) :
    (εD + 3.3 * σ * (εD * (8 / ψ0) * t1)) * (8 / ψ0) * t1 ≤ 1 / 100 ∧ εD * (8 / ψ0) * t1 ≤ 1 / 100 ∧
      εD * t1 ≤ ψ0 ^ 2 * 1e-6 := by
  have hσt : 0 ≤ σ * t1 := mul_nonneg hσ ht1
  have h1 : εD * t1 ≤ ψ0 ^ 2 * 1e-6 := by nlinarith
  have h2 : εD * t1 * (σ * t1) ≤ ψ0 ^ 2 * 1e-6 := by nlinarith
  refine ⟨?_, ?_, h1⟩
  · have e1 : (εD + 3.3 * σ * (εD * (8 / ψ0) * t1)) * (8 / ψ0) * t1
        = (8 * (εD * t1) + 211.2 * (εD * t1 * (σ * t1)) / ψ0) / ψ0 := by ring
    rw [e1, div_le_iff₀ hψpos]
    have h3 : 211.2 * (εD * t1 * (σ * t1)) / ψ0 ≤ 211.2 * (ψ0 * 1e-6) := by
      rw [div_le_iff₀ hψpos]; nlinarith
    nlinarith
  · have : εD * (8 / ψ0) * t1 = 8 * (εD * t1) / ψ0 := by ring
    rw [this, div_le_iff₀ hψpos]; nlinarith

/-- Numerical bound `(2 + F) exp(2 ε_D (1 + 8/ψ₀ + 2δ)² t₁) ≤ 10/ψ₀`. -/
theorem base_growing_Phi_ring_s_root_1_aux_flownum (εD t1 ψ0 dct F : ℝ)
    (hεD : 0 ≤ εD) (ht1 : 0 ≤ t1)
    (hψpos : 0 < ψ0) (hψsmall : ψ0 ≤ 1 / 100) (hdct : dct ≤ 1 / 100)
    (hεt : εD * t1 ≤ ψ0 ^ 2 * 1e-6) (hF0 : 0 ≤ F) (hF : F ≤ 8 / ψ0 + 2 * dct) :
    (2 + F) * Real.exp (2 * εD * (1 + (8 / ψ0 + 2 * dct)) ^ 2 * (t1 - 0)) ≤ 10 / ψ0 := by
  have hx : 2 * εD * (1 + (8 / ψ0 + 2 * dct)) ^ 2 * (t1 - 0) ≤ 1 / 2000 := by
    rw [sub_zero]
    have h1 : 1 + (8 / ψ0 + 2 * dct) ≤ 9 / ψ0 := by
      have : 1 + 2 * dct ≤ 1 / ψ0 := by rw [le_div_iff₀ hψpos]; nlinarith
      have e : 9 / ψ0 = 8 / ψ0 + 1 / ψ0 := by ring
      linarith
    have h0 : 0 ≤ 1 + (8 / ψ0 + 2 * dct) := by nlinarith
    have h2 : (1 + (8 / ψ0 + 2 * dct)) ^ 2 ≤ (9 / ψ0) ^ 2 := pow_le_pow_left₀ h0 h1 2
    calc 2 * εD * (1 + (8 / ψ0 + 2 * dct)) ^ 2 * t1
        ≤ 2 * εD * (9 / ψ0) ^ 2 * t1 := by gcongr
      _ = 162 * (εD * t1) / ψ0 ^ 2 := by field_simp; ring
      _ ≤ 162 * (ψ0 ^ 2 * 1e-6) / ψ0 ^ 2 := by gcongr
      _ = 162e-6 := by
        rw [mul_div_assoc, mul_comm (ψ0 ^ 2),
          mul_div_cancel_right₀ _ (pow_ne_zero 2 hψpos.ne')]
        norm_num
      _ ≤ 1 / 2000 := by norm_num
  have hexp : Real.exp (2 * εD * (1 + (8 / ψ0 + 2 * dct)) ^ 2 * (t1 - 0)) ≤ 1 + 1 / 1000 := by
    refine (Real.exp_le_exp.2 hx).trans ?_
    have h1 := Real.add_one_le_exp (-(1 / 2000 : ℝ))
    rw [Real.exp_neg] at h1
    have hpos := Real.exp_pos (1 / 2000 : ℝ)
    have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
    rw [mul_inv_cancel₀ hpos.ne'] at h2
    nlinarith
  have h10 : (2 + F) * Real.exp (2 * εD * (1 + (8 / ψ0 + 2 * dct)) ^ 2 * (t1 - 0)) ≤
      (2 + (8 / ψ0 + 2 * dct)) * (1 + 1 / 1000) :=
    mul_le_mul (by linarith) hexp (Real.exp_pos _).le (by linarith)
  refine h10.trans ?_
  have h200 : (100 : ℝ) ≤ 1 / ψ0 := by rw [le_div_iff₀ hψpos]; nlinarith
  have e8 : 8 / ψ0 = 8 * (1 / ψ0) := by ring
  have e10 : 10 / ψ0 = 10 * (1 / ψ0) := by ring
  rw [e8, e10]
  nlinarith

/-- Mean value bound `|f(b) - f(a)| ≤ C (b - a)` from `|f'| ≤ C`. -/
private theorem base_growing_Phi_ring_s_root_1_aux_mvt {f : ℝ → ℝ} {f' : ℝ → ℝ}
    {a b C : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) (hC : ∀ x ∈ Icc a b, |f' x| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx ↦ hf x hx) (fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hC x (Ico_subset_Icc_self hx)) b (right_mem_Icc.2 hab)
  simpa [Real.norm_eq_abs] using h

/-- Clock identity on the base run: `∫_s^u Ω₀` equals the change of `⟪e₂(ψ), ξ₁⟫` up to
`(ε_D + 3.3 √(κ_c A₀) ε_L) B_ξ (u - s)`. -/
theorem base_growing_Phi_ring_s_root_1_aux_clock (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (Cg : ℝ → ℝ) (b : RingBaseParams g) (T₀ : TowerData g b.kapC Pr)
    (T : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ) (ht1 : 0 < t₁)
    (hB : T.BaseOKRing Cg b) (hpr : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b)
      Kop T 0 c (1 / 80) (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hreg : T.RunRegular 0 t₁) (hψd : ∀ u ∈ Icc 0 t₁, DifferentiableAt ℝ T.pl.ψ u)
    (hΩb : ∀ s ∈ Icc 0 t₁, |T.pl.Om0 s| ≤ 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0))
    (hψnn : ∀ u ∈ Icc 0 t₁, 0 ≤ T.pl.ψ u ∧ T.pl.ψ u ≤ Real.pi)
    (εD Bξ εL : ℝ) (hεD : 0 ≤ εD) (hBξ1 : 1 ≤ Bξ) (hεL : 0 ≤ εL)
    (hE : ∀ s ∈ Icc 0 (t₁),
      ‖(T.nbg 1 (t₁)).D s - ((deriv T.pl.ψ s) • Evolution.Jop +
        (T.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ s)))
          (perp (frameE2 (T.pl.ψ s))))‖ ≤ εD)
    (hξ : ∀ s ∈ Icc 0 (t₁), ‖T.pl.xiN 1 s‖ ≤ Bξ)
    (hlev : ∀ s ∈ Icc 0 (t₁), |inner ℝ (perp (T.pl.xiN 1 s)) (T.pl.xiN 0 s) - 1| ≤ εL) :
    (∀ u ∈ Icc 0 (t₁), 0 ≤ T.pl.Om0 u) ∧
    inner ℝ (frameE2 (T.pl.ψ 0)) (T.pl.xiN 1 0) = 0 ∧
    ∀ s ∈ Icc 0 (t₁), ∀ u ∈ Icc 0 (t₁), s ≤ u →
      |(∫ τ in s..u, T.pl.Om0 τ) -
          (inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) -
            inner ℝ (frameE2 (T.pl.ψ s)) (T.pl.xiN 1 s))| ≤
        (εD + 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL) * Bξ * (u - s) := by
  have ht0 : T.pl.t 0 = 0 := hB.t_zero
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t 0 = 0; exact ht0
  have hwf : (T.nbg 1 (t₁)).WellFormed :=
    (nbg_regular_along_run g b.kapC Pr Kop hK χ₀ hχ η b T₀ T 0 c (1 / 80) (T₀.pl.P 1).Λ
      (T₀.pl.P 1).aPrev (t₁) hpr hreg
      1 le_rfl le_rfl (by rw [htIn]; exact ht1)).1
  have hM : 1 ≤ (T.pl.P 1).M := by
    unfold LayerParams.M; exact Nat.one_le_ceil_iff.2 (by have := (T.pl.P 1).β_pos; positivity)
  set B := T.nbg 1 (t₁)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsmooth, -, -, -, -, hreal, -, -⟩ := id hpr
  obtain ⟨R, hKR, -⟩ := hreal 1 le_rfl le_rfl
  have hBt : B.tIn = T.pl.tIn 1 := rfl
  have hBτ : B.τ = t₁ := rfl
  have hera : Icc B.tIn B.τ = Icc 0 (t₁) := by rw [hBt, hBτ, htIn]
  have hdiff : ∀ s ∈ Icc 0 (t₁), DifferentiableAt ℝ T.pl.ψ s := hψd
  have hψc : ContinuousOn T.pl.ψ (Icc 0 (t₁)) := hsmooth.continuousOn
  have hΩ0 : ∀ u ∈ Icc 0 (t₁), 0 ≤ T.pl.Om0 u := by
    intro u hu
    unfold Tower.TowerData.Om0
    refine mul_nonneg (by have := T.pl.base.A0_ge; have := hB.normalisation; nlinarith)
        (intervalIntegral.integral_nonneg hu.1 fun x hx ↦ ?_)
    obtain ⟨h0, h1⟩ := hψnn x ⟨hx.1, hx.2.trans hu.2⟩
    exact Real.sin_nonneg_of_nonneg_of_le_pi h0 h1
  have hΩc : ContinuousOn T.pl.Om0 (Icc 0 (t₁)) := by
    have hfun : T.pl.Om0 = fun t' ↦ b.kapC * T.pl.base.A0 * ∫ τ in (0 : ℝ)..t',
        Real.sin (T.pl.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (uIcc 0 (t₁)) volume := by
      rw [uIcc_of_le ht1.le]; exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le ht1.le] at hprim
    exact continuousOn_const.mul hprim
  set ev : ℝ → R2 := fun τ ↦ frameE2 (T.pl.ψ τ) with hev
  set α : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (T.pl.xiN 1 τ) with hα
  have hxiR : ∀ u ∈ Icc 0 (t₁), T.pl.xiN 1 u = Layer.xiN R.Xt u := by
    intro u hu
    exact hKR.xiN_eq u (by rw [htIn]; exact hu)
  have hξd : ∀ τ ∈ Icc 0 (t₁), HasDerivWithinAt (T.pl.xiN 1)
      (-(ContinuousLinearMap.adjoint (B.D τ) (T.pl.xiN 1 τ))) (Icc 0 (t₁)) τ := by
    intro τ hτ
    have h := Layer.hasDerivWithinAt_xiN B hwf (T.pl.P 1).M hM R.Xt R.phase τ
        (by rw [hera]; exact hτ)
    rw [hera] at h
    rw [hxiR τ hτ]
    exact h.congr (fun u hu ↦ hxiR u hu) (hxiR τ hτ)
  have hevd : ∀ τ ∈ Icc 0 (t₁), HasDerivWithinAt ev (deriv T.pl.ψ τ • perp (ev τ)) (Icc 0 (t₁)) τ :=
    fun τ hτ ↦
    (base_drive_level_aux_frameE2_hasDerivAt (hdiff τ hτ).hasDerivAt).hasDerivWithinAt
  set dα : ℝ → ℝ := fun τ ↦ inner ℝ (ev τ) (-(ContinuousLinearMap.adjoint (B.D τ) (T.pl.xiN 1 τ))) +
    inner ℝ (deriv T.pl.ψ τ • perp (ev τ)) (T.pl.xiN 1 τ) with hdα
  have hαd : ∀ τ ∈ Icc 0 (t₁), HasDerivWithinAt α (dα τ) (Icc 0 (t₁)) τ := fun τ hτ ↦
    (hevd τ hτ).inner ℝ (hξd τ hτ)
  have hrate : ∀ τ ∈ Icc 0 (t₁), |dα τ - T.pl.Om0 τ| ≤
      (εD + 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL) * Bξ := by
    intro τ hτ
    set M : R2 →L[ℝ] R2 := (deriv T.pl.ψ τ) • Evolution.Jop +
      (T.pl.Om0 τ) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T.pl.ψ τ)))
        (perp (frameE2 (T.pl.ψ τ))) with hMdef
    have hE' := hE τ hτ
    have hev0 : ev τ = T.pl.xiN 0 τ := by
      simp only [hev]; unfold Tower.TowerData.xiN; rw [ite_eq_left rfl]
    have hlev' := hlev τ hτ
    rw [← hev0] at hlev'
    have hq : inner ℝ (frameE2 (T.pl.ψ τ)) (frameE2 (T.pl.ψ τ)) = 1 :=
      Tower.flow_shear_aux_frameE2_sq _
    have hMe : M (ev τ) = (deriv T.pl.ψ τ) • perp (ev τ) + (T.pl.Om0 τ) • perp (ev τ) := by
      simp only [hMdef, hev, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, Evolution.Cof_deriv_along_aux_Jop_apply, hq, one_smul]
    have hpx : inner ℝ (perp (ev τ)) (T.pl.xiN 1 τ) = -inner ℝ (perp (T.pl.xiN 1 τ)) (ev τ) := by
      rw [inner_perp_left (ev τ)]
      congr 1
      exact real_inner_comm _ _
    have hid : dα τ - T.pl.Om0 τ = T.pl.Om0 τ * (inner ℝ (perp (T.pl.xiN 1 τ)) (ev τ) - 1) -
        inner ℝ ((B.D τ - M) (ev τ)) (T.pl.xiN 1 τ) := by
      simp only [hdα, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, sub_apply,
          inner_sub_left, hMe,
        inner_add_left, real_inner_smul_left, hpx]
      ring
    rw [hid]
    have h1 : |T.pl.Om0 τ * (inner ℝ (perp (T.pl.xiN 1 τ)) (ev τ) - 1)| ≤
        33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0) * εL := by
      rw [abs_mul]
      exact mul_le_mul (hΩb τ hτ) hlev' (abs_nonneg _) (by positivity)
    have h2 : |inner ℝ ((B.D τ - M) (ev τ)) (T.pl.xiN 1 τ)| ≤ εD * Bξ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      have hn : ‖(B.D τ - M) (ev τ)‖ ≤ εD := by
        refine ((B.D τ - M).le_opNorm _).trans ?_
        have : ‖ev τ‖ = 1 := by
          simp only [hev];
              exact BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2 _
        rw [this, mul_one]; exact hE'
      exact mul_le_mul hn (hξ τ hτ) (norm_nonneg _) hεD
    calc |T.pl.Om0 τ * (inner ℝ (perp (T.pl.xiN 1 τ)) (ev τ) - 1) -
          inner ℝ ((B.D τ - M) (ev τ)) (T.pl.xiN 1 τ)|
        ≤ |T.pl.Om0 τ * (inner ℝ (perp (T.pl.xiN 1 τ)) (ev τ) - 1)| +
          |inner ℝ ((B.D τ - M) (ev τ)) (T.pl.xiN 1 τ)| := abs_sub _ _
      _ ≤ 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0) * εL + εD * Bξ := add_le_add h1 h2
      _ ≤ (εD + 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL) * Bξ := by
          have h3 : 33 / 10 * Real.sqrt (b.kapC * T.pl.base.A0) * εL ≤
              3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL * Bξ := by
            have h4 : 0 ≤ 3.3 * Real.sqrt (b.kapC * T.pl.base.A0) * εL := by positivity
            have := le_mul_of_one_le_right h4 hBξ1
            norm_num at this ⊢; linarith
          nlinarith
  have hα0 : α 0 = 0 := by
    change inner ℝ (frameE2 (T.pl.ψ 0)) (T.pl.xiN 1 0) = 0
    have h1 : T.pl.xiN 1 0 = B.seedDir := by
      rw [hxiR 0 ⟨le_rfl, ht1.le⟩]
      have := Layer.xiN_tIn_eq_seedDir B (T.pl.P 1).M hM R.Xt R.phase
      rw [hBt, htIn] at this
      exact this
    have h2 : B.seedDir = frameE1 0 := by
      change frameE1 (T.pl.frameAt 1) - (Tower.TowerData.entryXOf 1) • frameE2 (T.pl.frameAt 1) =
          frameE1 0
      have hf : T.pl.frameAt 1 = 0 := by unfold Tower.TowerData.frameAt; simp
      have hx : Tower.TowerData.entryXOf 1 = 0 := by unfold Tower.TowerData.entryXOf; simp
      rw [hf, hx, zero_smul, sub_zero]
    rw [h1, h2, hB.rest.1]
    simp only [frameE2, frameE1, EuclideanSpace.inner_eq_star_dotProduct, e,
        Real.sin_zero, Real.cos_zero]
    simp [dotProduct]
  refine ⟨hΩ0, hα0, fun s hs u hu hsu ↦ ?_⟩
  have hI : ∀ x ∈ Icc s u, HasDerivWithinAt (fun v ↦ (∫ τ in s..v, T.pl.Om0 τ) - α v)
      (T.pl.Om0 x - dα x) (Icc s u) x := by
    intro x hx
    have hx' : x ∈ Icc 0 (t₁) := ⟨hs.1.trans hx.1, hx.2.trans hu.2⟩
    have hsub : Icc s u ⊆ Icc 0 (t₁) := Icc_subset_Icc hs.1 hu.2
    have hint : IntervalIntegrable T.pl.Om0 volume s x :=
      (hΩc.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc hs.1 hx'.2)).intervalIntegrable
    have hF : HasDerivWithinAt (fun v ↦ ∫ τ in s..v, T.pl.Om0 τ) (T.pl.Om0 x) (Icc s u) x := by
      have : Fact (x ∈ Icc s u) := ⟨hx⟩
      have hc : ContinuousWithinAt T.pl.Om0 (Icc s u) x := (hΩc.mono hsub).continuousWithinAt hx
      have hm : StronglyMeasurableAtFilter T.pl.Om0 (𝓝[Icc s u] x) volume :=
        (hΩc.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
      exact intervalIntegral.integral_hasDerivWithinAt_right hint hm hc
    exact hF.sub ((hαd x hx').mono hsub)
  have h := base_growing_Phi_ring_s_root_1_aux_mvt hsu hI (fun x hx ↦ by
    rw [abs_sub_comm]; exact hrate x ⟨hs.1.trans hx.1, hx.2.trans hu.2⟩)
  simp only [intervalIntegral.integral_same, zero_sub, sub_neg_eq_add] at h
  have e : (∫ τ in s..u, T.pl.Om0 τ) -
      (inner ℝ (frameE2 (T.pl.ψ u)) (T.pl.xiN 1 u) - inner ℝ (frameE2 (T.pl.ψ s)) (T.pl.xiN 1 s)) =
      ((∫ τ in s..u, T.pl.Om0 τ) - α u) + α s := by simp only [hα, hev]; ring
  rw [e]
  exact h

/-- Drive chain of a base run: the base drive, the run length bound, the slope bound, the level
drift bounds and the excursion bound `0 ≤ ψ ≤ 1.35 ψ₀` after the manoeuvre start, from the
budgets. -/
theorem base_alongRun_ring_s_ba_2_aux_driveChain {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (Kop : KOp) (hK : Ring3D.KaxiFacts g.r₀ Kop) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T₀ T' : TowerData g b.kapC Pr) (c : Tower.ControlMember Tower.flatScheme)
    (hW : LandingWindowsW) (t₁ : ℝ)
    (hB₀ : T₀.BaseOKRing Cg b) (hψ₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), T₀.pl.ψ t' = 0)
    (hfw₀ : ∀ t' ∈ Icc 0 (T₀.pl.manStart 1), (∀ x, T₀.pl.X 1 t' x = x 0) ∧ T₀.pl.childC 0 t' = 0 ∧
      inner ℝ (perp (T₀.pl.xiN 1 t')) (T₀.pl.xiN 0 t') = 1)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hhor : t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0)
    (hms : T₀.pl.manStart 1 ≤ t₁) (hag : Evolution.RunsAgreeUpTo T₀ T' 0 (T₀.pl.manStart 1))
    (hov : ∀ sv : ℝ, Evolution.Crossed T' 0 sv → T'.pl.slow 0 t₁ ≤ sv + c.D + 1 / 20)
    (Kψ : ℝ)
    (hdpsi : ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ → t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (μbar κbar εD : ℝ), (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧
        |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁) →
      (∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar) →
      ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁) →
      (∀ s ∈ Icc 0 t₁,
        ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
          (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
            (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD) →
      ∀ (Bξ εL : ℝ), 1 ≤ Bξ → 0 ≤ εL → εL ≤ 1 / 2 →
      (∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ Bξ) →
      (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ εL) →
      ∀ (κδ' : ℝ), 0 ≤ κδ' → κδ' ≤ 1 →
      (∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ' ∧ (T'.nbg 1 t₁).G s =
        (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s) →
      (0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 4 * (μbar * t₁ + κbar) + 4 * εL + 4 * κδ' ≤ 0.0008 ∧
        24 * μbar * t₁ + 8 * Bξ * (1 + 2 * Bξ) * εD / Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
        εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3) →
      ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ Kψ)
    (ρ : ℝ) (hρℓ : ρ ≤ b.ell0 / 4) (hρR : ρ ≤ g.R₀ / 2) (hn1 : ∀ s ∈ Icc 0 t₁, ‖T'.node 1 s‖ ≤ ρ)
    (μbar κbar εD κδ : ℝ)
    (hμ : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).mu t'| ≤ μbar ∧ |(T'.nbg 1 t₁).imu t'| ≤ μbar * t₁)
    (hκr : ∀ t' ∈ Icc 0 t₁, |(T'.nbg 1 t₁).kappaC t' / b.kapC - 1| ≤ κbar)
    (hκC1 : ContDiffOn ℝ 1 (fun s ↦ (T'.nbg 1 t₁).kappaC s) (Icc 0 t₁))
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hph : ∀ s ∈ Icc 0 t₁, |T'.pl.base.N0 *
      (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s)| ≤ κδ)
    (hsmall : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6)
    (hη10 : 24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 1e-10) :
    (∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧ (T'.nbg 1 t₁).G s =
      (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s) ∧
    (∃ (dR : ReducedSystem.Dressing) (εR ηR : ℝ), dR.IsC1 ∧ dR.InRealizedBigBox ∧
            dR.InAdditiveBox εR ηR ∧
      εR ≤ 0.0008 ∧ ηR ≤ 0.0002 ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁) ∧
      T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
        (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
          T'.pl.growth 1 (T'.pl.manStart 1))) ∧
    Tower.BaseDrive T₀.pl T'.pl t₁ ∧
    (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) ∧
    (∀ u ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧
      ‖T'.pl.xiN 1 u‖ ≤ 8 / T'.pl.psi0 1) ∧
    (∀ u ∈ Icc 0 t₁, |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0)) ∧
    (∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ Kψ) ∧
    (∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ 1) ∧
    (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
      εD * (8 / T'.pl.psi0 1) * t₁) ∧
    (∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤ 1e-4) ∧
    (∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧ T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1) := by
  obtain ⟨hμ0, hκ0, hεD0, hκδ0, hκδ1, hs1, hs2, hs3, hs4, hs5⟩ := hsmall
  obtain ⟨hψ₀', -, -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ₀']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ₀']; exact Tower.base_drive_aux_psi0_small
  have ht₁0 : 0 ≤ t₁ := by
    have h0 : T₀.pl.t 0 ≤ t₁ := hrun.2.2.2.1
    rw [hB₀.t_zero] at h0; exact h0
  have hGnode : ∀ s ∈ Icc 0 t₁, ∃ cG : ℝ, |cG - 1| ≤ κδ ∧
      (T'.nbg 1 t₁).G s = (cG * (T'.pl.base.Theta0 * T'.pl.base.N0)) • T'.pl.xiN 0 s := by
    intro s hs
    obtain ⟨cG, h1, h2⟩ := base_extend_ring_s_root_1_aux_node1G Cg b T' hB' ρ κδ t₁ hρℓ hρR s hs
        (hn1 s hs) (hph s hs)
    refine ⟨cG, h1.trans ?_, h2⟩
    nlinarith
  have hsmall' : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧ 0 ≤ κδ ∧ κδ ≤ 1 ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1e-4 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-4 ∧
      εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6 :=
    ⟨hμ0, hκ0, hεD0, hκδ0, hκδ1, hs1, hs2, hs3, hs4, hs5⟩
  have hlev := base_level_along_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hrun hB' hreg
      hms hag hfw₀ hov
    μbar κbar εD hμ hκr hκC1 hE κδ hκδ0 hGnode hsmall'
  obtain ⟨hdrive, -, hcap⟩ :=
    base_drive_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hB₀ hψ₀ hrun hB' hreg hms hag hfw₀ hov
    μbar κbar εD hμ hκr hκC1 hE κδ hκδ0 hGnode hsmall'
  have hstretch : ∀ u ∈ Icc 0 t₁, (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T'.pl.xiN 1 u‖ ∧
      ‖T'.pl.xiN 1 u‖ ≤ 8 / T'.pl.psi0 1 :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.2
  have hOm0 : ∀ u ∈ Icc 0 t₁, |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) :=
    fun u hu ↦ (hdrive.1 u hu).2.2.2.1
  have hdψ1 : ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ 1 := fun u hu ↦ (hdrive.1 u hu).2.2.1.2
  have hBξ : (1 : ℝ) ≤ 8 / T'.pl.psi0 1 := by
    rw [le_div_iff₀ hψpos]; linarith
  have hεL0 : 0 ≤ εD * (8 / T'.pl.psi0 1) * t₁ := by positivity
  have hεL2 : εD * (8 / T'.pl.psi0 1) * t₁ ≤ 1 / 2 := hs2.trans (by norm_num)
  have hξ : ∀ s ∈ Icc 0 t₁, ‖T'.pl.xiN 1 s‖ ≤ 8 / T'.pl.psi0 1 := fun s hs ↦ (hstretch s hs).2
  have hlevT : ∀ s ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 s)) (T'.pl.xiN 0 s) - 1| ≤
      εD * (8 / T'.pl.psi0 1) * t₁ := by
    intro s hs
    refine ((hlev s hs).2).trans ?_
    exact mul_le_mul_of_nonneg_left hs.2 (by positivity)
  have hag' : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) := by
    rw [min_eq_right hms]; exact hag
  have h83 : 8 * (8 / T'.pl.psi0 1) * (1 + 2 * (8 / T'.pl.psi0 1)) =
      8 * (8 / T'.pl.psi0 1) * (1 + 16 / T'.pl.psi0 1) := by ring
  have hsmall3 : 0 ≤ μbar ∧ 0 ≤ κbar ∧ 0 ≤ εD ∧
      4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 ∧
      24 * μbar * t₁ + 8 * (8 / T'.pl.psi0 1) * (1 + 2 * (8 / T'.pl.psi0 1)) * εD /
        Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 0.0002 ∧
      εD * t₁ * 8 ≤ T'.pl.psi0 1 * 1e-3 := by
    refine ⟨hμ0, hκ0, hεD0, hs1, by rw [h83]; exact hs3, hs4.trans ?_⟩
    exact mul_le_mul_of_nonneg_left (by norm_num) hψpos.le
  have hdψK : ∀ u ∈ Icc 0 t₁, |deriv T'.pl.ψ u| ≤ Kψ :=
    hdpsi T' c t₁ hrun hB' hreg hhor hag' μbar κbar εD hμ hκr hκC1 hE (8 / T'.pl.psi0 1)
      (εD * (8 / T'.pl.psi0 1) * t₁)
      hBξ hεL0 hεL2 hξ hlevT κδ hκδ0 hκδ1 hGnode hsmall3
  have hεR : 4 * (μbar * t₁ + κbar) + 4 * (εD * (8 / T'.pl.psi0 1) * t₁) + 4 * κδ ≤ 0.0008 := hs1
  have hηR : 4 * μbar * t₁ * 6 + 8 * (8 / T'.pl.psi0 1) * (1 + 2 * (8 / T'.pl.psi0 1)) * εD /
      Real.sqrt (b.kapC * T'.pl.base.A0) ≤ 1e-10 := by
    have e : 4 * μbar * t₁ * 6 = 24 * μbar * t₁ := by ring
    rw [e, h83]; exact hη10
  obtain ⟨dR, hdR, hbox, hsol, hz0⟩ :=
    base_reduced_ring Cg b Kop hK χ₀ hχ η T₀ T' c t₁ hrun hB' hms hag hreg
    εD (8 / T'.pl.psi0 1) (εD * (8 / T'.pl.psi0 1) * t₁) hεD0 hBξ hεL0 hεL2 hE hξ
      hlevT κδ hκδ0 hGnode
    μbar κbar 0.0008 1e-10 hμ hκr hκC1 hεR (by norm_num) hηR
  have hRB : dR.InRealizedBigBox :=
    { eps1 := fun s ↦ (hbox.eps1 s).trans (by norm_num)
      eps2 := fun s ↦ (hbox.eps2 s).trans (by norm_num)
      eps3 := fun s ↦ (hbox.eps3 s).trans (by norm_num)
      lam := fun s ↦ by rw [hbox.lam s, abs_zero]; norm_num
      eta := fun s ↦ hbox.eta s }
  have hexc : ∀ s ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ s → 0 ≤ T'.pl.ψ s ∧
      T'.pl.ψ s ≤ 1.35 * T'.pl.psi0 1 :=
    base_excursion_ring Cg b Kop hK χ₀ hχ η T₀ T' c hW t₁ hrun hB' hreg hms hag
      μbar κbar εD hμ hκr hκC1 hE (8 / T'.pl.psi0 1) (εD * (8 / T'.pl.psi0 1) * t₁) hBξ hεL0 hεL2 hξ
        hlevT κδ hκδ0 hGnode hsmall3
  refine ⟨hGnode, ⟨dR, 0.0008, 1e-10, hdR, hRB, hbox, le_rfl, by norm_num, hsol, hz0⟩, hdrive, hcap,
      hstretch, hOm0, hdψK, hdψ1, hlevT,
    fun s hs ↦ (hlevT s hs).trans hs2, hexc⟩

/-- During the free window the base phase offset, stretching rates and node 1 phase vanish and the
buoyancy at node 1 is `κ_c`. -/
theorem base_alongRun_ring_s_ba_2_aux_freeWindow {g : RingGeom} {Pr : Profiles}
    (b : RingBaseParams g) (Cg : ℝ → ℝ) (η : ℝ → ℝ)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (t₁ : ℝ) (ht₁ : 0 < t₁)
    (hman : t₁ ≤ T'.pl.manStart 1)
    (hkin : T'.NodeKinematics 0 t₁) (hsteer : T'.SteerAlongRun η t₁)
    (hdψ : ∀ s ∈ Icc 0 t₁, deriv T'.pl.ψ s = 0) (huL0 : ∀ s ∈ Icc 0 t₁, ∀ x, T'.pl.uL 0 s x = 0) :
    ∀ s ∈ Icc 0 t₁, T'.xc s = 0 ∧ T'.xcDot s = 0 ∧ T'.dTot 0 s = 0 ∧ T'.node 1 s = 0 ∧
    T'.nodeRel 1 s = 0 ∧
      T'.basePhaseOff s = 0 ∧ T'.muBar s = 0 ∧ (T'.nbg 1 t₁).mu s = 0 ∧ (T'.nbg 1 t₁).imu s = 0 ∧
      (T'.nbg 1 t₁).kappaC s = b.kapC ∧
      T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 s) (T'.node 1 s - T'.xc s) + T'.basePhaseOff s) = 0 ∧
      inner ℝ (T'.pl.xi 1 s) (T'.nodeRel 1 s) = 0 := by
  have htIn : T'.pl.tIn 1 = 0 := hB'.t_zero
  obtain ⟨-, hϖ', -, -, -, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hϖ : 0 ≤ T'.pl.varpiS 0 := by rw [hϖ']; positivity
  have hcwt1 : ∀ s ∈ Icc 0 t₁, T'.cwt 1 s = 0 := fun s hs ↦ by
    rw [TowerData.cwt_succ_eq]; exact T'.chiK_eq_zero_of_le_manStart 0 s hϖ (hs.2.trans hman)
  have hvSt : ∀ s ∈ Icc 0 t₁, ∀ y, T'.vSt s y = 0 := by
    intro s hs y
    rw [(hsteer.2 s hs).1]
    change vOfPsi g (ReducedSystem.PsiSt g η T'.xc T'.pl.ψ s) y = 0
    have hP : ReducedSystem.PsiSt g η T'.xc T'.pl.ψ s = fun _ ↦ (0 : ℝ) := by
      funext z; unfold ReducedSystem.PsiSt; rw [hdψ s hs]; ring
    rw [hP]; exact base_growingFacts_along_ring_s_pot_7_aux_vOfPsi_zero g y
  have hVlt : ∀ s ∈ Icc 0 t₁, ∀ x, T'.Vlt 1 s x = 0 := by
    intro s hs x
    unfold TowerData.Vlt TowerData.vStS
    simp only [Finset.range_one, Finset.sum_singleton]
    rw [hvSt s hs, huL0 s hs, add_zero]
  have hF : ∀ s ∈ Icc 0 t₁,
      (∑ m ∈ Finset.range (0 + 2),
        (if T'.pl.tIn m ≤ s then T'.cwt m s • T'.pl.uL m s 0 else 0)) = 0 := by
    intro s hs
    apply Finset.sum_eq_zero
    intro m hm
    have hm2 : m < 2 := by simpa using hm
    split_ifs with h
    · interval_cases m
      · rw [huL0 s hs, smul_zero]
      · rw [hcwt1 s hs, zero_smul]
    · rfl
  have hxc : ∀ s ∈ Icc 0 t₁, T'.xc s = 0 := by
    have h := base_alongRun_ring_s_ba_2_aux_frozen T'.xc t₁ (fun t ht ↦ by
      have h0 := hkin.centre t ht; rwa [hF t ht] at h0)
    intro s hs; rw [h s hs, hB'.xc_zero]
  have hxd : ∀ s ∈ Icc 0 t₁, T'.xcDot s = 0 := by
    intro s hs
    change derivWithin T'.xc (Ici 0) s = 0
    rcases lt_or_eq_of_le hs.2 with hlt | heq
    · have h0 := hkin.centre s hs
      rw [hF s hs] at h0
      have h1 : HasDerivWithinAt T'.xc 0 (Ici 0) s :=
        h0.mono_of_mem_nhdsWithin
          (Filter.mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds hlt))
          (fun x hx ↦ ⟨hx.1, le_of_lt hx.2⟩))
      exact h1.derivWithin (uniqueDiffOn_Ici 0 s (Set.mem_Ici.2 hs.1))
    · have h0 := hkin.centre_at
      rw [hF t₁ ⟨ht₁.le, le_rfl⟩] at h0
      rw [heq]; exact h0.derivWithin (uniqueDiffOn_Ici 0 t₁ (Set.mem_Ici.2 ht₁.le))
  have hdT : ∀ s ∈ Icc 0 t₁, T'.dTot 0 s = 0 := by
    intro s hs
    change (∫ u in (0 : ℝ)..s, ‖T'.xcDot u‖) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ ?_)]
    · simp
    · rw [uIcc_of_le hs.1] at hu
      change ‖T'.xcDot u‖ = 0
      rw [hxd u ⟨hu.1, hu.2.trans hs.2⟩, norm_zero]
  have hc0 : ∀ s ∈ Icc 0 t₁, T'.basePhaseOff s = 0 := by
    intro s hs
    change (∫ u in (0 : ℝ)..s, inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)) = 0
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun u hu ↦ ?_)]
    · simp
    · rw [uIcc_of_le hs.1] at hu
      change inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u) = 0
      rw [hxd u ⟨hu.1, hu.2.trans hs.2⟩, inner_zero_right]
  have hnodeW : ∀ u ∈ Icc (T'.pl.tIn 1) t₁,
      HasDerivWithinAt (T'.node 1) (T'.Vlt 1 u (T'.nodeRel 1 u)) (Icc (T'.pl.tIn 1) t₁) u :=
    fun u hu ↦ hkin.nodes 1 le_rfl u hu (by rw [htIn] at hu; exact hu.1)
  have hn1 : ∀ s ∈ Icc 0 t₁, T'.node 1 s = 0 := by
    have hder : ∀ t ∈ Icc 0 t₁, HasDerivWithinAt (T'.node 1) 0 (Icc 0 t₁) t := by grind
    have h := base_alongRun_ring_s_ba_2_aux_frozen (T'.node 1) t₁ hder
    have h10 : T'.node 1 0 = 0 := by
      have h0 := hkin.insert 1 le_rfl le_rfl (by rw [htIn]; exact ht₁.le)
      rw [htIn, hB'.xc_zero] at h0; exact h0
    intro s hs; rw [h s hs, h10]
  have hnR : ∀ s ∈ Icc 0 t₁, T'.nodeRel 1 s = 0 := fun s hs ↦ by
    unfold TowerData.nodeRel; rw [hn1 s hs, hxc s hs, sub_zero]
  have hmu : ∀ s ∈ Icc 0 t₁, (T'.nbg 1 t₁).mu s = 0 := by
    intro s hs
    have hs' : s ∈ Icc (T'.pl.tIn 1) t₁ := by rw [htIn]; exact hs
    have hτ : T'.pl.tIn 1 < t₁ := by rw [htIn]; exact ht₁
    have hd := TowerData.nbg_mu_eq_aux_clampExt (T'.node 1) (fun u ↦ T'.Vlt 1 u (T'.nodeRel 1 u))
        (T'.pl.tIn 1) t₁ hτ hnodeW s hs'
    have hvel : nodeVel (T'.nbg 1 t₁).xc s = T'.Vlt 1 s (T'.nodeRel 1 s) := by
      change derivWithin (fun s' ↦ T'.node 1 (max (min s' t₁) (T'.pl.tIn 1)) +
          (s' - max (min s' t₁) (T'.pl.tIn 1)) •
        derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) t₁)
          (max (min s' t₁) (T'.pl.tIn 1))) (Ici 0) s = _
      exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 s (Set.mem_Ici.2 hs.1))
    change (nodeVel (T'.nbg 1 t₁).xc s) 1 / g.rc (T'.nbg 1 t₁).xc s = 0
    rw [hvel, hVlt s hs]; simp
  have himu : ∀ s ∈ Icc 0 t₁, (T'.nbg 1 t₁).imu s = 0 := by
    intro s hs
    change (∫ r in (T'.nbg 1 t₁).tIn..s, (T'.nbg 1 t₁).mu r) = 0
    have ht : (T'.nbg 1 t₁).tIn = 0 := htIn
    rw [ht, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun r hr ↦ ?_)]
    · simp
    · rw [uIcc_of_le hs.1] at hr
      exact hmu r ⟨hr.1, hr.2.trans hs.2⟩
  have hκ : ∀ s ∈ Icc 0 t₁, (T'.nbg 1 t₁).kappaC s = b.kapC := by
    intro s hs
    have hmin : min s t₁ = s := min_eq_left hs.2
    have hcl : max s (T'.pl.tIn 1) = s := by rw [htIn]; exact max_eq_left hs.1
    have hTh0 : (T'.nbg 1 t₁).Th s 0 = T'.GamFlat 1 s (T'.nodeRel 1 s + 0) := by
      simp only [TowerData.nbg, hmin, hcl]
    have hxcn : (T'.nbg 1 t₁).xc s = T'.node 1 s := by
      change T'.node 1 (max (min s t₁) (T'.pl.tIn 1)) + (s - max (min s t₁) (T'.pl.tIn 1)) • _ = _
      rw [hmin, hcl, sub_self, zero_smul, add_zero]
    have hGF : T'.GamFlat 1 s 0 = b.Gbar0 := by
      unfold TowerData.GamFlat TowerData.GamBarS
      simp only [Finset.range_one, Finset.sum_singleton]
      obtain ⟨hθ, -, -⟩ := hB'.layer0 s hs.1
      have hθ0 := hθ 0
      simp only [hxc s hs, sub_zero, inner_zero_right, hc0 s hs, add_zero, mul_zero,
          Real.sin_zero, zero_mul] at hθ0
      rw [hxc s hs, zero_add, hθ0, hB'.GamBar_eq]
      change b.Gbar0 * b.η ‖(0 : R2)‖ + _ = _
      rw [norm_zero, b.η_one 0 (by linarith [g.R₀_pos])]
      simp
    change 2 * (T'.nbg 1 t₁).Th s 0 / (g.rad ((T'.nbg 1 t₁).xc s)) ^ 3 = b.kapC
    rw [hTh0, add_zero, hnR s hs, hGF, hxcn, hn1 s hs]
    change 2 * b.Gbar0 / (g.r₀ + (0 : R2) 1) ^ 3 = b.kapC
    unfold RingBaseParams.kapC kappa0
    simp
  intro s hs
  refine ⟨hxc s hs, hxd s hs, hdT s hs, hn1 s hs, hnR s hs, hc0 s hs, ?_, hmu s hs,
      himu s hs, hκ s hs, ?_, ?_⟩
  · change ‖T'.xcDot s‖ / T'.rc s = 0
    rw [hxd s hs, norm_zero, zero_div]
  · rw [hn1 s hs, hxc s hs, sub_zero, inner_zero_right, hc0 s hs]; ring
  · rw [hnR s hs, inner_zero_right]

/-- Along a base run the growth of layer 1 increases up to slow time `8/5`. -/
theorem base_alongRun_ring_s_nr_2_aux_monotone (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW)
    (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b)
    (hψ₀ : 0 < T'.pl.psi0 1) (hψ100 : T'.pl.psi0 1 ≤ 1 / 100) (hϖ : 0 < T'.pl.varpiS 0)
    (hw : 0 ≤ T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1) ∧
      T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1) ≤ 3 / 2)
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) :
    MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.ofSlow 0 (8 / 5)))) := by
  have hms0 : 0 ≤ T'.pl.manStart 1 := by
    rw [hB'.manStart1]; exact div_nonneg T'.pl.base.firstFreeLength_pos.le (Real.sqrt_nonneg _)
  have hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1) := by
    rw [(hB'.free_growth _ ⟨hms0, le_rfl⟩).1]; exact Real.cosh_pos _
  have hσ0 : 0 ≤ Real.sqrt (b.kapC * T'.pl.base.A0) := Real.sqrt_nonneg _
  have hfree : MonotoneOn (T'.pl.growth 1) (Icc 0 (min t₁ (T'.pl.manStart 1))) := by
    intro a ha a' ha' haa'
    have haI : a ∈ Icc 0 (T'.pl.manStart 1) := ⟨ha.1, ha.2.trans (min_le_right _ _)⟩
    have ha'I : a' ∈ Icc 0 (T'.pl.manStart 1) := ⟨ha'.1, ha'.2.trans (min_le_right _ _)⟩
    rw [(hB'.free_growth a haI).1, (hB'.free_growth a' ha'I).1, Real.cosh_le_cosh,
      abs_of_nonneg (mul_nonneg hσ0 ha.1), abs_of_nonneg (mul_nonneg hσ0 ha'.1)]
    exact mul_le_mul_of_nonneg_left haa' hσ0
  exact (base_growth_monotone_upTo85 g Pr Kop hK χ₀ hχ η Cg b hW T₀ T' c t₁ hrun hB' hψ₀
      hψ100 hϖ hΘ₀ hw hsvc
    dR hdR hRB hsol hfree).1

set_option maxHeartbeats 800000 in
-- 202801 heartbeats: 6 `linarith`, 4 `ring_nf`, 1 `positivity`; 128-line proof, 24-line statement
/-- Census of the node velocity on the base run: the velocity of layer 1 at the centre across its
crests is at most `C (log N₁)^C P₁ N₁^(-2+β)`. -/
theorem base_alongRun_ring_s_nr_2_aux_census {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (Cg : ℝ → ℝ) (T' : TowerData g κc Pr) (t' : ℝ)
    (htIn : T'.pl.tIn 1 = 0) (hCg : 0 ≤ Cg (T'.pl.P 1).β) (hβ417 : (T'.pl.P 1).β ≤ 4 / 17)
    (hthr' : NvlNthrRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ ≤ (T'.pl.P 1).N)
    (hpde : T'.StagePDEAtRing Cg 1 t')
    (R : Layer.NodeRecipeKin κc (T'.pl.P 1).M (T'.nbg 1 t')) (hKin : T'.IsKinOnRing 1 t' R)
    (hid : ∀ u ∈ Icc 0 t', ∀ x : R2, T'.pl.uL 1 u x =
      Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u))
    (ρ : ℝ) (hnR : ∀ u ∈ Icc 0 t', ‖T'.nodeRel 1 u‖ ≤ ρ)
    (hρ : ρ ≤ T'.pl.N 1 ^ (-2 + 9 / 4 * (T'.pl.P 1).β)) :
    ∀ u ∈ Icc 0 t',
      ‖T'.pl.uL 1 u 0‖ ≤
        (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ *
            Real.log (T'.pl.N 1) ^ NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ) *
              T'.gaugeL Cg 1 *
          (T'.pl.N 1 ^ (-2 + 2 * (T'.pl.P 1).β) + T'.pl.N 1 ^ (T'.pl.P 1).β *
            |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) (T'.nodeRel 1 u)| +
            2 * T'.pl.N 1 ^ (-(T'.pl.P 1).β) * ρ) ∧
      |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) (T'.pl.uL 1 u 0)| ≤
        (NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ *
            Real.log (T'.pl.N 1) ^ NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ) *
              T'.gaugeL Cg 1 *
          T'.pl.N 1 ^ (-2 + (T'.pl.P 1).β) := by
  intro u hu
  classical
  obtain ⟨R₀, hKin₀, hAmp, Kc, hRec, -, -⟩ := hpde
  have e10 : (1 : ℕ) - 1 = 0 := rfl
  rw [e10] at hRec
  have hNm : T'.pl.N 1 = (T'.pl.P 1).N := by rfl
  have hNpos : 0 < (T'.pl.P 1).N := (T'.pl.P 1).N_pos
  have hNe : Real.exp 1 ≤ (T'.pl.P 1).N := hRec.gauge.N_ge
  have hN1 : 1 ≤ (T'.pl.P 1).N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hCg0 : max (Cg (T'.pl.P 1).β) 0 = Cg (T'.pl.P 1).β := max_eq_left hCg
  have hGL : T'.gaugeL Cg 1 = (T'.pl.P 1).gauge (max (Cg (T'.pl.P 1).β) 0) := by rw [hCg0]; rfl
  have hspec := Classical.choose_spec (Classical.choose_spec
    (Layer.vLayer_nodeLip_struct_ring g Kop hK Pr (T'.pl.P 1).β (max (Cg (T'.pl.P 1).β) 0)
      (le_max_right (Cg (T'.pl.P 1).β) 0) χ₀ hχ))
  have h := hspec (T'.pl.P 1) rfl hthr' R₀ Kc (T'.pl.N 0)
    (Layer.targets_ring_s_cyl_8_aux_recipeMono _ R₀ Kc _ (le_max_left _ 0) hRec) hAmp
  have hu' : u ∈ Icc (T'.nbg 1 t').tIn (T'.nbg 1 t').τ := by
    change u ∈ Icc (T'.pl.tIn 1) t'; rw [htIn]; exact hu
  have huI : u ∈ Icc (T'.pl.tIn 1) t' := hu'
  obtain ⟨hΩ, hsite, hnorm, hlip⟩ := h u hu'
  set Cl : ℝ := NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ *
    Real.log (T'.pl.P 1).N ^ NvlCRingOf g Kop hK Pr (T'.pl.P 1).β (Cg (T'.pl.P 1).β) χ₀ hχ with hCl
  set G : ℝ := (T'.pl.P 1).gauge (max (Cg (T'.pl.P 1).β) 0) with hG
  set N : ℝ := (T'.pl.P 1).N
  set β : ℝ := (T'.pl.P 1).β with hβ
  set A : ℝ := Cl * (N ^ β * G) with hA
  have hcong := layerR_congr_of_isKinOnRing Kop T' 1 t' (T'.pl.N 0) χ₀ R₀ R hKin₀ hKin
  have hv : ∀ x, Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u x =
      Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u x :=
    fun x ↦ ((hcong u huI x).2.2.1).symm
  have hxiN : T'.pl.xiN 1 u = R₀.xiN u := hKin₀.xiN_eq u huI
  have hxi : T'.pl.xi 1 u = R₀.xi N u := by
    change T'.pl.N 1 • T'.pl.xiN 1 u = (T'.pl.P 1).N • R₀.xiN u
    rw [hNm, hxiN]
  have hxi0 : T'.pl.xi 1 u ≠ 0 := by
    rw [hxi]
    have hs := (hRec.stretch u hu').1
    have hpos : 0 < ‖R₀.xiN u‖ := lt_of_lt_of_le (by positivity) hs
    intro h0
    have : (T'.pl.P 1).N • R₀.xiN u = 0 := h0
    rcases smul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hNpos.ne'
    · exact absurd (norm_pos_iff.mp hpos) (not_not.mpr h1)
  have hunit : (‖R₀.xi N u‖)⁻¹ • R₀.xi N u = Tower.unitVec (T'.pl.xi 1 u) := by
    rw [← hxi]; unfold Tower.unitVec; rw [one_div]
  have hT : Layer.shearCLM (R₀.xi N u) =
      ContinuousLinearMap.smulRight (innerSL ℝ (Tower.unitVec (T'.pl.xi 1 u)))
        (Layer.perp (Tower.unitVec (T'.pl.xi 1 u))) := by
    rw [← hxi]; unfold Tower.unitVec; exact Layer.shearCLM_eq_smulRight_ring _
  set d : R2 := -T'.nodeRel 1 u with hd
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hnR u hu)
  have hdn : ‖d‖ ≤ ρ := by rw [hd, norm_neg]; exact hnR u hu
  have hρN : ρ ≤ N ^ (-2 + 9 / 4 * β) := by rw [hNm] at hρ; exact hρ
  have hdN : ‖d‖ ≤ N ^ (-2 + 9 / 4 * β) := hdn.trans hρN
  have huL : T'.pl.uL 1 u 0 = Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u d := by
    rw [hid u hu 0, hv, zero_sub]
  have hsite' := hsite
  have hnorm' := hnorm d hdN
  have hlip' := hlip d hdN
  have hNpow : ∀ a : ℝ, 0 < N ^ a := fun a ↦ Real.rpow_pos_of_pos hNpos a
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ A * N ^ (-2 + β) := (norm_nonneg _).trans (by rw [hA, hCl]; exact hsite')
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1) (hNpow _)
  have hV0 : ‖Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u 0‖ ≤ A * N ^ (-2 + β) := hsite'
  have hVn : |inner ℝ (Tower.unitVec (T'.pl.xi 1 u))
      (Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u d)| ≤ A * N ^ (-2 : ℝ) := by
    rw [← hunit]; exact hnorm'
  set Ω : ℝ := R₀.Omega N (Layer.ramp Pr (T'.nbg 1 t') (T'.pl.N 0)) (T'.pl.P 1).thetaSeed u
  have hΩA : |Ω| ≤ A := hΩ
  set V0 : R2 := Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u 0
  set Vd : R2 := Layer.vLayer Kop Pr (T'.pl.P 1) R₀ (T'.pl.N 0) χ₀ u d
  have hE : ‖Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d‖ ≤
      A * (N ^ (-(2 * β)) * ‖d‖ + N * ‖d‖ ^ 2) := hlip'
  set α : ℝ := |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) (T'.nodeRel 1 u)|
  have hξ1 : ‖Tower.unitVec (T'.pl.xi 1 u)‖ = 1 := frame2D_facts_aux_unit_norm _ hxi0
  have hSd : ‖Ω • Layer.shearCLM (R₀.xi N u) d‖ = |Ω| * α := by
    rw [hT, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
        norm_smul, Real.norm_eq_abs,
      frame2D_facts_aux_norm_perp, hξ1, mul_one, hd, inner_neg_right, abs_neg]
  have htri : ‖Vd‖ ≤ ‖Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d‖ + ‖V0‖ +
      ‖Ω • Layer.shearCLM (R₀.xi N u) d‖ := by
    have e : Vd = (Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d) + V0 -
        Ω • Layer.shearCLM (R₀.xi N u) d := by abel
    calc ‖Vd‖ = ‖(Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d) + V0 -
          Ω • Layer.shearCLM (R₀.xi N u) d‖ := by rw [← e]
      _ ≤ ‖(Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d) + V0‖ +
          ‖Ω • Layer.shearCLM (R₀.xi N u) d‖ :=
        norm_sub_le _ _
      _ ≤ _ := by have := norm_add_le (Vd - V0 + Ω • Layer.shearCLM (R₀.xi N u) d) V0; linarith
  have hrem : N ^ (-(2 * β)) * ‖d‖ + N * ‖d‖ ^ 2 ≤ 2 * N ^ (-(2 * β)) * ρ := by
    have h1 : N ^ (-(2 * β)) * ‖d‖ ≤ N ^ (-(2 * β)) * ρ :=
      mul_le_mul_of_nonneg_left hdn (hNpow _).le
    have h2 : ‖d‖ ^ 2 ≤ N ^ (-2 + 9 / 4 * β) * ρ := by
      rw [sq]; exact mul_le_mul hdN hdn (norm_nonneg _) (hNpow _).le
    have h3 : N * (N ^ (-2 + 9 / 4 * β) * ρ) = N ^ (-1 + 9 / 4 * β) * ρ := by
      rw [← mul_assoc]
      conv_lhs => rw [show N * N ^ (-2 + 9 / 4 * β) =
          N ^ (1 : ℝ) * N ^ (-2 + 9 / 4 * β) by rw [Real.rpow_one]]
      rw [← Real.rpow_add hNpos]; ring_nf
    have h4 : N ^ (-1 + 9 / 4 * β) ≤ N ^ (-(2 * β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by rw [hβ]; linarith)
    have h5 : N * ‖d‖ ^ 2 ≤ N ^ (-(2 * β)) * ρ := by
      calc N * ‖d‖ ^ 2 ≤ N * (N ^ (-2 + 9 / 4 * β) * ρ) := mul_le_mul_of_nonneg_left h2 hNpos.le
        _ = N ^ (-1 + 9 / 4 * β) * ρ := h3
        _ ≤ N ^ (-(2 * β)) * ρ := mul_le_mul_of_nonneg_right h4 hρ0
    linarith
  have hVd : ‖Vd‖ ≤ A * (N ^ (-2 + β) + α + 2 * N ^ (-(2 * β)) * ρ) := by
    have h1 : ‖Ω • Layer.shearCLM (R₀.xi N u) d‖ ≤ A * α := by
      rw [hSd]; exact mul_le_mul_of_nonneg_right hΩA (abs_nonneg _)
    have h2 : A * (N ^ (-(2 * β)) * ‖d‖ + N * ‖d‖ ^ 2) ≤ A * (2 * N ^ (-(2 * β)) * ρ) :=
      mul_le_mul_of_nonneg_left hrem hA0
    calc ‖Vd‖ ≤ A * (N ^ (-(2 * β)) * ‖d‖ + N * ‖d‖ ^ 2) + A * N ^ (-2 + β) +
          A * α := by linarith [htri, hE, hV0, h1]
      _ ≤ A * (2 * N ^ (-(2 * β)) * ρ) + A * N ^ (-2 + β) + A * α := by linarith
      _ = A * (N ^ (-2 + β) + α + 2 * N ^ (-(2 * β)) * ρ) := by ring
  have e1 : N ^ β * N ^ (-2 + β) = N ^ (-2 + 2 * β) := by rw [← Real.rpow_add hNpos]; ring_nf
  have e2 : N ^ β * N ^ (-(2 * β)) = N ^ (-β) := by rw [← Real.rpow_add hNpos]; ring_nf
  have e3 : N ^ β * N ^ (-2 : ℝ) = N ^ (-2 + β) := by rw [← Real.rpow_add hNpos]; ring_nf
  rw [hNm, hGL, ← hCl, huL]
  constructor
  · calc ‖Vd‖ ≤ A * (N ^ (-2 + β) + α + 2 * N ^ (-(2 * β)) * ρ) := hVd
      _ = Cl * G * (N ^ β * N ^ (-2 + β) + N ^ β * α + 2 * (N ^ β * N ^ (-(2 * β))) * ρ) := by
        rw [hA]; ring
      _ = Cl * G * (N ^ (-2 + 2 * β) + N ^ β * α + 2 * N ^ (-β) * ρ) := by rw [e1, e2]
  · calc |inner ℝ (Tower.unitVec (T'.pl.xi 1 u)) Vd| ≤ A * N ^ (-2 : ℝ) := hVn
      _ = Cl * G * (N ^ β * N ^ (-2 : ℝ)) := by rw [hA]; ring
      _ = Cl * G * N ^ (-2 + β) := by rw [e3]

/-- With the base conditions the node background of layer 1 has `A_flat = A₀` and `σ = √(κ_c
A₀)`. -/
theorem base_alongRun_ring_s_nr_2_aux_sigma {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (T₀ T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) :
    ∀ s, T'.pl.tIn 1 ≤ s → (T'.nbg 1 s).Aflat = T'.pl.base.A0 ∧ (T'.nbg 1 s).sigma b.kapC =
      Real.sqrt (b.kapC * T'.pl.base.A0) := by
  have hR := g.R₀_pos
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := ht0
  have ht₁ : 0 ≤ t₁ := by
    have := hrun.2.2.2.1; rw [← (hrun.1.pl.times 0 le_rfl).1, ht0] at this; exact this
  have hkin : T'.NodeKinematics 0 t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hins : T'.node 1 (T'.pl.tIn 1) = T'.xc (T'.pl.tIn 1) :=
    hkin.insert 1 le_rfl le_rfl (by rw [htIn]; exact ht₁)
  have hxc0 : T'.xc (T'.pl.tIn 1) = 0 := by rw [htIn]; exact hB'.xc_zero
  have hGnear : T'.GamBar =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : R2) (by positivity : 0 < g.R₀ / 2)] with x hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [hB'.GamBar_eq]
    change b.Gbar0 * b.η ‖x‖ = b.Gbar0
    rw [b.η_one _ hx.le, mul_one]
  have hcoreF : fderiv ℝ T'.GamBar (T'.xc (T'.pl.tIn 1)) = 0 := by
    rw [hxc0, hGnear.fderiv_eq]; exact fderiv_const_apply _
  have hGam : DifferentiableAt ℝ T'.GamBar (T'.xc (T'.pl.tIn 1)) := by
    rw [hxc0]; exact (hGnear.differentiableAt_iff).2 (differentiableAt_const _)
  have hθ0 : T'.pl.θL 0 (T'.pl.tIn 1) = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
    rw [htIn]; funext x; exact hB'.gam0_init x
  have hnear := base_prefix_data_ring_aux_Gam0_near Pr b T'.pl.base
  have hdiff : ∀ i < 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn 1)) 0 := by
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    rw [hθ0]
    refine (hnear.differentiableAt_iff).2 ?_
    have h1 : DifferentiableAt ℝ (fun x : R2 ↦ x 1) 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) : R2 →L[ℝ] ℝ).differentiableAt
    exact ((h1.const_mul _).sin.const_mul _).const_add _
  have hA4 : T'.pl.Aflat4 1 = T'.pl.base.A0 := by
    have hTh : (T'.pl.bg 1 (T'.pl.tIn 1)).Th (T'.pl.tIn 1) = fun x ↦ b.Gam0 T'.pl.base Pr.f x := by
      funext x
      change T'.pl.Thlt 1 (min (T'.pl.tIn 1) (T'.pl.tIn 1)) x = _
      unfold Tower.TowerData.Thlt
      rw [Finset.sum_range_one, min_self, hθ0]
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Layer.Background.G
    rw [hTh, base_prefix_data_ring_aux_pd_core T'.pl.base _ 0 hnear 0,
        base_prefix_data_ring_aux_pd_core T'.pl.base _ 0 hnear 1]
    have hΘN : T'.pl.base.Theta0 * T'.pl.base.N0 = -T'.pl.base.A0 := by
      have := T'.pl.base.N0_pos; unfold Tower.BaseParams.Theta0; field_simp
    have : ((T'.pl.base.Theta0 * T'.pl.base.N0 * (e 0 : R2) 1) • (e 0 : R2) +
        (T'.pl.base.Theta0 * T'.pl.base.N0 * (e 1 : R2) 1) • (e 1 : R2)) =
          (-T'.pl.base.A0) • e 1 := by
      rw [hΘN]; ext i; fin_cases i <;> simp [e]
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg,
        abs_of_pos (lt_of_lt_of_le one_pos T'.pl.base.A0_ge)]
    simp [e, PiLp.norm_single]
  intro s hs
  have hK0e := K0e_nbg_Aflat T' 1 s hs hcoreF hGam hdiff hins
  exact ⟨hK0e.1.trans hA4, by rw [hK0e.2.1, hA4]⟩

end EulerBlowup.Ring.Tower
