/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import EulerBlowup.StageStep.GrowthTailRing.DipFloor
import EulerBlowup.StageStep.GrowthTailRing.GrowthTail.FlatManoeuvre
import EulerBlowup.StageStep.GrowthTailRing.SelectedMember
import EulerBlowup.Tower.BaseRun.Drive.CrossingWindow
import EulerBlowup.Tower.BaseRun.Selection.Crossing
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.Tower.BaseRun.ChildRecords
import CAS.CEGA

/-!
# The propagator and the linear flow along a base run

Along a partial base run the propagator of layer one grows no faster than the growth
(`base_growing_H1_ring`), from the main propagator bound after the manoeuvre start
(`base_growing_H1_ring_s_bh_1_aux_main`) and the hyperbolic rotation that the conjugated propagator
is on the free window (`base_growing_H1_ring_s_asm_5_aux_windowIdent`). The linear flow stays below
`γ*` after the start of the manoeuvre when the node background gradient is the steering rotation
plus the base shear up to `ε_D` (`base_growing_Phi_ring`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- On a base run whose node background gradient is the steering rotation plus the base shear up to
`ε_D` and whose steering angle stays in `[0, 1.35 ψ₀]` after the manoeuvre start, the kinematic
propagator of every recipe of layer 1 stays below `γ*` after the manoeuvre start. -/
theorem base_growing_Phi_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hreg : T'.RunRegular 0 t₁)
    (hagm : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)))
    (hdrive : Tower.BaseDrive T₀.pl T'.pl t₁)
    (εD : ℝ) (hεD : 0 ≤ εD)
    (hE : ∀ s ∈ Icc 0 t₁,
      ‖(T'.nbg 1 t₁).D s - ((deriv T'.pl.ψ s) • Evolution.Jop +
        (T'.pl.Om0 s) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ s)))
          (perp (frameE2 (T'.pl.ψ s))))‖ ≤ εD)
    (hsmallD : εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) ≤ T'.pl.psi0 1 ^ 2 * 1e-6)
    (hexc : ∀ u ∈ Icc (T'.pl.manStart 1) t₁, 0 ≤ T'.pl.ψ u ∧ T'.pl.ψ u ≤ 1.35 * T'.pl.psi0 1) :
    ∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
      T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
        Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
      ∀ s' ∈ Icc (T'.pl.manStart 1) s, ∀ u ∈ Icc (T'.pl.manStart 1) s, ‖R.Phi u s'‖ ≤
        (T'.pl.P 1).gammaStar := by
  intro s hs R _ _ s' hs' u hu
  have ht₀0 : T₀.pl.t 0 = 0 := hT₀.t_zero
  have ht0 : T'.pl.t 0 = 0 := hB'.t_zero
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact ht0
  have htIn₀ : T₀.pl.tIn 1 = 0 := by change T₀.pl.t 0 = 0; exact ht₀0
  have hbase : T'.pl.base = T₀.pl.base := hrun.1.pl.base
  have hbase' : T'.pl.base = p := hbase.trans hT₀.base
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hmsEq : T₀.pl.manStart 1 = T'.pl.manStart 1 := by rw [hT₀.manStart, hB'.manStart1, hbase']
  have hms0 : 0 < T'.pl.manStart 1 := by rw [← hmsEq]; exact hT₀.manStart_pos
  have hss : T'.pl.manStart 1 ≤ s := hs'.1.trans hs'.2
  have hs0 : 0 < s := hms0.trans_le hss
  have hst : s ≤ t₁ := hs.2
  have hs'I : s' ∈ Icc 0 s := ⟨hms0.le.trans hs'.1, hs'.2⟩
  have huI : u ∈ Icc 0 s := ⟨hms0.le.trans hu.1, hu.2⟩
  have hψ' : T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 LayerParams.psi0; rw [hB'.steer1, hB'.units1, hκA]
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψ']; positivity
  have hψsmall : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψ']; exact base_drive_aux_psi0_small
  have hσ0 : 0 ≤ Real.sqrt (b.kapC * T'.pl.base.A0) := Real.sqrt_nonneg _
  have hψd : ∀ v ∈ Icc 0 s, DifferentiableAt ℝ T'.pl.ψ v :=
    fun v hv ↦ (hdrive.1 v ⟨hv.1, hv.2.trans hst⟩).2.2.1.1
  have hΩb : ∀ v ∈ Icc 0 s, |T'.pl.Om0 v| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0) :=
    fun v hv ↦
    (hdrive.1 v ⟨hv.1, hv.2.trans hst⟩).2.2.2.1
  have hhi : ∀ v ∈ Icc 0 s, ‖T'.pl.xiN 1 v‖ ≤ 8 / T'.pl.psi0 1 :=
    fun v hv ↦ (hdrive.1 v ⟨hv.1, hv.2.trans hst⟩).2.2.2.2.2
  have hψfree : ∀ v ∈ Icc 0 (T'.pl.manStart 1), T'.pl.ψ v = 0 := fun v hv ↦
    hB'.free_window v ⟨hv.1, by rw [← hB'.manStart1]; exact hv.2⟩
  have hψnn : ∀ v ∈ Icc 0 s, 0 ≤ T'.pl.ψ v ∧ T'.pl.ψ v ≤ Real.pi := by
    intro v hv
    rcases le_or_gt v (T'.pl.manStart 1) with h | h
    · rw [hψfree v ⟨hv.1, h⟩]; exact ⟨le_rfl, Real.pi_pos.le⟩
    · obtain ⟨h1, h2⟩ := hexc v ⟨h.le, hv.2.trans hst⟩
      exact ⟨h1, by nlinarith [Real.pi_gt_three]⟩
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 s) := fun v hv ↦ (hψd v hv).continuousAt.continuousWithinAt
  have hΩc : ContinuousOn T'.pl.Om0 (Icc 0 s) := by
    have hfun : T'.pl.Om0 = fun t' ↦ b.kapC * T'.pl.base.A0 * ∫ τ in (0 : ℝ)..t',
        Real.sin (T'.pl.ψ τ) := rfl
    rw [hfun]
    have hint : IntegrableOn (fun τ ↦ Real.sin (T'.pl.ψ τ)) (uIcc 0 s) volume := by
      rw [uIcc_of_le hs0.le]; exact (Real.continuous_sin.comp_continuousOn hψc).integrableOn_Icc
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume) hint
    rw [uIcc_of_le hs0.le] at hprim
    exact continuousOn_const.mul hprim
  have hmono : MonotoneOn T₀.pl.t {i | i ≤ 0} := by norm_num
  have h01 : 0 ≤ T₀.pl.tIn 1 := by rw [htIn₀]
  have hprs : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev s := by
    exact Tower.isPartialRun_restrict Kop hK χ₀ hχ η T₀ T' b 0 c t₁ s hrun
      hmono h01 ⟨by rw [ht₀0]; exact hs0.le, hst⟩ (hψd s ⟨hs0.le, le_rfl⟩)
  have hregs : T'.RunRegular 0 s := hreg.mono hst
  have hagpl := hagm.1
  have h0τ : (0 : ℝ) ≤ min t₁ (T₀.pl.manStart 1) := le_min (hs0.le.trans hst) hT₀.manStart_pos.le
  have hxiN1_0 : T'.pl.xiN 1 0 = T₀.pl.xiN 1 0 := by
    have hX := (hagpl.2.2.1 1 le_rfl le_rfl 0 ⟨by rw [htIn₀], h0τ⟩).1
    unfold Tower.TowerData.xiN
    rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero]
    have hX' : T'.pl.X 1 0 = T₀.pl.X 1 0 := (funext hX).symm
    rw [hX']
  have hxiN0_0 : T'.pl.xiN 0 0 = T₀.pl.xiN 0 0 := by
    unfold Tower.TowerData.xiN; rw [ite_eq_left rfl, ite_eq_left rfl, hagpl.1 0 h0τ]
  have hlev0 : inner ℝ (perp (T'.pl.xiN 1 (T₀.pl.t 0))) (T'.pl.xiN 0 (T₀.pl.t 0)) = 1 := by
    rw [ht₀0, hxiN1_0, hxiN0_0]; exact (hT₀.frozen 0 ⟨le_rfl, hT₀.manStart_pos.le⟩).1
  obtain ⟨Bξ, hBξ⟩ : ∃ x : ℝ, x = 8 / T'.pl.psi0 1 := ⟨_, rfl⟩
  have hBξ0 : 0 ≤ Bξ := by rw [hBξ]; exact div_nonneg (by norm_num) hψpos.le
  have hBξ1 : 1 ≤ Bξ := by rw [hBξ, le_div_iff₀ hψpos]; linarith [hψsmall]
  have hhiB : ∀ v ∈ Icc 0 s, ‖T'.pl.xiN 1 v‖ ≤ Bξ := fun v hv ↦ by rw [hBξ]; exact hhi v hv
  have hEs : ∀ τ ∈ Icc 0 s, ‖(T'.nbg 1 s).D τ - ((deriv T'.pl.ψ τ) • Evolution.Jop +
      (T'.pl.Om0 τ) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ τ)))
        (perp (frameE2 (T'.pl.ψ τ))))‖ ≤ εD := by
    intro τ hτ
    rw [(K0c_nbg_clamp T' 1 s τ hτ.2).1, ← (K0c_nbg_clamp T' 1 t₁ τ (hτ.2.trans hst)).1]
    exact hE τ ⟨hτ.1, hτ.2.trans hst⟩
  have hlev1 := base_drive_level_ring Cg b Kop hK χ₀ hχ η T₀ T' c (1 / 80) s hprs hB' hregs
      hlev0 εD Bξ hBξ0
    (fun τ hτ ↦ hEs τ (by rw [ht₀0] at hτ; exact hτ)) (fun τ hτ ↦
      hhiB τ (by rw [ht₀0] at hτ; exact hτ))
  obtain ⟨εL, hεL⟩ : ∃ x : ℝ, x = εD * Bξ * s := ⟨_, rfl⟩
  have hεL0 : 0 ≤ εL := by rw [hεL]; exact mul_nonneg (mul_nonneg hεD hBξ0) hs0.le
  have hlev' : ∀ τ ∈ Icc 0 s, |inner ℝ (perp (T'.pl.xiN 1 τ)) (T'.pl.xiN 0 τ) - 1| ≤ εL := by
    intro τ hτ
    have h := hlev1 τ (by rw [ht₀0]; exact hτ)
    rw [ht₀0, sub_zero] at h
    exact h.trans (by rw [hεL]; exact mul_le_mul_of_nonneg_left hτ.2 (mul_nonneg hεD hBξ0))
  obtain ⟨hΩ0, hα0, hint⟩ :=
    base_growing_Phi_ring_s_root_1_aux_clock g Pr Kop hK χ₀ hχ η Cg b T₀ T' c s hs0 hB' hprs
        hregs hψd hΩb hψnn
    εD Bξ εL hεD hBξ1 hεL0 hEs hhiB hlev'
  obtain ⟨δc, hδc⟩ : ∃ x : ℝ, x = (εD + 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0) * εL) * Bξ :=
    ⟨_, rfl⟩
  have hδc0 : 0 ≤ δc := by
    rw [hδc]; exact mul_nonneg
        (add_nonneg hεD (mul_nonneg (mul_nonneg (by norm_num) hσ0) hεL0)) hBξ0
  have hsmallS : εD * s * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * s) ≤
      T'.pl.psi0 1 ^ 2 * 1e-6 := by
    have h1 : εD * s ≤ εD * t₁ := mul_le_mul_of_nonneg_left hst hεD
    have h2 : 1 + Real.sqrt (b.kapC * T'.pl.base.A0) * s ≤
        1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁ := by
      have := mul_le_mul_of_nonneg_left hst hσ0; linarith
    have h3 : 0 ≤ 1 + Real.sqrt (b.kapC * T'.pl.base.A0) * s := by positivity
    calc εD * s * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * s)
        ≤ εD * t₁ * (1 + Real.sqrt (b.kapC * T'.pl.base.A0) * t₁) :=
          mul_le_mul h1 h2 h3 (mul_nonneg hεD (hs0.le.trans hst))
      _ ≤ T'.pl.psi0 1 ^ 2 * 1e-6 := hsmallD
  have hδsmall : δc * s ≤ 1 / 100 ∧ εL ≤ 1 / 100 ∧ εD * s ≤ T'.pl.psi0 1 ^ 2 * 1e-6 := by
    have h := base_growing_Phi_ring_s_root_1_aux_small εD s (Real.sqrt (b.kapC * T'.pl.base.A0))
        (T'.pl.psi0 1) hεD hs0.le hσ0 hψpos hψsmall hsmallS
    rw [hδc, hεL, hBξ]; exact h
  have hαle : ∀ v ∈ Icc 0 s, inner ℝ (frameE2 (T'.pl.ψ v)) (T'.pl.xiN 1 v) ≤ Bξ := by
    intro v hv
    have h := abs_real_inner_le_norm (frameE2 (T'.pl.ψ v)) (T'.pl.xiN 1 v)
    rw [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h
    exact ((le_abs_self _).trans h).trans (hhiB v hv)
  have hαge : ∀ v ∈ Icc 0 s, -(δc * s) ≤ inner ℝ (frameE2 (T'.pl.ψ v)) (T'.pl.xiN 1 v) := by
    intro v hv
    have h := hint 0 ⟨le_rfl, hs0.le⟩ v hv hv.1
    have hnn : 0 ≤ ∫ τ in (0 : ℝ)..v, T'.pl.Om0 τ :=
      intervalIntegral.integral_nonneg hv.1 fun x hx ↦ hΩ0 x ⟨hx.1, hx.2.trans hv.2⟩
    rw [hα0, sub_zero, abs_le] at h
    have : δc * (v - 0) ≤ δc * s := by rw [sub_zero]; exact mul_le_mul_of_nonneg_left hv.2 hδc0
    rw [hδc] at this ⊢; linarith [h.2]
  have hclock : ∀ a ∈ Icc 0 s, ∀ cc ∈ Icc 0 s, |∫ τ in a..cc, T'.pl.Om0 τ| ≤ Bξ + 2 * (δc * s) := by
    have key : ∀ a ∈ Icc 0 s, ∀ cc ∈ Icc 0 s, a ≤ cc → |∫ τ in a..cc, T'.pl.Om0 τ| ≤
        Bξ + 2 * (δc * s) := by
      intro a ha cc hcc hac
      have h := hint a ha cc hcc hac
      have hnn : 0 ≤ ∫ τ in a..cc, T'.pl.Om0 τ :=
        intervalIntegral.integral_nonneg hac fun x hx ↦ hΩ0 x ⟨ha.1.trans hx.1, hx.2.trans hcc.2⟩
      rw [abs_of_nonneg hnn]
      rw [abs_le, ← hδc] at h
      have hus : δc * (cc - a) ≤ δc * s :=
        mul_le_mul_of_nonneg_left (by linarith [ha.1, hcc.2]) hδc0
      have h1 := hαle cc hcc; have h2 := hαge a ha
      linarith [h.2]
    intro a ha cc hcc
    rcases le_total a cc with hac | hca
    · exact key a ha cc hcc hac
    · rw [intervalIntegral.integral_symm, abs_neg]; exact key cc hcc a ha hca
  have hBtIn : (T'.nbg 1 s).tIn = 0 := htIn
  have hBτ : (T'.nbg 1 s).τ = s := rfl
  have hsB : s' ∈ Icc (T'.nbg 1 s).tIn (T'.nbg 1 s).τ := by rw [hBtIn, hBτ]; exact hs'I
  set Er : ℝ → (R2 →L[ℝ] R2) := fun τ ↦ (T'.nbg 1 s).D τ - ((deriv T'.pl.ψ τ) • Evolution.Jop +
      (T'.pl.Om0 τ) • ContinuousLinearMap.smulRight (innerSL ℝ (frameE2 (T'.pl.ψ τ)))
        (perp (frameE2 (T'.pl.ψ τ)))) with hEr
  have hErb : ∀ τ ∈ Icc 0 s, ‖Er τ‖ ≤ εD := fun τ hτ ↦ by simp only [hEr]; exact hEs τ hτ
  have hFm0 : 0 ≤ Bξ + 2 * (δc * s) :=
    add_nonneg hBξ0 (mul_nonneg zero_le_two (mul_nonneg hδc0 hs0.le))
  have hb := base_growing_Phi_ring_s_root_1_aux_flowpert (Φ := fun τ ↦ R.Phi τ s')
      (Er := Er) Evolution.Jop
    Evolution.Cof_deriv_along_aux_Jop_apply s' hs'I hψd hΩc (R.flow.init s' hsB) εD
      (Bξ + 2 * (δc * s)) hεD hFm0
    hErb (fun τ hτ ↦ hclock s' hs'I τ hτ) (fun τ hτ ↦ by
      have h := R.flow.eqn s' hsB τ (by rw [hBtIn, hBτ]; exact hτ)
      rw [hBtIn, hBτ] at h
      refine h.congr_deriv ?_
      congr 1
      simp only [hEr]; abel) u huI
  have hb' : ‖R.Phi u s'‖ ≤ (2 + |∫ τ in s'..u, T'.pl.Om0 τ|) *
      Real.exp (2 * εD * (1 + (Bξ + 2 * (δc * s))) ^ 2 * (s - 0)) := hb
  refine hb'.trans ?_
  have hγ : (T'.pl.P 1).gammaStar = 10 / T'.pl.psi0 1 := rfl
  rw [hγ]
  have hF := hclock s' hs'I u huI
  have hF0 : 0 ≤ |∫ τ in s'..u, T'.pl.Om0 τ| := abs_nonneg _
  have h := base_growing_Phi_ring_s_root_1_aux_flownum εD s (T'.pl.psi0 1) (δc * s) |∫ τ in s'..u,
      T'.pl.Om0 τ|
    hεD hs0.le hψpos hψsmall hδsmall.1 hδsmall.2.2 hF0 (by rw [hBξ] at hF; exact hF)
  rw [hBξ]; exact h

/-- On the free window, where the conjugated propagator is the hyperbolic rotation
`hypRot(σ₀(t - s))`, the coefficients are `a_c = b_c = σ₀/σ`. -/
private theorem base_growing_H1_ring_s_asm_5_aux_windowIdent {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g} (R : Layer.NodeRecipeKin κ M B)
    (σ₀ m : ℝ) (hm : m ≤ B.τ) (htm : B.tIn < m) (hσ : 0 < B.sigma κ)
    (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (hR : ∀ s ∈ Icc B.tIn m, ∀ t ∈ Icc B.tIn m, R.Rtil t s = Tower.hypRot (σ₀ * (t - s))) :
    ∀ t ∈ Icc B.tIn m, R.ac t = σ₀ / B.sigma κ ∧ R.bc t = σ₀ / B.sigma κ := by
  intro t ht
  have htI : t ∈ Icc B.tIn B.τ := ⟨ht.1, ht.2.trans hm⟩
  have hP := Layer.Rtil_prop R hμ
  have h1 : HasDerivWithinAt (fun τ ↦ R.Rtil τ t)
      ((B.sigma κ • Layer.ampGen (R.ac t) (R.bc t)).comp (R.Rtil t t)) (Icc B.tIn m) t :=
    (hP.eqn t htI t htI).mono (Icc_subset_Icc_right hm)
  rw [hP.init t htI, ContinuousLinearMap.comp_id] at h1
  have h2 : HasDerivWithinAt (fun τ ↦ Tower.hypRot (σ₀ * (τ - t)))
      ((σ₀ • Layer.ampGen 1 1).comp (Tower.hypRot (σ₀ * (t - t)))) (Icc B.tIn m) t :=
    (Tower.baseKin_prop_aux_hypRot σ₀ t t).hasDerivWithinAt
  rw [sub_self, mul_zero, Tower.base_prefix_aux_hypRot_zero, ContinuousLinearMap.comp_id] at h2
  have h2' : HasDerivWithinAt (fun τ ↦ R.Rtil τ t) (σ₀ • Layer.ampGen 1 1) (Icc B.tIn m) t :=
    h2.congr (fun τ hτ ↦ hR t ht τ hτ) (hR t ht t ht)
  have huniq : B.sigma κ • Layer.ampGen (R.ac t) (R.bc t) = σ₀ • Layer.ampGen 1 1 :=
    (uniqueDiffOn_Icc htm t ht).eq_deriv _ h1 h2'
  have ha := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (e 1) 0) huniq
  have hb := congrArg (fun L : R2 →L[ℝ] R2 ↦ L (e 0) 1) huniq
  simp only [smul_apply, PiLp.smul_apply, smul_eq_mul,
    (Layer.ampGen_opNorm_apply_aux _ _ (e 1)).1,
      (Layer.ampGen_opNorm_apply_aux _ _ (e 0)).2] at ha hb
  have he1 : (e 1 : R2) 1 = 1 := by simp [e]
  have he0 : (e 0 : R2) 0 = 1 := by simp [e]
  rw [he1] at ha; rw [he0] at hb
  simp only [mul_one] at ha hb
  constructor
  · rw [eq_div_iff hσ.ne']; linarith
  · rw [eq_div_iff hσ.ne']; linarith

/-- With `|μ| ≤ μ̄` and `2 μ̄ (τ - t_in) ≤ 1`, the amplitude propagator is at most three times the
conjugated one. -/
private theorem base_growing_H1_ring_s_bh_1_aux_rhat {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (μbar : ℝ) (hτ : B.tIn ≤ B.τ)
    (hμc : ContinuousOn B.mu (Icc B.tIn B.τ))
    (hμb : ∀ t ∈ Icc B.tIn B.τ, |B.mu t| ≤ μbar) (hsmall : 2 * (μbar * (B.τ - B.tIn)) ≤ 1) :
    ∀ s ∈ Icc B.tIn B.τ, ∀ t ∈ Icc B.tIn B.τ, ‖R.Rhat t s‖ ≤ 3 * ‖R.Rtil t s‖ := by
  intro s hs t ht
  have hii : IntervalIntegrable B.mu MeasureTheory.volume B.tIn B.τ :=
    (hμc.intervalIntegrable_of_Icc hτ)
  have h := Layer.Rhat_le_Rtil R hii s hs t ht
  have hI : ∫ τ in B.tIn..B.τ, |B.mu τ| ≤ μbar * (B.τ - B.tIn) := by
    have h1 : ‖∫ τ in B.tIn..B.τ, |B.mu τ|‖ ≤ μbar * |B.τ - B.tIn| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [Set.uIoc_of_le hτ] at hx
      rw [Real.norm_eq_abs, abs_abs]; exact hμb x ⟨hx.1.le, hx.2⟩
    rw [abs_of_nonneg (sub_nonneg.2 hτ)] at h1
    exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans h1)
  have hexp : Real.exp (2 * ∫ τ in B.tIn..B.τ, |B.mu τ|) ≤ 3 := by
    have h1 : Real.exp (2 * ∫ τ in B.tIn..B.τ, |B.mu τ|) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (by linarith)
    exact h1.trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num)))
  exact h.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))

/-- For `0 < ψ ≤ 1/100` the propagator constant of the base stage is at least 1. -/
private theorem base_growing_H1_ring_s_bh_1_aux_Kge1 (ψ : ℝ) (hψpos : 0 < ψ) (hψ1 : ψ ≤ 1 / 100) :
    (1 : ℝ) ≤ 3 * ((Real.sqrt 2 * ((0.32 / ψ) / 0.63)) *
          (Real.exp (max (1.3 * ψ ^ 2 / ψ ^ 2) 0.36 * 1.6) / (ψ * (1 - 0.43)))) := by
  have hden : 0 < ψ * (1 - 0.43) := mul_pos hψpos (by norm_num)
  have h1 : 1 ≤ Real.sqrt 2 := by norm_num
  have h2 : 1 ≤ 0.32 / ψ / 0.63 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.63), le_div_iff₀ hψpos]
    calc 1 * 0.63 * ψ ≤ 1 * 0.63 * (1 / 100) := mul_le_mul_of_nonneg_left hψ1 (by norm_num)
      _ ≤ 0.32 := by norm_num
  have hden1 : ψ * (1 - 0.43) ≤ 1 :=
    calc ψ * (1 - 0.43) ≤ (1 / 100) * 1 := mul_le_mul hψ1 (by norm_num) (by norm_num) (by norm_num)
      _ ≤ 1 := by norm_num
  have h3 : 1 ≤ Real.exp (max (1.3 * ψ ^ 2 / ψ ^ 2) 0.36 * 1.6) / (ψ * (1 - 0.43)) := by
    rw [le_div_iff₀ hden, one_mul]
    exact hden1.trans (Real.one_le_exp
        (mul_nonneg (le_max_of_le_right (by norm_num)) (by norm_num)))
  have h123 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  exact h123.trans (le_mul_of_one_le_left (by positivity) (by norm_num))

/-- With continuous `μ` and recipe coefficients `a`, `b`, the conjugated coefficients `a_c`, `b_c`
are continuous. -/
private theorem base_growing_H1_ring_s_bh_1_aux_acbc {κ : ℝ} {M : ℕ} {g : RingGeom}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (hμ : ContinuousOn B.mu (Icc B.tIn B.τ))
    (ha : ContinuousOn R.a (Icc B.tIn B.τ)) (hb : ContinuousOn R.b (Icc B.tIn B.τ)) :
    ContinuousOn R.ac (Icc B.tIn B.τ) ∧ ContinuousOn R.bc (Icc B.tIn B.τ) := by
  have himu : ContinuousOn B.imu (Icc B.tIn B.τ) :=
    fun t _ ↦ (Layer.Rtil_prop_aux_imu B hμ t).continuousWithinAt
  have ha' : ContinuousOn R.ad (Icc B.tIn B.τ) := ha
  have hb' : ContinuousOn R.bd (Icc B.tIn B.τ) := hb
  exact ⟨ha'.mul himu.rexp, hb'.mul himu.neg.rexp⟩

set_option maxHeartbeats 400000 in
-- 204963 heartbeats: 34 `linarith`, 22 `norm_num`; 546-line proof, 43-line statement
/-- Main propagator bound on the base stage after the manoeuvre start:
`‖R̂(u, s')‖ growth(s') ≤ 3 K growth(u)` with an explicit constant `K` built from `ψ₀`. -/
private theorem base_growing_H1_ring_s_bh_1_aux_main (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW) (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) (hagm : Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)))
    (hcD : c.D ≤ rbD2) (hϖ : 0 < T'.pl.varpiS 0) (hΘ₀ : 0 < T'.pl.growth 1 (T'.pl.manStart 1))
    (dR : ReducedSystem.Dressing) (hdR : dR.IsC1) (hRB : dR.InRealizedBigBox)
    (hsol : T'.pl.manStart 1 ≤ t₁ →
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
        T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
      (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁))
    (hsvc : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv)
    (hland : ∀ sv : ℝ, 0 < sv →
      (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
        (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
      overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
      T'.pl.slow 0 t₁ ≤ sv + c.D)
    (hCpost : ∀ u ∈ Icc (T'.pl.manStart 1) t₁,
      (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
        overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
      T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u)
    (μbar : ℝ) (hμ0 : 0 ≤ μbar) (hμsmall : μbar * t₁ ≤ 1e-4)
    (hμb : ∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar)
    (hσB : ∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0))
    (hls1 : T'.pl.levelScale 0 = 1)
    (s : ℝ) (hs : s ∈ Icc 0 t₁) (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s))
    (hKR : T'.IsKinOnRing 1 s R)
    (hL : Layer.FirstOrderHypRing R (T'.pl.N 1)) :
    ∀ s' ∈ Icc (T'.pl.manStart 1) s, ∀ u ∈ Icc (T'.pl.manStart 1) s, s' ≤ u →
      ‖R.Rhat u s'‖ * R.growth s' ≤
        3 * ((Real.sqrt 2 * ((0.32 / T'.pl.psi0 1) / 0.63)) *
          (Real.exp (max (1.3 * T'.pl.psi0 1 ^ 2 / T'.pl.psi0 1 ^ 2) 0.36 * 1.6) /
            (T'.pl.psi0 1 * (1 - 0.43)))) *
        R.growth u := by
  intro s' hs' u hu hsu
  obtain ⟨hψeq, hϖeq, -, -, -, htIn0⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hψ1 : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψeq]; exact base_drive_aux_psi0_small
  have hκA : b.kapC * T'.pl.base.A0 = 1e5 := hB'.normalisation
  have hBtIn : (T'.nbg 1 s).tIn = 0 := htIn0
  have hBτ : (T'.nbg 1 s).τ = s := rfl
  have hσBeq : (T'.nbg 1 s).sigma b.kapC = Real.sqrt 1e5 := by rw [hσB s hs, hκA]
  have hσpos : 0 < (T'.nbg 1 s).sigma b.kapC := by rw [hσBeq]; positivity
  have hϖσ : T'.pl.varpiS 0 = T'.pl.psi0 1 * (T'.nbg 1 s).sigma b.kapC := by rw [hσBeq, hϖeq, hψeq]
  have hK1 := base_growing_H1_ring_s_bh_1_aux_Kge1 _ hψpos hψ1
  have hms_s : (T'.pl.manStart 1) ≤ s := hs'.1.trans (hsu.trans hu.2)
  have hmst : (T'.pl.manStart 1) ≤ t₁ := hms_s.trans hs.2
  have hbase : T'.pl.base = p := by rw [hrun.1.pl.base, hT₀.base]
  have hκp : b.kapC * p.A0 = 1e5 := by rw [← hbase]; exact hκA
  have hms0eq : T₀.pl.manStart 1 = (T'.pl.manStart 1) := by rw [hT₀.manStart, hB'.manStart1, hbase]
  have hms0 : 0 < (T'.pl.manStart 1) := hms0eq ▸ hT₀.manStart_pos
  have hmin : min t₁ (T₀.pl.manStart 1) = (T'.pl.manStart 1) := by
    rw [hms0eq]; exact min_eq_right hmst
  have hs0 : 0 < s := hms0.trans_le hms_s
  have hμc : ContinuousOn (T'.nbg 1 s).mu (Icc (T'.nbg 1 s).tIn (T'.nbg 1 s).τ) := hL.cont.2.2
  have hμb' : ∀ t ∈ Icc (T'.nbg 1 s).tIn (T'.nbg 1 s).τ, |(T'.nbg 1 s).mu t| ≤ μbar := fun t ht ↦
    hμb s hs t ⟨by rw [hBtIn] at ht; exact ht.1, ht.2⟩
  have hcont := base_growing_H1_ring_s_bh_1_aux_acbc R hμc hL.cont.1 hL.cont.2.1
  have hrh := base_growing_H1_ring_s_bh_1_aux_rhat R μbar (by rw [hBtIn, hBτ]; exact hs.1) hμc hμb'
    (by rw [hBtIn, hBτ, sub_zero]; nlinarith [hs.2, hs.1, hμ0, hμsmall])
  have hwin : ∀ s₁ ∈ Icc (T'.nbg 1 s).tIn (T'.pl.manStart 1),
      ∀ t ∈ Icc (T'.nbg 1 s).tIn (T'.pl.manStart 1), R.Rtil t s₁ =
      Tower.hypRot (Real.sqrt (b.kapC * p.A0) * (t - s₁)) := by
    intro s₁ hs₁ t ht
    rw [hBtIn] at hs₁ ht
    have htIn : T'.pl.tIn 1 = 0 := htIn0
    rw [hKR.Rtil_eq s₁ ⟨by rw [htIn]; exact hs₁.1, hs₁.2.trans hms_s⟩ t
        ⟨by rw [htIn]; exact ht.1, ht.2.trans hms_s⟩]
    exact ((prefix_frozen_transport g Pr Kop hK χ₀ hχ η Cg b p T₀ Λ₁ hT₀ T' t₁ hagm t
      ⟨ht.1, by rw [hmin]; exact ht.2⟩).2.2 s₁ ⟨hs₁.1, by rw [hmin]; exact hs₁.2⟩)
  have hσ₀ : Real.sqrt (b.kapC * p.A0) / (T'.nbg 1 s).sigma b.kapC = 1 := by
    rw [hκp, hσBeq]; exact div_self (by positivity)
  have hwinI : ∀ t ∈ Icc (T'.nbg 1 s).tIn (T'.pl.manStart 1), R.ac t = 1 ∧
      R.bc t = 1 := fun t ht ↦ by
    have h := base_growing_H1_ring_s_asm_5_aux_windowIdent R (Real.sqrt (b.kapC * p.A0))
        (T'.pl.manStart 1) hms_s
      (by rw [hBtIn]; exact hms0) hσpos hμc hwin t ht
    rw [hσ₀] at h; exact h
  obtain ⟨hAg, -, -, -, -, -, -, -, -, -, _, -, -, -, hpropag, _, -⟩ := id hrun
  have hcoc : ∀ s₁ ∈ Icc (T'.pl.manStart 1) (T'.nbg 1 s).τ,
      ∀ m ∈ Icc (T'.pl.manStart 1) (T'.nbg 1 s).τ, ∀ u₁ ∈ Icc (T'.pl.manStart 1) (T'.nbg 1 s).τ,
      s₁ ≤ m → m ≤ u₁ →
      R.Rtil u₁ s₁ = (R.Rtil u₁ m).comp (R.Rtil m s₁) := by
    obtain ⟨-, -, hP⟩ := hpropag 1 le_rfl le_rfl
    have hc := growing_H1R_along_s_bh_1_aux_cocycle R (T'.pl.Rhat 1) (T'.pl.tIn 1) s
      (fun s₁ hs₁ t ht ↦ hKR.Rtil_eq s₁ hs₁ t ht)
      (fun s₁ hs₁ t ht ↦ by
        obtain ⟨-, -, hu1, hu2⟩ := hP s₁ ⟨hs₁.1, hs₁.2.trans hs.2⟩ t ⟨ht.1, ht.2.trans hs.2⟩
        exact ⟨hu1, hu2⟩)
    have htIn : T'.pl.tIn 1 = 0 := htIn0
    have hsub : Icc (T'.pl.manStart 1) (T'.nbg 1 s).τ ⊆ Icc (T'.pl.tIn 1) s := by
      rw [htIn, hBτ]; exact Icc_subset_Icc_left hms0.le
    exact fun s₁ hs₁ m hm u₁ hu₁ ↦ hc s₁ (hsub hs₁) m (hsub hm) u₁ (hsub hu₁)
  have hslow : ∀ t', T'.pl.slow 0 t' = T'.pl.varpiS 0 * (t' - (T'.pl.manStart 1)) := fun _ ↦ rfl
  have hofs : ∀ σ, T'.pl.slow 0 (T'.pl.ofSlow 0 σ) = σ := fun σ ↦ by
    rw [hslow]; unfold Tower.TowerData.ofSlow; field_simp [hϖ.ne']; ring
  have hsof : ∀ t', T'.pl.ofSlow 0 (T'.pl.slow 0 t') = t' := fun t' ↦ by grind
  have hofmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.ofSlow 0 a₁ ≤ T'.pl.ofSlow 0 a₂ := fun a₁ a₂ h ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_le_div_of_nonneg_right h hϖ.le]
  have hofslt : ∀ a₁ a₂ : ℝ, a₁ < a₂ → T'.pl.ofSlow 0 a₁ < T'.pl.ofSlow 0 a₂ := fun a₁ a₂ h ↦ by
    unfold Tower.TowerData.ofSlow; linarith [div_lt_div_of_pos_right h hϖ]
  have hslowmono : ∀ a₁ a₂ : ℝ, a₁ ≤ a₂ → T'.pl.slow 0 a₁ ≤ T'.pl.slow 0 a₂ := fun a₁ a₂ h ↦ by
    rw [hslow, hslow]; exact mul_le_mul_of_nonneg_left (by linarith) hϖ.le
  have hof0 : T'.pl.ofSlow 0 0 = (T'.pl.manStart 1) := by
    unfold Tower.TowerData.ofSlow; rw [zero_div, add_zero]
  have hslms : T'.pl.slow 0 (T'.pl.manStart 1) = 0 := by rw [hslow, sub_self, mul_zero]
  have hS0 : 0 ≤ (T'.pl.slow 0 s) := by rw [hslow]; exact mul_nonneg hϖ.le (by linarith)
  have hSt : (T'.pl.slow 0 s) ≤ T'.pl.slow 0 t₁ := hslowmono _ _ hs.2
  have hofS : T'.pl.ofSlow 0 (T'.pl.slow 0 s) = s := hsof s
  have hslowI : ∀ t ∈ Icc (T'.pl.manStart 1) s, T'.pl.slow 0 t ∈ Icc 0 (T'.pl.slow 0 s) :=
    fun t ht ↦
    ⟨by rw [← hslms]; exact hslowmono _ _ ht.1, hslowmono _ _ ht.2⟩
  have hsolS : ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun σ ↦
      T'.pl.ψ (T'.pl.ofSlow 0 σ) / T'.pl.psi0 1) (T'.pl.zOf 0) 0 (T'.pl.slow 0 s) :=
    ⟨(hsol hmst).1.mono (Icc_subset_Icc_right hSt), fun σ hσ ↦
      (hsol hmst).2 σ ⟨hσ.1, hσ.2.trans_le hSt⟩⟩
  obtain ⟨sv, σv, hsv0, -, hz0, -, hsolpre, hbefore, hpost⟩ :=
    base_prefix_is_preCrossing_ring Cg b Kop hK χ₀ hχ η T₀ T' c (1 / 80) t₁ hrun hB'
      hϖ hψpos hΘ₀ hsvc
      (by linarith) s ⟨hms_s, hs.2⟩ dR hdR hsolS
  have hX01 : (Tower.TowerData.entryXOf 1) ∈ Icc (0 : ℝ) 1 := by
    unfold Tower.TowerData.entryXOf; split_ifs <;> exact ⟨by norm_num, by norm_num⟩
  obtain ⟨hGms, hWms⟩ := hB'.free_growth (T'.pl.manStart 1) ⟨hms0.le, le_rfl⟩
  have hLeq : Real.sqrt (b.kapC * T'.pl.base.A0) * (T'.pl.manStart 1) =
      T'.pl.base.firstFreeLength := by
    rw [hB'.manStart1]; field_simp
  have hL2 : 2 ≤ T'.pl.base.firstFreeLength := by rw [hbase]; exact hT₀.two_le
  have hwdef : T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      (T'.pl.growth 1 (T'.pl.manStart 1)) = Real.tanh (T'.pl.base.firstFreeLength) := by
    rw [hls1, one_mul, hGms, hWms, hLeq, Real.tanh_eq_sinh_div_cosh]
  have hw96 : 0.96 ≤ (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
      T'.pl.growth 1 (T'.pl.manStart 1)) := by rw [hwdef]; exact Tower.base_hab_aux_tanh_two _ hL2
  have hw1 :
      (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1)) ≤
      1 := by rw [hwdef]; exact (Real.tanh_lt_one _).le
  have hw :
      (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1)) ∈
      Icc (0 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have hbox : IsBoxPoint (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
      (T'.pl.growth 1 (T'.pl.manStart 1)) (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1)) :=
    ⟨⟨hψpos, hψ1, hX01, hw, by rw [Tower.TowerData.entryXOf_one]; norm_num⟩, hΘ₀⟩
  have hz0' : T'.pl.zOf 0 0 =
      rsInit (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1) (T'.pl.growth 1 (T'.pl.manStart 1))
      ((T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1)) *
        (T'.pl.growth 1 (T'.pl.manStart 1))) := by
    rw [hz0]; congr 1; rw [div_mul_cancel₀ _ hΘ₀.ne']
  have hzC : ∀ σ, (T'.pl.zOf 0 σ).C = T'.pl.childC 0 (T'.pl.ofSlow 0 σ) := fun σ ↦ by rfl
  have hland' : sv ≤ (T'.pl.slow 0 s) → (T'.pl.slow 0 s) ≤ sv + c.D := fun hsvS ↦ by
    obtain ⟨hbef, hcross, -⟩ := hpost hsvS
    exact hSt.trans (hland sv hsv0 hbef hcross)
  have hCpost' : ∀ σ ∈ Icc sv (T'.pl.slow 0 s), T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤
      (T'.pl.zOf 0 σ).C := by
    intro σ hσ
    obtain ⟨-, hcross, -⟩ := hpost (hσ.1.trans hσ.2)
    rw [hzC]
    refine hCpost (T'.pl.ofSlow 0 σ) ⟨by rw [← hof0]; exact hofmono _ _ (hsv0.le.trans hσ.1),
      (hofmono _ _ hσ.2).trans (by rw [hofS]; exact hs.2)⟩ ⟨sv,
        ⟨hsv0.le, by rw [hofs]; exact hσ.1⟩, hcross⟩
  have hpost' : sv ≤ (T'.pl.slow 0 s) →
      BoussinesqBlowup.overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.zOf 0 sv).C = 1 ∧ 1 ≤ sv ∧
      σv = ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR sv (T'.pl.zOf 0 sv) ∧
      (∃ Rr : ReducedSystem.DressedPreCrossingRun (T'.pl.psi0 1) (Tower.TowerData.entryXOf
        1) (T'.pl.growth
        1 (T'.pl.manStart 1)) (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1)) flatControl dR, Rr.x = T'.pl.zOf 0 ∧ Rr.sv = sv) ∧
      ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun σ ↦
        ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (σ - sv) (T'.pl.zOf 0 σ).C)
        (T'.pl.zOf 0) sv (min (T'.pl.slow 0 s) (sv + c.D)) := by
    intro hsvS
    obtain ⟨-, hcross, -, hsv1, hσv, hR, -, hsolpost⟩ := hpost hsvS
    exact ⟨by rw [hzC]; exact hcross, hsv1, hσv, hR, hsolpost⟩
  obtain ⟨hΘpos, _, hpfpre, hpfpost, hcrossF, hyF⟩ :=
    dressedPrefix_facts_at hW (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
      (T'.pl.growth 1 (T'.pl.manStart 1)) (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1)) hbox dR hdR hRB (T'.pl.zOf 0) (T'.pl.slow 0 s) sv σv c.D
      hS0 hsv0 c.pos hcD hz0' hsolpre hbefore hpost' hland' hCpost'
  have hratio := ratio_band_prefix hW (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
      (T'.pl.growth 1 (T'.pl.manStart 1)) (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1)) hbox dR hdR hRB (T'.pl.zOf 0)
    (min (T'.pl.slow 0 s) sv) hz0' hsolpre hbefore
  have hmin63 :
      min (T'.pl.psi0 1 * (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) /
        T'.pl.growth 1 (T'.pl.manStart 1))) (0.63 * T'.pl.psi0 1) = 0.63 * T'.pl.psi0 1 :=
    min_eq_right
      (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_trans (by norm_num) hw96) hψpos.le)
  have ht00 : T₀.pl.t 0 = 0 := hT₀.t_zero
  obtain ⟨⟨-, -, hcG, hcW⟩, hslowOf, htimeOf, hii, hii', hiii, -, -, hiv, hiv'⟩ :=
    dressedCoeffs_ident_along_run T₀ T' 0 hAg s (by rw [ht00]; exact hs0) R hKR hμc hϖ hψpos
      (by rw [hls1]; norm_num) hΘ₀ (by rw [ht00]; exact hms0.le) hσpos hcont
  simp only [zero_add] at hcG hcW hii hii' hiii hiv hiv'
  have hκa : T'.pl.levelScale 0 * T'.pl.varpiS 0 /
      (T'.pl.psi0 1 * (T'.nbg 1 s).sigma b.kapC) = 1 := by
    rw [hls1, one_mul, hϖσ]; exact div_self (mul_pos hψpos hσpos).ne'
  have hκb : T'.pl.varpiS 0 /
      (T'.pl.psi0 1 * T'.pl.levelScale 0 * (T'.nbg 1 s).sigma b.kapC) = 1 := by
    rw [hls1, mul_one, hϖσ]; exact div_self (mul_pos hψpos hσpos).ne'
  have hzΘ0 : (T'.pl.zOf 0 0).Θ = (T'.pl.growth 1 (T'.pl.manStart 1)) := by
    rw [hz0']; simp [rsInit, St.Θ]
  have hGrun : ∀ t ∈ Icc (T'.pl.manStart 1) s, R.growth t = (T'.pl.zOf 0 (T'.pl.slow 0 t)).Θ :=
    fun t ht ↦ by
    rw [(hii t ht).1]; unfold ReducedSystem.growthOf; rw [hslowOf, hzΘ0, mul_div_assoc',
        mul_div_cancel_left₀ _ hΘ₀.ne']
  have hWrun : ∀ t ∈ Icc (T'.pl.manStart 1) s, R.whatDc t =
      (T'.pl.zOf 0 (T'.pl.slow 0 t)).V / T'.pl.psi0 1 := fun t ht ↦ by
    rw [(hii t ht).2]; unfold ReducedSystem.whatOf
    rw [hslowOf, hzΘ0, hls1, div_one, mul_div_assoc',
        div_eq_div_iff (mul_pos hψpos hΘ₀).ne' hψpos.ne']; ring
  have hg : ∀ t ∈ Icc (T'.pl.manStart 1) (T'.nbg 1 s).τ, 0 < R.growth t := fun t ht ↦ by
    rw [hGrun t ht]; exact hΘpos _ (hslowI t ht)
  have hmstv : (T'.pl.manStart 1) ≤ (T'.pl.ofSlow 0 sv) := by rw [← hof0]; exact hofmono _ _ hsv0.le
  have hsltv : T'.pl.slow 0 (T'.pl.ofSlow 0 sv) = sv := hofs sv
  have hslow_min : ∀ t ∈ Icc (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) s), T'.pl.slow 0 t ∈
      Icc 0 (min (T'.pl.slow 0 s) sv) := fun t ht ↦
    ⟨(hslowI t ⟨ht.1, ht.2.trans (min_le_right _ _)⟩).1,
      le_min (hslowmono _ _ (ht.2.trans (min_le_right _ _)))
        (by rw [← hsltv]; exact hslowmono _ _ (ht.2.trans (min_le_left _ _)))⟩
  have hfloor : ∀ t ∈ Icc (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ),
      0.63 * R.growth t ≤ R.whatDc t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart 1) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).2
    rw [hmin63, le_div_iff₀ hΘ] at hr
    rw [hGrun t ht', hWrun t ht', le_div_iff₀ hψpos]; linarith
  have hcap : ∀ t ∈ Icc (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ), R.whatDc t ≤
      0.32 / T'.pl.psi0 1 * R.growth t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart 1) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).1
    rw [div_le_iff₀ hΘ] at hr
    rw [hGrun t ht', hWrun t ht', div_mul_eq_mul_div, div_le_div_iff_of_pos_right hψpos]; linarith
  rcases eq_or_lt_of_le hms_s with hseq | hmslt
  · have hu' : u = (T'.pl.manStart 1) := le_antisymm (hseq ▸ hu.2) hu.1
    have hs'' : s' = (T'.pl.manStart 1) := le_antisymm (hseq ▸ hs'.2) hs'.1
    have hid := R.prop.init (T'.pl.manStart 1) ⟨by rw [hBtIn]; exact hms0.le, hms_s⟩
    rw [hu', hs'', hid]
    have hG0 := hg (T'.pl.manStart 1) ⟨le_rfl, hms_s⟩
    calc ‖ContinuousLinearMap.id ℝ R2‖ * R.growth (T'.pl.manStart 1) ≤
          1 * R.growth (T'.pl.manStart 1) :=
          mul_le_mul_of_nonneg_right ContinuousLinearMap.norm_id_le hG0.le
      _ ≤ 3 * ((Real.sqrt 2 * ((0.32 / T'.pl.psi0 1) / 0.63)) *
          (Real.exp (max (1.3 * T'.pl.psi0 1 ^ 2 / T'.pl.psi0 1 ^ 2) 0.36 * 1.6) /
            (T'.pl.psi0 1 * (1 - 0.43)))) * R.growth (T'.pl.manStart
            1) := mul_le_mul_of_nonneg_right hK1 hG0.le
  have hGpos_era : ∀ t ∈ Icc (T₀.pl.t 0) s, 0 < T'.pl.growth 1 t := by
    intro t ht
    rw [ht00] at ht
    rcases le_or_gt t (T'.pl.manStart 1) with htm | htm
    · rw [(hB'.free_growth t ⟨ht.1, htm⟩).1]; exact Real.cosh_pos _
    · rw [← (hii' t ⟨by rw [ht00]; exact ht.1, ht.2⟩).1]; exact hg t ⟨htm.le, ht.2⟩
  have hSpos : 0 < (T'.pl.slow 0 s) := by rw [hslow]; exact mul_pos hϖ (by linarith)
  have hminpos : 0 < min (T'.pl.slow 0 s) sv := lt_min hSpos hsv0
  have hmstv' : (T'.pl.manStart 1) < (T'.pl.ofSlow 0 sv) := by rw [← hof0]; exact hofslt _ _ hsv0
  have hmin_of : T'.pl.ofSlow 0 (min (T'.pl.slow 0 s) sv) = min (T'.pl.ofSlow 0 sv) s := by
    rcases le_total (T'.pl.slow 0 s) sv with h | h
    · rw [min_eq_left h, hofS, min_eq_right (hofS.symm.trans_le (hofmono _ _ h))]
    · rw [min_eq_right h, min_eq_left ((hofmono _ _ h).trans_eq hofS)]
  have hWpos_pre : ∀ t ∈ Icc (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) s), 0 <
      R.whatDc t := fun t ht ↦ by
    have ht' : t ∈ Icc (T'.pl.manStart 1) s := ⟨ht.1, ht.2.trans (min_le_right _ _)⟩
    have hΘ := hΘpos _ (hslowI t ht')
    have hr := (hratio _ (hslow_min t ht)).2
    rw [hmin63, le_div_iff₀ hΘ] at hr
    have hVpos : 0 < (T'.pl.zOf 0 (T'.pl.slow 0 t)).V :=
      lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) hψpos) hΘ) hr
    rw [hWrun t ht']; exact div_pos hVpos hψpos
  have hWne_pre : ∀ t ∈ Ioo (T'.pl.ofSlow 0 0) (T'.pl.ofSlow 0 (min (T'.pl.slow 0 s) sv)),
      T'.pl.whatD 1 t ≠ 0 := fun t ht ↦ by
    rw [hof0, hmin_of] at ht
    rw [← (hii' t ⟨by rw [ht00]; exact hms0.le.trans ht.1.le, ht.2.le.trans (min_le_right _ _)⟩).2]
    exact (hWpos_pre t ⟨ht.1.le, ht.2.le⟩).ne'
  have hflatc : ContinuousOn flatControl (Icc 0 (min (T'.pl.slow 0 s) sv)) :=
    ReducedSystem.flatStep_contDiff.continuous.continuousOn
  have hidpre := hiv' dR flatControl 0 (min (T'.pl.slow 0 s) sv) le_rfl hminpos (min_le_left _ _)
      hdR hflatc hsolpre hGpos_era hWne_pre
  rw [hof0, hmin_of, hκa, hκb] at hidpre
  have heps2 : ∀ σ, |dR.ε₂ σ| ≤ 0.0015 := hRB.eps2
  have heps3 : ∀ σ, |dR.ε₃ σ| ≤ 0.0015 := hRB.eps3
  have haOf_nn : ∀ t, 0 ≤ ReducedSystem.aOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
      (T'.pl.manStart 1)
      dR (T'.pl.zOf 0) t := fun t ↦ by
    unfold ReducedSystem.aOf
    have h1 :
        0 ≤ 1 + dR.ε₂ (ReducedSystem.slowOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
          (T'.pl.manStart 1) t) := by
      have :=
        abs_le.1 (heps2 (ReducedSystem.slowOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
            (T'.pl.manStart 1) t)); linarith [this.1]
    have h2 : 0 ≤ BoussinesqBlowup.feedDen (T'.pl.psi0 1)
        ((T'.pl.zOf 0) (ReducedSystem.slowOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
          (T'.pl.manStart 1) t)).C := by
      unfold BoussinesqBlowup.feedDen; positivity
    exact mul_nonneg h1 (div_nonneg (sq_nonneg _) h2)
  have hslowlt : ∀ a₁ a₂ : ℝ, a₁ < a₂ → T'.pl.slow 0 a₁ < T'.pl.slow 0 a₂ := fun a₁ a₂ h ↦ by
    rw [hslow, hslow]; exact mul_lt_mul_of_pos_left (by linarith) hϖ
  have hbOf_nn : ∀ t ∈ Ico (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) s), 0 ≤
      ReducedSystem.bOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
        (T'.pl.manStart 1) dR flatControl
      (T'.pl.zOf 0) t := fun t ht ↦ by
    unfold ReducedSystem.bOf
    rw [hslowOf]
    have hσI : T'.pl.slow 0 t ∈ Ico 0 (min (T'.pl.slow 0 s) sv) := by
      refine ⟨by rw [← hslms]; exact hslowmono _ _ ht.1, lt_min ?_ ?_⟩
      · exact hslowlt _ _ (lt_of_lt_of_le ht.2 (min_le_right _ _))
      · rw [← hsltv]; exact hslowlt _ _ (lt_of_lt_of_le ht.2 (min_le_left _ _))
    have hβ := hbefore _ hσI
    have hp := hpfpre _ ⟨hσI.1, hσI.2.le⟩
    have hcos : 0 < Real.cos ((T'.pl.psi0 1) * flatControl (T'.pl.slow 0 t)) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_gt_three],
        by linarith [hp.2, Real.pi_gt_three]⟩
    rw [ReducedSystem.hab_h1_signs_torque_aux (T'.pl.psi0 1) (flatControl (T'.pl.slow 0 t))
        ((T'.pl.zOf 0) (T'.pl.slow 0 t)).C hψpos.ne' hcos.ne']
    have h3 : 0 ≤ 1 + dR.ε₃ (T'.pl.slow 0 t) := by
      have := abs_le.1 (heps3 (T'.pl.slow 0 t)); linarith [this.1]
    exact mul_nonneg h3 (mul_nonneg hcos.le (by linarith))
  have ha : ∀ t ∈ Icc (T'.nbg 1 s).tIn (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ), 0 ≤ R.ac t := by
    intro t ht; rw [hBtIn] at ht
    rcases le_or_gt t (T'.pl.manStart 1) with htm | htm
    · rw [(hwinI t ⟨by rw [hBtIn]; exact ht.1, htm⟩).1]; norm_num
    · rw [(hidpre t ⟨htm.le, ht.2⟩).1, one_mul]; exact haOf_nn t
  have hb : ∀ t ∈ Icc (T'.nbg 1 s).tIn (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ), 0 ≤ R.bc t := by
    have hIco : ∀ t ∈ Ico (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) s), 0 ≤
        R.bc t := fun t ht ↦ by
      rw [(hidpre t ⟨ht.1, ht.2.le⟩).2, one_mul]; exact hbOf_nn t ht
    have hne : (T'.pl.manStart 1) ≠ min (T'.pl.ofSlow 0 sv) s := (lt_min hmstv' hmslt).ne
    have hcc :
        ContinuousOn R.bc (closure (Ico (T'.pl.manStart 1) (min (T'.pl.ofSlow 0 sv) s))) := by
      rw [closure_Ico hne]
      exact hcont.2.mono (by rw [hBtIn]; exact Icc_subset_Icc hms0.le (min_le_right _ _))
    have hcl := le_on_closure (f := fun _ ↦ (0 : ℝ))
        (g := R.bc) (fun x hx ↦ hIco x hx) continuousOn_const hcc
    intro t ht; rw [hBtIn] at ht
    rcases le_or_gt t (T'.pl.manStart 1) with htm | htm
    · rw [(hwinI t ⟨by rw [hBtIn]; exact ht.1, htm⟩).2]; norm_num
    · exact hcl (by rw [closure_Ico hne]; exact ⟨htm.le, ht.2⟩)
  have hac : ContinuousOn R.ac (Icc (T'.nbg 1 s).tIn (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ)) :=
    hcont.1.mono (Icc_subset_Icc_right (min_le_right _ _))
  have hbc : ContinuousOn R.bc (Icc (T'.nbg 1 s).tIn (min (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ)) :=
    hcont.2.mono (Icc_subset_Icc_right (min_le_right _ _))
  have hot : ∀ t ∈ Icc (T'.pl.ofSlow 0 sv) s,
      (R.ac t ≤ 1.3 * (T'.pl.psi0 1) ^ 2 ∧ |R.bc t| ≤ 0.36) ∧ 0 ≤ R.ac t ∧
      (∀ t' ∈ Icc t s, (1 - 0.43) * R.growth t ≤ R.growth t') := by
    intro t ht
    have hsvS : sv ≤ (T'.pl.slow 0 s) := by
      by_contra hlt; rw [not_le] at hlt
      have := hofslt _ _ hlt; rw [hofS] at this; exact absurd (ht.1.trans ht.2) (not_le.2 this)
    obtain ⟨hcross, _, hσv, ⟨Rr, hRx, hRsv⟩, hsolpost⟩ := hpost' hsvS
    have hSD : min (T'.pl.slow 0 s) (sv + c.D) = (T'.pl.slow 0 s) := min_eq_left (hland' hsvS)
    rw [hSD] at hsolpost
    obtain ⟨_, hC9999, -, hσvI, -, hCΦ⟩ := hcrossF hsvS
    obtain ⟨y, hy, hzy, -⟩ := hyF hsvS
    have hy' : ReducedSystem.IsFlatOverTiltTrajectory (T'.pl.psi0 1)
        (ReducedSystem.dressedCoastSigma (T'.pl.psi0 1) dR Rr.sv (Rr.x Rr.sv)) c.D Rr.sv dR
        (Rr.x Rr.sv) y := by
      rw [hRx, hRsv, ← hσv]; exact hy
    obtain ⟨-, hβy, hdipy⟩ :=
      overTilt_dip_floor hW (T'.pl.psi0 1) (Tower.TowerData.entryXOf 1)
          (T'.pl.growth 1 (T'.pl.manStart 1))
      (T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.manStart 1) / T'.pl.growth 1 (T'.pl.manStart 1))
        hbox dR hdR hRB Rr c.D ⟨c.pos, hcD⟩ y hy'
    rw [hRx, hRsv, ← hσv] at hβy
    rw [hRsv] at hdipy
    have hIcc : ∀ σ ∈ Icc sv (T'.pl.slow 0 s), σ ∈ Icc sv (sv + c.D) :=
      fun σ hσ ↦ ⟨hσ.1, hσ.2.trans (hland' hsvS)⟩
    have hβz : ∀ σ ∈ Icc sv (T'.pl.slow 0 s), 1 ≤
        ReducedSystem.flatBeta (T'.pl.psi0 1) σv c.D (σ - sv) ((T'.pl.zOf 0) σ).C ∧
        ReducedSystem.flatBeta (T'.pl.psi0 1) σv c.D (σ - sv) ((T'.pl.zOf 0) σ).C ≤
          1.33 := fun σ hσ ↦ by
      rw [hzy hσ]; exact hβy σ (hIcc σ hσ)
    have hdipz : ∀ σ₁ σ₂ : ℝ, sv ≤ σ₁ → σ₁ ≤ σ₂ → σ₂ ≤ (T'.pl.slow 0 s) →
        (1 - 0.43) * ((T'.pl.zOf 0) σ₁).Θ ≤ ((T'.pl.zOf 0) σ₂).Θ := by
      intro σ₁ σ₂ h1 h2 h3
      rw [hzy ⟨h1, h2.trans h3⟩, hzy ⟨h1.trans h2, h3⟩]
      exact hdipy σ₁ σ₂ h1 h2 (h3.trans (hland' hsvS))
    have hslowt : T'.pl.slow 0 t ∈ Icc sv (T'.pl.slow 0 s) :=
      ⟨by rw [← hsltv]; exact hslowmono _ _ ht.1, hslowmono _ _ ht.2⟩
    have hdipR : ∀ t' ∈ Icc t s, (1 - 0.43) * R.growth t ≤ R.growth t' := fun t' ht' ↦ by
      rw [hGrun t ⟨hmstv.trans ht.1, ht.2⟩, hGrun t' ⟨hmstv.trans (ht.1.trans ht'.1), ht'.2⟩]
      exact hdipz _ _ hslowt.1 (hslowmono _ _ ht'.1) (hslowmono _ _ ht'.2)
    have hpf := hpfpost hsvS
    have htan : 0 < Real.tan (T'.pl.psi0 1) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two hψpos (by linarith [Real.pi_gt_three])
    have hCpos : ∀ σ ∈ Icc sv (T'.pl.slow 0 s), 0 < ((T'.pl.zOf 0) σ).C := fun σ hσ ↦
      lt_of_lt_of_le (by linarith) ((hCΦ σ hσ).1)
    have hCot : Real.cos 0.01 ≤ (T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1) :=
      growing_H1R_along_s_bh_1_aux_cot _ hψpos hψ1
    have hbid : ∀ t' ∈ Ioo (T'.pl.ofSlow 0 sv) s, R.bc t' =
        ReducedSystem.bOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
          (T'.pl.manStart 1) dR (fun σ ↦
          ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (σ - sv) ((T'.pl.zOf 0) σ).C)
          (T'.pl.zOf 0) t' := by
      intro t' ht'
      have h :=
        (hiv dR (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D
          (σ - sv) ((T'.pl.zOf 0) σ).C)
            sv (T'.pl.slow 0 s) hsv0.le le_rfl
        hsolpost t' (by rw [hofS]; exact ht')).2
      rw [hκb, one_mul] at h
      have hG : 0 < T'.pl.growth 1 t' :=
        hGpos_era t' ⟨by rw [ht00]; exact hms0.le.trans (hmstv.trans ht'.1.le), ht'.2.le⟩
      exact mul_right_cancel₀ hG.ne' h
    have hbneg : ∀ t' ∈ Ioo (T'.pl.ofSlow 0 sv) s, R.bc t' < 0 := by
      intro t' ht'
      rw [hbid t' ht']
      unfold ReducedSystem.bOf
      rw [hslowOf]
      have hσI : T'.pl.slow 0 t' ∈ Ioo sv (T'.pl.slow 0 s) :=
        ⟨by rw [← hsltv]; exact hslowlt _ _ ht'.1, hslowlt _ _ ht'.2⟩
      obtain ⟨hp0, hp1, hoβ, -⟩ := hpf _ ⟨hσI.1, hσI.2.le⟩
      have hcos :
          0 < Real.cos ((T'.pl.psi0 1) * ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D
            (T'.pl.slow 0 t' - sv) ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψpos.ne' hcos.ne', hoβ]
      have hCge : 1 ≤ ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C * Real.tan (T'.pl.psi0 1) /
          (T'.pl.psi0 1) := by
        rw [le_div_iff₀ hψpos, one_mul]
        have := (hCΦ _ ⟨hσI.1.le, hσI.2.le⟩).1
        rw [div_le_iff₀ htan] at this; exact this
      have hβgt := selected_member_monotone_aux_beta_gt (ψ₀ := (T'.pl.psi0 1)) (D := c.D)
          (C := ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C)
        (by linarith [hσvI.1] : 0 < σv) (by linarith [hσI.1] : 0 < T'.pl.slow 0 t' - sv)
        (by linarith [hσI.2, hland' hsvS] : T'.pl.slow 0 t' - sv < c.D) hCge
      have h3 : 0 < 1 + dR.ε₃ (T'.pl.slow 0 t') := by
        have := abs_le.1 (heps3 (T'.pl.slow 0 t')); linarith [this.1]
      exact mul_neg_of_pos_of_neg h3 (mul_neg_of_pos_of_neg hcos (by linarith))
    have hWanti : StrictAntiOn (T'.pl.whatD 1) (Icc (T'.pl.ofSlow 0 sv) s) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
        (hcW.mono (by rw [ht00]; exact Icc_subset_Icc_left (hms0.le.trans hmstv)))
      intro x hx
      rw [interior_Icc] at hx
      rw [((hiii x ⟨by rw [ht00]; exact hms0.trans_le (hmstv.trans hx.1.le), hx.2⟩).2).deriv]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hσpos (hbneg x hx))
        (hGpos_era x ⟨by rw [ht00]; exact hms0.le.trans (hmstv.trans hx.1.le), hx.2.le⟩)
    have hApre : ∀ t', R.ac t' =
        ReducedSystem.aOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1) (T'.pl.manStart 1)
          dR (T'.pl.zOf 0)
        t' → (T'.pl.manStart 1) ≤ t' → t' ≤ s → sv ≤ T'.pl.slow 0 t' →
        R.ac t' ≤ 1.3 * (T'.pl.psi0 1) ^ 2 := by
      intro t' hid _ h2 h3
      rw [hid]; unfold ReducedSystem.aOf; rw [hslowOf]
      have hC1 := (hCΦ _ ⟨h3, hslowmono _ _ h2⟩).1
      have hC0 : 0.9999 ≤ ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C := hC9999.trans hC1
      have hden' : 0.9998 ≤ BoussinesqBlowup.feedDen (T'.pl.psi0 1)
          ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C := by
        unfold BoussinesqBlowup.feedDen
        have h0 : (0 : ℝ) ≤ 0.9999 := by norm_num
        calc (0.9998 : ℝ) ≤ 0.9999 * 0.9999 := by norm_num
          _ ≤ ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C * ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C :=
            mul_le_mul hC0 hC0 h0 (h0.trans hC0)
          _ = ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C ^ 2 := (pow_two _).symm
          _ ≤ (T'.pl.psi0 1) ^ 2 + ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C ^ 2 :=
            le_add_of_nonneg_left (sq_nonneg _)
      have he : 1 + dR.ε₂ (T'.pl.slow 0 t') ≤ 1.0015 := by
        have := abs_le.1 (heps2 (T'.pl.slow 0 t')); linarith [this.2]
      have hq : (T'.pl.psi0 1) ^ 2 / BoussinesqBlowup.feedDen (T'.pl.psi0 1)
          ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C ≤ (T'.pl.psi0 1) ^ 2 / 0.9998 :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num) hden'
      calc (1 + dR.ε₂ (T'.pl.slow 0 t')) * ((T'.pl.psi0 1) ^ 2 / BoussinesqBlowup.feedDen
          (T'.pl.psi0 1) ((T'.pl.zOf 0) (T'.pl.slow 0 t')).C)
          ≤ 1.0015 * ((T'.pl.psi0 1) ^ 2 / 0.9998) := mul_le_mul he hq (by positivity) (by norm_num)
        _ = (1.0015 / 0.9998) * (T'.pl.psi0 1) ^ 2 := by ring
        _ ≤ 1.3 * (T'.pl.psi0 1) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    rcases eq_or_lt_of_le ht.1 with hteq | htlt
    · have hidtv := hidpre (T'.pl.ofSlow 0 sv) ⟨hmstv, le_min le_rfl (ht.1.trans ht.2)⟩
      refine ⟨⟨?_, ?_⟩, ?_, hdipR⟩
      · rw [← hteq]; exact hApre _ (by rw [hidtv.1, one_mul]) hmstv (ht.1.trans ht.2)
            (by rw [hsltv])
      · rw [← hteq, hidtv.2, one_mul]; unfold ReducedSystem.bOf; rw [hslowOf, hsltv]
        have hp := hpfpre sv ⟨hsv0.le, by rw [min_eq_right hsvS]⟩
        have hcos : 0 < Real.cos ((T'.pl.psi0 1) * flatControl sv) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hp.1, Real.pi_gt_three],
            by linarith [hp.2, Real.pi_gt_three]⟩
        rw [ReducedSystem.hab_h1_signs_torque_aux _ _ _ hψpos.ne' hcos.ne', hcross]; norm_num
      · rw [← hteq, hidtv.1, one_mul]; exact haOf_nn _
    · have hsvS' : sv < (T'.pl.slow 0 s) := by
        have := hslowlt _ _ (htlt.trans_le ht.2); rwa [hsltv] at this
      have hpfc := growing_H1R_along_s_bh_1_aux_pfot_cont (T'.pl.psi0 1) σv c.D sv sv
          (T'.pl.slow 0 s) (T'.pl.zOf 0) hsolpost.1 hCpos
      have hidpost : R.ac t = ReducedSystem.aOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
          (T'.pl.manStart 1) dR (T'.pl.zOf 0) t ∧
          R.bc t = ReducedSystem.bOf (T'.pl.psi0 1) (T'.pl.varpiS 0 / T'.pl.psi0 1)
            (T'.pl.manStart 1) dR
            (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D
              (σ - sv) ((T'.pl.zOf 0) σ).C)
            (T'.pl.zOf 0) t := by
        by_cases hz : ∃ tz ∈ Ioo (T'.pl.ofSlow 0 sv) s, T'.pl.whatD 1 tz = 0
        · obtain ⟨tz, htz, hz0⟩ := hz
          have hσz : T'.pl.slow 0 tz ∈ Ioo sv (T'.pl.slow 0 s) :=
            ⟨by rw [← hsltv]; exact hslowlt _ _ htz.1, hslowlt _ _ htz.2⟩
          have hoftz : T'.pl.ofSlow 0 (T'.pl.slow 0 tz) = tz := hsof tz
          rcases le_total t tz with htle | htge
          · have h1 := hiv' dR (fun σ ↦
                ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (σ - sv)
                  ((T'.pl.zOf 0) σ).C) sv
                (T'.pl.slow 0 tz)
              hsv0.le hσz.1 hσz.2.le hdR (hpfc.mono (Icc_subset_Icc_right hσz.2.le))
              ⟨hsolpost.1.mono (Icc_subset_Icc_right hσz.2.le), fun σ hσ ↦
                hsolpost.2 σ ⟨hσ.1, hσ.2.trans hσz.2⟩⟩ hGpos_era
              (fun t' ht' ↦ by
                rw [hoftz] at ht'
                exact (lt_of_eq_of_lt hz0.symm
                    (hWanti ⟨ht'.1.le, ht'.2.le.trans htz.2.le⟩ ⟨htz.1.le, htz.2.le⟩ ht'.2)).ne')
              t ⟨htlt.le, by rw [hoftz]; exact htle⟩
            rw [hκa, hκb, one_mul, one_mul] at h1; exact h1
          · have h2 := hiv' dR (fun σ ↦
                ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (σ - sv)
                  ((T'.pl.zOf 0) σ).C)
                (T'.pl.slow 0 tz) (T'.pl.slow 0 s)
              (hsv0.le.trans hσz.1.le) hσz.2 le_rfl hdR (hpfc.mono (Icc_subset_Icc_left hσz.1.le))
              ⟨hsolpost.1.mono (Icc_subset_Icc_left hσz.1.le), fun σ hσ ↦
                hsolpost.2 σ ⟨hσz.1.trans hσ.1, hσ.2⟩⟩ hGpos_era
              (fun t' ht' ↦ by
                rw [hoftz, hofS] at ht'
                exact ((hWanti ⟨htz.1.le, htz.2.le⟩
                    ⟨htz.1.le.trans ht'.1.le, ht'.2.le⟩ ht'.1).trans_eq hz0).ne)
              t ⟨by rw [hoftz]; exact htge, by rw [hofS]; exact ht.2⟩
            rw [hκa, hκb, one_mul, one_mul] at h2; exact h2
        · have h3 := hiv' dR (fun σ ↦
              ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D (σ - sv)
                ((T'.pl.zOf 0) σ).C) sv
              (T'.pl.slow 0 s) hsv0.le hsvS' le_rfl
            hdR hpfc hsolpost hGpos_era (fun t' ht' h0 ↦
              hz ⟨t', by rw [hofS] at ht'; exact ht', h0⟩) t ⟨htlt.le, by rw [hofS]; exact ht.2⟩
          rw [hκa, hκb, one_mul, one_mul] at h3; exact h3
      have hσt : T'.pl.slow 0 t ∈ Ioc sv (T'.pl.slow 0 s) :=
        ⟨by rw [← hsltv]; exact hslowlt _ _ htlt, hslowmono _ _ ht.2⟩
      refine ⟨⟨hApre t hidpost.1 (hmstv.trans ht.1) ht.2 hσt.1.le, ?_⟩,
          by rw [hidpost.1]; exact haOf_nn _, hdipR⟩
      have hK := growing_H1R_along_s_asm_5_aux_h2fieldsK (T'.pl.psi0 1)
          (T'.pl.varpiS 0 / T'.pl.psi0 1) (T'.pl.manStart 1) (T'.pl.slow 0 t) (T'.pl.slow 0 s)
          ((T'.pl.psi0 1) / Real.tan (T'.pl.psi0 1)) 0.33
        dR (fun σ ↦ ReducedSystem.flatOverTiltControl (T'.pl.psi0 1) σv c.D
          (σ - sv) ((T'.pl.zOf 0) σ).C)
          (T'.pl.zOf 0) hψpos (div_pos hϖ hψpos) (hsv0.le.trans hσt.1.le) hCot
        (fun σ hσ ↦ (hCΦ σ ⟨hσt.1.le.trans hσ.1, hσ.2⟩).1)
        (fun σ hσ ↦ ⟨(hpf σ ⟨hσt.1.trans_le hσ.1, hσ.2⟩).1,
          (hpf σ ⟨hσt.1.trans_le hσ.1, hσ.2⟩).2.1⟩)
        (fun σ hσ ↦ by
          obtain ⟨-, -, hoβ, -⟩ := hpf σ ⟨hσt.1.trans_le hσ.1, hσ.2⟩
          have hb := hβz σ ⟨hσt.1.le.trans hσ.1, hσ.2⟩
          rw [hoβ]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩)
        (by norm_num) (fun σ _ ↦ heps2 σ) (fun σ _ ↦ heps3 σ)
      have hb := (hK.1 t ⟨le_of_eq (by rw [htimeOf, hsof]), by rw [htimeOf, hofS]; exact ht.2⟩).2
      rw [hidpost.2]; exact hb.trans (by norm_num)
  have hsize : ∀ t ∈ Icc (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ, R.ac t ≤ 1.3 * (T'.pl.psi0 1) ^ 2 ∧
      |R.bc t| ≤ 0.36 := fun t ht ↦ (hot t ht).1
  have ha' : ∀ t ∈ Icc (T'.pl.ofSlow 0 sv) (T'.nbg 1 s).τ, 0 ≤ R.ac t := fun t ht ↦ (hot t ht).2.1
  have hdip : ∀ s₁ t : ℝ, (T'.pl.ofSlow 0 sv) ≤ s₁ → s₁ ≤ t → t ≤ (T'.nbg 1 s).τ →
      (1 - 0.43) * R.growth s₁ ≤ R.growth t :=
    fun s₁ t h1 h2 h3 ↦ (hot s₁ ⟨h1, h2.trans h3⟩).2.2 t ⟨h2, h3⟩
  have hdur : (T'.nbg 1 s).sigma b.kapC * (T'.pl.psi0 1) * ((T'.nbg 1 s).τ - (T'.pl.ofSlow 0 sv)) ≤
      1.6 := by
    have hrb : rbD2 ≤ 1.6 := by unfold rbD2; norm_num
    have he : (T'.nbg 1 s).sigma b.kapC * (T'.pl.psi0 1) * ((T'.nbg 1 s).τ - (T'.pl.ofSlow 0 sv)) =
        (T'.pl.slow 0 s) - sv := by
      rw [hBτ, show (T'.pl.slow 0 s) - sv =
          (T'.pl.slow 0 s) - T'.pl.slow 0 (T'.pl.ofSlow 0 sv) by rw [hsltv], hslow,
          hslow, hϖσ]; ring
    rw [he]
    rcases le_or_gt sv (T'.pl.slow 0 s) with h | h
    · linarith [hland' h, hcD, hrb]
    · linarith
  have hcore := growing_H1R_along_s_bh_1_aux_core R (T'.pl.psi0 1) (T'.pl.manStart 1)
      (T'.pl.ofSlow 0 sv) 0.63 (0.32 / (T'.pl.psi0 1)) (1.3 * (T'.pl.psi0 1) ^ 2) 0.36 1.6 0.43
    (by rw [hBtIn]; exact hms0.le) hmstv hσpos hμc hψpos (by linarith) hcoc ha hb hac hbc
      (by norm_num) (by norm_num)
    (by rw [le_div_iff₀ hψpos]; linarith) hg hfloor hcap (by norm_num) (by norm_num) hsize ha' hdur
      (by norm_num) hdip
  have hGs' : 0 < R.growth s' := hg s' ⟨hs'.1, hs'.2⟩
  have hR3 := hrh s' ⟨by rw [hBtIn]; exact hms0.le.trans hs'.1, hs'.2⟩ u
      ⟨by rw [hBtIn]; exact hms0.le.trans hu.1, hu.2⟩
  calc ‖R.Rhat u s'‖ * R.growth s' ≤
        3 * ‖R.Rtil u s'‖ * R.growth s' := mul_le_mul_of_nonneg_right hR3 hGs'.le
    _ = 3 * (‖R.Rtil u s'‖ * R.growth s') := by ring
    _ ≤ 3 * ((Real.sqrt 2 * ((0.32 / (T'.pl.psi0 1)) / 0.63)) *
          (Real.exp (max (1.3 * (T'.pl.psi0 1) ^ 2 / (T'.pl.psi0 1) ^ 2) 0.36 * 1.6) /
            ((T'.pl.psi0 1) * (1 - 0.43))) * R.growth u) :=
        mul_le_mul_of_nonneg_left (hcore s' u hs'.1 hsu hu.2) (by norm_num)
    _ = _ := by ring

/-- `H1` bound of layer 1 along a base run: there is `C` such that every recipe with the tower
kinematics and the `L43'` hypothesis satisfies `‖R̂(u, s')‖ growth(s') ≤ C growth(u)` after the
manoeuvre start. -/
theorem base_growing_H1_ring (g : RingGeom) (Pr : Profiles) (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (hW : LandingWindowsW) (N₀ A₀ : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
    ∀ (p : Tower.BaseParams), p.N0 = N₀ → p.A0 = A₀ → b.kapC * p.A0 = 1e5 →
    Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 → 3e4 ≤ p.N0 * g.r₀ →
    ∀ (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ),
      T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁ →
    ∀ (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ),
      T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
        (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁ →
      T'.BaseOKRing Cg b → T'.RunRegular 0 t₁ → t₁ ≤ T'.pl.manStart 1 + 4 / T'.pl.varpiS 0 →
      Evolution.RunsAgreeUpTo T₀ T' 0 (min t₁ (T₀.pl.manStart 1)) →
      ∀ (ρ : ℝ), 0 ≤ ρ → 4 * ρ ≤ g.R₀ →
      (∀ u ∈ Icc 0 t₁, ‖T'.xc u‖ ≤ ρ ∧ T'.dTot 0 u ≤ ρ ∧ ‖T'.node 1 u‖ ≤ ρ ∧ ‖T'.nodeRel 1 u‖ ≤ ρ ∧
        |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤ T'.pl.N 1 ^ (1 - T'.betaL 1) * ρ) →
      Tower.BaseDrive T₀.pl T'.pl t₁ →
            (∀ u ∈ Icc 0 t₁, T'.pl.manStart 1 ≤ u → T'.pl.childC 0 u ≤ 5.5) →
      (∀ u ∈ Icc 0 t₁, |inner ℝ (perp (T'.pl.xiN 1 u)) (T'.pl.xiN 0 u) - 1| ≤ 1e-4) →
      ∀ (dR : ReducedSystem.Dressing), dR.IsC1 → dR.InRealizedBigBox →
      (T'.pl.manStart 1 ≤ t₁ → ReducedSystem.SolvesDressedRs (T'.pl.psi0 1) dR (fun s ↦
            T'.pl.ψ (T'.pl.ofSlow 0 s) / T'.pl.psi0 1)
        (T'.pl.zOf 0) 0 (T'.pl.slow 0 t₁)) →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.ofSlow 0 sv ≤ t₁ → 1 ≤ sv) →
      (∀ u ∈ Icc (T'.pl.manStart 1) t₁,
            (∃ s' ∈ Icc 0 (T'.pl.slow 0 u),
              overTilt (T'.pl.psi0 1) (flatControl s') (T'.pl.childC 0 (T'.pl.ofSlow 0 s')) = 1) →
        T'.pl.psi0 1 / Real.tan (T'.pl.psi0 1) ≤ T'.pl.childC 0 u) →
      (∀ u ∈ Icc 0 t₁, 0 ≤ T'.pl.growth 1 u ∧ T'.pl.growth 1 u * (T'.pl.P 1).thetaSeed ≤
            32 * (T'.pl.P 1).thetaPark) →
      (∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ u ∈ Icc 0 s, 0 < R.growth u) →
      ∀ (μbar : ℝ), 0 ≤ μbar → μbar * t₁ ≤ 1e-4 →
            (∀ s ∈ Icc 0 t₁, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ μbar) →
      (∀ s ∈ Icc 0 t₁, (T'.nbg 1 s).sigma b.kapC = Real.sqrt (b.kapC * T'.pl.base.A0)) →
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * T'.pl.base.A0) → T'.pl.levelScale 0 = 1 →
      0 < T'.pl.growth 1 (T'.pl.manStart 1) →
      c.D ≤ rbD2 →
      (∀ sv : ℝ, 0 < sv →
            (∀ s ∈ Ico 0 sv, overTilt (T'.pl.psi0 1) (flatControl s)
              (T'.pl.childC 0 (T'.pl.ofSlow 0 s)) < 1) →
            overTilt (T'.pl.psi0 1) (flatControl sv) (T'.pl.childC 0 (T'.pl.ofSlow 0 sv)) = 1 →
            T'.pl.slow 0 t₁ ≤ sv + c.D) →
      ∀ s ∈ Icc 0 t₁, ∀ (R : Layer.NodeRecipeKin b.kapC (T'.pl.P 1).M (T'.nbg 1 s)),
            T'.IsKinOnRing 1 s R →
        Layer.FirstOrderHypRing R (T'.pl.N 1) →
      (∀ u ∈ Icc 0 s, ∀ x : R2, T'.pl.uL 1 u x =
            Layer.vLayer Kop Pr (T'.pl.P 1) R (T'.pl.N 0) χ₀ u (x - T'.nodeRel 1 u)) →
        ∀ s' ∈ Icc (T'.pl.manStart 1) s, ∀ u ∈ Icc (T'.pl.manStart 1) s, s' ≤ u →
            ‖R.Rhat u s'‖ * R.growth s' ≤ C * R.growth u := by
  refine ⟨3 * ((Real.sqrt 2 * ((0.32 / (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)))) / 0.63)) *
          (Real.exp (max (1.3 * (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2 /
            (0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) ^ 2) 0.36 * 1.6) /
            ((0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ))) * (1 - 0.43)))),
    base_growing_H1_ring_s_bh_1_aux_Kge1 _ (by positivity) base_drive_aux_psi0_small, ?_⟩
  intro p _ _ _ _ _ T₀ Λ₁ hT₀ T' c t₁ hrun hB' _ _ hagm ρ _ _ _ _ _ _ dR hdR hRB hsol hsvc
    hCpost _ _ μbar hμ0 hμsmall hμb hσB hϖeq hls1 hΘ₀ hcD hland s hs R hKR hL _ s' hs' u hu hsu
  obtain ⟨hψeq, -⟩ := base_drive_ring_s_cyl_5_aux_scalars T' hB'
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψeq]; positivity
  have hϖ : 0 < T'.pl.varpiS 0 := by
    rw [hϖeq, hB'.normalisation]; exact mul_pos hψpos (by positivity)
  have h := base_growing_H1_ring_s_bh_1_aux_main g Pr Kop hK χ₀ hχ η Cg b hW p T₀ Λ₁ hT₀ T' c t₁
      hrun hB' hagm hcD hϖ
    hΘ₀ dR hdR hRB hsol hsvc hland hCpost μbar hμ0 hμsmall hμb hσB hls1 s hs R hKR hL
      s' hs' u hu hsu
  rw [hψeq] at h
  exact h

end EulerBlowup.Ring.Tower
