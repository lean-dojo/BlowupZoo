/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import EulerBlowup.TowerData.CentreWeight

public import EulerBlowup.Tower.BaseRun.Drive
import CAS.CEGA
import EulerBlowup.Tower.BaseRun.Nodes.NodeBounds

/-!
# Drift of the centre and the nodes

Bounds on the drift of the moving centre, of the nodes of layers zero and one and of the base phase
offset along a partial run, in terms of the steering rate, the layer velocity at the node and the
length of the run. The frame coordinates `⟪e₂(ψ), d⟫` and `⟪e₂(ψ)^⊥, d⟫` of a path obey coupled
linear growth (`base_alongRun_ring_s_for_2_aux_coupled_bound`), which bounds the drift of node 1
and the centre (`base_alongRun_ring_s_for_2_aux_geom`) and of the base node
(`base_alongRun_ring_s_for_2_aux_geom0`). A Taylor bound along segments controls the phase offset
of node 1 (`base_alongRun_ring_s_pot_0_aux_alphaN`), and `base_alongRun_ring_s_tr_5_aux_num_master`
collects the numerical facts for `log N ≥ 10⁵`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff

namespace EulerBlowup.Ring.Tower
open BoussinesqBlowup

open BoussinesqBlowup.Layer BoussinesqBlowup.Tower EulerBlowup.Ring

/-- The base shear grows at most linearly after the free window: `|Ω₀(s)| ≤ κ_c A₀ max(0, s -
M)`. -/
theorem base_alongRun_ring_s_unq_3_aux_Om0_bound {g : RingGeom} {κc : ℝ} {Pr : Layer.Profiles}
    (T : TowerData g κc Pr) (M s : ℝ)
    (hM : 0 ≤ M) (hs : 0 ≤ s) (hκA : 0 ≤ κc * T.pl.base.A0) (hfw : ∀ t' ∈ Icc 0 M, T.pl.ψ t' = 0)
    (hψc : ContinuousOn T.pl.ψ (Icc 0 s)) :
    |T.pl.Om0 s| ≤ κc * T.pl.base.A0 * max 0 (s - M) := by
  unfold Tower.TowerData.Om0
  have hcont : ContinuousOn (fun τ ↦ Real.sin (T.pl.ψ τ)) (Icc 0 s) :=
    Real.continuous_sin.comp_continuousOn hψc
  have hii : ∀ a b, 0 ≤ a → a ≤ b → b ≤ s →
      IntervalIntegrable (fun τ ↦ Real.sin (T.pl.ψ τ)) MeasureTheory.volume a b :=
    fun a b ha hab hb ↦
      (hcont.mono (by rw [uIcc_of_le hab]; exact Icc_subset_Icc ha hb)).intervalIntegrable
  set m := min s M
  have hm0 : 0 ≤ m := le_min hs hM
  have hms : m ≤ s := min_le_left _ _
  have h1 : ∫ τ in (0 : ℝ)..m, Real.sin (T.pl.ψ τ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) (fun τ hτ ↦ ?_)]
    · simp
    · rw [uIcc_of_le hm0] at hτ
      change Real.sin (T.pl.ψ τ) = 0
      rw [hfw τ ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩, Real.sin_zero]
  have hsplit : ∫ τ in (0 : ℝ)..s, Real.sin (T.pl.ψ τ) = (∫ τ in (0 : ℝ)..m, Real.sin (T.pl.ψ τ)) +
      ∫ τ in m..s, Real.sin (T.pl.ψ τ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hii 0 m le_rfl hm0 hms)
      (hii m s hm0 hms le_rfl)).symm
  have h2 : |∫ τ in m..s, Real.sin (T.pl.ψ τ)| ≤ s - m := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := s) (C := 1)
        (f := fun τ ↦ Real.sin (T.pl.ψ τ))
      (fun τ _ ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.2 hms)] at this
    exact this
  have h3 : s - m ≤ max 0 (s - M) := by grind
  rw [hsplit, h1, zero_add, abs_mul, abs_of_nonneg hκA]
  exact mul_le_mul_of_nonneg_left (h2.trans h3) hκA

/-- The base node bounds `Lnode0` on `[0, t']` from the speed row of the base node, when node 1
stays close to the centre on `[0, t']`. -/
theorem base_alongRun_ring_s_ba_1_aux_Lnode0 {g : RingGeom} {Pr : Profiles} (η : ℝ → ℝ)
    (Cg Cv Cd : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (thrL t' : ℝ)
    (hL0 : ∀ (T' : TowerData g b.kapC Pr) (s : ℝ), 0 ≤ s → thrL ≤ T'.pl.N 1 →
      s ≤ Real.log (T'.pl.N 1) →
      T'.gaugeL Cd 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4) → T'.BaseOKRing Cd b →
      T'.SteerAlongRun η s → T'.NodeKinematics 0 s →
      (∀ u ∈ Icc 0 s, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 s) u ∧
        |deriv T'.pl.ψ u| ≤ 1) →
      (∀ u ∈ Icc 0 s, |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0)) →
      IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 s →
      T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 →
      (∀ j, 1 ≤ j → j ≤ 0 → T'.pl.N j ^ 2 ≤ T'.pl.N (j + 1)) →
      (∀ u ∈ Icc 0 s, ‖T'.xcDot u‖ ≤ 16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cv 1 ^ 2) →
      (∀ u ∈ Icc (T'.pl.tIn 1) s, ‖T'.nodeRel 1 u‖ ≤
        T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1) →
      T'.Lnode0 Cd 0 s)
    (ht' : 0 ≤ t') (hthr : thrL ≤ T'.pl.N 1) (ht'L : t' ≤ Real.log (T'.pl.N 1))
    (hSLd : T'.gaugeL Cd 1 ≤ T'.pl.N 1 ^ ((T'.pl.P 1).β / 4)) (hB' : T'.BaseOKRing Cg b)
    (hsteer : T'.SteerAlongRun η t') (hkin : T'.NodeKinematics 0 t')
    (hψd : ∀ u ∈ Icc 0 t', DifferentiableAt ℝ T'.pl.ψ u)
    (hψ1 : ∀ u ∈ Icc 0 t', |deriv T'.pl.ψ u| ≤ 1)
    (hOm0 : ∀ u ∈ Icc 0 t', |T'.pl.Om0 u| ≤ 33 / 10 * Real.sqrt (b.kapC * T'.pl.base.A0))
    (hN0L : T'.pl.base.N0 ^ 2 ≤ Real.log (T'.pl.N 1))
    (hspeed : ∀ u ∈ Icc 0 t', ‖T'.xcDot u‖ ≤
      16 * T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cv 1 ^ 2)
    (hrel : ∀ u ∈ Icc 0 t', ‖T'.nodeRel 1 u‖ ≤ T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cd 1) :
    ∀ s ∈ Icc 0 t', T'.Lnode0 Cd 0 s := by
  have htIn : T'.pl.tIn 1 = 0 := by change T'.pl.t 0 = 0; exact hB'.t_zero
  have hNpos : 0 < T'.pl.N 1 := by
    have h : T'.pl.N 1 = (T'.pl.P 1).N := by simp [Tower.TowerData.N]
    rw [h]; unfold Layer.LayerParams.N; exact Real.exp_pos _
  have hN0sq : T'.pl.base.N0 ^ 2 ≤ T'.pl.N 1 :=
    hN0L.trans ((Real.log_le_sub_one_of_pos hNpos).trans (by linarith))
  have hψ : ∀ u ∈ Icc 0 t', HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 t') u ∧
      |deriv T'.pl.ψ u| ≤ 1 :=
    fun u hu ↦ ⟨(hψd u hu).hasDerivAt.hasDerivWithinAt, hψ1 u hu⟩
  have hOm : ∀ u ∈ Icc 0 t', |T'.pl.Om0 u| ≤ 3.3 * Real.sqrt (b.kapC * T'.pl.base.A0) :=
    fun u hu ↦ (hOm0 u hu).trans_eq (by norm_num)
  have hint : IntervalIntegrable (fun u ↦ ‖T'.xcDot u‖) MeasureTheory.volume 0 t' :=
    hkin.centre_cont.norm.intervalIntegrable_of_Icc ht'
  have hL : T'.Lnode0 Cd 0 t' :=
    hL0 T' t' ht' hthr ht'L hSLd (baseOKRing_exponent_irrel T' Cg Cd b hB') hsteer hkin
      hψ hOm hint hN0sq
      (fun j hj hj0 ↦ absurd hj0 (by omega)) hspeed (fun u hu ↦
        hrel u (by rw [htIn] at hu; exact hu))
  intro s hs
  exact ⟨fun u hu ↦ hL.vel u ⟨hu.1, hu.2.trans hs.2⟩, fun u hu h1 ↦
      hL.sep u ⟨hu.1, hu.2.trans hs.2⟩ h1,
    fun u hu ↦ hL.dist u ⟨hu.1, hu.2.trans hs.2⟩⟩

/-- Arithmetic bound on the gradient error of the base node background by
`K_ψ ρ (4/r₀) + Ω_B (2ρ/r₀ + κδ² + 2κδ/(N₀ r₀))`. -/
theorem base_alongRun_ring_s_ba_1_aux_epsD_arith (r₀ N₀ ρ κδ a c nd φ ψd Om Kψ ΩB : ℝ)
    (hr : 0 < r₀) (hN : 0 < N₀) (hρ : 0 ≤ ρ) (hρr : 16 * ρ ≤ r₀)
    (ha : |a| ≤ ρ) (hc : |c| ≤ ρ) (hnd0 : 0 ≤ nd) (hnd : nd ≤ ρ) (hφ : |φ| ≤ κδ) (hψ : |ψd| ≤ Kψ)
    (hOm : |Om| ≤ ΩB) :
    |ψd| * nd * (1 / (r₀ + a) + (r₀ + c) / (r₀ + a) ^ 2) +
        |Om| * (|r₀ / (r₀ + a) - 1| + (r₀ / (r₀ + a)) * φ ^ 2 / 2 +
            (r₀ / (N₀ * (r₀ + a) ^ 2)) * |φ|) ≤
      Kψ * ρ * (4 / r₀) + ΩB * (2 * ρ / r₀ + κδ ^ 2 + 2 * κδ / (N₀ * r₀)) := by
  have ha' := abs_le.1 ha
  have hc' := abs_le.1 hc
  have hr1 : 15 / 16 * r₀ ≤ r₀ + a := by linarith [ha'.1]
  have hr1pos : 0 < r₀ + a := by linarith
  have h1 : 1 / (r₀ + a) ≤ 2 / r₀ := by
    rw [div_le_div_iff₀ hr1pos hr]; linarith
  have hsq : (15 / 16 * r₀) ^ 2 ≤ (r₀ + a) ^ 2 := pow_le_pow_left₀ (by linarith) hr1 2
  have h2 : (r₀ + c) / (r₀ + a) ^ 2 ≤ 2 / r₀ := by
    rw [div_le_div_iff₀ (pow_pos hr1pos 2) hr]; nlinarith [hc'.2]
  have h3 : |r₀ / (r₀ + a) - 1| ≤ 2 * ρ / r₀ := by
    have e : r₀ / (r₀ + a) - 1 = -a / (r₀ + a) := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hr1pos, div_le_div_iff₀ hr1pos hr]
    have : |a| * r₀ ≤ ρ * r₀ := mul_le_mul_of_nonneg_right ha hr.le
    nlinarith [abs_nonneg a]
  have h4 : r₀ / (r₀ + a) ≤ 2 := by rw [div_le_iff₀ hr1pos]; linarith
  have h5 : r₀ / (N₀ * (r₀ + a) ^ 2) ≤ 2 / (N₀ * r₀) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : r₀ * r₀ ≤ 2 * (r₀ + a) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hN.le]
  have hK0 : 0 ≤ Kψ := (abs_nonneg _).trans hψ
  have hbr1 : 0 ≤ 1 / (r₀ + a) + (r₀ + c) / (r₀ + a) ^ 2 := by
    have : 0 ≤ r₀ + c := by linarith [hc'.1]
    positivity
  have hT1 : |ψd| * nd * (1 / (r₀ + a) + (r₀ + c) / (r₀ + a) ^ 2) ≤ Kψ * ρ * (4 / r₀) := by
    have hA : |ψd| * nd ≤ Kψ * ρ := mul_le_mul hψ hnd hnd0 hK0
    have hB : 1 / (r₀ + a) + (r₀ + c) / (r₀ + a) ^ 2 ≤ 4 / r₀ := by grind
    exact mul_le_mul hA hB hbr1 (mul_nonneg hK0 hρ)
  have hφ2 : φ ^ 2 ≤ κδ ^ 2 := by
    have h := sq_le_sq' (abs_le.1 hφ).1 (abs_le.1 hφ).2
    exact h
  have hbr2 : 0 ≤ |r₀ / (r₀ + a) - 1| + (r₀ / (r₀ + a)) * φ ^ 2 / 2 + (r₀ / (N₀ * (r₀ + a) ^ 2)) *
      |φ| := by positivity
  have hT2 : |Om| * (|r₀ / (r₀ + a) - 1| + (r₀ / (r₀ + a)) * φ ^ 2 / 2 +
      (r₀ / (N₀ * (r₀ + a) ^ 2)) * |φ|) ≤
      ΩB * (2 * ρ / r₀ + κδ ^ 2 + 2 * κδ / (N₀ * r₀)) := by
    have hB : |r₀ / (r₀ + a) - 1| + (r₀ / (r₀ + a)) * φ ^ 2 / 2 + (r₀ / (N₀ * (r₀ + a) ^ 2)) * |φ| ≤
        2 * ρ / r₀ + κδ ^ 2 + 2 * κδ / (N₀ * r₀) := by
      have hm : (r₀ / (r₀ + a)) * φ ^ 2 / 2 ≤ κδ ^ 2 := by
        have : (r₀ / (r₀ + a)) * φ ^ 2 ≤ 2 * κδ ^ 2 := mul_le_mul h4 hφ2 (sq_nonneg _) (by norm_num)
        linarith
      have hl : (r₀ / (N₀ * (r₀ + a) ^ 2)) * |φ| ≤ 2 / (N₀ * r₀) * κδ :=
        mul_le_mul h5 hφ (abs_nonneg _) (by positivity)
      have e : 2 / (N₀ * r₀) * κδ = 2 * κδ / (N₀ * r₀) := by ring
      linarith
    exact mul_le_mul hOm hB hbr2 ((abs_nonneg _).trans hOm)
  linarith

/-- Pinned values along a partial base run: `ψ₀(1)` and `ϖ₀` are those of the prefix and the base
schedule, `κ_c A₀ = 10⁵` with `√(κ_c A₀) ≥ 316`, and the base sizes are positive. -/
theorem base_alongRun_ring_s_ba_1_aux_pins {g : RingGeom} {Pr : Profiles} (Kop : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ Kop)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ) (Cg : ℝ → ℝ) (b : RingBaseParams g)
    (p : Tower.BaseParams)
    (T₀ : TowerData g b.kapC Pr) (Λ₁ : ℝ)
    (hT₀ : T₀.IsBasePrefixRing (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop Cg b p Λ₁)
    (T' : TowerData g b.kapC Pr) (c : ControlMember flatScheme) (t₁ : ℝ)
    (hrun : T₀.IsPartialRun (PDEIface.ofPDE g b.kapC Pr Kop hK χ₀ hχ η b) Kop T' 0 c (1 / 80)
      (T₀.pl.P 1).Λ (T₀.pl.P 1).aPrev t₁)
    (hB' : T'.BaseOKRing Cg b) :
    T'.pl.P 1 = T₀.pl.P 1 ∧ T'.pl.N 1 = T₀.pl.N 1 ∧
    (T'.betaL 1 = T₀.betaL 1 ∧ T₀.betaL 1 = 1 / 80) ∧
    (∀ C : ℝ → ℝ, T'.gaugeL C 1 = T₀.gaugeL C 1) ∧ (T'.pl.base = T₀.pl.base ∧ T₀.pl.base = p) ∧
    (T'.pl.tIn 1 = 0 ∧ T'.pl.t 0 = 0 ∧ T₀.pl.t 0 = 0) ∧
    (T'.pl.manStart 1 = T₀.pl.manStart 1 ∧
      T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) ∧
      0 < T₀.pl.manStart 1) ∧
    (T'.pl.psi0 1 = T₀.pl.psi0 1 ∧ T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) ∧
      0 < T'.pl.psi0 1 ∧ T'.pl.psi0 1 ≤ 1 / 100) ∧
    (T'.pl.varpiS 0 = T₀.pl.varpiS 0 ∧
      T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) ∧ 0 < T'.pl.varpiS 0) ∧
    (b.kapC * p.A0 = 1e5 ∧ (316 : ℝ) ≤ Real.sqrt (b.kapC * p.A0) ∧ 0 < p.N0 ∧ 1 ≤ p.A0 ∧
      Real.sqrt (b.kapC * p.A0) / 2 ≤ p.N0 ∧ 0 < b.kapC) := by
  obtain ⟨hag, hβ1, -, -, -, -, hΛ, haPrev, -, -, -, -, -, -, -, -, -, -, -, -⟩ := hrun
  have hB₀ : T₀.BaseOKRing Cg b := hT₀.baseOK
  have hβ1' : (T'.pl.P 1).β = 1 / 80 := hβ1
  have hΛ' : (T'.pl.P 1).Λ = (T₀.pl.P 1).Λ := hΛ
  have haPrev' : (T'.pl.P 1).aPrev = (T₀.pl.P 1).aPrev := haPrev
  have hβ01 : (T₀.pl.P 1).β = 1 / 80 := hB₀.beta1
  have hbase' : T'.pl.base = T₀.pl.base := hag.pl.base
  have hbp : T₀.pl.base = p := hT₀.base
  have hP : T'.pl.P 1 = T₀.pl.P 1 := by
    have h1 : (T'.pl.P 1).β = (T₀.pl.P 1).β := by rw [hβ1', hβ01]
    have h3 : (T'.pl.P 1).steer = (T₀.pl.P 1).steer := by rw [hB'.steer1, hB₀.steer1]
    rcases hq : T'.pl.P 1 with ⟨β1, Λ1, s1, a1, p1, p2, p3⟩
    rcases hq0 : T₀.pl.P 1 with ⟨β0, Λ0, s0, a0, q1, q2, q3⟩
    rw [hq, hq0] at h1 hΛ' h3 haPrev'
    simp only at h1 hΛ' h3 haPrev'
    subst h1; subst hΛ'; subst h3; subst haPrev'; rfl
  have hN1 : T'.pl.N 1 = T₀.pl.N 1 := by simp only [Tower.TowerData.N, one_ne_zero, ite_false, hP]
  have hκA : b.kapC * p.A0 = 1e5 := by have h := hB'.normalisation; rwa [hbase', hbp] at h
  have h316 : (316 : ℝ) ≤ Real.sqrt (b.kapC * p.A0) := by
    rw [hκA]
    have h := Real.sqrt_le_sqrt (show ((316 : ℝ)) ^ 2 ≤ (1e5 : ℝ) by norm_num)
    rwa [Real.sqrt_sq (by norm_num)] at h
  have hκ : 0 < b.kapC := by
    have h1 := b.Gbar0_pos; have h2 := g.r₀_pos
    change 0 < kappa0 g b.Gbar0; unfold kappa0; positivity
  have hψv : T'.pl.psi0 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold Tower.TowerData.psi0 Layer.LayerParams.psi0
    rw [hB'.units1, hB'.steer1, hbase', hbp, hκA]
  have hψ0 : T'.pl.psi0 1 = T₀.pl.psi0 1 := by unfold Tower.TowerData.psi0; rw [hP]
  have hψpos : 0 < T'.pl.psi0 1 := by rw [hψv]; positivity
  have hψle : T'.pl.psi0 1 ≤ 1 / 100 := by rw [hψv]; exact base_drive_aux_psi0_small
  have hman' : T'.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := by
    rw [hB'.manStart1, hbase', hbp]
  have hman0 : T₀.pl.manStart 1 = p.firstFreeLength / Real.sqrt (b.kapC * p.A0) := hT₀.manStart
  have hϖ' : T'.pl.varpiS 0 = T'.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0, hbase', hbp]
  have hϖ0 : T₀.pl.varpiS 0 = T₀.pl.psi0 1 * Real.sqrt (b.kapC * p.A0) := by
    unfold Tower.TowerData.varpiS; rw [chain_drive_man_budget_aux_Agrad0, hbp]
  have hσpos : 0 < Real.sqrt (b.kapC * p.A0) := by linarith
  refine ⟨hP, hN1, ⟨by unfold TowerData.betaL; rw [hP], by unfold TowerData.betaL; exact hβ01⟩,
    fun C ↦ by unfold TowerData.gaugeL; rw [hP], ⟨hbase', hbp⟩,
    ⟨by change T'.pl.t 0 = 0; exact hB'.t_zero, hB'.t_zero, hT₀.t_zero⟩,
    ⟨by rw [hman', hman0], hman0, hT₀.manStart_pos⟩, ⟨hψ0, hψv, hψpos, hψle⟩,
    ⟨by rw [hϖ', hϖ0, hψ0], hϖ', by rw [hϖ']; exact mul_pos hψpos hσpos⟩,
    ⟨hκA, h316, p.N0_pos, p.A0_ge, ?_, hκ⟩⟩
  have h := hB'.N0_ge; rwa [hbase', hbp] at h

/-- Coordinates of the rotation: `J v = (-v₁, v₀)`. -/
private theorem base_alongRun_ring_s_for_2_aux_rotJ_apply (v : R2) : Frame.rotJ v 0 = -(v 1) ∧
    Frame.rotJ v 1 = v 0 := by
  constructor <;> simp [Frame.rotJ]

/-- `e₂(θ)^⊥ = (-cos θ, -sin θ)`. -/
private theorem base_alongRun_ring_s_for_2_aux_perp_frameE2 (θ : ℝ) :
    Layer.perp (Layer.frameE2 θ) = (-(Real.cos θ)) • e 0 + (-(Real.sin θ)) • e 1 := by
  ext i; fin_cases i <;> simp [Layer.perp, Layer.frameE2, e]

/-- `⟪f, J w⟫ = -⟪f^⊥, w⟫`. -/
private theorem base_alongRun_ring_s_for_2_aux_inner_rotJ (f w : R2) : inner ℝ f (Frame.rotJ w) =
    -inner ℝ (Layer.perp f) w := by
  obtain ⟨r0, r1⟩ := base_alongRun_ring_s_for_2_aux_rotJ_apply w
  obtain ⟨p0, p1⟩ := frame2D_facts_aux_perp_coord f
  rw [inner_coord, inner_coord, r0, r1, p0, p1]
  ring

/-- `⟪f^⊥, J w⟫ = ⟪f, w⟫`. -/
private theorem base_alongRun_ring_s_for_2_aux_inner_perp_rotJ (f w : R2) :
    inner ℝ (Layer.perp f) (Frame.rotJ w) = inner ℝ f w := by
  obtain ⟨r0, r1⟩ := base_alongRun_ring_s_for_2_aux_rotJ_apply w
  obtain ⟨p0, p1⟩ := frame2D_facts_aux_perp_coord f
  rw [inner_coord, inner_coord, r0, r1, p0, p1]
  ring

/-- `‖e₂(θ)^⊥‖ = 1`. -/
private theorem base_alongRun_ring_s_for_2_aux_perp_frameE2_norm (θ : ℝ) :
    ‖Layer.perp (Layer.frameE2 θ)‖ = 1 := by
  rw [frame2D_facts_aux_norm_perp,
      BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2]

/-- `|⟪e₂(θ), v⟫| ≤ ‖v‖`. -/
private theorem base_alongRun_ring_s_for_2_aux_abs_inner_frameE2_le (θ : ℝ)
    (v : R2) : |inner ℝ (Layer.frameE2 θ) v| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm (Layer.frameE2 θ) v
  rwa [BoussinesqBlowup.TowerEstimates.TowerData.siteJets_base_aux_norm_frameE2, one_mul] at h

/-- `|⟪e₂(θ)^⊥, v⟫| ≤ ‖v‖`. -/
private theorem base_alongRun_ring_s_for_2_aux_abs_inner_perp_le (θ : ℝ) (v : R2) :
    |inner ℝ (Layer.perp (Layer.frameE2 θ)) v| ≤ ‖v‖ := by
  have h := abs_real_inner_le_norm (Layer.perp (Layer.frameE2 θ)) v
  rwa [base_alongRun_ring_s_for_2_aux_perp_frameE2_norm, one_mul] at h

/-- `‖v‖ ≤ |⟪e₂(θ), v⟫| + |⟪e₂(θ)^⊥, v⟫|`. -/
private theorem base_alongRun_ring_s_for_2_aux_norm_le_frame (θ : ℝ) (v : R2) :
    ‖v‖ ≤ |inner ℝ (Layer.frameE2 θ) v| + |inner ℝ (Layer.perp (Layer.frameE2 θ)) v| := by
  have hsq := Tower.flow_shear_aux_norm_sq v θ
  have ha := abs_nonneg (inner ℝ (Layer.frameE2 θ) v)
  have hb := abs_nonneg (inner ℝ (Layer.perp (Layer.frameE2 θ)) v)
  have h2 : ‖v‖ ^ 2 ≤ (|inner ℝ (Layer.frameE2 θ) v| +
      |inner ℝ (Layer.perp (Layer.frameE2 θ)) v|) ^ 2 := by
    rw [hsq]
    nlinarith [sq_abs (inner ℝ (Layer.frameE2 θ) v),
      sq_abs (inner ℝ (Layer.perp (Layer.frameE2 θ)) v), mul_nonneg ha hb]
  nlinarith [h2, norm_nonneg v, ha, hb]

/-- `θ ↦ e₂(θ)^⊥` has derivative `-e₂(θ)`. -/
private theorem base_alongRun_ring_s_for_2_aux_perpFrameE2_hasDerivAt (θ : ℝ) :
    HasDerivAt (fun φ ↦ Layer.perp (Layer.frameE2 φ)) (-Layer.frameE2 θ) θ := by
  have hfun : (fun φ ↦ Layer.perp (Layer.frameE2 φ)) = fun φ ↦
      (-(Real.cos φ)) • (e 0 : R2) + (-(Real.sin φ)) • e 1 :=
    funext fun φ ↦ base_alongRun_ring_s_for_2_aux_perp_frameE2 φ
  have hval : -Layer.frameE2 θ = (-(-(Real.sin θ))) • (e 0 : R2) + (-(Real.cos θ)) • e 1 := by
    ext i; fin_cases i <;> simp [Layer.frameE2, e]
  rw [hfun, hval]
  have h1 : HasDerivAt (fun φ ↦ (-(Real.cos φ)) • (e 0 : R2)) ((-(-(Real.sin θ))) • e 0) θ :=
    (Real.hasDerivAt_cos θ).neg.smul_const (e 0)
  have h2 : HasDerivAt (fun φ ↦ (-(Real.sin φ)) • (e 1 : R2)) ((-(Real.cos θ)) • e 1) θ :=
    (Real.hasDerivAt_sin θ).neg.smul_const (e 1)
  exact h1.add h2

/-- Chain rule: `u ↦ e₂(ψ u)` has derivative `ψ' e₂(ψ)^⊥`. -/
private theorem base_alongRun_ring_s_for_2_aux_frameE2_comp (ψ : ℝ → ℝ) (S : Set ℝ) (u ψ' : ℝ)
    (hψ : HasDerivWithinAt ψ ψ' S u) :
    HasDerivWithinAt (fun u ↦ Layer.frameE2 (ψ u)) (ψ' • Layer.perp (Layer.frameE2 (ψ u))) S u := by
  exact (BoussinesqBlowup.Evolution.Tower.Cof_deriv_along_aux_frameE2 (ψ u)).scomp_hasDerivWithinAt
      u hψ

/-- Chain rule: `u ↦ e₂(ψ u)^⊥` has derivative `-ψ' e₂(ψ)`. -/
private theorem base_alongRun_ring_s_for_2_aux_perpFrameE2_comp (ψ : ℝ → ℝ) (S : Set ℝ) (u ψ' : ℝ)
    (hψ : HasDerivWithinAt ψ ψ' S u) :
    HasDerivWithinAt (fun u ↦ Layer.perp (Layer.frameE2 (ψ u)))
      (ψ' • (-Layer.frameE2 (ψ u))) S u := by
  exact (base_alongRun_ring_s_for_2_aux_perpFrameE2_hasDerivAt (ψ u)).scomp_hasDerivWithinAt u hψ

/-- Derivative of the frame coordinate `⟪e₂(ψ), d⟫` of a path: `⟪e₂(ψ), d' - ψ' J d⟫`. -/
private theorem base_alongRun_ring_s_for_2_aux_front_coord_deriv (ψ : ℝ → ℝ) (d : ℝ → R2) (τ : ℝ)
    (ψ' : ℝ → ℝ) (d' : ℝ → R2)
    (hψ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt ψ (ψ' u) (Icc 0 τ) u)
    (hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt d (d' u) (Icc 0 τ) u) :
    ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦ inner ℝ (Layer.frameE2 (ψ u)) (d u))
      (inner ℝ (Layer.frameE2 (ψ u)) (d' u - ψ' u • Frame.rotJ (d u))) (Icc 0 τ) u := by
  intro u hu
  have h :=
    (base_alongRun_ring_s_for_2_aux_frameE2_comp ψ (Icc 0 τ) u (ψ' u) (hψ u hu)).inner ℝ (hd u hu)
  refine h.congr_deriv ?_
  rw [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      base_alongRun_ring_s_for_2_aux_inner_rotJ]
  ring

/-- Derivative of the normal frame coordinate `⟪e₂(ψ)^⊥, d⟫` of a path: `⟪e₂(ψ)^⊥, d' - ψ' J d⟫`. -/
private theorem base_alongRun_ring_s_for_2_aux_normal_coord_deriv (ψ : ℝ → ℝ) (d : ℝ → R2) (τ : ℝ)
    (ψ' : ℝ → ℝ) (d' : ℝ → R2)
    (hψ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt ψ (ψ' u) (Icc 0 τ) u)
    (hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt d (d' u) (Icc 0 τ) u) :
    ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦ inner ℝ (Layer.perp (Layer.frameE2 (ψ u))) (d u))
      (inner ℝ (Layer.perp (Layer.frameE2 (ψ u))) (d' u - ψ' u • Frame.rotJ (d u)))
        (Icc 0 τ) u := by
  intro u hu
  have h :=
    (base_alongRun_ring_s_for_2_aux_perpFrameE2_comp ψ (Icc 0 τ) u (ψ' u) (hψ u hu)).inner ℝ
        (hd u hu)
  refine h.congr_deriv ?_
  rw [inner_sub_right, smul_neg, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
    base_alongRun_ring_s_for_2_aux_inner_perp_rotJ]
  ring

/-- Coupled linear growth: from 0, with `|c'| ≤ U`, `|p'| ≤ ε` and `|q'| ≤ A(|p| + |c|) + ε + U`,
the three functions grow at most like `U u`, `ε u` and `(A(ε + U)τ + ε + U) u`. -/
private theorem base_alongRun_ring_s_for_2_aux_coupled_bound (p q c p' q' c' : ℝ → ℝ) (τ A ε U : ℝ)
    (hA : 0 ≤ A) (hε : 0 ≤ ε) (hU : 0 ≤ U)
    (hp : ∀ u ∈ Icc 0 τ, HasDerivWithinAt p (p' u) (Icc 0 τ) u)
    (hq : ∀ u ∈ Icc 0 τ, HasDerivWithinAt q (q' u) (Icc 0 τ) u)
    (hc : ∀ u ∈ Icc 0 τ, HasDerivWithinAt c (c' u) (Icc 0 τ) u)
    (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hc0 : c 0 = 0)
    (hc' : ∀ u ∈ Icc 0 τ, |c' u| ≤ U) (hp' : ∀ u ∈ Icc 0 τ, |p' u| ≤ ε)
    (hq' : ∀ u ∈ Icc 0 τ, |q' u| ≤ A * (|p u| + |c u|) + ε + U) :
    ∀ u ∈ Icc 0 τ, |c u| ≤ U * u ∧ |p u| ≤ ε * u ∧ |q u| ≤ (A * (ε + U) * τ + ε + U) * u := by
  have hcB := base_alongRun_ring_s_tr_5_aux_lin_bound c c' τ U hc hc' hc0
  have hpB := base_alongRun_ring_s_tr_5_aux_lin_bound p p' τ ε hp hp' hp0
  have hqB : ∀ u ∈ Icc 0 τ, |q' u| ≤ A * (ε + U) * τ + ε + U := by
    intro u hu
    have h1 := hpB u hu
    have h2 := hcB u hu
    have h3 := hq' u hu
    have h4a : ε * u ≤ ε * τ := mul_le_mul_of_nonneg_left hu.2 hε
    have h4b : U * u ≤ U * τ := mul_le_mul_of_nonneg_left hu.2 hU
    have h5 : A * (|p u| + |c u|) ≤ A * ((ε + U) * τ) := mul_le_mul_of_nonneg_left (by linarith) hA
    linarith
  have hqB' := base_alongRun_ring_s_tr_5_aux_lin_bound q q' τ _ hq hqB hq0
  intro u hu
  exact ⟨hcB u hu, hpB u hu, hqB' u hu⟩

/-- Derivative of the phase coordinate `⟪ξ, d⟫` of an offset solving `d' = V(d) - V(0) - e`, with
`ξ` dual transported by `D`. -/
private theorem base_alongRun_ring_s_pot_0_aux_offset_deriv (ξ d e : ℝ → R2) (V : ℝ → R2 → R2)
    (D : ℝ → (R2 →L[ℝ] R2)) (τ : ℝ)
    (hξ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt ξ
      (-(ContinuousLinearMap.adjoint (D u)) (ξ u)) (Icc 0 τ) u)
    (hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt d (V u (d u) - V u 0 - e u) (Icc 0 τ) u) :
    ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦ inner ℝ (ξ u) (d u))
      (inner ℝ (ξ u) (V u (d u) - V u 0 - D u (d u) - e u)) (Icc 0 τ) u := by
  intro u hu
  have h := (hξ u hu).inner ℝ (hd u hu)
  refine h.congr_deriv ?_
  simp only [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, inner_sub_right]
  ring

/-- The phase coordinate of the offset grows at most like `B_ξ (M ρ_n² + ν) u`. -/
private theorem base_alongRun_ring_s_pot_0_aux_offset_bound (ξ d e : ℝ → R2) (V : ℝ → R2 → R2)
    (D : ℝ → (R2 →L[ℝ] R2)) (τ M ν Bξ ρn : ℝ) (hM : 0 ≤ M) (hν : 0 ≤ ν) (hBξ0 : 0 ≤ Bξ)
    (hξ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt ξ
      (-(ContinuousLinearMap.adjoint (D u)) (ξ u)) (Icc 0 τ) u)
    (hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt d (V u (d u) - V u 0 - e u) (Icc 0 τ) u)
    (h0 : d 0 = 0)
    (hTay : ∀ u ∈ Icc 0 τ, ‖V u 0 - V u (d u) - D u (0 - d u)‖ ≤ M * ‖d u‖ ^ 2)
    (hρn : ∀ u ∈ Icc 0 τ, ‖d u‖ ≤ ρn)
    (he : ∀ u ∈ Icc 0 τ, |inner ℝ (ξ u) (e u)| ≤ ‖ξ u‖ * ν)
    (hBξ : ∀ u ∈ Icc 0 τ, ‖ξ u‖ ≤ Bξ) :
    ∀ u ∈ Icc 0 τ, |inner ℝ (ξ u) (d u)| ≤ Bξ * (M * ρn ^ 2 + ν) * u := by
  have hder := base_alongRun_ring_s_pot_0_aux_offset_deriv ξ d e V D τ hξ hd
  refine base_alongRun_ring_s_tr_5_aux_lin_bound (fun u ↦ inner ℝ (ξ u) (d u)) (fun u ↦
      inner ℝ (ξ u) (V u (d u) - V u 0 - D u (d u) - e u)) τ (Bξ * (M * ρn ^ 2 + ν)) hder
      ?_ (by simp [h0])
  intro u hu
  have hsplit : inner ℝ (ξ u) (V u (d u) - V u 0 - D u (d u) - e u)
      = -(inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u))) - inner ℝ (ξ u) (e u) := by
    simp only [inner_sub_right, map_sub, map_zero, inner_zero_right]
    ring
  have h1 : |inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u))| ≤ Bξ * (M * ρn ^ 2) := by
    calc |inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u))|
        ≤ ‖ξ u‖ * ‖V u 0 - V u (d u) - D u (0 - d u)‖ := abs_real_inner_le_norm _ _
      _ ≤ Bξ * (M * ‖d u‖ ^ 2) := mul_le_mul (hBξ u hu) (hTay u hu) (norm_nonneg _) hBξ0
      _ ≤ Bξ * (M * ρn ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hρn u hu) 2) hM) hBξ0
  have h2 : |inner ℝ (ξ u) (e u)| ≤ Bξ * ν :=
    (he u hu).trans (mul_le_mul_of_nonneg_right (hBξ u hu) hν)
  rw [hsplit]
  calc |-(inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u))) - inner ℝ (ξ u) (e u)|
      ≤ |-(inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u)))| + |inner ℝ (ξ u) (e u)| :=
        abs_sub _ _
    _ = |inner ℝ (ξ u) (V u 0 - V u (d u) - D u (0 - d u))| + |inner ℝ (ξ u) (e u)| := by
      rw [abs_neg]
    _ ≤ Bξ * (M * ρn ^ 2) + Bξ * ν := add_le_add h1 h2
    _ = Bξ * (M * ρn ^ 2 + ν) := by ring

/-- Taylor bound on a convex set from a Lipschitz bound of the derivative relative to `x`. -/
private theorem base_alongRun_ring_s_pot_0_aux_taylor2 (f : R2 → R2)
    (f' : R2 → (R2 →L[ℝ] R2)) (s : Set R2)
    (hs : Convex ℝ s) (x y : R2) (hx : x ∈ s) (hy : y ∈ s) (M : ℝ)
    (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hL : ∀ z ∈ s, ‖f' z - f' x‖ ≤ M * ‖y - x‖) :
    ‖f y - f x - f' x (y - x)‖ ≤ M * ‖y - x‖ ^ 2 := by
  have h := hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf hL hx hy
  calc ‖f y - f x - f' x (y - x)‖ ≤ M * ‖y - x‖ * ‖y - x‖ := h
    _ = M * ‖y - x‖ ^ 2 := by ring

/-- Points of the segment `[x, y]` are within `‖y - x‖` of `x`. -/
private theorem base_alongRun_ring_s_pot_0_aux_seg_norm (x y z : R2) (hz : z ∈ segment ℝ x y) :
    ‖z - x‖ ≤ ‖y - x‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  have hx : a • x + b • y - x = b • (y - x) := by
    rw [smul_sub]
    have : a = 1 - b := by linarith
    rw [this, sub_smul, one_smul]
    abel
  rw [hx, norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
  calc b * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = ‖y - x‖ := one_mul _

/-- Taylor bound along a segment: `‖f y - f x - f'(x)(y - x)‖ ≤ Λ ‖y - x‖²` when
`‖f'(z) - f'(x)‖ ≤ Λ ‖z - x‖` on the segment. -/
private theorem base_alongRun_ring_s_pot_0_aux_taylor2_seg (f : R2 → R2) (f' : R2 → (R2 →L[ℝ] R2))
    (x y : R2) (Λ : ℝ)
    (hΛ : 0 ≤ Λ)
    (hf : ∀ z ∈ segment ℝ x y, HasFDerivWithinAt f (f' z) (segment ℝ x y) z)
    (hL : ∀ z ∈ segment ℝ x y, ‖f' z - f' x‖ ≤ Λ * ‖z - x‖) :
    ‖f y - f x - f' x (y - x)‖ ≤ Λ * ‖y - x‖ ^ 2 :=
  base_alongRun_ring_s_pot_0_aux_taylor2 f f' (segment ℝ x y) (convex_segment x y) x y
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y) Λ hf
    (fun z hz ↦ (hL z hz).trans
      (mul_le_mul_of_nonneg_left (base_alongRun_ring_s_pot_0_aux_seg_norm x y z hz) hΛ))

/-- `|⟪v̂, w⟫| = |⟪v, w⟫|/‖v‖`. -/
theorem base_alongRun_ring_s_pot_0_aux_unit_inner (v w : R2) :
    |inner ℝ (Tower.unitVec v) w| = |inner ℝ v w| / ‖v‖ := by
  unfold Tower.unitVec
  rw [real_inner_smul_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ‖v‖)]
  ring

/-- `|⟪v̂, w⟫| ≤ c |⟪v, w⟫|` when `‖v‖ ≥ 1/c`. -/
private theorem base_alongRun_ring_s_pot_0_aux_unit_inner_le (v w : R2) (c : ℝ) (hc : 0 < c)
    (hv : 1 / c ≤ ‖v‖) :
    |inner ℝ (Tower.unitVec v) w| ≤ c * |inner ℝ v w| := by
  rw [base_alongRun_ring_s_pot_0_aux_unit_inner, div_eq_inv_mul]
  have hvpos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv
  have hinv : ‖v‖⁻¹ ≤ c := by
    rw [inv_le_comm₀ hvpos hc, ← one_div]
    exact hv
  exact mul_le_mul_of_nonneg_right hinv (abs_nonneg _)

/-- `|⟪v̂, w⟫| ≤ √2 |⟪v, w⟫|` when `‖v‖ ≥ 2^(-1/2)`. -/
theorem base_alongRun_ring_s_pot_0_aux_unit_inner_rpow (v w : R2)
    (hv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖v‖) :
    |inner ℝ (Tower.unitVec v) w| ≤ Real.sqrt 2 * |inner ℝ v w| := by
  have h : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt 2 := by cas
  exact base_alongRun_ring_s_pot_0_aux_unit_inner_le v w (Real.sqrt 2) (by positivity) (h ▸ hv)

/-- Phase offset of node 1 on the base run: with `C²` bounds on `Vlt 1` near the centre and the
normal centre velocity error at most `ν`, `|⟪ξ₁, x₁ - x_c⟫| ≤ B_ξ (8 P³ ρ_n² + ν) u`. -/
theorem base_alongRun_ring_s_pot_0_aux_alphaN {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (τ : ℝ) (hτ : 0 < τ)
    (hkin : T'.NodeKinematics 0 τ) (htIn : T'.pl.tIn 1 = 0)
    (hxiT : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (T'.pl.xi 1)
      (-(ContinuousLinearMap.adjoint (fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u))) (T'.pl.xi 1 u))
        (Icc 0 τ) u)
    (r P ρn Bξ ν : ℝ) (hP : 0 ≤ P) (hρn0 : 0 ≤ ρn) (hν : 0 ≤ ν) (hBξ0 : 0 ≤ Bξ) (hρr : ρn ≤ r)
    (hC2 : ∀ u ∈ Icc 0 τ, ∀ x ∈ Metric.closedBall (0 : R2) r, DifferentiableAt ℝ (T'.Vlt 1 u) x ∧
      DifferentiableAt ℝ (fderiv ℝ (T'.Vlt 1 u)) x ∧ ‖fderiv ℝ (T'.Vlt 1 u) x‖ ≤ 4 * P ^ 2 ∧
      ‖fderiv ℝ (fderiv ℝ (T'.Vlt 1 u)) x‖ ≤ 8 * P ^ 3)
    (hρn : ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 1 u‖ ≤ ρn) (hBξ : ∀ u ∈ Icc 0 τ, ‖T'.pl.xi 1 u‖ ≤ Bξ)
    (hnormal : ∀ u ∈ Icc 0 τ,
      |inner ℝ (T'.pl.xi 1 u) (T'.xcDot u - T'.Vlt 1 u 0)| ≤ ‖T'.pl.xi 1 u‖ * ν) :
    ∀ u ∈ Icc 0 τ, |inner ℝ (T'.pl.xi 1 u) (T'.nodeRel 1 u)| ≤
      Bξ * (8 * P ^ 3 * ρn ^ 2 + ν) * u := by
  have hr0 : 0 ≤ r := hρn0.trans hρr
  have hM : (0 : ℝ) ≤ 8 * P ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hP 3)
  have hxc := base_alongRun_ring_s_tr_5_aux_xcDot T' 0 τ hkin
  have hd : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (T'.nodeRel 1)
      (T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u 0 - (T'.xcDot u - T'.Vlt 1 u 0)) (Icc 0 τ) u := by
    intro u hu
    have hn := hkin.nodes 1 le_rfl u (by rw [htIn]; exact hu) hu.1
    rw [htIn] at hn
    have h : HasDerivWithinAt (T'.node 1 - T'.xc)
        (T'.Vlt 1 u (T'.nodeRel 1 u) - T'.Vlt 1 u 0 - (T'.xcDot u - T'.Vlt 1 u 0)) (Icc 0 τ) u :=
      (hn.sub (hxc u hu)).congr_deriv (by abel)
    exact h
  have h0 : T'.nodeRel 1 0 = 0 := by
    have hins := hkin.insert 1 le_rfl le_rfl (by rw [htIn]; exact hτ.le)
    rw [htIn] at hins
    change T'.node 1 0 - T'.xc 0 = 0
    rw [hins, sub_self]
  have hTay : ∀ u ∈ Icc 0 τ, ‖T'.Vlt 1 u 0 - T'.Vlt 1 u (T'.nodeRel 1 u)
      - (fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u)) (0 - T'.nodeRel 1 u)‖ ≤
        8 * P ^ 3 * ‖T'.nodeRel 1 u‖ ^ 2 := by
    intro u hu
    have hxB : T'.nodeRel 1 u ∈ Metric.closedBall (0 : R2) r := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hρn u hu).trans hρr
    have h0B : (0 : R2) ∈ Metric.closedBall (0 : R2) r := Metric.mem_closedBall_self hr0
    have hseg : segment ℝ (T'.nodeRel 1 u) 0 ⊆ Metric.closedBall (0 : R2) r :=
      (convex_closedBall _ _).segment_subset hxB h0B
    have hf : ∀ z ∈ segment ℝ (T'.nodeRel 1 u) 0,
        HasFDerivWithinAt (T'.Vlt 1 u) (fderiv ℝ (T'.Vlt 1 u) z) (segment ℝ (T'.nodeRel 1 u) 0) z :=
      fun z hz ↦ (hC2 u hu z (hseg hz)).1.hasFDerivAt.hasFDerivWithinAt
    have hL : ∀ z ∈ segment ℝ (T'.nodeRel 1 u) 0,
        ‖fderiv ℝ (T'.Vlt 1 u) z - fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u)‖ ≤
          8 * P ^ 3 * ‖z - T'.nodeRel 1 u‖ :=
      fun z hz ↦ (convex_closedBall (0 : R2) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun w hw ↦ (hC2 u hu w hw).2.1.hasFDerivAt.hasFDerivWithinAt)
        (fun w hw ↦ (hC2 u hu w hw).2.2.2) hxB (hseg hz)
    have h := base_alongRun_ring_s_pot_0_aux_taylor2_seg (T'.Vlt 1 u) (fderiv ℝ (T'.Vlt 1 u))
        (T'.nodeRel 1 u) 0
      (8 * P ^ 3) hM hf hL
    have hn : ‖(0 : R2) - T'.nodeRel 1 u‖ = ‖T'.nodeRel 1 u‖ := by rw [zero_sub, norm_neg]
    rw [hn] at h
    exact h
  exact base_alongRun_ring_s_pot_0_aux_offset_bound (T'.pl.xi 1) (T'.nodeRel 1)
    (fun u ↦ T'.xcDot u - T'.Vlt 1 u 0) (T'.Vlt 1) (fun u ↦ fderiv ℝ (T'.Vlt 1 u) (T'.nodeRel 1 u))
    τ (8 * P ^ 3) ν Bξ ρn hM hν hBξ0 hxiT hd h0 hTay hρn hnormal hBξ

/-- Drift of node 1 and the centre on the base run: the frame coordinates of `x₁ - x_c`, its norm,
the centre speed, the centre position and the travelled distance grow at most linearly with explicit
rates. -/
theorem base_alongRun_ring_s_for_2_aux_geom {g : RingGeom} {Pr : Profiles} (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (τ : ℝ) (hτ : 0 < τ)
    (hkin : T'.NodeKinematics 0 τ) (hst : T'.SteerAlongRun η τ)
    (K ΩB U ρc ρn ρ1 : ℝ) (hK : 0 ≤ K) (hΩB : 0 ≤ ΩB) (hU : 0 ≤ U) (hρc0 : 0 ≤ ρc)
    (hρ1 : ρ1 ≤ b.ell0 / 4) (hρ1r : ρ1 ≤ g.r₀ / 8) (hρcℓ : ρc ≤ b.ell0 / 4)
    (hρcr8 : ρc ≤ g.r₀ / 8)
    (hρcn : ρc + ρn ≤ g.R₀ / 2)
    (hψ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 τ) u ∧
      |deriv T'.pl.ψ u| ≤ K)
    (hOm : ∀ u ∈ Icc 0 τ, |T'.pl.Om0 u| ≤ ΩB)
    (hu1 : ∀ u ∈ Icc 0 τ, ‖T'.cwt 1 u • T'.pl.uL 1 u 0‖ ≤ U)
    (hxc : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc) (hnR : ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 1 u‖ ≤ ρn)
    (hn1 : ∀ u ∈ Icc 0 τ, ‖T'.node 1 u‖ ≤ ρ1) :
    ∀ u ∈ Icc 0 τ,
      |T'.basePhaseOff u| ≤ U * u ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u| ≤
          4 / g.r₀ * K * ρn ^ 2 * u ∧
      |inner ℝ (Layer.perp (T'.pl.xiN 0 u)) (T'.nodeRel 1 u)| ≤
        (8 / 7 * ΩB * (4 / g.r₀ * K * ρn ^ 2 + U) * τ + 4 / g.r₀ * K * ρn ^ 2 + U) * u ∧
      ‖T'.nodeRel 1 u‖ ≤ (4 / g.r₀ * K * ρn ^ 2 * u + U * u) +
        (8 / 7 * ΩB * (4 / g.r₀ * K * ρn ^ 2 + U) * τ + 4 / g.r₀ * K * ρn ^ 2 + U) * u ∧
      ‖T'.xcDot u‖ ≤ 8 / 7 * ΩB * (U * u) + U ∧
      ‖T'.xc u‖ ≤ (8 / 7 * ΩB * U * τ + U) * u ∧ T'.dTot 0 u ≤ (8 / 7 * ΩB * U * τ + U) * u := by
  have hρc : ρc ≤ g.r₀ / 2 := by linarith
  have hr := g.r₀_pos
  have ht0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact hB'.t_zero
  have ht1 : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; exact hB'.t_zero
  have hxiN : ∀ u, T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := fun u ↦ by
    simp [Tower.TowerData.xiN]
  have hcw0 : ∀ u, T'.cwt 0 u = 1 := fun u ↦ by simp [TowerData.cwt]
  have hdRel : ∀ u, T'.nodeRel 1 u = T'.node 1 u - T'.xc u := fun u ↦ rfl
  have h4 : 0 ≤ 4 / g.r₀ := by positivity
  have hA : 0 ≤ 8 / 7 * ΩB := mul_nonneg (by norm_num) hΩB
  have hε : 0 ≤ 4 / g.r₀ * K * ρn ^ 2 := mul_nonneg (mul_nonneg h4 hK) (sq_nonneg _)
  have hxcD : ∀ u ∈ Icc 0 τ, HasDerivWithinAt T'.xc (T'.xcDot u) (Icc 0 τ) u :=
    base_alongRun_ring_s_tr_5_aux_xcDot T' 0 τ hkin
  have hxcDotEq : ∀ u ∈ Icc 0 τ, T'.xcDot u = T'.pl.uL 0 u 0 + T'.cwt 1 u • T'.pl.uL 1 u 0 := by
    intro u hu
    have huniq : UniqueDiffWithinAt ℝ (Icc 0 τ) u := uniqueDiffOn_Icc hτ u hu
    have e : T'.xcDot u =
        ∑ m ∈ Finset.range (0 + 2),
          (if T'.pl.tIn m ≤ u then T'.cwt m u • T'.pl.uL m u 0 else 0) := by
      rw [← (hxcD u hu).derivWithin huniq, (hkin.centre u hu).derivWithin huniq]
    rw [e]
    simp [Finset.sum_range_succ, ht0, ht1, hu.1, hcw0]
  have hVlt : ∀ u ∈ Icc 0 τ, T'.Vlt 1 u (T'.nodeRel 1 u) =
      ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) + T'.pl.uL 0 u (T'.nodeRel 1 u) := by
    intro u hu
    have h1 : T'.Vlt 1 u (T'.nodeRel 1 u) = T'.vStS u (T'.nodeRel 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) := by
      simp [TowerData.Vlt]
    rw [h1, TowerData.vStS, (hst.2 u hu).1]
    congr 2
    simp [TowerData.nodeRel]
  have hnodeD : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (T'.node 1)
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) + T'.pl.uL 0 u (T'.nodeRel 1 u))
        (Icc 0 τ) u := by
    intro u hu
    have h := hkin.nodes 1 le_rfl u (by rw [ht1]; exact hu) hu.1
    rw [ht1, hVlt u hu] at h
    exact h
  have hdD : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (T'.nodeRel 1)
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u)
        (Icc 0 τ) u :=
    fun u hu ↦ (hnodeD u hu).sub (hxcD u hu)
  have hψc : ContinuousOn T'.pl.ψ (Icc 0 τ) := fun u hu ↦ (hψ u hu).1.continuousWithinAt
  obtain ⟨hc0, hcD⟩ := base_stepFacts_ring_s_pot_4_aux_basePhaseOff T' τ hψc hkin.centre_cont
  have hsite : ∀ u ∈ Icc 0 τ, inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.pl.uL 0 u 0) = 0 ∧
      ‖T'.pl.uL 0 u 0‖ ≤ 8 / 7 * ΩB * |T'.basePhaseOff u| := by
    intro u hu
    have h := base_alongRun_ring_s_unq_3_aux_layer0_at T' Cg b hB' u hu.1 (T'.xc u)
      ((hxc u hu).trans hρcℓ) ((hxc u hu).trans hρcr8)
    rw [sub_self, inner_zero_right, zero_add, hxiN] at h
    exact ⟨h.1,
        h.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hOm u hu) (by norm_num)) (abs_nonneg _))⟩
  have hnode : ∀ u ∈ Icc 0 τ,
      inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.pl.uL 0 u (T'.nodeRel 1 u)) = 0 ∧
      ‖T'.pl.uL 0 u (T'.nodeRel 1 u)‖ ≤
        8 / 7 * ΩB * |inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) +
          T'.basePhaseOff u| := by
    intro u hu
    have h := base_alongRun_ring_s_unq_3_aux_layer0_at T' Cg b hB' u hu.1 (T'.node 1 u)
      ((hn1 u hu).trans hρ1) ((hn1 u hu).trans hρ1r)
    rw [hxiN, ← hdRel] at h
    exact ⟨h.1,
        h.2.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hOm u hu) (by norm_num)) (abs_nonneg _))⟩
  have hxcDot : ∀ u ∈ Icc 0 τ, ‖T'.xcDot u‖ ≤ 8 / 7 * ΩB * |T'.basePhaseOff u| + U ∧
      |inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u)| ≤ U := by
    intro u hu
    obtain ⟨hs1, hs2⟩ := hsite u hu
    rw [hxcDotEq u hu]
    refine ⟨(norm_add_le _ _).trans (add_le_add hs2 (hu1 u hu)), ?_⟩
    rw [hxiN, inner_add_right, hs1, zero_add]
    exact (base_alongRun_ring_s_for_2_aux_abs_inner_frameE2_le _ _).trans (hu1 u hu)
  have hP : ∀ u ∈ Icc 0 τ, HasDerivWithinAt
      (fun u ↦ inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)
      (inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
        (deriv T'.pl.ψ u) • Frame.rotJ (T'.node 1 u - T'.xc u))) (Icc 0 τ) u ∧
      |inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
        (deriv T'.pl.ψ u) • Frame.rotJ (T'.node 1 u - T'.xc u))| ≤ 4 / g.r₀ * K * ρn ^ 2 := by
    intro u hu
    have hxcs : ‖T'.xc u‖ ≤ g.r₀ / 2 := (hxc u hu).trans hρc
    have hzs : ‖T'.node 1 u - T'.xc u‖ ≤ g.R₀ / 2 := by grind
    have hc : HasDerivWithinAt T'.basePhaseOff (inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.xcDot u))
        (Icc 0 τ) u := by
      grind
    have h := base_alongRun_ring_s_tr_5_aux_phase_rate g η hη T'.pl.ψ T'.basePhaseOff T'.xc
        (T'.node 1) (Icc 0 τ) u
      (T'.xcDot u) (T'.pl.uL 0 u (T'.nodeRel 1 u)) (hψ u hu).1 (hxcD u hu) (hnodeD u hu) hc
        (hnode u hu).1 hxcs hzs
    refine ⟨h.1, h.2.trans ?_⟩
    have hd2 : ‖T'.node 1 u - T'.xc u‖ ^ 2 ≤ ρn ^ 2 := by
      have h := hnR u hu; rw [hdRel] at h
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hψ u hu).2 h4) hd2 (by positivity)
        (mul_nonneg h4 hK)
  have hQ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt
      (fun u ↦ inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u))) (T'.nodeRel 1 u))
      (inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
          T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u))) (Icc 0 τ) u ∧
      |inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
          T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u))| ≤
        8 / 7 * ΩB * (|inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) +
          T'.basePhaseOff u| +
          |T'.basePhaseOff u|) + 4 / g.r₀ * K * ρn ^ 2 + U := by
    intro u hu
    refine ⟨base_alongRun_ring_s_for_2_aux_normal_coord_deriv T'.pl.ψ (T'.nodeRel 1) τ
        (deriv T'.pl.ψ)
      (fun u ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u)
      (fun u hu ↦ (hψ u hu).1) hdD u hu, ?_⟩
    have hxcs : ‖T'.xc u‖ ≤ g.r₀ / 2 := (hxc u hu).trans hρc
    have hds : ‖T'.nodeRel 1 u‖ ≤ g.R₀ / 2 := by
      linarith [hnR u hu, hxc u hu, norm_nonneg (T'.xc u)]
    have hcore := (base_alongRun_ring_s_tr_5_aux_vst_core g η hη T'.xc T'.pl.ψ u
      hxcs (T'.nodeRel 1 u) hds).2
    have e : T'.xc u + T'.nodeRel 1 u = T'.node 1 u := by rw [hdRel]; abel
    rw [e] at hcore
    have hcore' : ‖ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
        deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)‖ ≤
        4 / g.r₀ * K * ρn ^ 2 :=
      hcore.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hψ u hu).2 h4)
        (pow_le_pow_left₀ (norm_nonneg _) (hnR u hu) 2) (by positivity) (mul_nonneg h4 hK))
    have hsplit : (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u) =
        (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)) +
          T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u := by abel
    rw [hsplit]
    calc |inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
          ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
            deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)) +
            T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u)|
        ≤ ‖(ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)) +
            T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u‖ :=
              base_alongRun_ring_s_for_2_aux_abs_inner_perp_le _ _
      _ ≤ ‖ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)‖ +
            ‖T'.pl.uL 0 u (T'.nodeRel 1 u)‖ + ‖T'.xcDot u‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 4 / g.r₀ * K * ρn ^ 2 +
            8 / 7 * ΩB * |inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) +
              T'.basePhaseOff u| +
            (8 / 7 * ΩB * |T'.basePhaseOff u| + U) :=
          add_le_add (add_le_add hcore' (hnode u hu).2) (hxcDot u hu).1
      _ = 8 / 7 * ΩB * (|inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) +
          T'.basePhaseOff u| +
            |T'.basePhaseOff u|) + 4 / g.r₀ * K * ρn ^ 2 + U := by ring
  have hd0 : T'.nodeRel 1 0 = 0 := by
    have h := hkin.insert 1 le_rfl le_rfl (by rw [ht1]; exact hτ.le)
    rw [ht1] at h
    rw [hdRel, h, sub_self]
  have hP0 : inner ℝ (Layer.frameE2 (T'.pl.ψ 0)) (T'.node 1 0 - T'.xc 0) +
      T'.basePhaseOff 0 = 0 := by
    rw [← hdRel, hd0, inner_zero_right, zero_add, hc0]
  have hQ0 : inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ 0))) (T'.nodeRel 1 0) = 0 := by
    rw [hd0, inner_zero_right]
  have hmain := base_alongRun_ring_s_for_2_aux_coupled_bound
    (fun u ↦ inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)
    (fun u ↦ inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u))) (T'.nodeRel 1 u))
    T'.basePhaseOff
    (fun u ↦ inner ℝ (Layer.frameE2 (T'.pl.ψ u))
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) -
      (deriv T'.pl.ψ u) • Frame.rotJ (T'.node 1 u - T'.xc u)))
    (fun u ↦ inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
      ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.node 1 u) +
        T'.pl.uL 0 u (T'.nodeRel 1 u) - T'.xcDot u) -
        deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 1 u)))
    (fun u ↦ inner ℝ (T'.pl.xiN 0 u) (T'.xcDot u))
    τ (8 / 7 * ΩB) (4 / g.r₀ * K * ρn ^ 2) U hA hε hU
    (fun u hu ↦ (hP u hu).1) (fun u hu ↦ (hQ u hu).1) hcD hP0 hQ0 hc0
    (fun u hu ↦ (hxcDot u hu).2) (fun u hu ↦ (hP u hu).2) (fun u hu ↦ (hQ u hu).2)
  have hvB : ∀ s ∈ Icc 0 τ, ‖T'.xcDot s‖ ≤ 8 / 7 * ΩB * (U * s) + U := fun s hs ↦
    (hxcDot s hs).1.trans (add_le_add (mul_le_mul_of_nonneg_left (hmain s hs).1 hA) le_rfl)
  have hvB' : ∀ s ∈ Icc 0 τ, ‖T'.xcDot s‖ ≤ 8 / 7 * ΩB * U * τ + U := by
    intro s hs
    have h : 8 / 7 * ΩB * (U * s) ≤ 8 / 7 * ΩB * (U * τ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.2 hU) hA
    linarith [hvB s hs]
  intro u hu
  obtain ⟨h1, h2, h3⟩ := hmain u hu
  have hxcB : ‖T'.xc u‖ ≤ (8 / 7 * ΩB * U * τ + U) * u :=
    base_alongRun_ring_s_ba_2_aux_pathBound T'.xc T'.xcDot τ _ hxcD hB'.xc_zero hvB' u hu
  have hdT : T'.dTot 0 u ≤ (8 / 7 * ΩB * U * τ + U) * u := by
    have hb : ∀ x ∈ Set.uIoc (0 : ℝ) u, ‖(fun r ↦ ‖T'.xcDot r‖) x‖ ≤ 8 / 7 * ΩB * U * τ + U :=
      fun x hx ↦ by
      rw [uIoc_of_le hu.1] at hx
      rw [norm_norm]; exact hvB' x ⟨hx.1.le, hx.2.trans hu.2⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at h
    exact (le_abs_self _).trans h
  have hpc : |inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.nodeRel 1 u)| ≤
      4 / g.r₀ * K * ρn ^ 2 * u + U * u := by
    have e : inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.nodeRel 1 u) =
        (inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u) -
          T'.basePhaseOff u := by
      grind
    rw [e, abs_le]
    constructor <;>
        linarith [le_abs_self (inner ℝ (Layer.frameE2 (T'.pl.ψ u))
          (T'.node 1 u - T'.xc u) + T'.basePhaseOff u),
      neg_abs_le (inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u),
      le_abs_self (T'.basePhaseOff u), neg_abs_le (T'.basePhaseOff u), h1, h2]
  have hnB := (base_alongRun_ring_s_for_2_aux_norm_le_frame (T'.pl.ψ u) (T'.nodeRel 1 u)).trans
      (add_le_add hpc h3)
  refine ⟨h1, ?_, ?_, hnB, ?_, hxcB, hdT⟩
  · rw [hxiN]; exact h2
  · rw [hxiN]; exact h3
  · exact (hvB u hu)

/-- Bounds on `|μ|`, the buoyancy error and the base phase at node 1 on `[0, τ]` pass to every
shorter horizon `s ≤ τ`. -/
theorem base_alongRun_ring_s_for_2_aux_subhorizon {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (τ : ℝ)
    (htIn : T'.pl.tIn 1 = 0) (hkin : T'.NodeKinematics 0 τ)
    (M Mκ Mφ : ℝ) (hM : 0 ≤ M)
    (hμ : ∀ u ∈ Icc 0 τ, |(T'.nbg 1 τ).mu u| ≤ M)
    (hκC : ∀ u ∈ Icc 0 τ, |(T'.nbg 1 τ).kappaC u / κc - 1| ≤ Mκ)
    (hφ : ∀ u ∈ Icc 0 τ, |T'.pl.base.N0 *
      (inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)| ≤ Mφ) :
    ∀ s ∈ Icc 0 τ, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).mu u| ≤ M ∧ |(T'.nbg 1 s).kappaC u / κc - 1| ≤ Mκ ∧
      |T'.pl.base.N0 * (inner ℝ (T'.pl.xiN 0 u) (T'.node 1 u - T'.xc u) + T'.basePhaseOff u)| ≤
          Mφ := by
  have hnode : ∀ t' ∈ Icc (T'.pl.tIn 1) τ,
      HasDerivWithinAt (T'.node 1) (T'.Vlt 1 t' (T'.nodeRel 1 t')) (Icc (T'.pl.tIn 1) τ) t' :=
    fun t' ht' ↦ hkin.nodes 1 le_rfl t' ht' (htIn.symm.le.trans ht'.1)
  intro s hs u hu
  have huτ : u ∈ Icc 0 τ := ⟨hu.1, hu.2.trans hs.2⟩
  have hκeq : (T'.nbg 1 s).kappaC u = (T'.nbg 1 τ).kappaC u :=
    base_drive_ring_s_asm_1_aux_kappaC_clamp T' 1 (by rw [htIn]; exact hu) hs.2
  refine ⟨?_, by rw [hκeq]; exact hκC u huτ, hφ u huτ⟩
  rcases lt_or_eq_of_le hs.1 with hs0 | hs0
  · rw [(base_alongRun_ring_s_ba_2_aux_clamps T' htIn hs0 hs.2 hnode u hu).1]
    exact hμ u huτ
  · subst hs0
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    subst hu0
    have hcl : ∀ t : ℝ, max (min t 0) (T'.pl.tIn 1) = 0 := fun t ↦ by grind
    have hV0 : derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) 0) 0 = 0 := by
      rw [htIn, Set.Icc_self]
      apply derivWithin_zero_of_not_accPt
      rw [accPt_iff_nhds]
      intro h
      obtain ⟨y, hy, hne⟩ := h Set.univ Filter.univ_mem
      exact hne (Set.mem_singleton_iff.mp hy.2)
    have hX : (T'.nbg 1 0).xc = fun _ ↦ T'.node 1 0 := by
      funext t
      change T'.node 1 (max (min t 0) (T'.pl.tIn 1)) + (t - max (min t 0) (T'.pl.tIn 1)) •
        derivWithin (T'.node 1) (Icc (T'.pl.tIn 1) 0) (max (min t 0) (T'.pl.tIn 1)) = T'.node 1 0
      rw [hcl t, hV0, smul_zero, add_zero]
    have hmu0 : (T'.nbg 1 0).mu 0 = 0 := by
      change (nodeVel (T'.nbg 1 0).xc 0) 1 / g.rc (T'.nbg 1 0).xc 0 = 0
      rw [hX]
      simp [nodeVel]
    rw [hmu0, abs_zero]; exact hM

/-- `C²` package for the background of layer 1: on the ball of radius `r` around the centre, `Vlt 1`
is twice differentiable with `‖D Vlt‖ ≤ 4 P²` and `‖D² Vlt‖ ≤ 8 P³`, when node 1 stays within
`r`. -/
theorem base_alongRun_ring_s_pot_0_aux_C2pack {g : RingGeom} {κc : ℝ} {Pr : Profiles} (Cg : ℝ → ℝ)
    (T' : TowerData g κc Pr) (τ : ℝ)
    (htIn : T'.pl.tIn 1 = 0) (hpde : T'.StagePDEAtRing Cg 1 τ)
    (r : ℝ) (hr0 : 0 ≤ r) (hr1 : 2 * r < 2) (hr2 : 2 * r < g.r₀ / 4)
    (hnR : ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 1 u‖ ≤ r) :
    ∀ u ∈ Icc 0 τ, ∀ x ∈ Metric.closedBall (0 : R2) r,
      DifferentiableAt ℝ (T'.Vlt 1 u) x ∧ DifferentiableAt ℝ (fderiv ℝ (T'.Vlt 1 u)) x ∧
      ‖fderiv ℝ (T'.Vlt 1 u) x‖ ≤ 4 * T'.gaugeL Cg 1 ^ 2 ∧ ‖fderiv ℝ (fderiv ℝ (T'.Vlt 1 u)) x‖ ≤
        8 * T'.gaugeL Cg 1 ^ 3 := by
  obtain ⟨R, _, _, Kc, hRH, _, ε, _, _⟩ := hpde
  have hP : Kc.P ≤ T'.gaugeL Cg 1 := hRH.gauge.P
  have hP0 : 0 ≤ Kc.P := zero_le_one.trans Kc.P_one
  have hr : ∀ u ∈ Icc (T'.pl.tIn 1) τ, ∀ x ∈ Metric.closedBall (0 : R2) r,
      ‖x - T'.nodeRel 1 u‖ < 2 ∧ x - T'.nodeRel 1 u ∈ Ring3D.halfPlane (3 * g.r₀ / 4) := by
    intro u hu x hx
    rw [htIn] at hu
    have hx' : ‖x‖ ≤ r := by rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hd : ‖x - T'.nodeRel 1 u‖ ≤ 2 * r := (norm_sub_le _ _).trans (by linarith [hnR u hu])
    refine ⟨lt_of_le_of_lt hd hr1, ?_⟩
    change -(3 * g.r₀ / 4) < (x - T'.nodeRel 1 u) 1
    have h1 : |(x - T'.nodeRel 1 u) 1| ≤ ‖x - T'.nodeRel 1 u‖ := by
      rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le _ 1
    have h2 := neg_abs_le ((x - T'.nodeRel 1 u) 1)
    linarith
  intro u hu
  have hu' : u ∈ Icc (T'.pl.tIn 1) τ := by rw [htIn]; exact hu
  exact olderBackground_C2_near_site_aux_C2 T' 1 τ hRH (P := T'.gaugeL Cg 1) hP hP0
      (r := r) hr u hu'

/-- With the base conditions and the base initial state the level scale of stage 0 is 1. -/
theorem base_alongRun_ring_s_pot_0_aux_levelScale1 {g : RingGeom} {Pr : Profiles} (Cg : ℝ → ℝ)
    (b : RingBaseParams g)
    (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (hms : 0 < T'.pl.manStart 1) (hψ : 0 < T'.pl.psi0 1)
    (hinit : T'.pl.zOf 0 0 = rsInit (T'.pl.psi0 1) 0 (T'.pl.growth 1 (T'.pl.manStart 1))
      (Real.tanh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) *
        T'.pl.growth 1 (T'.pl.manStart 1))) :
    T'.pl.levelScale 0 = 1 := by
  obtain ⟨hGms, hWms⟩ := hB'.free_growth (T'.pl.manStart 1) ⟨hms.le, le_rfl⟩
  have hσ₀pos : 0 < Real.sqrt (b.kapC * T'.pl.base.A0) :=
    Real.sqrt_pos.2 (by rw [hB'.normalisation]; norm_num)
  have hV : (T'.pl.zOf 0 0) 3 =
      T'.pl.psi0 1 * T'.pl.levelScale 0 * T'.pl.whatD 1 (T'.pl.ofSlow 0 0) := rfl
  rw [hinit, show T'.pl.ofSlow 0 0 =
      T'.pl.manStart 1 by unfold Tower.TowerData.ofSlow; simp, hWms] at hV
  simp only [rsInit, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at hV
  rw [hGms, Real.tanh_eq_sinh_div_cosh, div_mul_cancel₀ _ (Real.cosh_pos _).ne'] at hV
  have hsinh : 0 < Real.sinh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1) :=
    Real.sinh_pos_iff.2 (mul_pos hσ₀pos hms)
  have := mul_left_cancel₀ hψ.ne'
    (show T'.pl.psi0 1 * (T'.pl.levelScale 0 *
      Real.sinh (Real.sqrt (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)) =
      T'.pl.psi0 1 *
        (1 * Real.sinh (Real.sqrt
          (b.kapC * T'.pl.base.A0) * T'.pl.manStart 1)) by rw [← mul_assoc, ← hV]; ring)
  exact mul_right_cancel₀ hsinh.ne' this

/-- With `|μ| ≤ M` the accumulated stretching at node 1 obeys `|∫μ| ≤ M u` for every shorter
horizon. -/
theorem base_alongRun_ring_s_for_2_aux_subhorizon_imu {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (τ : ℝ)
    (htIn : T'.pl.tIn 1 = 0) (hkin : T'.NodeKinematics 0 τ) (M : ℝ)
    (hμ : ∀ u ∈ Icc 0 τ, |(T'.nbg 1 τ).mu u| ≤ M) :
    ∀ s ∈ Icc 0 τ, ∀ u ∈ Icc 0 s, |(T'.nbg 1 s).imu u| ≤ M * u := by
  have hnode : ∀ t' ∈ Icc (T'.pl.tIn 1) τ,
      HasDerivWithinAt (T'.node 1) (T'.Vlt 1 t' (T'.nodeRel 1 t')) (Icc (T'.pl.tIn 1) τ) t' :=
    fun t' ht' ↦ hkin.nodes 1 le_rfl t' ht' (htIn.symm.le.trans ht'.1)
  intro s hs u hu
  change |∫ r in (T'.nbg 1 s).tIn..u, (T'.nbg 1 s).mu r| ≤ M * u
  have ht : (T'.nbg 1 s).tIn = T'.pl.tIn 1 := rfl
  rw [ht, htIn]
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · subst hu0
    simp [intervalIntegral.integral_same]
  · have hs0 : 0 < s := hu0.trans_le hu.2
    have hb : ∀ x ∈ Set.uIoc (0 : ℝ) u, ‖(T'.nbg 1 s).mu x‖ ≤ M := fun x hx ↦ by
      rw [uIoc_of_le hu.1] at hx
      rw [Real.norm_eq_abs, (base_alongRun_ring_s_ba_2_aux_clamps T' htIn hs0 hs.2 hnode x
          ⟨hx.1.le, hx.2.trans hu.2⟩).1]
      exact hμ x ⟨hx.1.le, hx.2.trans (hu.2.trans hs.2)⟩
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hu.1] at h
    exact h

/-- Drift of the base node: its offset from the centre grows at most like
`(2·4/r₀ K ρ₀² + U + V) u`, and it stays within `ρ_c` plus that. -/
theorem base_alongRun_ring_s_for_2_aux_geom0 {g : RingGeom} {Pr : Profiles} (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (τ : ℝ) (hτ : 0 < τ)
    (hkin : T'.NodeKinematics 0 τ) (hst : T'.SteerAlongRun η τ)
    (K U V ρc ρ0 : ℝ) (hK : 0 ≤ K) (hρc0 : 0 ≤ ρc)
    (hρcℓ : ρc ≤ b.ell0 / 4) (hρcr8 : ρc ≤ g.r₀ / 8) (hρc0n : ρc + ρ0 ≤ g.R₀ / 2)
    (hψ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt T'.pl.ψ (deriv T'.pl.ψ u) (Icc 0 τ) u ∧
      |deriv T'.pl.ψ u| ≤ K)
    (hu1 : ∀ u ∈ Icc 0 τ, ‖T'.cwt 1 u • T'.pl.uL 1 u 0‖ ≤ U) (hV' : ∀ u ∈ Icc 0 τ, ‖T'.xcDot u‖ ≤ V)
    (hxc : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc) (hn0 : ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 0 u‖ ≤ ρ0) :
    ∀ u ∈ Icc 0 τ, ‖T'.nodeRel 0 u‖ ≤ (2 * (4 / g.r₀ * K * ρ0 ^ 2) + U + V) * u ∧
      ‖T'.node 0 u‖ ≤ ρc + (2 * (4 / g.r₀ * K * ρ0 ^ 2) + U + V) * u := by
  have hρc : ρc ≤ g.r₀ / 2 := by linarith
  have hr := g.r₀_pos
  have ht0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact hB'.t_zero
  have ht1 : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; exact hB'.t_zero
  have hxiN : ∀ u, T'.pl.xiN 0 u = Layer.frameE2 (T'.pl.ψ u) := fun u ↦ by
    simp [Tower.TowerData.xiN]
  have hcw0 : ∀ u, T'.cwt 0 u = 1 := fun u ↦ by simp [TowerData.cwt]
  have hdRel : ∀ u, T'.nodeRel 0 u = T'.node 0 u - T'.xc u := fun u ↦ rfl
  have h4 : 0 ≤ 4 / g.r₀ := by positivity
  have hxcD : ∀ u ∈ Icc 0 τ, HasDerivWithinAt T'.xc (T'.xcDot u) (Icc 0 τ) u :=
    base_alongRun_ring_s_tr_5_aux_xcDot T' 0 τ hkin
  have hxcDotEq : ∀ u ∈ Icc 0 τ, T'.xcDot u = T'.pl.uL 0 u 0 + T'.cwt 1 u • T'.pl.uL 1 u 0 := by
    intro u hu
    have huniq : UniqueDiffWithinAt ℝ (Icc 0 τ) u := uniqueDiffOn_Icc hτ u hu
    have e : T'.xcDot u =
        ∑ m ∈ Finset.range (0 + 2),
          (if T'.pl.tIn m ≤ u then T'.cwt m u • T'.pl.uL m u 0 else 0) := by
      rw [← (hxcD u hu).derivWithin huniq, (hkin.centre u hu).derivWithin huniq]
    rw [e]
    simp [Finset.sum_range_succ, ht0, ht1, hu.1, hcw0]
  have hVlt0 : ∀ u ∈ Icc 0 τ, T'.Vlt 0 u (T'.nodeRel 0 u) =
      ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) := by
    intro u hu
    have h1 : T'.Vlt 0 u (T'.nodeRel 0 u) = T'.vStS u (T'.nodeRel 0 u) := by simp [TowerData.Vlt]
    rw [h1, TowerData.vStS, (hst.2 u hu).1]
  have hdD : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (T'.nodeRel 0)
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u)
        (Icc 0 τ) u := by
    intro u hu
    have h := hkin.nodes 0 (Nat.zero_le _) u (by rw [ht0]; exact hu) hu.1
    rw [ht0, hVlt0 u hu] at h
    exact h.sub (hxcD u hu)
  have hsite : ∀ u ∈ Icc 0 τ, |inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.xcDot u)| ≤ U := by
    intro u hu
    have h := base_alongRun_ring_s_unq_3_aux_layer0_at T' Cg b hB' u hu.1 (T'.xc u)
      ((hxc u hu).trans hρcℓ) ((hxc u hu).trans hρcr8)
    rw [sub_self, hxiN] at h
    rw [hxcDotEq u hu, inner_add_right, h.1, zero_add]
    exact (base_alongRun_ring_s_for_2_aux_abs_inner_frameE2_le _ _).trans (hu1 u hu)
  have hcore : ∀ u ∈ Icc 0 τ,
      ‖ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) -
        deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u)‖ ≤
        4 / g.r₀ * K * ρ0 ^ 2 := by
    intro u hu
    have hxcs : ‖T'.xc u‖ ≤ g.r₀ / 2 := (hxc u hu).trans hρc
    have hds : ‖T'.nodeRel 0 u‖ ≤ g.R₀ / 2 := by
      linarith [hn0 u hu, hxc u hu, norm_nonneg (T'.xc u)]
    have h := (base_alongRun_ring_s_tr_5_aux_vst_core g η hη T'.xc T'.pl.ψ u
      hxcs (T'.nodeRel 0 u) hds).2
    exact h.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hψ u hu).2 h4)
      (pow_le_pow_left₀ (norm_nonneg _) (hn0 u hu) 2) (by positivity) (mul_nonneg h4 hK))
  have hsplit :
      ∀ u, (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u) -
        deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u) =
      (ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) -
        deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u)) -
        T'.xcDot u := fun u ↦ by abel
  have hP : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦
      inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.nodeRel 0 u))
      (inner ℝ (Layer.frameE2 (T'.pl.ψ u))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u))) (Icc 0 τ) u ∧
      |inner ℝ (Layer.frameE2 (T'.pl.ψ u))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u))| ≤ 4 / g.r₀ * K * ρ0 ^ 2 + U := by
    intro u hu
    refine ⟨base_alongRun_ring_s_for_2_aux_front_coord_deriv T'.pl.ψ (T'.nodeRel 0) τ
        (deriv T'.pl.ψ)
      (fun u ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u)
      (fun u hu ↦ (hψ u hu).1) hdD u hu, ?_⟩
    rw [hsplit u, inner_sub_right]
    have ha :=
      abs_le.mp
          ((base_alongRun_ring_s_for_2_aux_abs_inner_frameE2_le (T'.pl.ψ u) _).trans (hcore u hu))
    have hb := abs_le.mp (hsite u hu)
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hQ : ∀ u ∈ Icc 0 τ, HasDerivWithinAt (fun u ↦
      inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u))) (T'.nodeRel 0 u))
      (inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u))) (Icc 0 τ) u ∧
      |inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u)))
        ((ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u) -
          deriv T'.pl.ψ u • Frame.rotJ (T'.nodeRel 0 u))| ≤ 4 / g.r₀ * K * ρ0 ^ 2 + V := by
    intro u hu
    refine ⟨base_alongRun_ring_s_for_2_aux_normal_coord_deriv T'.pl.ψ (T'.nodeRel 0) τ
        (deriv T'.pl.ψ)
      (fun u ↦ ReducedSystem.vSt g η T'.xc T'.pl.ψ u (T'.xc u + T'.nodeRel 0 u) - T'.xcDot u)
      (fun u hu ↦ (hψ u hu).1) hdD u hu, ?_⟩
    rw [hsplit u, inner_sub_right]
    have ha :=
      abs_le.mp
          ((base_alongRun_ring_s_for_2_aux_abs_inner_perp_le (T'.pl.ψ u) _).trans (hcore u hu))
    have hb :=
      abs_le.mp ((base_alongRun_ring_s_for_2_aux_abs_inner_perp_le (T'.pl.ψ u) _).trans (hV' u hu))
    exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
  have hd0 : T'.nodeRel 0 0 = 0 := by rw [hdRel, hB'.node_zero, hB'.xc_zero, sub_self]
  have hPB := base_alongRun_ring_s_tr_5_aux_lin_bound (fun u ↦
      inner ℝ (Layer.frameE2 (T'.pl.ψ u)) (T'.nodeRel 0 u)) _ τ (4 / g.r₀ * K * ρ0 ^ 2 + U)
      (fun u hu ↦ (hP u hu).1) (fun u hu ↦ (hP u hu).2)
      (by show inner ℝ (Layer.frameE2 (T'.pl.ψ 0)) (T'.nodeRel 0 0) = 0; rw [hd0, inner_zero_right])
  have hQB := base_alongRun_ring_s_tr_5_aux_lin_bound (fun u ↦
      inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ u))) (T'.nodeRel 0 u)) _ τ (4 / g.r₀ *
        K * ρ0 ^ 2 + V)
      (fun u hu ↦ (hQ u hu).1) (fun u hu ↦ (hQ u hu).2)
      (by show inner ℝ (Layer.perp (Layer.frameE2 (T'.pl.ψ 0))) (T'.nodeRel 0 0) =
           0; rw [hd0, inner_zero_right])
  intro u hu
  have h1 := hPB u hu
  have h2 := hQB u hu
  have hd : ‖T'.nodeRel 0 u‖ ≤ (2 * (4 / g.r₀ * K * ρ0 ^ 2) + U + V) * u := by
    have h := (base_alongRun_ring_s_for_2_aux_norm_le_frame (T'.pl.ψ u) (T'.nodeRel 0 u)).trans
        (add_le_add h1 h2)
    linarith
  refine ⟨hd, ?_⟩
  have e : T'.node 0 u = T'.xc u + T'.nodeRel 0 u := by rw [hdRel]; abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (hxc u hu) hd)

/-- Identities for the centre on the base run: `ẋ_c = u₀(0) + w₁ u₁(0)`, the background of layer 1
at the centre is the base velocity, which is orthogonal to `ξ₀` and at most
`8/7 |Ω₀| |basePhaseOff|`, and `w₁ ∈ [0, 1]`. -/
theorem base_alongRun_ring_s_for_2_aux_centre_ids {g : RingGeom} {Pr : Profiles} (η : ℝ → ℝ)
    (hη : ReducedSystem.SteerCutoff η) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b)
    (τ : ℝ) (hτ : 0 < τ)
    (hkin : T'.NodeKinematics 0 τ) (hst : T'.SteerAlongRun η τ) (ρc : ℝ) (hρc : ρc ≤ g.r₀ / 2)
    (hρcℓ : ρc ≤ b.ell0 / 4) (hρcr8 : ρc ≤ g.r₀ / 8) (hxc : ∀ u ∈ Icc 0 τ, ‖T'.xc u‖ ≤ ρc) :
    ∀ u ∈ Icc 0 τ, T'.xcDot u = T'.pl.uL 0 u 0 + T'.cwt 1 u • T'.pl.uL 1 u 0 ∧
    T'.Vlt 1 u 0 = T'.pl.uL 0 u 0 ∧
      inner ℝ (T'.pl.xiN 0 u) (T'.pl.uL 0 u 0) = 0 ∧
      ‖T'.pl.uL 0 u 0‖ ≤ 8 / 7 * |T'.pl.Om0 u| * |T'.basePhaseOff u| ∧
      0 ≤ T'.cwt 1 u ∧ T'.cwt 1 u ≤ 1 := by
  have ht0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact hB'.t_zero
  have ht1 : T'.pl.tIn 1 = 0 := by change T'.pl.t (1 - 1) = 0; exact hB'.t_zero
  have hcw0 : ∀ u, T'.cwt 0 u = 1 := fun u ↦ by simp [TowerData.cwt]
  intro u hu
  have hxcD := base_alongRun_ring_s_tr_5_aux_xcDot T' 0 τ hkin u hu
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 τ) u := uniqueDiffOn_Icc hτ u hu
  have e : T'.xcDot u =
      ∑ m ∈ Finset.range (0 + 2), (if T'.pl.tIn m ≤ u then T'.cwt m u • T'.pl.uL m u 0 else 0) := by
    rw [← hxcD.derivWithin huniq, (hkin.centre u hu).derivWithin huniq]
  have hxcEq : T'.xcDot u = T'.pl.uL 0 u 0 + T'.cwt 1 u • T'.pl.uL 1 u 0 := by
    rw [e]
    simp [Finset.sum_range_succ, ht0, ht1, hu.1, hcw0]
  have hV : T'.Vlt 1 u 0 = T'.pl.uL 0 u 0 := by
    have h1 : T'.Vlt 1 u 0 = T'.vStS u 0 + T'.pl.uL 0 u 0 := by simp [TowerData.Vlt]
    have h2 : T'.vStS u 0 = 0 := by
      unfold TowerData.vStS
      rw [add_zero, (hst.2 u hu).1]
      exact (ReducedSystem.vSt_eq_rotation_near_node g η hη T'.xc T'.pl.ψ u
          ((hxc u hu).trans hρc)).2.1
    rw [h1, h2, zero_add]
  have h := base_alongRun_ring_s_unq_3_aux_layer0_at T' Cg b hB' u hu.1 (T'.xc u)
    ((hxc u hu).trans hρcℓ) ((hxc u hu).trans hρcr8)
  rw [sub_self, inner_zero_right, zero_add] at h
  have hc := T'.cwt_mem_Icc 1 u
  exact ⟨hxcEq, hV, h.1, h.2, hc.1, hc.2⟩

/-- During the free window, with `ψ' = 0`, the base node stays at the origin and its offset is
`-x_c`. -/
theorem base_alongRun_ring_s_for_2_aux_fw_node0 {g : RingGeom} {Pr : Profiles}
    (η : ℝ → ℝ) (Cg : ℝ → ℝ)
    (b : RingBaseParams g) (T' : TowerData g b.kapC Pr) (hB' : T'.BaseOKRing Cg b) (τm : ℝ)
    (hkin : T'.NodeKinematics 0 τm) (hst : T'.SteerAlongRun η τm)
    (hdψ : ∀ s ∈ Icc 0 τm, deriv T'.pl.ψ s = 0) :
    ∀ s ∈ Icc 0 τm, T'.node 0 s = 0 ∧ T'.nodeRel 0 s = -T'.xc s := by
  have ht0 : T'.pl.tIn 0 = 0 := by change T'.pl.t (0 - 1) = 0; exact hB'.t_zero
  have hvSt : ∀ s ∈ Icc 0 τm, ∀ y, T'.vSt s y = 0 := by
    intro s hs y
    rw [(hst.2 s hs).1]
    change vOfPsi g (ReducedSystem.PsiSt g η T'.xc T'.pl.ψ s) y = 0
    have hP : ReducedSystem.PsiSt g η T'.xc T'.pl.ψ s = fun _ ↦ (0 : ℝ) := by
      funext z; unfold ReducedSystem.PsiSt; rw [hdψ s hs]; ring
    rw [hP]; exact base_growingFacts_along_ring_s_pot_7_aux_vOfPsi_zero g y
  have hVlt0 : ∀ s ∈ Icc 0 τm, T'.Vlt 0 s (T'.nodeRel 0 s) = 0 := by
    intro s hs
    unfold TowerData.Vlt TowerData.vStS
    simp only [Finset.range_zero, Finset.sum_empty, add_zero]
    exact hvSt s hs _
  have hnd : ∀ s ∈ Icc 0 τm, HasDerivWithinAt (T'.node 0) 0 (Icc 0 τm) s := by
    intro s hs
    have h := hkin.nodes 0 (Nat.zero_le _) s (by rw [ht0]; exact hs) hs.1
    rw [ht0, hVlt0 s hs] at h
    exact h
  have hfz := base_alongRun_ring_s_ba_2_aux_frozen (T'.node 0) τm hnd
  intro s hs
  have hn : T'.node 0 s = 0 := by rw [hfz s hs, hB'.node_zero]
  refine ⟨hn, ?_⟩
  change T'.node 0 s - T'.xc s = -T'.xc s
  rw [hn, zero_sub]

/-- Master numerical bound for `log N ≥ 10⁵`: `(log N)^20 10³⁰ ≤ N`, negative powers of `N` absorb
it, and lower powers of `log N` are below the 20th. -/
theorem base_alongRun_ring_s_tr_5_aux_num_master (N : ℝ) (hN : 0 < N)
    (hL5 : (1e5 : ℝ) ≤ Real.log N) :
    Real.log N ^ 20 * 1e30 ≤ N ∧ (∀ a : ℝ, a ≤ -1 → N ^ a * (Real.log N ^ 20 * 1e30) ≤ 1) ∧ 1 ≤ N ∧
      (∀ k : ℕ, k ≤ 20 → Real.log N ^ k ≤ Real.log N ^ 20) := by
  set L := Real.log N with hLdef
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL5
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hexp : Real.exp L = N := by rw [hLdef, Real.exp_log hN]
  have h40 : L ^ 40 / (Nat.factorial 40 : ℝ) ≤ N := by
    rw [← hexp]; exact Real.pow_div_factorial_le_exp L hL0 40
  have hL20 : (1e100 : ℝ) ≤ L ^ 20 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1e5) hL5 20
    norm_num at h ⊢; exact h
  have key : L ^ 20 * 1e30 ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by linarith
  refine ⟨key, fun a ha ↦ ?_, hN1, fun k hk ↦ pow_le_pow_right₀ hL1 hk⟩
  calc N ^ a * (L ^ 20 * 1e30) ≤ N ^ (-1 : ℝ) * N :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hN1 ha) key (by positivity)
          (Real.rpow_nonneg hN.le _)
    _ = 1 := by rw [Real.rpow_neg_one, inv_mul_cancel₀ hN.ne']

/-- Numerical facts for the base confinement radii: the radii `ρ`, `ρ_c`, `ρ_n` are ordered and
small, and all base sizes are below `log N₁`, for `log N₁ ≥ 10⁵`. -/
theorem base_alongRun_ring_s_tr_5_aux_num_n0 (N Gg Gv Gd Cnv ψ₀ Lf σ₀ N0 A0 r₀ R₀ ℓ₀ κ β : ℝ)
    (hβ : β = 1 / 80)
    (hN : 0 < N) (hL : (N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹) ^ 2 ≤ Real.log N)
    (hGg : 1 ≤ Gg) (hGgv : Gg ≤ Gv) (hGvd : Gv ≤ Gd) (hCl : 0 ≤ Cnv * Real.log N ^ Cnv)
    (hthin : N ^ (-1 + 2 * β) * Gd ≤ 1) (hSLd : Gd ≤ N ^ (β / 4))
    (hσ : σ₀ = Real.sqrt 1e5) (hκ : 0 < κ)
    (hψ0 : 0 < ψ₀) (hψ100 : ψ₀ ≤ 1 / 100) (hψL : ψ₀⁻¹ ≤ Real.log N)
    (hLf2 : 2 ≤ Lf) (hLfL : 80 * (Lf - 1) ≤ Real.log N)
    (hN0 : σ₀ / 2 ≤ N0) (hA0 : 1 ≤ A0) (hr₀ : 0 < r₀) (hR₀r : R₀ ≤ r₀ / 4) (hℓ₀ : 0 < ℓ₀)
    (hℓR : ℓ₀ ≤ R₀ / 4)
    (hcore : N ^ (-2 + 2 * β) * Gd ≤ min (ℓ₀ / 4) (R₀ / 2))
    (ρ T1 ρc ρn Cl aF U φF : ℝ)
    (hρ : ρ = N ^ (-2 + 2 * β) * Gd) (hT1 : T1 = (Lf + 4 / ψ₀) / σ₀)
    (hρc : ρc = ρ * min r₀ 1 / 16) (hρn : ρn = ρ * min r₀ 1 / 64)
    (hCldef : Cl = Cnv * Real.log N ^ Cnv)
    (haF : aF = 2 * (8 * N / ψ₀) * (8 * Gg ^ 3 * ρn ^ 2 + Cl * Gg * N ^ (-2 + β)) * T1)
    (hU : U = Cl * Gg * (N ^ (-2 + 2 * β) + N ^ β * (Real.sqrt 2 * aF / N) + 2 * N ^ (-β) * ρn))
    (hφF : φF = 32 * ρn ^ 2 * T1 / r₀) :
    0 < N ^ (-2 + 2 * β) ∧ 0 < ρ ∧ (1e5 : ℝ) ≤ Real.log N ∧ Real.exp 1 ≤ N ∧ 0 < T1 ∧
    T1 ≤ Real.log N ∧
    N0 ^ 2 ≤ Real.log N ∧ 0 ≤ U ∧ 0 ≤ aF ∧ ρ ≤ N ^ (-2 + 9 / 4 * β) ∧ 16 * ρ ≤ r₀ ∧
    ρc + ρn ≤ ρ ∧ ρn ≤ ρ / 2 ∧
    1 / 16 ≤ T1 ∧ 1 ≤ T1 ∧ 0 ≤ ρc ∧ 0 ≤ ρn ∧ ρ ≤ 1 ∧ 316 ≤ σ₀ ∧ σ₀ ≤ 317 ∧
    N0 ≤ Real.log N ∧ A0 ≤ Real.log N ∧ r₀ ≤ Real.log N ∧ r₀⁻¹ ≤ Real.log N ∧
    κ * r₀ ^ 3 / 2 ≤ Real.log N ∧
    ℓ₀⁻¹ ≤ Real.log N ∧ σ₀ ≤ Real.log N ∧ 0 ≤ Cl ∧ ρn ≤ ρ / 64 ∧ ρn / r₀ ≤ ρ / 64 ∧
    ρc / r₀ ≤ ρ / 16 ∧
    Lf + 4 / ψ₀ ≤ 5 * Real.log N ∧ 402 ≤ Lf + 4 / ψ₀ ∧ ρ ≤ ℓ₀ / 4 ∧ 0 ≤ φF := by
  subst hβ
  set L := Real.log N with hLdef
  set s := N0 + A0 + σ₀ + κ * r₀ ^ 3 / 2 + r₀ + r₀⁻¹ + ℓ₀⁻¹ with hsdef
  have hσ316 : 316 ≤ σ₀ := by
    rw [hσ]
    calc (316 : ℝ) = Real.sqrt (316 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt 1e5 := Real.sqrt_le_sqrt (by norm_num)
  have hσ317 : σ₀ ≤ 317 := by
    rw [hσ]
    exact (Real.sqrt_le_sqrt (by norm_num : (1e5 : ℝ) ≤ 317 ^ 2)).trans (le_of_eq
      (Real.sqrt_sq (by norm_num)))
  have hσ0 : 0 < σ₀ := by linarith
  have hσsq : σ₀ ^ 2 = 1e5 := by rw [hσ]; exact Real.sq_sqrt (by norm_num)
  have hN00 : 0 < N0 := by linarith
  have hri : 0 < r₀⁻¹ := inv_pos.2 hr₀
  have hli : 0 < ℓ₀⁻¹ := inv_pos.2 hℓ₀
  have hkr : 0 < κ * r₀ ^ 3 / 2 := by positivity
  have hsσ : σ₀ ≤ s := by rw [hsdef]; linarith
  have hs0 : 0 ≤ s := hσ0.le.trans hsσ
  have hL5 : (1e5 : ℝ) ≤ L := by
    have h := pow_le_pow_left₀ hσ0.le hsσ 2
    rw [hσsq] at h; exact h.trans hL
  have hL1 : 1 ≤ L := le_trans (by norm_num) hL5
  have hs1 : 1 ≤ s := by linarith
  have hsL : s ≤ L := by
    have h2 := mul_le_mul_of_nonneg_left hs1 hs0
    rw [mul_one, ← pow_two] at h2
    exact h2.trans hL
  have hN0L : N0 ≤ L := by rw [hsdef] at hsL; linarith
  have hA0L : A0 ≤ L := by rw [hsdef] at hsL; linarith
  have hr0L : r₀ ≤ L := by rw [hsdef] at hsL; linarith
  have hriL : r₀⁻¹ ≤ L := by rw [hsdef] at hsL; linarith
  have hkrL : κ * r₀ ^ 3 / 2 ≤ L := by rw [hsdef] at hsL; linarith
  have hliL : ℓ₀⁻¹ ≤ L := by rw [hsdef] at hsL; linarith
  have hσL : σ₀ ≤ L := hsσ.trans hsL
  have hN0sq : N0 ^ 2 ≤ L := by
    have h1 : N0 ≤ s := by rw [hsdef]; linarith
    exact (pow_le_pow_left₀ hN00.le h1 2).trans hL
  obtain ⟨_, _, hN1, _⟩ := base_alongRun_ring_s_tr_5_aux_num_master N hN hL5
  have hexp1 : Real.exp 1 ≤ N := by
    have h := Real.exp_le_exp.2 hL1
    rwa [hLdef, Real.exp_log hN] at h
  have hψi : 400 ≤ 4 / ψ₀ := by rw [le_div_iff₀ hψ0]; linarith
  have hψi' : 4 / ψ₀ ≤ 4 * L := by rw [div_eq_mul_inv]; linarith
  have hTh402 : 402 ≤ Lf + 4 / ψ₀ := by linarith
  have hTh5 : Lf + 4 / ψ₀ ≤ 5 * L := by linarith
  have hT10 : 0 < T1 := by rw [hT1]; positivity
  have hT11 : 1 ≤ T1 := by rw [hT1, le_div_iff₀ hσ0]; linarith
  have hT1L : T1 ≤ L := by
    have h := mul_le_mul_of_nonneg_left hσ316 (by linarith : (0 : ℝ) ≤ L)
    rw [hT1, div_le_iff₀ hσ0]; linarith
  have hNp : 0 < N ^ (-2 + 2 * (1 / 80 : ℝ)) := Real.rpow_pos_of_pos hN _
  have hGd1 : 1 ≤ Gd := hGg.trans (hGgv.trans hGvd)
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ94 : ρ ≤ N ^ (-2 + 9 / 4 * (1 / 80 : ℝ)) := by
    rw [hρ]
    calc N ^ (-2 + 2 * (1 / 80 : ℝ)) * Gd ≤ N ^ (-2 + 2 * (1 / 80 : ℝ)) * N ^ ((1 / 80 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hSLd hNp.le
      _ = N ^ (-2 + 9 / 4 * (1 / 80 : ℝ)) := by rw [← Real.rpow_add hN]; norm_num
  have hρℓ : ρ ≤ ℓ₀ / 4 := by rw [hρ]; exact hcore.trans (min_le_left _ _)
  have hρr : 16 * ρ ≤ r₀ := by linarith
  have hρ1 : ρ ≤ 1 := by
    have h1 : N ^ (-2 + 2 * (1 / 80 : ℝ)) ≤ N ^ (-1 + 2 * (1 / 80 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    rw [hρ]; exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans hthin
  have hm1 : min r₀ 1 ≤ 1 := min_le_right _ _
  have hmr : min r₀ 1 ≤ r₀ := min_le_left _ _
  have hρm : ρ * min r₀ 1 ≤ ρ := by
    have := mul_le_mul_of_nonneg_left hm1 hρ0.le; rwa [mul_one] at this
  have hρc0 : 0 ≤ ρc := by rw [hρc]; positivity
  have hρn0 : 0 ≤ ρn := by rw [hρn]; positivity
  have hρcn : ρc + ρn ≤ ρ := by rw [hρc, hρn]; linarith [hρ0.le]
  have hρn2 : ρn ≤ ρ / 2 := by rw [hρn]; linarith [hρ0.le]
  have hρn64 : ρn ≤ ρ / 64 := by rw [hρn]; linarith
  have hρnr : ρn / r₀ ≤ ρ / 64 := by
    rw [hρn, div_le_iff₀ hr₀]
    have : ρ * min r₀ 1 ≤ ρ * r₀ := mul_le_mul_of_nonneg_left hmr hρ0.le
    linarith
  have hρcr : ρc / r₀ ≤ ρ / 16 := by
    rw [hρc, div_le_iff₀ hr₀]
    have : ρ * min r₀ 1 ≤ ρ * r₀ := mul_le_mul_of_nonneg_left hmr hρ0.le
    linarith
  have hCl0 : 0 ≤ Cl := by rw [hCldef]; exact hCl
  have haF0 : 0 ≤ aF := by rw [haF]; positivity
  have hU0 : 0 ≤ U := by rw [hU]; positivity
  have hφF0 : 0 ≤ φF := by rw [hφF]; positivity
  exact ⟨hNp, hρ0, hL5, hexp1, hT10, hT1L, hN0sq, hU0, haF0, hρ94, hρr, hρcn, hρn2, by linarith,
      hT11, hρc0, hρn0, hρ1,
    hσ316, hσ317, hN0L, hA0L, hr0L, hriL, hkrL, hliL, hσL, hCl0, hρn64, hρnr, hρcr, hTh5,
      hTh402, hρℓ, hφF0⟩

end EulerBlowup.Ring.Tower
