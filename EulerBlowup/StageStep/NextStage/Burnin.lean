/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.StageStep.WindowKit
import BoussinesqBlowup.TowerEstimates.OlderLayers.OrrStrain.TorqueFeed

public import EulerBlowup.StageStep.NextStage.StateNext
import CAS.CEGA

/-!
# The burn-in of the ring stage

During the stage every older layer has finished its burn-in: its background rate is `sqrt (κc *
Aflat4 m)`, its ramp ends before it parks and the background swirl has zero gradient at the centre
(`chainR_burnin`). The child satisfies the same rate bounds (`chainR_burnin_succ`), and at the start
of the manoeuvre the gradient amplitude of the parent is close to its flat value
(`chainR_drive_exit`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace EulerBlowup.Ring
open BoussinesqBlowup
namespace Tower

open BoussinesqBlowup.Layer

section Rows
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T T' : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)
    (c : Tower.ControlMember Tower.flatScheme) (t₁ ts : ℝ)
  (m : ℕ)

/-- When the background swirl is the base swirl, it has zero gradient at every point within
`R₀ / 2`. -/
theorem chainR_burnin_aux_flat {g : RingGeom} {κc : ℝ} {Pr : Profiles} (b : RingBaseParams g)
    (T' : TowerData g κc Pr)
    (hGB : T'.GamBar = b.GamBar) (x : R2) (hxc : ‖x‖ ≤ g.R₀ / 2) :
      HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) x := by
  rw [hGB]
  have hηd : ∀ s : ℝ, s ≤ g.R₀ / 2 → HasDerivAt b.η 0 s := by
    intro s hs
    have hdiff : DifferentiableAt ℝ b.η s := (b.η_smooth.differentiable (by simp)).differentiableAt
    have hw : HasDerivWithinAt b.η 0 (Iic s) s := by
      have hc : HasDerivWithinAt (fun _ : ℝ ↦ (1 : ℝ)) 0 (Iic s) s :=
        hasDerivWithinAt_const s (Iic s) 1
      exact hc.congr (fun y hy ↦ b.η_one y (le_trans hy hs)) (b.η_one s hs)
    have huniq : derivWithin b.η (Iic s) s = deriv b.η s :=
      hdiff.derivWithin (uniqueDiffWithinAt_Iic s)
    rw [← hw.derivWithin (uniqueDiffWithinAt_Iic s), huniq]
    exact hdiff.hasDerivAt
  rcases eq_or_ne x 0 with h0 | h0
  · rw [h0]
    have hev : (fun y : R2 ↦ b.GamBar y) =ᶠ[𝓝 (0 : R2)] fun _ ↦ b.Gbar0 := by
      refine Filter.eventuallyEq_of_mem
          (Metric.ball_mem_nhds 0 (by linarith [g.R₀_pos] : (0 : ℝ) < g.R₀ / 2)) ?_
      intro y hy
      rw [Metric.mem_ball, dist_zero_right] at hy
      change b.Gbar0 * b.η ‖y‖ = b.Gbar0
      rw [b.η_one _ hy.le, mul_one]
    exact (hasFDerivAt_const b.Gbar0 (0 : R2)).congr_of_eventuallyEq hev
  · have hn : HasFDerivAt (fun y : R2 ↦ ‖y‖) (fderiv ℝ (fun y : R2 ↦ ‖y‖) x) x :=
      ((contDiffAt_norm (n := 1) ℝ h0).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := ((hηd ‖x‖ hxc).comp_hasFDerivAt x hn).const_mul b.Gbar0
    simp only [zero_smul, smul_zero] at hcomp
    exact hcomp

/-- Under the node kinematics the centre stays within the total drift:
`‖xc u‖ ≤ dTot 0 u ≤ dTot 0 τ`. -/
theorem chainR_burnin_aux_site {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (k : ℕ) (τ : ℝ)
    (hNK : T'.NodeKinematics k τ) (hx0 : T'.xc 0 = 0) (u : ℝ) (hu : u ∈ Icc 0 τ) :
    ‖T'.xc u‖ ≤ T'.dTot 0 u ∧ T'.dTot 0 u ≤ T'.dTot 0 τ := by
  set v : ℝ → R2 := fun t ↦ ∑ m ∈ Finset.range (k + 2),
      if T'.pl.tIn m ≤ t then T'.cwt m t • T'.pl.uL m t 0 else 0
  have hder : ∀ t ∈ Icc 0 τ, HasDerivWithinAt T'.xc (v t) (Icc 0 τ) t := hNK.centre
  have hdot : ∀ t ∈ Icc 0 τ, T'.xcDot t = v t := by
    intro t ht
    change derivWithin T'.xc (Ici 0) t = v t
    rcases lt_or_eq_of_le ht.2 with hlt | heq
    · have h1 : HasDerivWithinAt T'.xc (v t) (Ici 0) t := by
        refine (hder t ht).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Iio τ, isOpen_Iio, hlt, fun y hy ↦ ⟨hy.2, le_of_lt hy.1⟩⟩
      exact h1.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    · subst heq
      exact hNK.centre_at.derivWithin (uniqueDiffOn_Ici 0 t ht.1)
  have hvcont : ContinuousOn v (Icc 0 τ) := hNK.centre_cont.congr fun t ht ↦ (hdot t ht).symm
  have hxcont : ContinuousOn T'.xc (Icc 0 τ) := fun t ht ↦ (hder t ht).continuousWithinAt
  have hftc : ∫ s in (0 : ℝ)..u, v s = T'.xc u - T'.xc 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu.1
        (hxcont.mono (Icc_subset_Icc_right hu.2))
      (fun s hs ↦ ?_) ((hvcont.mono (Icc_subset_Icc_right hu.2)).intervalIntegrable_of_Icc hu.1)
    have hsI : s ∈ Icc 0 τ := ⟨hs.1.le, hs.2.le.trans hu.2⟩
    have hat : HasDerivAt T'.xc (v s) s :=
      (hder s hsI).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le hu.2))
    exact hat.hasDerivWithinAt
  have hnn : ∀ a b' : ℝ, a ≤ b' → 0 ≤ ∫ s in a..b', ‖T'.xcDot s‖ := fun a b' hab ↦
    intervalIntegral.integral_nonneg hab fun s _ ↦ norm_nonneg _
  have hint : ∀ a b' : ℝ, Icc a b' ⊆ Icc 0 τ → a ≤ b' →
      IntervalIntegrable (fun s ↦ ‖T'.xcDot s‖) volume a b' := by
    intro a b' hsub hab
    refine ((continuous_norm.comp_continuousOn (hvcont.mono hsub)).congr fun s hs ↦
        ?_).intervalIntegrable_of_Icc hab
    change ‖T'.xcDot s‖ = ‖v s‖; rw [hdot s (hsub hs)]
  refine ⟨?_, ?_⟩
  · rw [hx0, sub_zero] at hftc
    rw [← hftc]
    calc ‖∫ s in (0 : ℝ)..u, v s‖ ≤ ∫ s in (0 : ℝ)..u,
          ‖v s‖ := intervalIntegral.norm_integral_le_integral_norm hu.1
      _ = T'.dTot 0 u := by
          unfold TowerData.dTot
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le hu.1] at hs
          show ‖v s‖ = ‖T'.xcDot s‖; rw [hdot s ⟨hs.1, hs.2.trans hu.2⟩]
  · unfold TowerData.dTot
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint 0 u (Icc_subset_Icc_right hu.2) hu.1)
      (hint u τ (Icc_subset_Icc_left hu.1) hu.2)]
    linarith [hnn u τ hu.2]

/-- The `(e 0, 0)` entry of the transported frame `Rtil` from the start of the background is the
growth of the recipe. -/
theorem chainR_burnin_aux_rtil {κ : ℝ} {M : ℕ} {g : RingGeom} {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B)
    (t : ℝ) : R.Rtil t B.tIn (e 0) 0 = R.growth t := by
  have h0 : B.imu B.tIn = 0 := by
    unfold Layer.NodeBackground.imu; exact intervalIntegral.integral_same
  unfold Layer.NodeRecipeKin.Rtil Layer.NodeRecipeKin.growth
  rw [h0, Real.exp_zero, one_smul]
  have he : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 1 : R2)) (e 0) = e 0 := by
    ext j; fin_cases j <;> simp [e]
  simp only [ContinuousLinearMap.comp_apply, he]
  simp [e]

/-- The burn-in amplitude `Aflat4 m` is at most the dressed sum of the older gradient amplitudes at
`tIn m`, given their site jet bounds. -/
private theorem chainR_burnin_aux_G {g : RingGeom} {κc : ℝ} {Pr : Profiles} (T' : TowerData g κc Pr)
    (eps : ℕ → ℝ) (m : ℕ)
    (hj : ∀ i < m, SiteJetBoundsRing T' eps i (T'.pl.tIn m)) :
    T'.pl.Aflat4 m ≤ ∑ i ∈ Finset.range m, (1 + eps i) * T'.pl.Agrad i (T'.pl.tIn m) := by
  set s := T'.pl.tIn m
  have hTh : (T'.pl.bg m s).Th s = fun x ↦ ∑ i ∈ Finset.range m, T'.pl.θL i s x := by
    funext x
    change T'.pl.Thlt m (min s s) x = _
    rw [min_self]; rfl
  have hdiff : ∀ i ∈ Finset.range m, DifferentiableAt ℝ (T'.pl.θL i s) 0 := fun i hi ↦
    (hj i (Finset.mem_range.1 hi)).diffθ
  have hpd : ∀ j : Fin 2, pd j ((T'.pl.bg m s).Th s) 0 = ∑ i ∈ Finset.range m,
      pd j (T'.pl.θL i s) 0 := by
    intro j
    unfold pd
    rw [hTh, fderiv_fun_sum hdiff, sum_apply]
  have hG : (T'.pl.bg m s).G s = ∑ i ∈ Finset.range m,
      ((pd 0 (T'.pl.θL i s) 0) • e 0 + (pd 1 (T'.pl.θL i s) 0) • e 1) := by
    unfold Layer.Background.G
    rw [hpd 0, hpd 1, Finset.sum_smul, Finset.sum_smul, ← Finset.sum_add_distrib]
  unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt
  rw [hG]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hθ := (hj i (Finset.mem_range.1 hi)).theta
  have hA : ‖T'.pl.Theta i s • T'.pl.xi i s‖ = T'.pl.Agrad i s := by
    rw [norm_smul, Real.norm_eq_abs]; rfl
  calc ‖(pd 0 (T'.pl.θL i s) 0) • e 0 + (pd 1 (T'.pl.θL i s) 0) • e 1‖
      ≤ ‖(pd 0 (T'.pl.θL i s) 0) • e 0 + (pd 1 (T'.pl.θL i s) 0) • e 1 -
        T'.pl.Theta i s • T'.pl.xi i s‖ +
          ‖T'.pl.Theta i s • T'.pl.xi i s‖ := norm_le_norm_sub_add _ _
    _ ≤ eps i * T'.pl.Agrad i s + T'.pl.Agrad i s := add_le_add hθ hA.le
    _ = (1 + eps i) * T'.pl.Agrad i s := by ring

/-- The burn-in amplitude of layer 1 is the base amplitude: `Aflat4 1 = A0`. -/
theorem chainR_burnin_aux_A1 {g : RingGeom} {κc : ℝ} {Pr : Profiles} (b : RingBaseParams g)
    (T : TowerData g κc Pr)
    (ht0 : T.pl.t 0 = 0) (hθ0 : ∀ x, T.pl.θL 0 0 x = b.Gam0 T.pl.base Pr.f x) :
      T.pl.Aflat4 1 = T.pl.base.A0 := by
  set p := T.pl.base
  have hN0 := p.N0_pos
  have hA0 := p.A0_ge
  have hΘN : p.Theta0 * p.N0 = -p.A0 := by simp only [Tower.BaseParams.Theta0]; field_simp
  have hf1 : ∀ᶠ y in 𝓝 (0 : R2), Pr.f (b.ell0⁻¹ • y) = 1 := by
    have hb : Metric.ball (0 : R2) (b.ell0 / 2) ∈ 𝓝 (0 : R2) :=
      Metric.ball_mem_nhds 0 (by linarith [b.ell0_pos])
    filter_upwards [hb] with y hy
    apply Pr.hf.eq_one
    rw [mem_ball_zero_iff] at hy
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos b.ell0_pos, inv_mul_le_iff₀ b.ell0_pos]
    linarith
  have hev0 : b.Gam0 p Pr.f =ᶠ[𝓝 (0 : R2)] fun y ↦ p.Theta0 * Real.sin (p.N0 * y 1) := by
    filter_upwards [hf1] with y hy
    simp only [RingBaseParams.Gam0, hy, mul_one]
  have hproj : ∀ x : R2, HasFDerivAt (fun y : R2 ↦ y 1)
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ) x :=
    fun x ↦ (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt
  have hlin : HasFDerivAt (fun y : R2 ↦ p.N0 * y 1)
      (p.N0 • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 :=
    (hproj 0).const_mul p.N0
  have hsin : HasFDerivAt (fun y : R2 ↦ p.Theta0 * Real.sin (p.N0 * y 1))
      (p.Theta0 • (Real.cos (p.N0 * (0 : R2) 1) •
        (p.N0 • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)))) 0 :=
    ((Real.hasDerivAt_sin _).comp_hasFDerivAt (0 : R2) hlin).const_mul p.Theta0
  have hG0 : HasFDerivAt (b.Gam0 p Pr.f)
      ((p.Theta0 * p.N0) • (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ)) 0 := by
    have h := hsin.congr_of_eventuallyEq hev0
    have hz : (0 : R2) 1 = 0 := rfl
    rw [hz, mul_zero, Real.cos_zero, one_smul, smul_smul] at h
    exact h
  have hpd : ∀ j : Fin 2, pd j (T.pl.θL 0 0) 0 = p.Theta0 * p.N0 * (e j : R2) 1 := by
    intro j
    have hfun : T.pl.θL 0 0 = b.Gam0 p Pr.f := funext hθ0
    unfold pd; rw [hfun, hG0.fderiv]; rfl
  have hTh : (T.pl.bg 1 0).Th 0 = T.pl.θL 0 0 := by
    funext x
    change T.pl.Thlt 1 (min 0 0) x = _
    unfold Tower.TowerData.Thlt
    rw [Finset.sum_range_one, min_self]
  unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt Layer.Background.G
  have htIn : T.pl.tIn 1 = 0 := by change T.pl.t (1 - 1) = 0; exact ht0
  rw [htIn, hTh, hpd 0, hpd 1]
  have : ((p.Theta0 * p.N0 * (e 0 : R2) 1) • (e 0 : R2) +
      (p.Theta0 * p.N0 * (e 1 : R2) 1) • (e 1 : R2)) = (-p.A0) • e 1 := by
    rw [hΘN]; ext i; fin_cases i <;> simp [e]
  rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  simp [e, PiLp.norm_single]

/-- In a tower state the gradient amplitude of each layer stays below `exp 0.123 · Aflat i` from its
parking time to `t k`. -/
private theorem chainR_burnin_aux_grad {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (pde : PDEIface g κc Pr)
    (T : TowerData g κc Pr)
    (Cg : ℝ → ℝ) (k : ℕ) (hS : T.State pde Cg k) (hκ : 0 < κc)
    (i : ℕ) (hik : i ≤ k) (u : ℝ) (hu : u ∈ Icc (T.pl.t i) (T.pl.t k)) :
    T.pl.Agrad i u ≤ Real.exp 0.123 * T.pl.Aflat i := by
  have hR := hS.1
  have hk : 1 ≤ k := hR.hk
  have hsz := schedule_sizes_ring pde T Cg k hS
  obtain ⟨-, hhi⟩ := hR.S4_grad i hik u hu
  have hnnA : 1 ≤ i → 0 ≤ T.pl.incrA i k := by
    intro hi1
    obtain ⟨fA, ρ, hG, -, -, hθ⟩ :=
      TowerEstimates.TowerData.schedule_prefix T.pl k hR.toStateCore
    obtain ⟨hθpos, -⟩ := Tower.Schedule.Lm_le_pos_aux fA ρ hG
    have hsteer : 0 < T.pl.steer i := by
      change 0 < (T.pl.P i).steer
      rw [(hR.sched i hi1 hik).1, ← hθ i (by omega)]
      exact hθpos i
    have hς : 0 < T.pl.varsigma k := (hsz.2.2.2.2.2.2.2.2.2.2 k hk le_rfl).1
    have hA : 0 ≤ T.pl.frakA (i - 1) := (mul_pos hκ (hR.Aflat_pos (i - 1) (by omega))).le
    unfold Tower.TowerData.incrA
    rw [ite_eq_right (by omega)]
    have := Real.rpow_nonneg hA (1 / 6 : ℝ)
    positivity
  have hAt : (1 + TowerData.ηrelR) * ∑ k' ∈ Finset.Ico i k, T.pl.incrA i k' ≤
      0.008 * (1 + 1.1e-5) := by
    rcases Nat.eq_zero_or_pos i with hi0 | hi1
    · subst hi0
      have : ∀ k', T.pl.incrA 0 k' = 0 := fun k' ↦ by unfold Tower.TowerData.incrA; simp
      simp only [this, Finset.sum_const_zero, mul_zero]; norm_num
    · have h := hsz.2.2.2.2.2.1 i hi1 hik
      rw [Finset.sum_Ico_succ_top hik] at h
      have := hnnA hi1
      simp only [TowerData.ηrelR] at h ⊢; nlinarith
  have hexp : T.pl.Agrad i u / T.pl.Aflat i ≤ Real.exp 0.123 := hhi.trans (Real.exp_le_exp.2 (by
    simp only [Tower.TowerData.ηabs, TowerData.ηrelR] at hAt ⊢; linarith))
  exact (div_le_iff₀ (hR.Aflat_pos i hik)).1 hexp

/-- The burn-in amplitude of layer `m ≥ 2` is at most `(1 + 10⁻⁸) · 1.0001 · Aflat (m - 1)`. -/
private theorem chainR_pde_layer_aux_aflat_ratio
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k + 1) :
      T.pl.Aflat4 m ≤ (1 + 1e-8) * (1.0001 * T.pl.Aflat (m - 1)) := by
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  set n := m - 1
  have hn1 : 1 ≤ n := by omega
  have hApos := hR.Aflat_pos
  set s := T.pl.tIn m
  have hsn : s = T.pl.t n := rfl
  have hstk : s ≤ T.pl.t k := htmono (m - 1) k (by omega) le_rfl
  have hj : ∀ i < m, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦
    hD.jetsPrefix i (by omega) s ⟨htmono i (m - 1) (by omega) (by omega), hstk⟩
  have heps : ∀ i < m, 0 ≤ T.epsJRing Cε i ∧ T.epsJRing Cε i ≤ 1e-8 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0; exact ⟨hD.eps0.1, hD.eps0.2.1.trans (by norm_num)⟩
    · rw [K0i_epsJRing_succ T Cε i h1]
      refine ⟨(hD.abs10.1 i (by omega)).1, (hD.abs10.2 i (by omega)).trans ?_⟩
      have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        linarith)
      linarith [mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1e-8)]
  have hG := chainR_burnin_aux_G T (T.epsJRing Cε) m hj
  have hA0 : ∀ i, 0 ≤ T.pl.Agrad i s := fun i ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hG' : T.pl.Aflat4 m ≤ (1 + 1e-8) * ∑ i ∈ Finset.range m, T.pl.Agrad i s := by
    refine hG.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right
      (by linarith [(heps i (Finset.mem_range.1 hi)).2]) (hA0 i)
  obtain ⟨hAc, hσmono, hσsum⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hR.toStateCore
  have hold : ∑ i ∈ Finset.range n, T.pl.Agrad i s ≤
      Real.exp 0.123 * ((1 + 2e-5) * 1e-10 * T.pl.Aflat n) := by
    have hterm : ∀ i ∈ Finset.range n, T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      exact chainR_burnin_aux_grad _ T Cn k hD.state hκ i (by omega) s
          ⟨htmono i n (by omega) (by omega), hstk⟩
    have hσpos' : ∀ i, i ≤ k → 0 < T.pl.sigmaFlat i :=
      fun i hi ↦ Real.sqrt_pos.2 (mul_pos hκ (hApos i hi))
    have hsqi : ∀ i, i ≤ k → T.pl.sigmaFlat i ^ 2 = κc * T.pl.Aflat i := fun i hi ↦
      Real.sq_sqrt (mul_pos hκ (hApos i hi)).le
    have hAi : ∀ i ∈ Finset.range n, T.pl.Aflat i ≤
        T.pl.sigmaFlat i * T.pl.sigmaFlat (n - 1) / κc := by
      intro i hi
      have hi' := Finset.mem_range.1 hi
      rw [le_div_iff₀ hκ, ← sub_nonneg]
      have h1 := hσmono i (n - 1) (by omega) (by omega)
      have h2 := hsqi i (by omega)
      nlinarith [hσpos' i (by omega)]
    have hsumA : ∑ i ∈ Finset.range n, T.pl.Aflat i ≤ (1 + 2e-5) * T.pl.Aflat (n - 1) := by
      calc ∑ i ∈ Finset.range n, T.pl.Aflat i ≤ ∑ i ∈ Finset.range n,
            T.pl.sigmaFlat i * T.pl.sigmaFlat (n - 1) / κc :=
            Finset.sum_le_sum hAi
        _ = (∑ i ∈ Finset.range n, T.pl.sigmaFlat i) * T.pl.sigmaFlat (n - 1) / κc := by
            rw [Finset.sum_mul, Finset.sum_div]
        _ ≤ ((1 + 2e-5) * T.pl.sigmaFlat (n - 1)) * T.pl.sigmaFlat (n - 1) / κc := by
            apply div_le_div_of_nonneg_right _ hκ.le
            exact mul_le_mul_of_nonneg_right (hσsum n hn1 (by omega)) (hσpos' _ (by omega)).le
        _ = (1 + 2e-5) * T.pl.Aflat (n - 1) := by
            rw [div_eq_iff hκ.ne']
            have h := hsqi (n - 1) (by omega)
            nlinarith [h]
    have hstep : T.pl.Aflat (n - 1) * 1e10 ≤ T.pl.Aflat n := by
      have := hAc (n - 1) n (by omega) (by omega)
      rwa [show n - (n - 1) = 1 by omega, pow_one] at this
    calc ∑ i ∈ Finset.range n, T.pl.Agrad i s ≤ ∑ i ∈ Finset.range n,
          Real.exp 0.123 * T.pl.Aflat i :=
          Finset.sum_le_sum hterm
      _ = Real.exp 0.123 * ∑ i ∈ Finset.range n, T.pl.Aflat i := by rw [Finset.mul_sum]
      _ ≤ Real.exp 0.123 * ((1 + 2e-5) * T.pl.Aflat (n - 1)) :=
          mul_le_mul_of_nonneg_left hsumA (Real.exp_pos _).le
      _ ≤ Real.exp 0.123 * ((1 + 2e-5) * 1e-10 * T.pl.Aflat n) := by
          apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
          nlinarith
  have hown : T.pl.Agrad n s = T.pl.Aflat n := by rw [hsn]; rfl
  have hsum : ∑ i ∈ Finset.range m, T.pl.Agrad i s ≤ 1.0001 * T.pl.Aflat n := by
    rw [show m = n + 1 by omega, Finset.sum_range_succ, hown]
    have he : Real.exp 0.123 ≤ 1.141 := by cega
    have hA := (hApos n (by omega)).le
    nlinarith [hold, mul_le_mul_of_nonneg_right he
        (by positivity : (0 : ℝ) ≤ (1 + 2e-5) * 1e-10 * T.pl.Aflat n)]
  exact hG'.trans (mul_le_mul_of_nonneg_left hsum (by norm_num))

/-- From the bound on `Aflat4 m`, the burn-in rate is below the old frequency:
`κc Aflat4 m ≤ 4 N (m - 1)²`. -/
private theorem chainR_burnin_aux_ladder2
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k + 1)
    (hG : T.pl.Aflat4 m ≤ (1 + 1e-8) * (1.0001 * T.pl.Aflat (m - 1))) : κc * T.pl.Aflat4 m ≤
      4 * T.pl.N (m - 1) ^ 2 := by
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  set n := m - 1
  have hn1 : 1 ≤ n := by omega
  have hNposT : ∀ i, 0 < T.pl.N i := fun i ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl i
  have hstk : T.pl.t n ≤ T.pl.t k := htmono n k (by omega) le_rfl
  obtain ⟨Rn, hKn, hampn, Kn, hRHn, -⟩ := (hD.state.2.recipes n hn1 (by omega)).1
  have hGn := hRHn.gauge
  have htn : T.pl.t n ∈ Icc (T.pl.tIn n) (T.pl.t k) :=
    ⟨htmono (n - 1) n (by omega) (by omega), hstk⟩
  obtain ⟨hg0, hgle⟩ := hampn (T.pl.t n) htn
  have hgr : Rn.growth (T.pl.t n) = T.pl.growth n (T.pl.t n) := by
    rw [← chainR_burnin_aux_rtil Rn (T.pl.t n)]
    change Rn.Rtil (T.pl.t n) (T.pl.tIn n) (e 0) 0 = T.pl.Rhat n (T.pl.t n) (T.pl.tIn n) (e 0) 0
    rw [hKn.Rtil_eq (T.pl.tIn n) ⟨le_rfl, htn.1.trans htn.2⟩ (T.pl.t n) htn]
  rw [hgr] at hg0 hgle
  have hramp1 : T.pl.ramp n (T.pl.t n) = 1 := by
    unfold Tower.TowerData.ramp
    apply Pr.hw.one
    have hre := hR.ramp_end n hn1 (by omega)
    have hNp := hNposT (n - 1)
    have hdt : (T.pl.N (n - 1))⁻¹ ≤ T.pl.t n - T.pl.tIn n := by linarith
    calc (1 : ℝ) = T.pl.N (n - 1) * (T.pl.N (n - 1))⁻¹ := by field_simp
      _ ≤ T.pl.N (n - 1) * (T.pl.t n - T.pl.tIn n) := mul_le_mul_of_nonneg_left hdt hNp.le
  have hNn : T.pl.N n = (T.pl.P n).N := by simp [Tower.TowerData.N, show n ≠ 0 by omega]
  have hseed : 0 < (T.pl.P n).thetaSeed := by
    unfold Layer.LayerParams.thetaSeed; exact Real.rpow_pos_of_pos (by rw [← hNn]; exact hNposT n) _
  have hTheta : |T.pl.Theta n (T.pl.t n)| ≤ 32 * (T.pl.P n).thetaPark := by
    unfold Tower.TowerData.Theta
    rw [ite_eq_right (by omega), hramp1, one_mul, abs_mul, show |Tower.TowerData.sgnAmp| =
        1 by norm_num [Tower.TowerData.sgnAmp],
      one_mul, abs_of_nonneg (mul_nonneg hseed.le hg0)]
    linarith
  have hW := hR.W3_stretch n hn1 (by omega)
  have hψpos : 0 < T.pl.psi0 n := hGn.psi0_pos
  have hxi : ‖T.pl.xi n (T.pl.t n)‖ ≤ 5.7 * T.pl.N n / T.pl.psi0 n := by
    have : ‖T.pl.xi n (T.pl.t n)‖ = T.pl.N n * ‖T.pl.xiN n (T.pl.t n)‖ := by
      simp only [Tower.TowerData.xi, norm_smul, Real.norm_of_nonneg (hNposT n).le]
    rw [this, le_div_iff₀ hψpos]
    nlinarith [hW.2, hNposT n]
  have hAn : T.pl.Aflat n ≤ 32 * (T.pl.P n).thetaPark * (5.7 * T.pl.N n / T.pl.psi0 n) := by
    change |T.pl.Theta n (T.pl.t n)| * ‖T.pl.xi n (T.pl.t n)‖ ≤ _
    exact mul_le_mul hTheta hxi (norm_nonneg _) (by nlinarith)
  set Pg := (T.pl.P n).gauge (Cn (T.pl.P n).β) with hPg
  have hκP : κc ≤ Pg := hGn.kappa.2.1
  have hγP : 10 / T.pl.psi0 n ≤ Pg := hGn.gammaStar
  have hβn : 0 < (T.pl.P n).β := (hR.beta_dyadic n n hn1 le_rfl (by omega)).1
  have hβ80 : (T.pl.P n).β ≤ 1 / 80 := (hR.beta_dyadic n n hn1 le_rfl (by omega)).2.1
  have h12 := (hD.absRing n hn1 (by omega)).2.1.abs12
  have hPg' : Tower.gaugeP (Cn (T.pl.P n).β) (T.pl.N n) = Pg := by
    rw [hPg]; unfold Tower.gaugeP Layer.LayerParams.gauge; rw [hNn]
  rw [hPg'] at h12
  have hNn0 : 0 < T.pl.N n := hNposT n
  have hNge1 : 1 ≤ T.pl.N n := by rw [hNn]; exact (Real.one_le_exp (by norm_num)).trans hGn.N_ge
  have hPg0 : 0 ≤ Pg := hκ.le.trans hκP
  have hpark : (T.pl.P n).thetaPark * T.pl.N n = T.pl.N n ^ (T.pl.P n).β := by
    unfold Layer.LayerParams.thetaPark; rw [← hNn, ← Real.rpow_add_one hNn0.ne']; ring_nf
  have hκψ : κc * (10 / T.pl.psi0 n) ≤ Pg * Pg := mul_le_mul hκP hγP (by positivity) hPg0
  have hstep1 : κc * T.pl.Aflat4 m ≤ (1 + 1e-8) * 1.0001 * (κc * T.pl.Aflat n) := by
    calc κc * T.pl.Aflat4 m ≤
          κc * ((1 + 1e-8) * (1.0001 * T.pl.Aflat n)) := mul_le_mul_of_nonneg_left hG hκ.le
      _ = (1 + 1e-8) * 1.0001 * (κc * T.pl.Aflat n) := by ring
  have hstep2 : κc * T.pl.Aflat n ≤ 18.24 * (Pg * Pg) * T.pl.N n ^ (T.pl.P n).β := by
    calc κc * T.pl.Aflat n ≤ κc * (32 * (T.pl.P n).thetaPark * (5.7 * T.pl.N n / T.pl.psi0 n)) :=
          mul_le_mul_of_nonneg_left hAn hκ.le
      _ = 18.24 * (κc * (10 / T.pl.psi0 n)) * ((T.pl.P n).thetaPark * T.pl.N n) := by ring
      _ ≤ 18.24 * (Pg * Pg) * T.pl.N n ^ (T.pl.P n).β := by
          rw [hpark]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκψ (by norm_num))
            (Real.rpow_nonneg hNn0.le _)
  have hs7 : (2.5 : ℝ) ≤ Real.sqrt 7 := by cega
  have hPN : Pg * T.pl.N n ^ (-((T.pl.P n).β / 2)) ≤ 0.01 := by
    have h0 : 0 ≤ Pg * T.pl.N n ^ (-((T.pl.P n).β / 2)) :=
      mul_nonneg hPg0 (Real.rpow_nonneg hNn0.le _)
    nlinarith [h12, h0]
  have hP2 : Pg * Pg ≤ 1e-4 * T.pl.N n ^ (T.pl.P n).β := by
    have hmul : T.pl.N n ^ (-((T.pl.P n).β / 2)) * T.pl.N n ^ (-((T.pl.P n).β / 2)) * T.pl.N n ^
        (T.pl.P n).β = 1 := by
      cas
    have h0 : 0 ≤ Pg * T.pl.N n ^ (-((T.pl.P n).β / 2)) :=
      mul_nonneg hPg0 (Real.rpow_nonneg hNn0.le _)
    have hsq : (Pg * T.pl.N n ^ (-((T.pl.P n).β / 2))) * (Pg * T.pl.N n ^ (-((T.pl.P n).β / 2))) ≤
        0.01 * 0.01 :=
      mul_le_mul hPN hPN h0 (by norm_num)
    calc Pg * Pg = (Pg * T.pl.N n ^ (-((T.pl.P n).β / 2))) *
          (Pg * T.pl.N n ^ (-((T.pl.P n).β / 2))) *
          T.pl.N n ^ (T.pl.P n).β := by grind
      _ ≤ (0.01 * 0.01) * T.pl.N n ^ (T.pl.P n).β :=
        mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hNn0.le _)
      _ = 1e-4 * T.pl.N n ^ (T.pl.P n).β := by norm_num
  have hpow : T.pl.N n ^ (T.pl.P n).β * T.pl.N n ^ (T.pl.P n).β ≤ T.pl.N n ^ (2 : ℝ) := by
    rw [← Real.rpow_add hNn0]
    exact Real.rpow_le_rpow_of_exponent_le hNge1 (by linarith)
  calc κc * T.pl.Aflat4 m ≤ (1 + 1e-8) * 1.0001 * (κc * T.pl.Aflat n) := hstep1
    _ ≤ (1 + 1e-8) * 1.0001 * (18.24 * (Pg * Pg) * T.pl.N n ^ (T.pl.P n).β) :=
        mul_le_mul_of_nonneg_left hstep2 (by norm_num)
    _ ≤ (1 + 1e-8) * 1.0001 *
        (18.24 * (1e-4 * T.pl.N n ^ (T.pl.P n).β) * T.pl.N n ^ (T.pl.P n).β) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2 (by norm_num))
            (Real.rpow_nonneg hNn0.le _)
    _ = ((1 + 1e-8) * 1.0001 * 18.24 * 1e-4) *
        (T.pl.N n ^ (T.pl.P n).β * T.pl.N n ^ (T.pl.P n).β) := by ring
    _ ≤ 4 * (T.pl.N n ^ (T.pl.P n).β * T.pl.N n ^ (T.pl.P n).β) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ ≤ 4 * T.pl.N n ^ (2 : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = 4 * T.pl.N n ^ 2 := by rw [Real.rpow_two]

/-- The burn-in rate of layer `m ≥ 2` is below the frequency of its parent:
`κc Aflat4 m ≤ 4 N (m - 1)²`. -/
private theorem chainR_burnin_aux_ladder
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (m : ℕ) (hm : 2 ≤ m) (hmk : m ≤ k + 1) : κc * T.pl.Aflat4 m ≤ 4 * T.pl.N (m - 1) ^ 2 :=
  chainR_burnin_aux_ladder2 K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD m hm hmk
    (chainR_pde_layer_aux_aflat_ratio K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b
      T k βnext hD m hm hmk)

/-- Burn-in of the older layers. At a carried time `ts` every layer `1 ≤ m ≤ k` has node rate
`σ = √(κc Aflat4 m)` with `1 / N (m - 1) ≤ 2 / σ`, its ramp ends before `t m`, and the background
swirl has zero gradient at the centre up to `ts`. -/
theorem chainR_burnin
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hts : ts ∈ Icc (T.pl.t k) t₁) (hcar : StageCarried Cn T T' k ts) (hm : 1 ≤ m) (hmk : m ≤ k) :
    (0 < T'.pl.N (m - 1) ∧ (T'.nbg m ts).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 m) ∧
        (T'.pl.N (m - 1))⁻¹ ≤ 2 / (T'.nbg m ts).sigma κc) ∧
      T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m ∧
      ∀ u ∈ Icc 0 ts, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, _, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hR.t_mono
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have hNpos : ∀ i, 0 < T'.pl.N i := fun i ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl i
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hNm1 : T'.pl.N (m - 1) = T.pl.N (m - 1) := (hsc (m - 1) (by omega)).2.2.2.1
  have htm : T'.pl.t m = T.pl.t m := (hsc m hmk).1
  have htIn : T'.pl.tIn m = T.pl.tIn m := (hsc (m - 1) (by omega)).1
  have hramp : T'.pl.tIn m + (T'.pl.N (m - 1))⁻¹ ≤ T'.pl.t m := by
    rw [htIn, hNm1, htm]; exact hR.ramp_end m hm hmk
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hts0 : 0 ≤ ts := by
    have := htmono 0 k (Nat.zero_le _) le_rfl; rw [hR.t_zero] at this; exact this.trans hts.1
  have hNK' : T'.NodeKinematics k ts :=
    nodeKinematics_restrict T' k t₁ ts hNK
      ⟨by change T'.pl.t (k + 1 - 1) ≤ ts; rw [Nat.add_sub_cancel, htk]; exact hts.1, hts.2⟩ hts0
  obtain ⟨-, -, -, -, -, -, hdtot, -⟩ := hcar
  have hN1 : T'.pl.N 1 = T.pl.N 1 := (hsc 1 hk).2.2.2.1
  have hP1 : T'.pl.P 1 = T.pl.P 1 := (hsc 1 hk).2.2.1
  obtain ⟨hβ1, hβ1', -⟩ := hR.beta_dyadic 1 1 le_rfl le_rfl hk
  have habs1 := (hD.absRing 1 le_rfl hk).2.1
  have hsmall : T'.pl.N 1 ^ (-2 + 2 * T'.betaL 1) * T'.gaugeL Cn 1 ≤ g.R₀ / 2 := by
    have h0 := habs1.abs0R
    unfold Tower.gammaStarGauge Tower.gaugeP at h0
    have hRR : Kc.R₀ = g.R₀ := hD.kgeom.2
    have hell : ell0Ring Kc.R₀ (Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β) ≤ g.R₀ / 2 := by
      unfold ell0Ring; rw [hRR]; exact min_le_left _ _
    have hN1pos : 0 < T.pl.N 1 := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl 1
    have hN1ge : 1 ≤ T.pl.N 1 := by
      have h4 := (hD.basesmall).2.2.2.2.2
      have := g.r₀_pos
      by_contra hlt; push Not at hlt
      have : Real.log (T.pl.N 1) ≤ 0 := Real.log_nonpos hN1pos.le hlt.le
      linarith
    have hG0 : 0 ≤ Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β :=
      Real.rpow_nonneg (Real.log_nonneg hN1ge) _
    have hpow : T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) ≤ T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) :=
      Real.rpow_le_rpow_of_exponent_le hN1ge (by linarith)
    unfold TowerData.gaugeL TowerData.betaL Layer.LayerParams.gauge
    rw [hN1, hP1, show (T.pl.P 1).N = T.pl.N 1 by simp [Tower.TowerData.N]]
    calc T.pl.N 1 ^ (-2 + 2 * (T.pl.P 1).β) * Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β
        ≤ T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) * Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β :=
          mul_le_mul_of_nonneg_right hpow hG0
      _ ≤ 10 * Real.log (T.pl.N 1) ^ Cn (T.pl.P 1).β * T.pl.N 1 ^ (-(2 * (T.pl.P 1).β)) := by
          have := Real.rpow_nonneg hN1pos.le (-(2 * (T.pl.P 1).β)); nlinarith
      _ ≤ _ := h0
      _ ≤ g.R₀ / 2 := hell
  have hcore : ∀ u ∈ Icc 0 ts, HasFDerivAt T'.GamBar (0 : R2 →L[ℝ] ℝ) (T'.xc u) := by
    intro u hu
    obtain ⟨h1, h2⟩ := chainR_burnin_aux_site T' k ts hNK' hB'.xc_zero u hu
    exact chainR_burnin_aux_flat b T' hB'.GamBar_eq (T'.xc u)
        ((h1.trans h2).trans (hdtot.trans hsmall))
  have hσ : (T'.nbg m ts).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 m) := by
    have htin0 : 0 ≤ T'.pl.tIn m := by
      rw [htIn]
      have := htmono 0 (m - 1) (Nat.zero_le _) (by omega)
      rw [hR.t_zero] at this
      exact this
    have htints : T'.pl.tIn m ≤ ts := by
      rw [htIn]; exact (htmono (m - 1) k (by omega) le_rfl).trans hts.1
    have hc := hcore (T'.pl.tIn m) ⟨htin0, htints⟩
    have hins : T'.node m (T'.pl.tIn m) = T'.xc (T'.pl.tIn m) :=
      hNK.insert m hm (by omega) (htints.trans hts.2)
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn m)) 0 := by
      intro i hi
      have hf := (hA.pl.fields i (by omega) (T.pl.tIn m) (htmono (m - 1) k (by omega) le_rfl)).1
      rw [htIn, hf]
      exact (hD.jetsPrefix i (by omega) (T.pl.tIn m) ⟨htmono i (m - 1) (by omega) (by omega),
        htmono (m - 1) k (by omega) le_rfl⟩).diffθ
    exact (K0e_nbg_Aflat T' m ts htints hc.fderiv hc.differentiableAt hdiff hins).2.1
  refine ⟨⟨hNpos _, hσ, ?_⟩, hramp, hcore⟩
  have hA4eq : T'.pl.Aflat4 m = T.pl.Aflat4 m := by
    have hbg := Tower.bg_eq_of_agrees T.pl T'.pl k hA.pl m (by omega)
        (htmono (m - 1) k (by omega) le_rfl)
      (T.pl.tIn m) (htmono (m - 1) k (by omega) le_rfl)
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt; rw [htIn, hbg]
  have hA1 : 1 ≤ T'.pl.Aflat4 m := by
    obtain ⟨Rm, _, -, Km, hRHm, -⟩ := (hD.state.2.recipes m hm hmk).1
    have h1 := hRHm.gauge.Aflat.1
    have hnb : T'.nbg m (T.pl.t k) = T.nbg m (T.pl.t k) :=
      nbg_transport T T' k hA (fun i hi ↦ htmono i k hi le_rfl) m hmk (T.pl.t k) le_rfl
    have htin0 : 0 ≤ T'.pl.tIn m := by
      rw [htIn]
      have := htmono 0 (m - 1) (Nat.zero_le _) (by omega)
      rw [hR.t_zero] at this
      exact this
    have htintk : T'.pl.tIn m ≤ T.pl.t k := by rw [htIn]; exact htmono (m - 1) k (by omega) le_rfl
    have hc := hcore (T'.pl.tIn m) ⟨htin0, htintk.trans hts.1⟩
    have hins : T'.node m (T'.pl.tIn m) = T'.xc (T'.pl.tIn m) :=
      hNK.insert m hm (by omega) ((htintk.trans hts.1).trans hts.2)
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn m)) 0 := by
      intro i hi
      have hf := (hA.pl.fields i (by omega) (T.pl.tIn m) (htmono (m - 1) k (by omega) le_rfl)).1
      rw [htIn, hf]
      exact (hD.jetsPrefix i (by omega) (T.pl.tIn m) ⟨htmono i (m - 1) (by omega) (by omega),
        htmono (m - 1) k (by omega) le_rfl⟩).diffθ
    have hK := (K0e_nbg_Aflat T' m (T.pl.t k) htintk hc.fderiv hc.differentiableAt hdiff hins).1
    rw [← hK, hnb]; exact h1
  have hσpos : 0 < (T'.nbg m ts).sigma κc := by rw [hσ]; exact Real.sqrt_pos.2 (by nlinarith)
  suffices hmain : κc * T.pl.Aflat4 m ≤ 4 * T.pl.N (m - 1) ^ 2 by
    have hN' := hNpos (m - 1)
    have hσle : (T'.nbg m ts).sigma κc ≤ 2 * T'.pl.N (m - 1) := by
      rw [hσ, hA4eq, hNm1]
      calc Real.sqrt (κc * T.pl.Aflat4 m) ≤
            Real.sqrt (4 * T.pl.N (m - 1) ^ 2) := Real.sqrt_le_sqrt hmain
        _ = 2 * T.pl.N (m - 1) := by
            rw [show (4 : ℝ) * T.pl.N (m - 1) ^ 2 = (2 * T.pl.N (m - 1)) ^ 2 by ring,
              Real.sqrt_sq (by rw [← hNm1]; linarith)]
    rw [inv_eq_one_div, div_le_div_iff₀ hN' hσpos]
    linarith
  set n := m - 1
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · have hm1 : m = 1 := by omega
    rw [hn0, hm1, chainR_burnin_aux_A1 b T hR.t_zero hD.base.gam0_init, hD.base.normalisation]
    have hNb : T.pl.N 0 = T.pl.base.N0 := by simp [Tower.TowerData.N]
    rw [hNb]
    have h1 := hD.base.N0_ge
    rw [hD.base.normalisation] at h1
    have hs : Real.sqrt 1e5 ^ 2 = 1e5 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg (1e5 : ℝ)]
  · exact chainR_burnin_aux_ladder K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD m
        (by omega) (by omega)

/-- Burn-in of the child: when `Aflat4 (k + 1) > 0`, its node rate is `σ = √(κc Aflat4 (k + 1))` and
`1 / N k ≤ 2 / σ`. -/
theorem chainR_burnin_succ
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) (hcar : StageCarried Cn T T' k ts)
    (hA4 : 0 < T'.pl.Aflat4 (k + 1)) :
    (T'.nbg (k + 1) ts).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) ∧
    (T'.pl.N k)⁻¹ ≤ 2 / (T'.nbg (k + 1) ts).sigma κc := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hR.t_mono
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have hNpos : ∀ i, 0 < T'.pl.N i := fun i ↦ TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl i
  have htk : T'.pl.t k = T.pl.t k := (hsc k le_rfl).1
  have hNk : T'.pl.N k = T.pl.N k := (hsc k le_rfl).2.2.2.1
  have htIn : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have ht0 : 0 ≤ T.pl.t k := by
    have := htmono 0 k (Nat.zero_le _) le_rfl; rw [hR.t_zero] at this; exact this
  obtain ⟨-, -, hcore⟩ := chainR_burnin (hD := hD) (hrun := hrun) (hB' := hB') (hts := hts)
      (hcar := hcar) (hm := hk) (hmk := le_rfl)
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have htints : T'.pl.tIn (k + 1) ≤ ts := by rw [htIn]; exact hts.1
  have hσ : (T'.nbg (k + 1) ts).sigma κc = Real.sqrt (κc * T'.pl.Aflat4 (k + 1)) := by
    have hc := hcore (T'.pl.tIn (k + 1)) ⟨by rw [htIn]; exact ht0, htints⟩
    have hins : T'.node (k + 1) (T'.pl.tIn (k + 1)) = T'.xc (T'.pl.tIn (k + 1)) :=
      hNK.insert (k + 1) (by omega) le_rfl (htints.trans hts.2)
    have hdiff : ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn (k + 1))) 0 := by
      intro i hi
      have hf := (hA.pl.fields i (by omega) (T.pl.t k) le_rfl).1
      rw [htIn, hf]
      exact (hD.jetsPrefix i (by omega) (T.pl.t k) ⟨htmono i k (by omega) le_rfl, le_rfl⟩).diffθ
    exact (K0e_nbg_Aflat T' (k + 1) ts htints hc.fderiv hc.differentiableAt hdiff hins).2.1
  refine ⟨hσ, ?_⟩
  have hA4eq : T'.pl.Aflat4 (k + 1) = T.pl.Aflat4 (k + 1) := by
    have hbg := Tower.bg_eq_of_agrees T.pl T'.pl k hA.pl (k + 1) le_rfl
        (by change T.pl.t (k + 1 - 1) ≤ _; rw [Nat.add_sub_cancel])
      (T.pl.tIn (k + 1)) (by change T.pl.t (k + 1 - 1) ≤ _; rw [Nat.add_sub_cancel])
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt
    rw [show T'.pl.tIn (k + 1) =
        T.pl.tIn (k + 1) by rw [htIn]; change _ = T.pl.t (k + 1 - 1); rw [Nat.add_sub_cancel], hbg]
  have hσpos : 0 < (T'.nbg (k + 1) ts).sigma κc := by
    rw [hσ]; exact Real.sqrt_pos.2 (mul_pos hκ hA4)
  have hmain : κc * T.pl.Aflat4 (k + 1) ≤ 4 * T.pl.N k ^ 2 := by
    have h := chainR_burnin_aux_ladder K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
        (k + 1) (by omega) le_rfl
    simpa using h
  have hN' := hNpos k
  have hσle : (T'.nbg (k + 1) ts).sigma κc ≤ 2 * T'.pl.N k := by
    rw [hσ, hA4eq, hNk]
    calc Real.sqrt (κc * T.pl.Aflat4 (k + 1)) ≤
          Real.sqrt (4 * T.pl.N k ^ 2) := Real.sqrt_le_sqrt hmain
      _ = 2 * T.pl.N k := by
          rw [show (4 : ℝ) * T.pl.N k ^ 2 = (2 * T.pl.N k) ^ 2 by ring,
              Real.sqrt_sq (by rw [← hNk]; linarith)]
  rw [inv_eq_one_div, div_le_div_iff₀ hN' hσpos]
  linarith

/-- For `N > 1`, `P ≥ 1` and `N ^ (-β) P ≤ 10⁻⁶`, the power `N ^ β` is at least `10⁶` and
`β log N ≥ 12`. -/
theorem chainR_pde_layer_aux_aflat_beta_of_abs {N P β : ℝ} (hN : 1 < N) (hP : 1 ≤ P)
    (habs : N ^ (-β) * P ≤ 1e-6) :
    (1e6 : ℝ) ≤ N ^ β ∧ 12 ≤ β * Real.log N := by
  have hN0 : 0 < N := by linarith
  have hNb : 0 < N ^ β := Real.rpow_pos_of_pos hN0 _
  have h1 : (1e6 : ℝ) ≤ N ^ β := by
    have e : N ^ (-β) = (N ^ β)⁻¹ := Real.rpow_neg hN0.le β
    rw [e, inv_mul_eq_div, div_le_iff₀ hNb] at habs
    nlinarith
  refine ⟨h1, ?_⟩
  have h2 : Real.log 1e6 ≤ Real.log (N ^ β) := Real.log_le_log (by norm_num) h1
  rw [Real.log_rpow hN0] at h2
  have h3 : (12 : ℝ) ≤ Real.log 1e6 := by cega
  linarith

/-- In a reduced state with `log N j ≥ 4`, the frequencies dominate the first: `log N 1 ≤ log N
j`. -/
private theorem chainR_pde_layer_aux_aflat_logmono {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T : TowerData g κc Pr) (Cn : ℝ → ℝ) (k : ℕ)
    (hR : T.StateRed Cn k) (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j)) :
    ∀ j, 1 ≤ j → j ≤ k → Real.log (T.pl.N 1) ≤ Real.log (T.pl.N j) := by
  have step : ∀ n, 1 ≤ n → n + 1 ≤ k → Real.log (T.pl.N n) ≤ Real.log (T.pl.N (n + 1)) :=
    fun n hn hnk ↦ by
    have := (hR.S7_gauge n hn hnk).2.2.2; linarith [hlogN4 n hn (by omega)]
  intro j hj hjk
  induction j with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0; exact le_rfl
    · exact (ih hn (by omega)).trans (step n hn hjk)

/-- The burn-in amplitude of a layer `1 ≤ m ≤ k` is below its gauge `gauge (Cr β)`. -/
private theorem chainR_pde_layer_aux_aflat_gauge
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j))
    (m : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k) : T.pl.Aflat4 m ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have hNn : T.pl.N m = (T.pl.P m).N := by simp [Tower.TowerData.N, show m ≠ 0 by omega]
  obtain ⟨hβ0, hβ80, -⟩ := hR.beta_dyadic m m hm le_rfl hmk
  have hL4 : 4 ≤ Real.log (T.pl.N m) := hlogN4 m hm hmk
  have hL1 : 1 ≤ Real.log (T.pl.N m) := by linarith
  have hL0 : 0 ≤ Real.log (T.pl.N m) := by linarith
  have hNpos : 0 < T.pl.N m := TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl m
  have hN1 : 1 < T.pl.N m := by
    by_contra hle
    push Not at hle
    have : Real.log (T.pl.N m) ≤ 0 := Real.log_nonpos hNpos.le hle
    linarith
  have hCr : (7.2 : ℝ) ≤ Cr (T.pl.P m).β := by
    have h1 := hD.cg _ hβ0 hβ80
    have h2 : (640 : ℝ) ≤ 8 / (T.pl.P m).β := by rw [le_div_iff₀ hβ0]; nlinarith
    linarith
  have hCn0 : 0 ≤ Cn (T.pl.P m).β := by have := hD.cn (T.pl.P m).β; linarith
  have hPn1 : 1 ≤ Tower.gaugeP (Cn (T.pl.P m).β) (T.pl.N m) := by
    unfold Tower.gaugeP; exact Real.one_le_rpow hL1 hCn0
  have hβL : 12 ≤ (T.pl.P m).β * Real.log (T.pl.N m) :=
    (chainR_pde_layer_aux_aflat_beta_of_abs hN1 hPn1 (hD.absRing m hm hmk).2.1.abs5R_drift.2.2.2).2
  have hA0 : T.pl.base.A0 ≤ Real.log (T.pl.N m) :=
    hD.basesmall.2.1.trans (chainR_pde_layer_aux_aflat_logmono T Cn k hR hlogN4 m hm hmk)
  have hκA0 : κc * T.pl.base.A0 = 1e5 := hD.base.normalisation
  have hA0pos : 0 < T.pl.base.A0 := by nlinarith
  have hgauge : Real.log (T.pl.N m) ^ (7.2 : ℝ) ≤ (T.pl.P m).gauge (Cr (T.pl.P m).β) := by
    unfold Layer.LayerParams.gauge; rw [← hNn]; exact Real.rpow_le_rpow_of_exponent_le hL1 hCr
  refine le_trans ?_ hgauge
  rcases Nat.lt_or_ge m 2 with hlt | hm2
  · have hm1 : m = 1 := by omega
    have hA1 : T.pl.Aflat4 m = T.pl.base.A0 := by
      rw [hm1]; exact chainR_burnin_aux_A1 b T hR.t_zero hD.base.gam0_init
    rw [hA1]
    calc T.pl.base.A0 ≤ Real.log (T.pl.N m) := hA0
      _ = Real.log (T.pl.N m) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Real.log (T.pl.N m) ^ (7.2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · have hrat := chainR_pde_layer_aux_aflat_ratio K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k
        βnext hD m hm2 (by omega)
    obtain ⟨-, -, hfrak, -⟩ := hR.S7_gauge (m - 1) (by omega) (by omega)
    rw [show m - 1 + 1 = m by omega] at hfrak
    have hAf : T.pl.Aflat (m - 1) = T.pl.frakA (m - 1) * T.pl.base.A0 / 1e5 := by
      unfold Tower.TowerData.frakA
      rw [show κc * T.pl.Aflat (m - 1) * T.pl.base.A0 / 1e5 =
          T.pl.Aflat (m - 1) * (κc * T.pl.base.A0) / 1e5 by ring, hκA0]; ring
    set L := Real.log (T.pl.N m)
    set β' := (T.pl.P m).β
    have hx : L / (5 * β') ≤ L ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hx0 : 0 ≤ L / (5 * β') := by positivity
    have h62 : (L / (5 * β')) ^ (3.1 : ℝ) ≤ L ^ (6.2 : ℝ) := by
      calc (L / (5 * β')) ^ (3.1 : ℝ) ≤
            (L ^ 2) ^ (3.1 : ℝ) := Real.rpow_le_rpow hx0 hx (by norm_num)
        _ = L ^ (6.2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have hL72 : L ^ (6.2 : ℝ) * L = L ^ (7.2 : ℝ) := by
      rw [show (7.2 : ℝ) = 6.2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
    have hpos72 : 0 ≤ L ^ (7.2 : ℝ) := Real.rpow_nonneg hL0 _
    calc T.pl.Aflat4 m ≤ (1 + 1e-8) * (1.0001 * T.pl.Aflat (m - 1)) := hrat
      _ = (1 + 1e-8) * 1.0001 * (T.pl.frakA (m - 1) * T.pl.base.A0 / 1e5) := by rw [hAf]; ring
      _ ≤ (1 + 1e-8) * 1.0001 * ((L / (5 * β')) ^ (3.1 : ℝ) * L / 1e5) := by gcongr
      _ ≤ (1 + 1e-8) * 1.0001 * (L ^ (6.2 : ℝ) * L / 1e5) := by gcongr
      _ = ((1 + 1e-8) * 1.0001 / 1e5) * L ^ (7.2 : ℝ) := by rw [← hL72]; ring
      _ ≤ L ^ (7.2 : ℝ) := by nlinarith [hpos72]

/-- In a row context, the burn-in amplitude of layer `m ≥ 1` lies between 1 and its gauge. -/
theorem chainR_pde_layer_aux_aflat (h : RowCtx (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd
    Cn Cε En EnFloor NEn NCd Nrow (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T T' k βnext
    Λnext aPrevNext c t₁ ts m)
    (hm : 1 ≤ m) : 1 ≤ T'.pl.Aflat4 m ∧ T'.pl.Aflat4 m ≤ (T'.pl.P m).gauge (Cr (T'.pl.P m).β) := by
  have hD := h.hyps
  have hrun := h.run
  have hmk : m ≤ k := h.hm
  have hts := h.ts_mem
  have hR := hD.state.1
  have hA : T.AgreesUpTo T' k := hrun.1
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hA.pl hR.t_mono
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have htIn : T'.pl.tIn m = T.pl.tIn m := (hsc (m - 1) (by omega)).1
  have hPm : T'.pl.P m = T.pl.P m := (hsc m hmk).2.2.1
  have hA4eq : T'.pl.Aflat4 m = T.pl.Aflat4 m := by
    have hbg := Tower.bg_eq_of_agrees T.pl T'.pl k hA.pl m (by omega)
        (htmono (m - 1) k (by omega) le_rfl)
      (T.pl.tIn m) (htmono (m - 1) k (by omega) le_rfl)
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt; rw [htIn, hbg]
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA1 : 1 ≤ T'.pl.Aflat4 m := by
    obtain ⟨Rm, _, -, Km, hRHm, -⟩ := (hD.state.2.recipes m hm hmk).1
    have h1 := hRHm.gauge.Aflat.1
    have hnb : T'.nbg m (T.pl.t k) = T.nbg m (T.pl.t k) :=
      nbg_transport T T' k hA (fun i hi ↦ htmono i k hi le_rfl) m hmk (T.pl.t k) le_rfl
    have htin0 : 0 ≤ T'.pl.tIn m := by
      rw [htIn]
      have := htmono 0 (m - 1) (Nat.zero_le _) (by omega)
      rw [hR.t_zero] at this
      exact this
    have htintk : T'.pl.tIn m ≤ T.pl.t k := by rw [htIn]; exact htmono (m - 1) k (by omega) le_rfl
    have hc := h.core (T'.pl.tIn m) ⟨htin0, htintk.trans hts.1⟩
    have hins : T'.node m (T'.pl.tIn m) = T'.xc (T'.pl.tIn m) :=
      hNK.insert m hm (by omega) ((htintk.trans hts.1).trans hts.2)
    have hdiff : ∀ i < m, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn m)) 0 := by
      intro i hi
      have hf := (hA.pl.fields i (by omega) (T.pl.tIn m) (htmono (m - 1) k (by omega) le_rfl)).1
      rw [htIn, hf]
      exact (hD.jetsPrefix i (by omega) (T.pl.tIn m) ⟨htmono i (m - 1) (by omega) (by omega),
        htmono (m - 1) k (by omega) le_rfl⟩).diffθ
    have hK := (K0e_nbg_Aflat T' m (T.pl.t k) htintk hc.fderiv hc.differentiableAt hdiff hins).1
    rw [← hK, hnb]; exact h1
  refine ⟨hA1, ?_⟩
  have hlogN4 : ∀ j, 1 ≤ j → j ≤ k → 4 ≤ Real.log (T.pl.N j) := fun j hj hjk ↦ by
    rw [← (hsc j hjk).2.2.2.1]; exact h.logN4 j hj (by omega)
  rw [hA4eq, hPm]
  exact chainR_pde_layer_aux_aflat_gauge K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext hD
      hlogN4 m hm hmk

end Rows

section Chain
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} (K : KOp)
    (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
  (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
  (NStar Cr Cd Cn Cε En EnFloor NEn NCd Nrow : ℝ → ℝ) (Kc : ThrConsts)
  (b : RingBaseParams g) (T : TowerData g κc Pr) (k : ℕ) (βnext Λnext aPrevNext : ℝ)

/-- The constants at the exit of the free window: the run agrees with the tower on the old layers
before `t k` (wave vectors, amplitudes, frequencies, schedules), the parent ramp fits in its era,
`psi0 k ∈ (0, 0.01]`, `psi0 (k + 1) > 0`, the child steering is the scheduled one, and `T'` is in
its state at `k`. -/
theorem chainR_drive_exit_s_tr_1_aux_consts
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁) :
    0 < κc ∧ 1 ≤ k ∧ T'.pl.t k = T.pl.t k ∧ T.pl.t k < T'.pl.manStart (k + 1) ∧
    T.pl.t k ≤ ts ∧ ts ≤ t₁ ∧
    T'.pl.tIn (k + 1) = T.pl.t k ∧ T'.pl.tIn k = T.pl.t (k - 1) ∧ T.pl.t (k - 1) < T.pl.t k ∧
    (∀ i ≤ k, (∀ t' ≤ T.pl.t k, T'.pl.xiN i t' = T.pl.xiN i t' ∧ T'.pl.xi i t' = T.pl.xi i t' ∧
        T'.pl.Theta i t' = T.pl.Theta i t' ∧ T'.pl.growth i t' = T.pl.growth i t' ∧
        T'.pl.Agrad i t' = T.pl.Agrad i t') ∧
      T'.pl.N i = T.pl.N i ∧ T'.pl.Aflat i = T.pl.Aflat i ∧ T'.pl.sigmaFlat i = T.pl.sigmaFlat i ∧
      T'.pl.frakA i = T.pl.frakA i ∧
      T'.pl.t i = T.pl.t i) ∧
    (∀ i ≤ k, 0 < T'.pl.Aflat i ∧ T'.pl.P i = T.pl.P i ∧ T'.pl.psi0 i = T.pl.psi0 i) ∧
    T'.pl.tIn k + (T'.pl.N (k - 1))⁻¹ ≤ T'.pl.t k ∧ 0 < T'.pl.sigmaFlat (k - 1) ∧
    (0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01) ∧ 0 < T'.pl.psi0 (k + 1) ∧
    (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) ∧
    T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k := by
  have hk := hD.hk
  have hSR := hD.state.1
  have hκ := hD.kpos
  have hApl : T.pl.AgreesUpTo T'.pl k := hrun.1.pl
  have hagree := Tower.WindowKit.child_sweep_band_aux_agree T.pl T'.pl k hApl hSR.t_mono
  obtain ⟨hsc, -, -, -⟩ := TowerEstimates.TowerData.agrees_scalars T.pl T'.pl k hApl hSR.t_mono
  have htk : T'.pl.t k = T.pl.t k := (hagree k le_rfl).2.2.2.2.2
  have ht0D : T.pl.t k < T'.pl.manStart (k + 1) := hrun.2.2.2.2.1
  have htkm1 : T.pl.t (k - 1) < T.pl.t k :=
    hSR.t_mono (show k - 1 ∈ {i : ℕ | i ≤ k} by change k - 1 ≤ k; omega) (show k ∈
      {i : ℕ | i ≤ k} by
      change k ≤ k; exact le_rfl) (by omega)
  have htInk : T'.pl.tIn k = T.pl.t (k - 1) := by
    change T'.pl.t (k - 1) = _; exact (hagree (k - 1) (by omega)).2.2.2.2.2
  have htInk1 : T'.pl.tIn (k + 1) = T.pl.t k := by cas
  have hAflat_pos : ∀ i ≤ k, 0 < T'.pl.Aflat i := by
    intro i hi; rw [(hagree i hi).2.2.1]; exact hSR.Aflat_pos i hi
  have hS' : T'.State (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) Cn k :=
    stateR_transport _ (PDEIface.ofPDE_isLocal g κc Pr K hK χ₀ hχ η b) Cn T T' k hrun.1 hD.state
  have hψk : 0 < T'.pl.psi0 k ∧ T'.pl.psi0 k ≤ 0.01 := by
    obtain ⟨hrec, -, -⟩ := hD.state.2.recipes k hk le_rfl
    have hrec' : T.StagePDEAtRing Cn k (T.pl.t k) := hrec
    obtain ⟨R, -, -, Kc', hRH, -, -⟩ := hrec'
    rw [(hsc k le_rfl).2.2.2.2.2.2.2.2]
    exact ⟨hRH.gauge.psi0_pos, hRH.gauge.psi0_le⟩
  have hfr : 0 < T.pl.frakA k := by
    unfold Tower.TowerData.frakA; exact mul_pos hκ (hSR.Aflat_pos k le_rfl)
  have hρ : 0 < T.pl.rho k := by
    unfold Tower.TowerData.rho
    exact div_pos (hSR.Aflat_pos k le_rfl) (hSR.Aflat_pos (k - 1) (by omega))
  have hsteer : (T'.pl.P (k + 1)).steer = T.pl.steerSched (k + 1) := hrun.2.2.1
  have hψ0 : 0 < T'.pl.psi0 (k + 1) :=
    (Tower.steerSched_pos T.pl k hfr hρ (T'.pl.P (k + 1)) hsteer).2
  have hσpos : 0 < T'.pl.sigmaFlat (k - 1) :=
    Real.sqrt_pos.2 (mul_pos hκ (hAflat_pos (k - 1) (by omega)))
  have hramp : T'.pl.tIn k + (T'.pl.N (k - 1))⁻¹ ≤ T'.pl.t k := hS'.1.ramp_end k hk le_rfl
  refine ⟨hκ, hk, htk, ht0D, hts.1, hts.2, htInk1, htInk, htkm1, hagree, fun i hi ↦
      ⟨hAflat_pos i hi, (hsc i hi).2.2.1,
    (hsc i hi).2.2.2.2.2.2.2.2⟩, hramp, hσpos, hψk, hψ0, hsteer, hS'⟩

/-- Under the stage conditions, a zero tilt makes the parent wave vector vertical with positive
height. -/
private theorem chainR_drive_exit_s_tr_1_aux_vertical (T' : TowerData g κc Pr) (ts : ℝ)
    (hcond : Tower.StageCond T.pl T'.pl k ts)
    (u : ℝ) (hu : u ∈ Icc (T.pl.t k) ts) (hτ0 : T'.pl.tauTilt k u = 0) :
    T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 ∧ 0 < T'.pl.xiN k u 1 ∧ T'.pl.xiN k u 0 = 0 := by
  have hAk := (hcond.2.2.2.2.1 u hu).1
  have hxi_ne : T'.pl.xiN k u ≠ 0 := by
    intro hzero
    have h2 : T'.pl.Agrad k u = 0 := by
      unfold Tower.TowerData.Agrad Tower.TowerData.xi; rw [hzero, smul_zero, norm_zero, mul_zero]
    rw [h2, zero_div] at hAk
    linarith [Real.exp_pos (-(1e-6 : ℝ))]
  obtain ⟨hx0, hy⟩ := Tower.WindowKit.child_sweep_band_aux_vertical (T'.pl.xiN k u) hxi_ne hτ0
  have hvert : T'.pl.xiN k u = (T'.pl.xiN k u 1) • e 1 := by ext i; fin_cases i <;> simp [e, hx0]
  exact ⟨hvert, hy, hx0⟩

/-- Along a kinematic recipe of layer `k`, the amplitude `Theta k` is constant on `[tk, tw]`. -/
private theorem chainR_drive_exit_s_cyl_7_aux_ThetaCore {g : RingGeom} {κc : ℝ} {Pr : Profiles}
    (T' : TowerData g κc Pr) (k : ℕ) (hk : 1 ≤ k) (hκ : 0 < κc)
    (t₁ tk tw : ℝ) (htk : T'.pl.tIn k ≤ tk) (htw : tk ≤ tw) (hw1 : tw ≤ t₁)
    (hramp_end : T'.pl.tIn k + (T'.pl.N (k - 1))⁻¹ ≤ tk) (hNpos : 0 < T'.pl.N (k - 1))
    (R : Layer.NodeRecipeKin κc (T'.pl.P k).M (T'.nbg k t₁)) (hKin : T'.IsKinOnRing k t₁ R)
    (hμ : ContinuousOn (T'.nbg k t₁).mu (Icc (T'.pl.tIn k) t₁))
    (hΩk0 : ∀ u ∈ Ico tk tw, T'.pl.Omega k u = 0) (hAflat4 : 0 < T'.pl.Aflat4 k)
    (t : ℝ) (ht : t ∈ Icc tk tw) :
    T'.pl.Theta k t = T'.pl.Theta k tk ∧ 0 < T'.pl.N k := by
  have hk0 : k ≠ 0 := by omega
  have hN : 0 < T'.pl.N k := by
    change 0 < (if k = 0 then T'.pl.base.N0 else (T'.pl.P k).N)
    rw [ite_eq_right hk0]; exact Real.exp_pos _
  have hramp : ∀ u, tk ≤ u → T'.pl.ramp k u = 1 := by
    intro u hu
    change Pr.wb (T'.pl.N (k - 1) * (u - T'.pl.tIn k)) = 1
    apply Pr.hw.one
    have h1 : (T'.pl.N (k - 1))⁻¹ ≤ u - T'.pl.tIn k := by linarith
    calc (1 : ℝ) = T'.pl.N (k - 1) * (T'.pl.N (k - 1))⁻¹ := by rw [mul_inv_cancel₀ hNpos.ne']
      _ ≤ T'.pl.N (k - 1) * (u - T'.pl.tIn k) := mul_le_mul_of_nonneg_left h1 hNpos.le
  have hseed : 0 < (T'.pl.P k).thetaSeed := by
    unfold Layer.LayerParams.thetaSeed Layer.LayerParams.N; exact Real.rpow_pos_of_pos
        (Real.exp_pos _) _
  have hnu : T'.pl.nu k ≠ 0 := by
    change T'.pl.N k * Real.sqrt (κc / T'.pl.Aflat4 k) ≠ 0
    exact mul_ne_zero hN.ne' (Real.sqrt_ne_zero'.mpr (div_pos hκ hAflat4))
  have hwhat : ∀ u ∈ Ico tk tw, T'.pl.whatD k u = 0 := by
    intro u hu
    have h := hΩk0 u hu
    have h' : Tower.TowerData.sgnAmp *
        (T'.pl.nu k * (T'.pl.ramp k u * (T'.pl.P k).thetaSeed * T'.pl.whatD k u)) = 0 := by
      have e : T'.pl.Omega k u =
          Tower.TowerData.sgnAmp * (T'.pl.nu k *
            (T'.pl.ramp k u * (T'.pl.P k).thetaSeed * T'.pl.whatD k u)) := by
        change (if k = 0 then T'.pl.Om0 u else _) = _
        rw [ite_eq_right hk0]
      rw [← e, h]
    rw [hramp u hu.1] at h'
    have hsgn : (Tower.TowerData.sgnAmp : ℝ) ≠ 0 := by unfold Tower.TowerData.sgnAmp; norm_num
    rcases mul_eq_zero.mp h' with h1 | h1
    · exact absurd h1 hsgn
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd h2 hnu
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exfalso; rw [one_mul] at h3; exact hseed.ne' h3
    · exact h3
  have hera : ∀ u ∈ Icc tk t, u ∈ Icc (T'.pl.tIn k) t₁ :=
    fun u hu ↦ ⟨htk.trans hu.1, hu.2.trans (ht.2.trans hw1)⟩
  have htIn_mem : T'.pl.tIn k ∈ Icc (T'.pl.tIn k) t₁ := ⟨le_rfl, htk.trans (htw.trans hw1)⟩
  have hprop := Layer.Rtil_prop R hμ
  have hgrowth_eq : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.pl.growth k u =
      (R.Rtil u (T'.pl.tIn k) (e 0)) 0 := by
    intro u hu
    change (T'.pl.Rhat k u (T'.pl.tIn k) (e 0)) 0 = _
    rw [← hKin.Rtil_eq (T'.pl.tIn k) htIn_mem u hu]
  have hwhat_eq : ∀ u ∈ Icc (T'.pl.tIn k) t₁, T'.pl.whatD k u =
      (R.Rtil u (T'.pl.tIn k) (e 0)) 1 := by
    intro u hu
    change (T'.pl.Rhat k u (T'.pl.tIn k) (e 0)) 1 = _
    rw [← hKin.Rtil_eq (T'.pl.tIn k) htIn_mem u hu]
  have hderiv : ∀ u ∈ Icc (T'.pl.tIn k) t₁,
      HasDerivWithinAt (fun τ ↦ (R.Rtil τ (T'.pl.tIn k) (e 0)) 0)
      ((T'.nbg k t₁).sigma κc * R.ac u * (R.Rtil u (T'.pl.tIn k) (e 0)) 1)
        (Icc (T'.pl.tIn k) t₁) u := by
    intro u hu
    have h := hprop.eqn (T'.pl.tIn k) htIn_mem u hu
    have h1 : HasDerivWithinAt (fun τ ↦ R.Rtil τ (T'.pl.tIn k) (e 0))
        ((((T'.nbg k t₁).sigma κc • Layer.ampGen (R.ac u) (R.bc u)).comp
          (R.Rtil u (T'.pl.tIn k))) (e 0))
        (Icc (T'.pl.tIn k) t₁) u :=
      ((ContinuousLinearMap.apply ℝ R2 (e 0)).hasFDerivAt.comp_hasDerivWithinAt u h)
    have h2 :=
      ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt u h1)
    refine h2.congr_deriv ?_
    simp [Layer.ampGen, e]
    ring
  have hgrowth_const : T'.pl.growth k t = T'.pl.growth k tk := by
    rcases eq_or_lt_of_le ht.1 with heq | hlt
    · rw [heq]
    have hU : UniqueDiffOn ℝ (Icc tk t) := uniqueDiffOn_Icc hlt
    have hdiff : DifferentiableOn ℝ (fun τ ↦ (R.Rtil τ (T'.pl.tIn k) (e 0)) 0) (Icc tk t) :=
      fun u hu ↦
      ((hderiv u (hera u hu)).mono (fun x hx ↦ hera x hx)).differentiableWithinAt
    have hzero : ∀ u ∈ Ico tk t,
        derivWithin (fun τ ↦ (R.Rtil τ (T'.pl.tIn k) (e 0)) 0) (Icc tk t) u = 0 := by
      intro u hu
      have hu' : u ∈ Icc tk t := ⟨hu.1, hu.2.le⟩
      rw [((hderiv u (hera u hu')).mono (fun x hx ↦ hera x hx)).derivWithin (hU u hu')]
      rw [← hwhat_eq u (hera u hu'), hwhat u ⟨hu.1, hu.2.trans_le ht.2⟩, mul_zero]
    have h := constant_of_derivWithin_zero hdiff hzero t ⟨ht.1, le_rfl⟩
    rw [hgrowth_eq t (hera t ⟨ht.1, le_rfl⟩), hgrowth_eq tk (hera tk ⟨le_rfl, ht.1⟩)]
    exact h
  have hTeq : T'.pl.Theta k t = T'.pl.Theta k tk := by
    change (if k =
        0 then
        T'.pl.base.Theta0 else
         Tower.TowerData.sgnAmp * (T'.pl.ramp k t * (T'.pl.P k).thetaSeed * T'.pl.growth k t)) =
      (if k =
        0 then
        T'.pl.base.Theta0 else
         Tower.TowerData.sgnAmp * (T'.pl.ramp k tk * (T'.pl.P k).thetaSeed * T'.pl.growth k tk))
    rw [ite_eq_right hk0, ite_eq_right hk0, hramp t ht.1, hramp tk le_rfl, hgrowth_const]
  exact ⟨hTeq, hN⟩

/-- The parent amplitude `Theta k` is constant on the free window. -/
private theorem chainR_drive_exit_s_cyl_7_aux_Theta
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hAflat4 : 0 < T'.pl.Aflat4 k)
    (t : ℝ) (ht : t ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1)))) :
    T'.pl.Theta k t = T'.pl.Theta k (T.pl.t k) := by
  obtain ⟨hκ, hk, htk, ht0D, htks, htst, -, htInk, htkm1, -, -, hrampEnd, -⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T k βnext Λnext
      aPrevNext hD c T' t₁ hrun ts hts
  have hrun' := hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hreal, -, -⟩ := hrun'
  obtain ⟨R, hKin, -⟩ := hreal k hk (Nat.le_succ k)
  have htInlt : T'.pl.tIn k < t₁ := by rw [htInk]; linarith
  have hμ :=
    (nbg_regular_along_run g κc Pr K hK χ₀ hχ η b T T' k c βnext Λnext aPrevNext t₁ hrun hreg k hk
        (Nat.le_succ k)
    htInlt).2.1
  have hNpos : 0 < T'.pl.N (k - 1) := by
    change 0 < (if k - 1 = 0 then T'.pl.base.N0 else (T'.pl.P (k - 1)).N)
    split_ifs
    · exact T'.pl.base.N0_pos
    · exact Real.exp_pos _
  have htIntk : T'.pl.tIn k ≤ T.pl.t k := by rw [htInk]; exact htkm1.le
  have hrampEnd' : T'.pl.tIn k + (T'.pl.N (k - 1))⁻¹ ≤ T.pl.t k := by rw [← htk]; exact hrampEnd
  exact (chainR_drive_exit_s_cyl_7_aux_ThetaCore T' k hk hκ t₁ (T.pl.t k)
      (min ts (T'.pl.manStart (k + 1))) htIntk (le_min htks ht0D.le)
    ((min_le_left _ _).trans htst) hrampEnd' hNpos R hKin hμ hΩk0 hAflat4 t ht).1

/-- At the manoeuvre start the gradient amplitude of the parent is close to its flat value:
`Agrad k (manStart (k + 1)) ≤ exp 0.0064 · Aflat k`, given the height band of the free window. -/
theorem chainR_drive_exit
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hreg : T'.RunRegular k t₁) (ts : ℝ) (hts : ts ∈ Icc (T.pl.t k) t₁)
    (hcar : ∀ s ∈ Ico (T.pl.t k) ts, StageCarried Cn T T' k s)
    (hcond : Tower.StageCond T.pl T'.pl k ts)
    (hτk0 : ∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.tauTilt k u = 0)
    (hΩk0 : ∀ u ∈ Ico (T.pl.t k) (min ts (T'.pl.manStart (k + 1))), T'.pl.Omega k u = 0)
    (hyband : (∀ u ∈ Icc (T.pl.t k) (min ts (T'.pl.manStart (k + 1))),
      -1.4e-5 ≤ Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ∧
      Real.log (T'.pl.xiN k u 1 / T'.pl.xiN k (T.pl.t k) 1) ≤ 0.00634)) :
    T'.pl.manStart (k + 1) ≤ ts → T'.pl.Agrad k (T'.pl.manStart (k + 1)) ≤
      Real.exp 0.0064 * T.pl.Aflat k := by
  intro hms
  obtain ⟨hκ, hk, htk, ht0D, htks, htst, -, -, -, hagree, _, -, _, -, -, -, -⟩ :=
    chainR_drive_exit_s_tr_1_aux_consts (hD := hD) (hrun := hrun) (hts := hts)
  set ms := T'.pl.manStart (k + 1)
  have hmin : min ts ms = ms := min_eq_right hms
  have hmsI : ms ∈ Icc (T.pl.t k) (min ts ms) := by rw [hmin]; exact ⟨ht0D.le, le_rfl⟩
  have htkI : T.pl.t k ∈ Icc (T.pl.t k) (min ts ms) := ⟨le_rfl, le_min htks ht0D.le⟩
  obtain ⟨hvms, hyms, -⟩ := chainR_drive_exit_s_tr_1_aux_vertical (hcond := hcond) (u := ms)
      (hu := ⟨ht0D.le, hms⟩) (hτ0 := hτk0 ms hmsI)
  obtain ⟨hvtk, hytk, -⟩ := chainR_drive_exit_s_tr_1_aux_vertical (hcond := hcond) (u := T.pl.t k)
      (hu := ⟨le_rfl, htks⟩) (hτ0 := hτk0 _ htkI)
  have hAflat4 : 0 < T'.pl.Aflat4 k := by
    obtain ⟨⟨hNp, hσeq, hinv⟩, -, -⟩ := chainR_burnin (hD := hD) (hrun := hrun) (hB' := hB')
        (hts := ⟨le_rfl, htks.trans htst⟩)
      (hcar := hcar (T.pl.t k) (by exact ⟨le_rfl, lt_of_lt_of_le ht0D hms⟩)) (hm := hk)
        (hmk := le_rfl)
    have hσp : 0 < (T'.nbg k (T.pl.t k)).sigma κc := by
      by_contra hc
      push Not at hc
      have : 2 / (T'.nbg k (T.pl.t k)).sigma κc ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos (by norm_num) hc
      linarith [inv_pos.2 hNp]
    rw [hσeq] at hσp
    have h2 := Real.sqrt_pos.1 hσp
    exact pos_of_mul_pos_right h2 hκ.le
  have hΘ : T'.pl.Theta k ms = T'.pl.Theta k (T.pl.t k) :=
    chainR_drive_exit_s_cyl_7_aux_Theta (hD := hD) (hrun := hrun) (hreg := hreg)
      (hts := hts) (hΩk0 := hΩk0)
      (hAflat4 := hAflat4) (ht := hmsI)
  obtain ⟨-, hlog⟩ := hyband ms hmsI
  have hratio : T'.pl.xiN k ms 1 ≤ Real.exp 0.00634 * T'.pl.xiN k (T.pl.t k) 1 := by
    have h := Real.exp_le_exp.2 hlog
    rw [Real.exp_log (div_pos hyms hytk)] at h
    rwa [div_le_iff₀ hytk] at h
  have hN : 0 < T'.pl.N k := TowerEstimates.TowerData.amp_ode_aux_N_pos T'.pl k
  have hnorm : ∀ u (y : ℝ), T'.pl.xiN k u = y • e 1 → 0 < y →
      T'.pl.Agrad k u = |T'.pl.Theta k u| * (T'.pl.N k * y) := by
    intro u y hv hy
    unfold Tower.TowerData.Agrad Tower.TowerData.xi
    rw [hv, smul_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hN hy)]
    have : ‖(e 1 : R2)‖ = 1 := by simp [e]
    rw [this, mul_one]
  have hAms := hnorm ms _ hvms hyms
  have hAtk := hnorm (T.pl.t k) _ hvtk hytk
  have hAflat_eq : T.pl.Aflat k =
      |T'.pl.Theta k (T.pl.t k)| * (T'.pl.N k * T'.pl.xiN k (T.pl.t k) 1) := by
    rw [← (hagree k le_rfl).2.2.1]
    unfold Tower.TowerData.Aflat
    rw [htk]; exact hAtk
  have he : Real.exp 0.00634 ≤ Real.exp 0.0064 := Real.exp_le_exp.2 (by norm_num)
  have hΘ0 : 0 ≤ |T'.pl.Theta k (T.pl.t k)| := abs_nonneg _
  rw [hAms, hΘ, hAflat_eq]
  calc |T'.pl.Theta k (T.pl.t k)| * (T'.pl.N k * T'.pl.xiN k ms 1)
      ≤ |T'.pl.Theta k (T.pl.t k)| * (T'.pl.N k * (Real.exp 0.00634 * T'.pl.xiN k (T.pl.t k) 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio hN.le) hΘ0
    _ = Real.exp 0.00634 * (|T'.pl.Theta k (T.pl.t k)| *
        (T'.pl.N k * T'.pl.xiN k (T.pl.t k) 1)) := by ring
    _ ≤ Real.exp 0.0064 * (|T'.pl.Theta k (T.pl.t k)| * (T'.pl.N k * T'.pl.xiN k (T.pl.t k) 1)) :=
        mul_le_mul_of_nonneg_right he (by positivity)

/-- The flat amplitude of the child node background is the burn-in amplitude `Aflat4 (k + 1)`, it is
at least 1 and within a factor `1 ± 2.4·10⁻⁸` of `Aflat k`. -/
theorem theoremHR_chain_at_aux_nbgA4
    (hD : HStageHyps (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cd Cn Cε En Nrow
      (thr4RingOf g K hK Pr Cr χ₀ hχ) Kc b T k βnext)
    (c : Tower.ControlMember Tower.flatScheme) (T' : TowerData g κc Pr) (t₁ : ℝ)
    (hrun : T.IsPartialRun (PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K T' k c
      βnext Λnext aPrevNext t₁) (hB' : T'.BaseOKRing Cn b)
    (hcar : StageCarried Cn T T' k t₁) :
    (T'.nbg (k + 1) t₁).Aflat = T.pl.Aflat4 (k + 1) ∧ 1 ≤ (T'.nbg (k + 1) t₁).Aflat ∧
      (T'.nbg (k + 1) t₁).Aflat ≤ (1 + 2.4e-8) * T.pl.Aflat k ∧ (1 - 2.4e-8) * T.pl.Aflat k ≤
        (T'.nbg (k + 1) t₁).Aflat ∧
      T'.pl.Aflat4 (k + 1) = T.pl.Aflat4 (k + 1) := by
  have hk : 1 ≤ k := hD.hk
  have hκ : 0 < κc := hD.kpos
  have hR := hD.state.1
  have hA := hrun.1
  have ht₁ : T.pl.t k ≤ t₁ := hrun.2.2.2.1
  have htmono : ∀ i j, i ≤ j → j ≤ k → T.pl.t i ≤ T.pl.t j := fun i j hij hjk ↦
    hR.t_mono.monotoneOn (show i ≤ k by omega) (show j ≤ k from hjk) hij
  have ht0 : 0 ≤ T.pl.t k := by have := htmono 0 k (Nat.zero_le _) le_rfl; rwa [hR.t_zero] at this
  have htIn' : T'.pl.tIn (k + 1) = T.pl.t k := by
    change T'.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]; exact (hA.pl.times k le_rfl).1
  have htIn : T.pl.tIn (k + 1) = T.pl.t k := by
    change T.pl.t (k + 1 - 1) = T.pl.t k; rw [Nat.add_sub_cancel]
  have hcore :=
    (chainR_burnin K hK χ₀ hχ η NStar Cr Cd Cn Cε En Nrow Kc b T T' k βnext Λnext aPrevNext c t₁
        t₁ k hD hrun hB'
    ⟨ht₁, le_rfl⟩ hcar hk le_rfl).2.2
  have hc := hcore (T'.pl.tIn (k + 1)) ⟨by rw [htIn']; exact ht0, by rw [htIn']; exact ht₁⟩
  have hNK : T'.NodeKinematics k t₁ := hrun.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hins : T'.node (k + 1) (T'.pl.tIn (k + 1)) = T'.xc (T'.pl.tIn (k + 1)) :=
    hNK.insert (k + 1) (by omega) le_rfl (by rw [htIn']; exact ht₁)
  have hdiff : ∀ i < k + 1, DifferentiableAt ℝ (T'.pl.θL i (T'.pl.tIn (k + 1))) 0 := by
    intro i hi
    have hf := (hA.pl.fields i (by omega) (T.pl.t k) le_rfl).1
    rw [htIn', hf]
    exact (hD.jetsPrefix i (by omega) (T.pl.t k) ⟨htmono i k (by omega) le_rfl, le_rfl⟩).diffθ
  have hAeq' : (T'.nbg (k + 1) t₁).Aflat = T'.pl.Aflat4 (k + 1) :=
    (K0e_nbg_Aflat T' (k + 1) t₁ (by rw [htIn']; exact ht₁) hc.fderiv
      hc.differentiableAt hdiff hins).1
  have hA4eq : T'.pl.Aflat4 (k + 1) = T.pl.Aflat4 (k + 1) := by
    have hbg := Tower.bg_eq_of_agrees T.pl T'.pl k hA.pl (k + 1) le_rfl (by rw [htIn])
        (T.pl.tIn (k + 1)) (by rw [htIn])
    unfold Tower.TowerData.Aflat4 Tower.TowerData.Glt; rw [htIn', ← htIn, hbg]
  have hAeq : (T'.nbg (k + 1) t₁).Aflat = T.pl.Aflat4 (k + 1) := hAeq'.trans hA4eq
  rw [hAeq]
  set s := T.pl.tIn (k + 1) with hsdef
  have hs : s = T.pl.t k := htIn
  have hApos := hR.Aflat_pos
  have hAk := hApos k le_rfl
  have hj : ∀ i < k + 1, SiteJetBoundsRing T (T.epsJRing Cε) i s := fun i hi ↦ by
    rw [hs]; exact hD.jetsPrefix i (by omega) (T.pl.t k) ⟨htmono i k (by omega) le_rfl, le_rfl⟩
  have heps : ∀ i < k + 1, 0 ≤ T.epsJRing Cε i ∧ T.epsJRing Cε i ≤ 1e-8 := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | h1
    · subst h0; exact ⟨hD.eps0.1, hD.eps0.2.1.trans (by norm_num)⟩
    · rw [K0i_epsJRing_succ T Cε i h1]
      refine ⟨(hD.abs10.1 i (by omega)).1, (hD.abs10.2 i (by omega)).trans ?_⟩
      have : (2 : ℝ) ^ (-((i : ℝ) + 1)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
        linarith)
      linarith [mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1e-8)]
  obtain ⟨hAc, hσmono, -⟩ := TowerEstimates.TowerData.aflat_chain T.pl k hR.toStateCore
  have hAmono : ∀ i, i < k + 1 → T.pl.Aflat i ≤ T.pl.Aflat k := fun i hi ↦ by
    have h := hAc i k (by omega) le_rfl
    nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 1e10 by norm_num) (n := k - i), hApos i (by omega)]
  have hApast : ∀ i, i < k + 1 → T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat i := fun i hi ↦ by
    rw [hs]
    exact chainR_burnin_aux_grad _ T Cn k hD.state hκ i (by omega) (T.pl.t k) ⟨htmono i k
      (by omega) le_rfl, le_rfl⟩
  have hAkk : T.pl.Agrad k s = T.pl.Aflat k := by rw [hs]; rfl
  have he : Real.exp 0.123 ≤ 1.1310 := by cega
  have holder : ∑ i ∈ Finset.range k, T.pl.Agrad i s ≤ 1.2e-10 * T.pl.Aflat k := by
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [Finset.sum_range_one]
      have h0 := hApast 0 (by omega)
      have hc := hAc 0 1 (by omega) le_rfl
      rw [pow_one] at hc
      nlinarith [hApos 0 (by omega), Real.exp_pos (0.123 : ℝ)]
    · calc ∑ i ∈ Finset.range k, T.pl.Agrad i s ≤ ∑ i ∈ Finset.range k,
            Real.exp 0.123 * T.pl.Aflat i :=
            Finset.sum_le_sum fun i hi ↦ hApast i (by have := Finset.mem_range.1 hi; omega)
        _ = Real.exp 0.123 * ∑ i ∈ Finset.range k, T.pl.Aflat i := by rw [Finset.mul_sum]
        _ ≤ Real.exp 0.123 * ((1 + 2e-10) * T.pl.Aflat (k - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            have hsplit : ∑ i ∈ Finset.range k, T.pl.Aflat i = ∑ i ∈ Finset.range (k - 1),
                T.pl.Aflat i + T.pl.Aflat (k - 1) := by
              rw [show k = (k - 1) + 1 by omega, Finset.sum_range_succ, Nat.add_sub_cancel]
            have htail : ∑ i ∈ Finset.range (k - 1), T.pl.Aflat i ≤ 2e-10 * T.pl.Aflat (k - 1) := by
              have hterm : ∀ i ∈ Finset.range (k - 1), T.pl.Aflat i ≤
                  (1e10 : ℝ)⁻¹ ^ (k - 1 - i) * T.pl.Aflat (k - 1) := by
                intro i hi
                have hi' := Finset.mem_range.1 hi
                have h := hAc i (k - 1) (by omega) (by omega)
                have hp : 0 < (1e10 : ℝ) ^ (k - 1 - i) := by positivity
                rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ hp]; linarith
              refine (Finset.sum_le_sum hterm).trans ?_
              rw [← Finset.sum_mul]
              have hgeo : ∑ i ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (k - 1 - i) ≤ 2e-10 := by
                have hre : ∑ i ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (k - 1 - i) =
                    ∑ j ∈ Finset.range (k - 1), ((1e10 : ℝ)⁻¹) ^ (j + 1) := by
                  rw [← Finset.sum_range_reflect]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  have hj' := Finset.mem_range.1 hj
                  congr 1; omega
                rw [hre]
                have hq : ∀ n : ℕ, ∑ j ∈ Finset.range n, ((1e10 : ℝ)⁻¹) ^ (j + 1) ≤ 2e-10 := by
                  intro n
                  have h1 : ∑ j ∈ Finset.range n, ((1e10 : ℝ)⁻¹) ^ (j + 1) =
                      (1e10 : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ((1e10 : ℝ)⁻¹) ^ j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
                  rw [h1]
                  have h2 : ∑ j ∈ Finset.range n, ((1e10 : ℝ)⁻¹) ^ j ≤ 2 := by
                    rw [geom_sum_eq (by norm_num : ((1e10 : ℝ)⁻¹) ≠ 1) n,
                      show ((1e10 : ℝ)⁻¹) ^ n - 1 = -(1 - ((1e10 : ℝ)⁻¹) ^ n) by ring,
                      show ((1e10 : ℝ)⁻¹) - 1 = -(1 - (1e10 : ℝ)⁻¹) by ring, neg_div_neg_eq,
                      div_le_iff₀ (by norm_num : (0 : ℝ) < 1 - (1e10 : ℝ)⁻¹)]
                    have : (0 : ℝ) ≤ ((1e10 : ℝ)⁻¹) ^ n := by positivity
                    norm_num; linarith
                  nlinarith
                exact hq _
              nlinarith [hApos (k - 1) (by omega)]
            rw [hsplit]; linarith
        _ ≤ 1.2e-10 * T.pl.Aflat k := by
            have hc := hAc (k - 1) k (by omega) le_rfl
            rw [show k - (k - 1) = 1 by omega, pow_one] at hc
            nlinarith [hApos (k - 1) (by omega), Real.exp_pos (0.123 : ℝ)]
  have hnormA : ∀ i, ‖T.pl.Theta i s • T.pl.xi i s‖ = T.pl.Agrad i s := fun i ↦ by
    unfold Tower.TowerData.Agrad; rw [norm_smul, Real.norm_eq_abs]
  have hGMdef : TowerEstimates.TowerData.GM T.pl (k + 1) s = ∑ i ∈ Finset.range (k + 1),
      T.pl.Theta i s • T.pl.xi i s := rfl
  have hΛ : ∀ i < k + 1, T.pl.Agrad i s ≤ Real.exp 0.123 * T.pl.Aflat k := fun i hi ↦
    (hApast i hi).trans (mul_le_mul_of_nonneg_left (hAmono i hi) (Real.exp_pos _).le)
  have herr0 :=
    (K13_siteErr_le_ring T (T.epsJRing Cε) (k + 1) s (Real.exp 0.123 * T.pl.Aflat k) hj
        (fun i hi ↦ (heps i hi).1)
    (fun i hi ↦ by rw [Nat.add_sub_cancel]; exact hσmono i k (by omega) le_rfl) hΛ).2
  have hUp : TowerEstimates.epsUpTo (T.epsJRing Cε) (k + 1) ≤ 1e-10 + 1e-8 := by
    obtain ⟨hε00, -, hsumP⟩ := Tower.abs10UpTo_of_sched T.pl Cε (k + 1) hD.abs10
    unfold TowerEstimates.epsUpTo
    rw [Finset.sum_range_succ']
    have h1 : ∑ i ∈ Finset.range k, T.epsJRing Cε (i + 1) / 1.84 =
        (∑ j ∈ Finset.range (k + 1), T.pl.epsJ Cε j) / 1.84 := by
      rw [Finset.sum_range_succ' (fun j ↦ T.pl.epsJ Cε j), hε00, add_zero, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [K0i_epsJRing_succ T Cε (i + 1) (by omega)]
    rw [h1]
    have h0 : T.epsJRing Cε 0 / 1.84 ≤ 1e-10 := by
      have := hD.eps0.2.1; have := hD.eps0.1
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.84)]; linarith
    linarith
  have herr : ‖T.pl.Glt (k + 1) s - TowerEstimates.TowerData.GM T.pl (k + 1) s‖ ≤
      2.3e-8 * T.pl.Aflat k := by
    refine herr0.trans ?_
    have h1 : 1.84 * TowerEstimates.epsUpTo (T.epsJRing Cε) (k + 1) *
        (Real.exp 0.123 * T.pl.Aflat k) ≤
        1.84 * (1e-10 + 1e-8) * (1.1310 * T.pl.Aflat k) :=
      mul_le_mul (by nlinarith) (mul_le_mul_of_nonneg_right he hAk.le) (by positivity) (by norm_num)
    nlinarith
  have hA4def : T.pl.Aflat4 (k + 1) = ‖T.pl.Glt (k + 1) s‖ := by unfold Tower.TowerData.Aflat4; rfl
  have hmain : T.pl.Theta k s • T.pl.xi k s = TowerEstimates.TowerData.GM T.pl (k + 1) s -
      ∑ i ∈ Finset.range k,
      T.pl.Theta i s • T.pl.xi i s := by
    rw [hGMdef, Finset.sum_range_succ]; abel
  have holderN : ‖∑ i ∈ Finset.range k, T.pl.Theta i s • T.pl.xi i s‖ ≤ 1.2e-10 * T.pl.Aflat k :=
    (norm_sum_le _ _).trans (by simp_rw [hnormA]; exact holder)
  have hup : T.pl.Aflat4 (k + 1) ≤ (1 + 2.4e-8) * T.pl.Aflat k := by
    rw [hA4def]
    calc ‖T.pl.Glt (k + 1) s‖ ≤ ‖TowerEstimates.TowerData.GM T.pl (k + 1) s‖ + ‖T.pl.Glt (k + 1) s -
          TowerEstimates.TowerData.GM T.pl (k + 1) s‖ := by
          have := norm_add_le (TowerEstimates.TowerData.GM T.pl (k + 1) s) (T.pl.Glt (k + 1) s -
              TowerEstimates.TowerData.GM T.pl (k + 1) s)
          rwa [add_sub_cancel] at this
      _ ≤ (‖∑ i ∈ Finset.range k, T.pl.Theta i s • T.pl.xi i s‖ + ‖T.pl.Theta k s • T.pl.xi k s‖) +
            ‖T.pl.Glt (k + 1) s - TowerEstimates.TowerData.GM T.pl (k + 1) s‖ := by
          gcongr
          rw [hGMdef, Finset.sum_range_succ]; exact norm_add_le _ _
      _ ≤ 1.2e-10 * T.pl.Aflat k + T.pl.Aflat k + 2.3e-8 * T.pl.Aflat k := by
        rw [hnormA k, hAkk]; linarith
      _ ≤ (1 + 2.4e-8) * T.pl.Aflat k := by linarith [hAk]
  have hlo : (1 - 2.4e-8) * T.pl.Aflat k ≤ T.pl.Aflat4 (k + 1) := by
    rw [hA4def]
    have h1 : ‖T.pl.Theta k s • T.pl.xi k s‖ ≤ ‖T.pl.Glt (k + 1) s‖ +
        ‖∑ i ∈ Finset.range k, T.pl.Theta i s • T.pl.xi i s‖ + ‖T.pl.Glt (k + 1) s -
          TowerEstimates.TowerData.GM T.pl (k + 1) s‖ := by
      rw [hmain]
      calc ‖TowerEstimates.TowerData.GM T.pl (k + 1) s - ∑ i ∈ Finset.range k,
            T.pl.Theta i s • T.pl.xi i s‖
          ≤ ‖TowerEstimates.TowerData.GM T.pl (k + 1) s‖ + ‖∑ i ∈ Finset.range k,
            T.pl.Theta i s • T.pl.xi i s‖ := norm_sub_le _ _
        _ ≤ (‖T.pl.Glt (k + 1) s‖ + ‖T.pl.Glt (k + 1) s -
            TowerEstimates.TowerData.GM T.pl (k + 1) s‖) +
              ‖∑ i ∈ Finset.range k, T.pl.Theta i s • T.pl.xi i s‖ := by
            gcongr
            have :=
              norm_sub_le (T.pl.Glt (k + 1) s) (T.pl.Glt (k + 1) s -
                TowerEstimates.TowerData.GM T.pl (k + 1) s)
            rwa [sub_sub_cancel] at this
        _ = _ := by ring
    rw [hnormA k, hAkk] at h1
    nlinarith [hAk]
  have hAbig : (1e10 : ℝ) ≤ T.pl.Aflat k := by
    have h := hAc 0 k (Nat.zero_le _) le_rfl
    rw [TowerEstimates.TowerData.schedule_prefix_aux_aflat0, Nat.sub_zero] at h
    have hp : (1e10 : ℝ) ≤ (1e10 : ℝ) ^ k := by
      calc (1e10 : ℝ) = (1e10 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (1e10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    nlinarith [T.pl.base.A0_ge, pow_nonneg (show (0 : ℝ) ≤ 1e10 by norm_num) k]
  exact ⟨rfl, by nlinarith, hup, hlo, hA4eq⟩

end Chain
end Tower
end EulerBlowup.Ring
