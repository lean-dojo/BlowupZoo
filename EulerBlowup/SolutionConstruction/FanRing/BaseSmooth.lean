/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Evolution.MemberRuns.HistoryFields
import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanKit.WeightedBounds
import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates
import Mathlib.Analysis.Real.Pi.Bounds

public import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness

/-!
# The fan bridge facts of the base

We prove that the growth of each older layer is nonnegative (`fanBridge_growth_nonneg`), and we
prove the tilt and the shear of the base layer (`fanBridge_base_tilt`, `fanBridge_base_shear`), the
smallness of `eps0` (`fanBridge_eps0_small`) and the dictionary of the fan bridge
(`fanBridge_dict`). The scale bounds on `Snd` and `varpiS`, the smoothness of the base and the site
readers are in `EulerBlowup.SolutionConstruction.FanRing.BaseSmooth.Smoothness`.
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology Metric
open scoped ContDiff ENNReal NNReal
namespace EulerBlowup
open BoussinesqBlowup
namespace Ring
namespace SolutionConstruction
open BoussinesqBlowup.Layer BoussinesqBlowup.Tower BoussinesqBlowup.SolutionConstruction
    EulerBlowup.Ring.Tower
variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {pde : Tower.PDEIface g κc Pr}
    {K : (R2 → ℝ) → R2 → R2} {b : Tower.RingBaseParams g}

/-- The first entry of the conjugated propagator is that of `Rhat`. -/
private theorem fanBridge_growth_nonneg_s_for_2_aux_Rtil_e0 {κ : ℝ} {M : ℕ}
    {B : Layer.NodeBackground g}
    (R : Layer.NodeRecipeKin κ M B) (t s : ℝ) :
    (R.Rtil t s (e 0)) 0 = (R.Rhat t s (e 0)) 0 := by
  have h1 : ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (e 0) +
      (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (Real.exp (B.imu s) • e 1)) (e 0) =
        e 0 := by
    ext i; fin_cases i <;> simp [e]
  unfold Layer.NodeRecipeKin.Rtil
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h1]
  simp [e]

/-- The growth of each older layer is nonnegative. -/
theorem fanBridge_growth_nonneg (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (l' : ℕ) (hl'1 : 1 ≤ l') (hl'k : l' ≤ k) :
    ∀ y ∈ Icc (T.pl.tIn l') (T.pl.t k), 0 ≤ T.pl.growth l' y := by
  have hk : 1 ≤ k := by omega
  intro y hy
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hIk : T.pl.t k ∈ T.pl.I k := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older k hk (T.pl.t k) hIk l' hl'1 hl'k
  obtain ⟨R, hKin, -, Kc, hH, -, -⟩ := hst
  have htin : T.pl.tIn l' ∈ Icc (T.pl.tIn l') (T.pl.t k) := ⟨le_rfl, hy.1.trans hy.2⟩
  have h := (hH.growth_pos y hy).le
  have e1 : R.growth y = (R.Rtil y (T.pl.tIn l') (e 0)) 0 := by
    rw [fanBridge_growth_nonneg_s_for_2_aux_Rtil_e0]; rfl
  rw [e1, hKin.Rtil_eq _ htin _ hy] at h
  exact h

/-- The scheduled angles `psi0Sched` sum to at most `0.00691`. -/
private theorem fanBridge_base_tilt_s_rc_2_aux_psi0Sched_sum (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ n, n ≤ k + 1 → ∑ j ∈ Finset.Icc 1 n, T.pl.psi0Sched j ≤ 0.00691 := by
  obtain ⟨-, h2, h3, -⟩ :=
    Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg
      k (hT.state k hk)
  have key : ∀ n, 1 ≤ n → n ≤ k + 1 →
      ∑ j ∈ Finset.Icc 1 n, T.pl.psi0Sched j ≤ 0.00691 - 0.0005 * T.pl.psi0Sched n := by
    intro n hn1 hn
    induction n with
    | zero => omega
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with hm0 | hm1
      · subst hm0
        simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
        have := (h2 1 le_rfl (by omega)).2
        linarith
      · have ih' := ih hm1 (by omega)
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
        have hr := h3 m hm1 (by omega)
        have hp := (h2 (m + 1) (by omega) hn).1
        linarith
  intro n hn
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · subst hn0; simp; norm_num
  · have := key n hn1 hn
    have := (h2 n hn1 hn).1
    linarith

/-- The tilt of the base layer has derivative minus the strain of its unit wave vector by
`Dlt 0`. -/
theorem fanBridge_base_tilt (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1))) :
    HasDerivAt (T.pl.tauTilt 0)
      (-inner ℝ (unitVec (T.pl.xiN 0 u)) ((T.pl.Dlt 0 u) (perp (unitVec (T.pl.xiN 0 u))))) u := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hk1 : 1 ≤ k + 1 := by omega
  have hS := (hT.state (k + 1) hk1).1
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hsum := fanBridge_base_tilt_s_rc_2_aux_psi0Sched_sum NStar Cr Cg K hK χ₀ hχ η T hT (k + 1)
      hk1 (k + 1) (by omega)
  have hψsmall : ∀ s ∈ Icc 0 (T.pl.t (k + 1)), |T.pl.ψ s| < 1 := by
    intro s hs
    have h := hS.S9_sup s hs
    have h2 : ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.pl.psi0Sched j = 2 * ∑ j ∈ Finset.Icc 1 (k + 1),
        T.pl.psi0Sched j := by
      rw [Finset.mul_sum]
    have h3 : ∑ j ∈ Finset.Icc 1 (k + 1),
        2 * (T.pl.steerSched j * T.pl.frakA (j - 1) ^ (-(1 / 3 : ℝ))) =
        ∑ j ∈ Finset.Icc 1 (k + 1), 2 * T.pl.psi0Sched j := by rfl
    rw [h3, h2] at h
    linarith
  have htk0 : 0 < T.pl.t k := by
    have := hSF.t_strictMono (show 0 < k by omega); rwa [hSF.t_zero] at this
  have hu0 : 0 < u := by linarith [hu.1]
  have hev : T.pl.tauTilt 0 =ᶠ[nhds u] T.pl.ψ := by
    filter_upwards [Ioo_mem_nhds hu.1 hu.2] with s hs
    have hs0 : s ∈ Icc 0 (T.pl.t (k + 1)) := ⟨by linarith [hs.1, htk0], hs.2.le⟩
    have hm := hψsmall s hs0
    exact Tower.chain_closed_aux_base_tilt T.pl s ⟨by linarith [(abs_lt.1 hm).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hm).2, Real.pi_gt_three]⟩
  have hψd : HasDerivAt T.pl.ψ (deriv T.pl.ψ u) u := by
    have hd : DifferentiableOn ℝ T.pl.ψ (Icc 0 (T.pl.t (k + 1))) :=
      hrun.smooth.differentiableOn (by simp)
    exact ((hd u ⟨hu0.le, hu.2.le⟩).differentiableAt (Icc_mem_nhds hu0 hu.2)).hasDerivAt
  refine (hψd.congr_of_eventuallyEq hev).congr_deriv ?_
  have hD0 : ∀ v w : R2, inner ℝ v ((T.pl.Dlt 0 u) w) = deriv T.pl.ψ u * inner ℝ v (Jop w) := by
    intro v w
    have hfSt : fderiv ℝ (T.pl.uSt u) 0 = (deriv T.pl.ψ u) • Jop :=
      TowerEstimates.TowerData.steering_site_gradient T.pl u
    have hU : (T.pl.bg 0 u).U u = T.pl.uSt u := by
      funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
    have hD : T.pl.Dlt 0 u = (deriv T.pl.ψ u) • Jop := by
      rw [Tower.TowerData.Dlt, Background.D, hU, hfSt]
    rw [hD, smul_apply, inner_smul_right]
  have hne0 : T.pl.xiN 0 u ≠ 0 := by
    intro h; have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u).1
    rw [h, norm_zero] at h1; exact zero_ne_one h1
  rw [hD0, fan_kit_aux_Jframe _ hne0]
  ring

/-- The rotation rate of the base layer has derivative `κc A_grad sin τ_tilt`. -/
theorem fanBridge_base_shear (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ Ioo (T.pl.t k) (T.pl.t (k + 1))) :
    HasDerivAt (T.pl.Omega 0) (κc * T.pl.Agrad 0 u * Real.sin (T.pl.tauTilt 0 u)) u := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  obtain ⟨hc, hrun⟩ := hT.run k hk
  have hψc : ContinuousOn T.pl.ψ (Icc 0 (T.pl.t (k + 1))) := hrun.smooth.continuousOn
  have hu0 : 0 < u := by
    have := hSF.t_strictMono.monotone (Nat.zero_le k); rw [hSF.t_zero] at this; linarith [hu.1]
  have h := Evolution.Tower.run_solvesStage_aux_Om0 T.pl (T.pl.t (k + 1)) u hψc ⟨hu0, hu.2⟩
  have hfun : T.pl.Omega 0 = T.pl.Om0 := by funext s; simp [Tower.TowerData.Omega]
  rw [hfun]
  refine h.congr_deriv ?_
  obtain ⟨h1, -, hA, -⟩ := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T.pl u
  have hs : Real.sin (T.pl.tauTilt 0 u) = Real.sin (T.pl.ψ u) := by
    have := fan_ident_aux_sin (T.pl.xiN 0 u)
    rw [h1, div_one] at this
    rw [Tower.TowerData.tauTilt, Tower.TowerData.zc, this]
    simp [Tower.TowerData.xiN, frameE2, e]
  rw [hA, hs]

/-- There are site jet errors `epsJRing` with the schedule `Abs10Sched`, holding at every stage, and
the base error is at most `2.7e-4 (e^(-0.05) ψ₀Sched 1)²`. -/
theorem fanBridge_eps0_small (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T) :
    ∃ Cε : ℝ → ℝ, (∀ k, 1 ≤ k → T.pl.Abs10Sched Cε (k + 1)) ∧
      (∀ i : ℕ, ∀ s : ℝ, T.pl.t i ≤ s → s < T.pl.Tstar →
        Tower.SiteJetBoundsRing T (T.epsJRing Cε) i s) ∧
      0 ≤ T.epsJRing Cε 0 ∧ T.epsJRing Cε 0 ≤
        2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2 := by
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have hB := hT.base
  obtain ⟨Cε, hsched, hjets⟩ := hT.jets
  refine ⟨Cε, hsched, hjets, ?_⟩
  have hI1 : T.pl.t 1 ∈ T.pl.I 1 := ⟨le_rfl, (hSF.t_strictMono (Nat.lt_succ_self _)).le⟩
  obtain ⟨-, -, hst, -, -⟩ := hT.older 1 le_rfl (T.pl.t 1) hI1 1 le_rfl le_rfl
  obtain ⟨R, -, -, Kc, hH, -, -⟩ := hst
  have hNm : T.pl.N 1 = (T.pl.P 1).N := by simp [TowerData.N]
  have hNe : Real.exp 1 ≤ T.pl.N 1 := by rw [hNm]; exact hH.gauge.N_ge
  set N : ℝ := T.pl.N 1
  set β : ℝ := (T.pl.P 1).β
  have hβ : 0 < β := (T.pl.P 1).β_pos
  have hβle : β ≤ 1 / 80 := (T.pl.P 1).β_le
  have hN1 : 1 ≤ N := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) hNe
  have hNpos : 0 < N := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hgJ : T.pl.gaugeJ Cε 1 = T.gaugeL Cε 1 := by rfl
  have hg0 : 0 ≤ T.gaugeL Cε 1 := by
    rw [← hgJ]; unfold TowerData.gaugeJ; exact Real.rpow_nonneg hlog0 _
  have heps : T.epsJRing Cε 0 = N ^ (-2 + 2 * β) * T.gaugeL Cε 1 := by rfl
  constructor
  · rw [heps]; exact mul_nonneg (Real.rpow_nonneg hNpos.le _) hg0
  have h1 := (hsched 1 le_rfl).2 1 (by norm_num)
  have hε1 : T.pl.epsJ Cε 1 = N ^ (-(3 * β / 2)) * T.gaugeL Cε 1 := by rfl
  rw [hε1] at h1
  have h22 : (2 : ℝ) ^ (-(((1 : ℕ) : ℝ) + 1)) = 1 / 4 := by norm_num
  rw [h22] at h1
  have hX : 0 < N ^ (3 * β / 2) := Real.rpow_pos_of_pos hNpos _
  have hgle : T.gaugeL Cε 1 ≤ 2.5e-9 * N ^ (3 * β / 2) := by
    have h2 := mul_le_mul_of_nonneg_right h1 hX.le
    rw [mul_comm (N ^ (-(3 * β / 2))) _, mul_assoc, ← Real.rpow_add hNpos, show -(3 * β / 2) +
        3 * β / 2 = 0 by ring,
      Real.rpow_zero, mul_one] at h2
    linarith
  have hL : T.epsJRing Cε 0 ≤ 2.5e-9 := by
    rw [heps]
    calc N ^ (-2 + 2 * β) * T.gaugeL Cε 1 ≤ N ^ (-2 + 2 * β) * (2.5e-9 * N ^ (3 * β / 2)) :=
          mul_le_mul_of_nonneg_left hgle (Real.rpow_nonneg hNpos.le _)
      _ = 2.5e-9 * (N ^ (-2 + 2 * β) * N ^ (3 * β / 2)) := by rw [mul_left_comm]
      _ = 2.5e-9 * N ^ (-2 + 2 * β + 3 * β / 2) := by rw [← Real.rpow_add hNpos]
      _ ≤ 2.5e-9 * 1 :=
        mul_le_mul_of_nonneg_left
            (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)) (by norm_num)
      _ = 2.5e-9 := mul_one _
  have hA0 : T.pl.Aflat 0 = T.pl.base.A0 :=
    BoussinesqBlowup.TowerEstimates.TowerData.schedule_prefix_aux_aflat0 T.pl
  have hψS : T.pl.psi0Sched 1 = 0.45 / Real.sqrt 2 * (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    unfold TowerData.psi0Sched TowerData.steerSched Schedule.steerR TowerData.frakA
    rw [ite_eq_left (by norm_num), show (1 : ℕ) - 1 = 0 from rfl, hA0, hB.normalisation]
  have hs2 : Real.sqrt 2 ≤ 1.415 := by cega
  have hs2pos : 0 < Real.sqrt 2 := by positivity
  have h46 : (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤ 46.42 := by
    have h : (1e5 : ℝ) ≤ (46.42 : ℝ) ^ (3 : ℕ) := by norm_num
    calc (1e5 : ℝ) ^ (1 / 3 : ℝ) ≤
          ((46.42 : ℝ) ^ (3 : ℕ)) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by norm_num) h (by norm_num)
      _ = 46.42 := by norm_num
  have h3 : (1 / 46.42 : ℝ) ≤ (1e5 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), one_div]
    exact inv_anti₀ (by positivity) h46
  have hq : 0.45 / (1.415 : ℝ) ≤ 0.45 / Real.sqrt 2 :=
    div_le_div_of_nonneg_left (by norm_num) hs2pos hs2
  have hψlo : (0.45 / 1.415) * (1 / 46.42) ≤ T.pl.psi0Sched 1 := by
    rw [hψS]; exact mul_le_mul hq h3 (by norm_num) (by positivity)
  have hexp : (0.95 : ℝ) ≤ Real.exp (-0.05) := by have := Real.add_one_le_exp (-0.05 : ℝ); linarith
  have hprod : 0.95 * ((0.45 / 1.415) * (1 / 46.42)) ≤ Real.exp (-0.05) * T.pl.psi0Sched 1 :=
    mul_le_mul hexp hψlo (by norm_num) (Real.exp_pos _).le
  have hsq : (0.95 * ((0.45 / 1.415) * (1 / 46.42))) ^ 2 ≤
      (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hprod 2
  have hR : (2.5e-9 : ℝ) ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched 1) ^ 2 := by linarith
  exact hL.trans hR

/-- The dictionary of the fan bridge for layer `m`: positive flat value, `A_grad` within a factor of
the flat value, `ν |Theta| ≤ 8 √2 √κc A_flat`, and the frequency relations `N_(m-1) ≤ (log N_m)^Cg`,
`N_m ≥ e`. -/
theorem fanBridge_dict (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K) (χ₀ : R2 → ℝ)
    (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hCrle : ∀ β : ℝ, 0 < β → β ≤ 1 / 80 → Cr β ≤ Cg β)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (k : ℕ) (hk : 1 ≤ k) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m ≤ k) (u : ℝ) (hu : u ∈ T.pl.I k) :
    0 < T.pl.Aflat m ∧ T.pl.Agrad m u ≤ 8 * T.pl.Aflat m ∧ T.pl.Aflat m / 2 ≤ T.pl.Agrad m u ∧
    1 ≤ T.pl.Aflat4 m ∧
      T.pl.nu m * |T.pl.Theta m u| ≤ 8 * Real.sqrt 2 * Real.sqrt κc * T.pl.Aflat m ∧
      1 ≤ T.pl.N (m - 1) ∧ T.pl.N (m - 1) ≤ Real.log (T.pl.N m) ^ Cg (T.pl.P m).β ∧
      Real.exp 1 ≤ T.pl.N m := by
  have hκ := hT.kpos
  obtain ⟨hILr, -, hst, -, -⟩ := hT.older k hk u hu m hm1 hmk
  have hIL := hILr.L
  obtain ⟨R, hK, -, Kc, hH, -, -⟩ := hst
  have hG := hH.gauge
  have hSRk : T.StateRed Cg k := (hT.state k hk).1
  have htm : T.pl.t m ≤ u := by
    have h1 : T.pl.t m ≤ T.pl.t k := by
      rcases eq_or_lt_of_le hmk with h | h
      · rw [h]
      · exact (hSRk.t_mono (Set.mem_ofPred.mpr hmk) (Set.mem_ofPred.mpr (le_refl k)) h).le
    exact h1.trans hu.1
  have htIn : T.pl.tIn m ≤ u := by
    have h0 : T.pl.tIn m ≤ T.pl.t m := by
      change T.pl.t (m - 1) ≤ T.pl.t m
      have hmm := hSRk.man_mem m hm1 hmk
      exact (hmm.1.trans hmm.2).le
    exact h0.trans htm
  obtain ⟨hAlo, hAhi⟩ := hIL.A_window u ⟨htIn, le_rfl⟩ htm
  have hAflat : 0 < T.pl.Aflat m := by
    have hSRm : T.StateRed Cg m := (hT.state m hm1).1
    exact hSRm.Aflat_pos m le_rfl
  have hNm : T.pl.N m = (T.pl.P m).N := by simp [TowerData.N, show m ≠ 0 by omega]
  have hNe : Real.exp 1 ≤ T.pl.N m := by rw [hNm]; exact hG.N_ge
  have hNpos : 0 < T.pl.N m := (Real.exp_pos 1).trans_le hNe
  have hSF := staircase_facts_ring NStar Cr Cg T hT
  have htIn0 : 0 ≤ T.pl.tIn m := by
    rw [show T.pl.tIn m = T.pl.t (m - 1) from rfl, ← hSF.t_zero]; exact hSF.t_strictMono.monotone
        (Nat.zero_le _)
  have htInT : T.pl.tIn m < T.pl.Tstar := lt_of_le_of_lt (htIn.trans hu.2) (hSF.t_lt (k + 1))
  have hc := hcore (T.pl.tIn m) htIn0 htInT
  obtain ⟨Cε, -, hjets⟩ := hT.jets
  have hdiff : ∀ i < m, DifferentiableAt ℝ (T.pl.θL i (T.pl.tIn m)) 0 := fun i hi ↦
    (hjets i (T.pl.tIn m) (hSF.t_strictMono.monotone (show i ≤ m - 1 by omega)) htInT).diffθ
  have hins : T.node m (T.pl.tIn m) = T.xc (T.pl.tIn m) := hSRk.node_ins m hm1 (by omega)
  have hAf : (T.nbg m u).Aflat = T.pl.Aflat4 m :=
    (Tower.K0e_nbg_Aflat T m u htIn hc.fderiv hc.differentiableAt hdiff hins).1
  have hAf4 : 1 ≤ T.pl.Aflat4 m := by rw [← hAf]; exact hG.Aflat.1
  have hxi : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖T.pl.xiN m u‖ := by
    have h : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN u‖ := (hH.stretch u ⟨htIn, le_rfl⟩).1
    rwa [← hK.xiN_eq u ⟨htIn, le_rfl⟩] at h
  have h2inv : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by cas
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hxipos : 0 < ‖T.pl.xiN m u‖ := lt_of_lt_of_le (by rw [h2inv]; positivity) hxi
  have hxiinv : ‖T.pl.xiN m u‖⁻¹ ≤ Real.sqrt 2 := by
    rw [h2inv] at hxi
    have := inv_anti₀ (by positivity) hxi
    rwa [inv_inv] at this
  have hAgrad : T.pl.Agrad m u = |T.pl.Theta m u| * (T.pl.N m * ‖T.pl.xiN m u‖) := by
    unfold TowerData.Agrad TowerData.xi; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hNpos]
  have hNT : T.pl.N m * |T.pl.Theta m u| = T.pl.Agrad m u * ‖T.pl.xiN m u‖⁻¹ := by grind
  have hν : T.pl.nu m * |T.pl.Theta m u| =
      Real.sqrt (κc / T.pl.Aflat4 m) * (T.pl.Agrad m u * ‖T.pl.xiN m u‖⁻¹) := by
    unfold TowerData.nu; rw [← hNT]; ring
  have hsq : Real.sqrt (κc / T.pl.Aflat4 m) ≤ Real.sqrt κc := by
    apply Real.sqrt_le_sqrt
    exact div_le_self hκ.le hAf4
  refine ⟨hAflat, hAhi, hAlo, hAf4, ?_, hG.Nprev.1, ?_, hNe⟩
  · rw [hν]
    have hA0 : 0 ≤ T.pl.Agrad m u := by unfold TowerData.Agrad; positivity
    calc Real.sqrt (κc / T.pl.Aflat4 m) * (T.pl.Agrad m u * ‖T.pl.xiN m u‖⁻¹)
        ≤ Real.sqrt κc * (8 * T.pl.Aflat m * Real.sqrt 2) :=
          mul_le_mul hsq (mul_le_mul hAhi hxiinv (by positivity) (by positivity)) (by positivity)
            (Real.sqrt_nonneg _)
      _ = 8 * Real.sqrt 2 * Real.sqrt κc * T.pl.Aflat m := by ring
  · have h := hG.Nprev.2
    unfold LayerParams.gauge at h
    rw [← hNm] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le ?_ (hCrle _ (T.pl.P m).β_pos (T.pl.P m).β_le))
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hNe

end SolutionConstruction
end Ring
end EulerBlowup
