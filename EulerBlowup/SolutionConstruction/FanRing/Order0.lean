/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.TowerEstimates.OlderLayers.Rates.ScheduleSizes
import Mathlib.Analysis.Real.Pi.Bounds

import EulerBlowup.SolutionConstruction.FanRing.BaseSmooth
public import EulerBlowup.SolutionConstruction.FanRing.FanBounds
import CAS.CEGA
public import BoussinesqBlowup.SolutionConstruction.TimeRegularity.FanOrderZero.Bounds

/-!
# The fan at order zero

The stage and the slow form of the fan bridge (`fanBridge_stage`, `fanBridge_sform`) and the fan
bounds at order zero (`fan_order0_ring`).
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

variable {g : RingGeom} {κc : ℝ} {Pr : Profiles} {K : (R2 → ℝ) → R2 → R2}
    {b : Tower.RingBaseParams g}

/-- Kinematic facts of layer `m` on a stage: nonzero wave vectors and smooth growth, amplitude
`whatD`, rotation rate `Omega` and tilt rate `Theta`. -/
private theorem fan_order0_ring_s_cyl_4_aux_kinfacts (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u))
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.pl.I k₁) :
    ContDiffOn ℝ ∞ (T.pl.xiN m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.pl.Dlt m) (Icc (T.pl.tIn m) t') ∧
    (∀ u ∈ Icc (T.pl.tIn m) t', T.pl.xiN m u ≠ 0) ∧
    ContDiffOn ℝ ∞ (T.pl.growth m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.pl.whatD m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.pl.Omega m) (Icc (T.pl.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.pl.Theta m) (Icc (T.pl.tIn m) t') := by
  obtain ⟨htIn, hst, hxs, hRj, -, -⟩ :=
    fanBridge_kin_facts NStar Cr Cg K hK χ₀ hχ η T hT hcore m k₁ hm hmk t' ht'
  obtain ⟨thr4, Kc, hKc, hNring⟩ := hΘ.nring
  obtain ⟨hD, -⟩ := fanBridge_bg_coeff_smooth NStar Cr Cg K hK χ₀ hχ η T hT hΘ thr4 Kc hKc hNring
      hΘ.cg hΘ.cutR m k₁ hmk t' ht'
  have hDeq : ∀ u ∈ Icc (T.pl.tIn m) t', (T.pl.bg m t').D u = T.pl.Dlt m u := by
    intro u hu; simp only [TowerData.Dlt, Background.D, TowerData.bg, min_self, min_eq_left hu.2]
  have hD' : ContDiffOn ℝ ∞ (T.pl.Dlt m) (Icc (T.pl.tIn m) t') := hD.congr fun u hu ↦
      (hDeq u hu).symm
  have hne : ∀ u ∈ Icc (T.pl.tIn m) t', T.pl.xiN m u ≠ 0 := by
    intro u hu h0
    have h := hst u hu
    rw [h0, norm_zero] at h
    have : (0 : ℝ) < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  have hmem : T.pl.tIn m ∈ Icc (T.pl.tIn m) t' := ⟨le_rfl, htIn.le⟩
  have hslice : ContDiffOn ℝ ∞ (fun t ↦ T.pl.Rhat m t (T.pl.tIn m)) (Icc (T.pl.tIn m) t') :=
    hRj.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ mk_mem_prod ht hmem)
  have hvec : ContDiffOn ℝ ∞ (fun t ↦ T.pl.Rhat m t (T.pl.tIn m) (e 0)) (Icc (T.pl.tIn m) t') :=
    hslice.clm_apply contDiffOn_const
  have hc0 : ContDiffOn ℝ ∞ (fun t ↦ T.pl.Rhat m t (T.pl.tIn m) (e 0) 0) (Icc (T.pl.tIn m) t') :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvec
  have hc1 : ContDiffOn ℝ ∞ (fun t ↦ T.pl.Rhat m t (T.pl.tIn m) (e 0) 1) (Icc (T.pl.tIn m) t') :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvec
  have hgr : ContDiffOn ℝ ∞ (T.pl.growth m) (Icc (T.pl.tIn m) t') := hc0.congr fun t _ ↦ by
    unfold TowerData.growth; rfl
  have hwd : ContDiffOn ℝ ∞ (T.pl.whatD m) (Icc (T.pl.tIn m) t') := hc1.congr fun t _ ↦ by
    unfold TowerData.whatD; rfl
  have hramp : ContDiff ℝ ∞ (T.pl.ramp m) := by
    have : T.pl.ramp m = fun t ↦ Pr.wb (T.pl.N (m - 1) * (t - T.pl.tIn m)) := rfl
    rw [this]; exact Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hm0 : m ≠ 0 := by omega
  refine ⟨hxs, hD', hne, hgr, hwd, ?_, ?_⟩
  · have : T.pl.Omega m = fun t ↦
        TowerData.sgnAmp * (T.pl.nu m *
          (T.pl.ramp m t * (T.pl.P m).thetaSeed * T.pl.whatD m t)) := by
      funext t; simp [TowerData.Omega, hm0]
    rw [this]
    exact contDiffOn_const.mul
        (contDiffOn_const.mul ((hramp.contDiffOn.mul contDiffOn_const).mul hwd))
  · have : T.pl.Theta m = fun t ↦
        TowerData.sgnAmp * (T.pl.ramp m t * (T.pl.P m).thetaSeed * T.pl.growth m t) := by
      funext t; simp [TowerData.Theta, hm0]
    rw [this]
    exact contDiffOn_const.mul ((hramp.contDiffOn.mul contDiffOn_const).mul hgr)

/-- The ring tower specification gives the order-zero fan facts of its planar tower. -/
theorem fanOrder0Facts_ring (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    SolutionConstruction.FanOrder0Facts NStar T.pl where
  core := hT.toCore
  windows := hT.windows
  older := fun k hk t' ht m h1 h2 ↦
    ⟨(hT.older k hk t' ht m h1 h2).1.L, (hT.older k hk t' ht m h1 h2).2.1⟩
  sizes := fun k hk ↦
    let h := Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg k
      (hT.state k hk)
    ⟨h.1, h.2.1⟩
  psi_smooth := fun k hk ↦ by
    obtain ⟨_, hrun⟩ := hT.run k hk; exact hrun.smooth
  kin := fan_order0_ring_s_cyl_4_aux_kinfacts NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore

/-- On the manoeuvre of stage `k`: `|Omega_k| ≤ 3.3 σ_flat`, `|τ_tilt| ≤ 1.35 ψ₀` and the slow time
at the stage end is positive. -/
theorem fanBridge_stage (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (k : ℕ) :
    0 < T.pl.psi0 (k + 1) ∧ 0 < T.pl.Aflat k ∧
    T.pl.Aflat k / 2 ≤ T.pl.Agrad k (T.pl.manStart (k + 1)) ∧
    (∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), |T.pl.Omega k u| ≤
      3.3 * T.pl.sigmaFlat k) ∧
    (∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), |T.pl.tauTilt k u| ≤
      1.35 * T.pl.psi0 (k + 1)) ∧
    0 < T.pl.slow k (T.pl.t (k + 1)) :=
  SolutionConstruction.fan_order0_aux_stage T.pl
    (fanOrder0Facts_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hΘ.core) k

/-- The site gradient of the first `i` layers is within `∑ eps σ_flat` of the sum of their
conjugated shear rotations. -/
private theorem fanBridge_sform_s_cyl_4_aux_coeff (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ)
    (i : ℕ) (t' : ℝ)
    (h : ∀ i' < i, Tower.SiteJetBoundsRing T eps i' t') :
    ‖T.pl.Dlt i t' - ((deriv T.pl.ψ t') • Jop +
        ∑ i' ∈ Finset.range i, (T.conjFactor i' t' * T.pl.Omega i' t') •
          ContinuousLinearMap.smulRight (innerSL ℝ (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t'))
            (perp (‖T.pl.xi i' t'‖⁻¹ • T.pl.xi i' t')))‖ ≤ ∑ i' ∈ Finset.range i,
              eps i' * T.pl.sigmaFlat i' := by
  have hmem : ∀ i' ∈ Finset.range i, i' < i := fun i' hi' ↦ Finset.mem_range.mp hi'
  have hdSt : DifferentiableAt ℝ (T.pl.uSt t') 0 := by
    have hev : T.pl.uSt t' =ᶠ[nhds 0] ⇑((deriv T.pl.ψ t') • Jop) := by
      filter_upwards [Metric.ball_mem_nhds (0 : R2) (by norm_num : (0 : ℝ) < 2)] with y hy
      rw [smul_apply, Tower.TowerData.uSt,
        TowerEstimates.TowerData.steering_site_gradient_aux2 Pr.H Pr.hH y (by simpa using hy)]
    exact ((deriv T.pl.ψ t') • Jop).differentiableAt.congr_of_eventuallyEq hev
  have hfSt : fderiv ℝ (T.pl.uSt t') 0 = (deriv T.pl.ψ t') • Jop :=
    TowerEstimates.TowerData.steering_site_gradient T.pl t'
  have hdu : ∀ i' ∈ Finset.range i, DifferentiableAt ℝ (T.pl.uL i' t') 0 :=
    fun i' hi' ↦ (h i' (hmem i' hi')).diffu
  have hU : (T.pl.bg i t').U t' = fun x ↦ T.pl.uSt t' x + ∑ i' ∈ Finset.range i,
      T.pl.uL i' t' x := by
    funext x; simp [Tower.TowerData.bg, Tower.TowerData.Ult]
  have hD : T.pl.Dlt i t' = fderiv ℝ (T.pl.uSt t') 0 + ∑ i' ∈ Finset.range i,
      fderiv ℝ (T.pl.uL i' t') 0 := by
    rw [Tower.TowerData.Dlt, Background.D, hU,
        fderiv_fun_add hdSt (DifferentiableAt.fun_sum hdu), fderiv_fun_sum hdu]
  rw [hD, hfSt, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)
  exact (h i' (hmem i' hi')).vel

/-- The true strain of the parent is bounded by the shear rotations of the older layers, weighted by
the squared angle between the wave vectors, plus the site jet errors. -/
private theorem fanBridge_sform (T : Tower.TowerData g κc Pr) (eps : ℕ → ℝ) (k : ℕ) (t : ℝ)
    (hjets : ∀ i < k, Tower.SiteJetBoundsRing T eps i t) :
    |T.pl.Strue k t| ≤ (∑ i ∈ Finset.range k,
        |T.conjFactor i t * T.pl.Omega i t| * ‖unitVec (T.pl.xiN k t) -
        unitVec (T.pl.xi i t)‖ ^ 2) +
      ∑ i ∈ Finset.range k, eps i * T.pl.sigmaFlat i := by
  -- A zero wave vector gives `Strue = 0 / 0 = 0`, and the right side is nonnegative.
  by_cases hn0 : T.pl.xiN k t = 0
  · have hS0 : T.pl.Strue k t = 0 := by unfold Tower.TowerData.Strue; simp [hn0]
    have hE := (norm_nonneg _).trans (fanBridge_sform_s_cyl_4_aux_coeff T eps k t hjets)
    have h1 : 0 ≤ ∑ i ∈ Finset.range k, |T.conjFactor i t * T.pl.Omega i t| *
        ‖unitVec (T.pl.xiN k t) - unitVec (T.pl.xi i t)‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by positivity
    rw [hS0, abs_zero]
    linarith
  set n : R2 := T.pl.xiN k t with hn
  set DMc : R2 →L[ℝ] R2 := (deriv T.pl.ψ t) • Jop +
      ∑ i' ∈ Finset.range k, (T.conjFactor i' t * T.pl.Omega i' t) •
        ContinuousLinearMap.smulRight (innerSL ℝ (‖T.pl.xi i' t‖⁻¹ • T.pl.xi i' t))
          (perp (‖T.pl.xi i' t‖⁻¹ • T.pl.xi i' t))
    with hDMc
  have hErr : ‖T.pl.Dlt k t - DMc‖ ≤ ∑ i' ∈ Finset.range k, eps i' * T.pl.sigmaFlat i' :=
    fanBridge_sform_s_cyl_4_aux_coeff T eps k t hjets
  have hunitEq : ∀ i' ∈ Finset.range k, ‖T.pl.xi i' t‖⁻¹ • T.pl.xi i' t =
      unitVec (T.pl.xi i' t) := by
    intro i' _; simp [unitVec, one_div]
  have hPi : ∀ v : R2, inner ℝ n ((ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) (perp n)) =
      -(inner ℝ n (perp v)) ^ 2 := by
    intro v
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
      (chain_drive_classfacts_aux_perp v n).1]
    have : inner ℝ (perp v) n = inner ℝ n (perp v) := real_inner_comm _ _
    rw [this]; ring
  have hclassM : inner ℝ n ((DMc - deriv T.pl.ψ t • Jop) (perp n)) =
      -∑ i' ∈ Finset.range k, (T.conjFactor i' t * T.pl.Omega i' t) *
        inner ℝ n (perp (unitVec (T.pl.xi i' t))) ^ 2 := by
    rw [hDMc, add_sub_cancel_left]
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_sum, real_inner_smul_right, hPi]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [hunitEq i' hi']; ring
  have hS : T.pl.Strue k t =
      (∑ i' ∈ Finset.range k, (T.conjFactor i' t * T.pl.Omega i' t) *
        inner ℝ n (perp (unitVec (T.pl.xi i' t))) ^ 2 -
      inner ℝ n ((T.pl.Dlt k t - DMc) (perp n))) / ‖n‖ ^ 2 := by
    unfold TowerData.Strue
    rw [← hn]
    have : (T.pl.Dlt k t) (perp n) - deriv T.pl.ψ t • perp (perp n) =
        (DMc - deriv T.pl.ψ t • Jop) (perp n) + (T.pl.Dlt k t - DMc) (perp n) := by
      have hJ : Jop (perp n) = perp (perp n) := by
        ext j; fin_cases j <;> simp [Jop, perp, e, EuclideanSpace.inner_single_left]
      simp only [sub_apply, smul_apply, hJ]; abel
    rw [this, inner_add_right, hclassM]
    ring
  have hnhat : ∀ v : R2, ‖v‖ = 1 → inner ℝ n (perp v) ^ 2 ≤ ‖unitVec n - v‖ ^ 2 * ‖n‖ ^ 2 := by
    intro v hv
    have h4 := (chain_drive_classfacts_aux_perp (unitVec n) v).2.2.2
    rw [hv, one_pow, mul_one] at h4
    have hsc : inner ℝ (unitVec n) (perp v) = (1 / ‖n‖) * inner ℝ n (perp v) := by
      unfold unitVec; rw [real_inner_smul_left]
    rw [hsc] at h4
    have : inner ℝ n (perp v) ^ 2 = ((1 / ‖n‖) * inner ℝ n (perp v)) ^ 2 * ‖n‖ ^ 2 := by
      field_simp
    rw [this]; exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
  have hunit : ∀ i', T.pl.xi i' t ≠ 0 → ‖unitVec (T.pl.xi i' t)‖ = 1 := by
    intro i' hne
    unfold unitVec; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
        one_div_mul_cancel (norm_ne_zero_iff.2 hne)]
  have hpn : ‖perp n‖ = ‖n‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two];
        simp [perp, e]; ring_nf
  rw [hS, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖n‖ ^ 2), div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' _ ↦ ?_)) ?_
  · rw [abs_mul, abs_pow, sq_abs, mul_assoc]
    by_cases hxi0 : T.pl.xi i' t = 0
    · -- A zero wave vector of an older layer contributes `perp 0 = 0`.
      have h0 : unitVec (T.pl.xi i' t) = 0 := by rw [hxi0]; simp [unitVec]
      have hp0 : perp (0 : R2) = 0 := by ext j; fin_cases j <;> simp [perp, e]
      rw [h0, hp0, inner_zero_right, zero_pow two_ne_zero, mul_zero]
      positivity
    exact mul_le_mul_of_nonneg_left (hnhat _ (hunit i' hxi0)) (abs_nonneg _)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
    rw [hpn]
    have : ‖n‖ * (‖T.pl.Dlt k t - DMc‖ * ‖n‖) = ‖T.pl.Dlt k t - DMc‖ * ‖n‖ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hErr (sq_nonneg _)

set_option maxHeartbeats 800000 in
-- 233956 heartbeats: 6 `nlinarith`, 9 `omega`, 7 `norm_num`; 89-line proof, 10-line statement
/-- On stage `k` the true strain is at most `52 Ξ`, with `Ξ` a bound on `∑ ψ₀ varpiS`. -/
private theorem fan_order0_ring_s_cyl_4_aux_strue (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hF : SolutionConstruction.FanOrder0Facts NStar T.pl) (Ξ : ℝ)
    (hΞ : ∀ k, ∑ m ∈ Finset.range k, T.pl.psi0 (m + 1) * T.pl.varpiS m ≤ Ξ)
    (k : ℕ) (hk : 1 ≤ k) (t' : ℝ) (ht' : t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1)))
    (hT' : t' < T.pl.Tstar) :
    |T.pl.Strue k t'| ≤ 52 * Ξ := by
  have htc : t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)) := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨hκ, _, hmono, _, _, _⟩ := SolutionConstruction.fan_order0_aux_facts T.pl hF k hk t' htc
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  obtain ⟨hsz, hszS, -⟩ :=
    Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg
      (k + 1) (hT.state (k + 1) (by omega))
  obtain ⟨Cε, habs, hjets, _, hε0⟩ := fanBridge_eps0_small NStar Cr Cg K hK χ₀ hχ η T hT
  obtain ⟨hε, -⟩ := habs k hk
  have hlay := SolutionConstruction.fan_order0_aux_layer T.pl hF k hk t' htc
  have hSJ : ∀ i < k, Tower.SiteJetBoundsRing T (T.epsJRing Cε) i t' := fun i hi ↦
    hjets i t' ((hmono i k hi.le (by omega)).trans ht'.1) hT'
  have hS := fanBridge_sform T (T.epsJRing Cε) k t' hSJ
  have hexp7 : Real.exp 1e-7 ≤ 1.0000002 := by cega
  obtain ⟨hxk, -, hτk, -⟩ := hlay k le_rfl
  have hψk := (hsz (k + 1) (by omega) le_rfl)
  have hτk' : |T.pl.tauTilt k t'| < Real.pi / 2 :=
    hτk.trans_lt (by nlinarith [Real.pi_gt_three, hψk.2.1])
  obtain ⟨-, hek⟩ := SolutionConstruction.fan_order0_aux_unit_e1 (T.pl.xiN k t') hxk hτk'
  have hterm : ∀ i ∈ Finset.range k,
      |T.conjFactor i t' * T.pl.Omega i t'| * ‖unitVec (T.pl.xiN k t') -
          unitVec (T.pl.xi i t')‖ ^ 2 +
          T.epsJRing Cε i * T.pl.sigmaFlat i ≤
        52 * (T.pl.psi0 (i + 1) * T.pl.varpiS i) := by
    intro i hi'
    have hi := Finset.mem_range.1 hi'
    obtain ⟨hxi, -, hτi, hσψ⟩ := hlay i hi.le
    have hψi := hsz (i + 1) (by omega) (by omega)
    have hψSi := hszS (i + 1) (by omega) (by omega)
    have hanti := SolutionConstruction.fan_order0_aux_psi_anti T.pl hFS i k hi.le
    have hτi' : |T.pl.tauTilt i t'| < Real.pi / 2 :=
      hτi.trans_lt (by nlinarith [Real.pi_gt_three, hψi.2.1])
    obtain ⟨-, hei⟩ := SolutionConstruction.fan_order0_aux_unit_e1 (T.pl.xiN i t') hxi hτi'
    have hui : unitVec (T.pl.xi i t') = unitVec (T.pl.xiN i t') :=
      TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T.pl i) _
    have hdiff : ‖unitVec (T.pl.xiN k t') - unitVec (T.pl.xi i t')‖ ≤ 3.33 * T.pl.psi0 (i + 1) := by
      rw [hui]
      calc ‖unitVec (T.pl.xiN k t') - unitVec (T.pl.xiN i t')‖
          = ‖(unitVec (T.pl.xiN k t') - e 1) - (unitVec (T.pl.xiN i t') - e 1)‖ := by congr 1; abel
        _ ≤ ‖unitVec (T.pl.xiN k t') - e 1‖ + ‖unitVec (T.pl.xiN i t') - e 1‖ := norm_sub_le _ _
        _ ≤ |T.pl.tauTilt k t'| + |T.pl.tauTilt i t'| := add_le_add hek hei
        _ ≤ 1.662 * T.pl.psi0 (k + 1) + 1.662 * T.pl.psi0 (i + 1) := add_le_add hτk hτi
        _ ≤ 3.33 * T.pl.psi0 (i + 1) := by nlinarith [hψi.1, hanti]
    have hΩ := SolutionConstruction.fan_order0_aux_shear T.pl hF k hk i hi.le t' htc
    have hσ0 : 0 ≤ T.pl.sigmaFlat i := Real.sqrt_nonneg _
    obtain ⟨hc1, hc2⟩ := (hSJ i hi).conj
    have hc0 : 0 ≤ T.conjFactor i t' := (Real.exp_pos _).le.trans hc1
    have hcΩ : |T.conjFactor i t' * T.pl.Omega i t'| ≤ 1.0000002 * (3.3 * T.pl.sigmaFlat i) := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_mul (hc2.trans hexp7) hΩ (abs_nonneg _) (by norm_num)
    have h1 : |T.conjFactor i t' * T.pl.Omega i t'| * ‖unitVec (T.pl.xiN k t') -
        unitVec (T.pl.xi i t')‖ ^ 2 ≤
        36.6 * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ^ 2) := by
      have hsq : ‖unitVec (T.pl.xiN k t') - unitVec (T.pl.xi i t')‖ ^ 2 ≤
          (3.33 * T.pl.psi0 (i + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      calc |T.conjFactor i t' * T.pl.Omega i t'| * ‖unitVec (T.pl.xiN k t') -
            unitVec (T.pl.xi i t')‖ ^ 2
          ≤ (1.0000002 * (3.3 * T.pl.sigmaFlat i)) * (3.33 * T.pl.psi0 (i + 1)) ^ 2 :=
            mul_le_mul hcΩ hsq (sq_nonneg _) (by positivity)
        _ = (1.0000002 * 36.59337) * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ^ 2) := by ring
        _ ≤ 36.6 * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ^ 2) := by
          nlinarith [mul_nonneg hσ0 (sq_nonneg (T.pl.psi0 (i + 1)))]
    have h2 : T.epsJRing Cε i * T.pl.sigmaFlat i ≤
        2.7e-4 * (T.pl.sigmaFlat i * T.pl.psi0 (i + 1) ^ 2) := by
      have hεi : T.epsJRing Cε i ≤ 2.7e-4 * (Real.exp (-0.05) * T.pl.psi0Sched (i + 1)) ^ 2 := by
        rcases Nat.eq_zero_or_pos i with rfl | hip
        · simpa using hε0
        · have hepsEq : T.epsJRing Cε i = T.pl.epsJ Cε i := by
            simp [Tower.TowerData.epsJRing, Tower.TowerData.epsJ, Tower.TowerData.gaugeL,
                Tower.TowerData.gaugeJ, Layer.LayerParams.gauge,
              Tower.TowerData.N, show i ≠ 0 by omega]
          rw [hepsEq]; exact (hε i (by omega)).2
      have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
      have hle : Real.exp (-0.05) * T.pl.psi0Sched (i + 1) ≤ T.pl.psi0 (i + 1) :=
        (mul_le_mul_of_nonneg_right hexp hψSi.1.le).trans hψi.2.2.1
      have hsq : (Real.exp (-0.05) * T.pl.psi0Sched (i + 1)) ^ 2 ≤ T.pl.psi0 (i + 1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hψSi.1.le) hle 2
      nlinarith [mul_le_mul_of_nonneg_right
          (hεi.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) hσ0]
    nlinarith [hσψ, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      mul_nonneg hσ0 (sq_nonneg (T.pl.psi0 (i + 1))),
        Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) < 2.0164 by norm_num)]
  refine hS.trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hΞ k) (by norm_num)

/-- On stage `k`, the site velocity gradient of each older layer is within `2.7e-4 √2 ψ₀ varpiS` of
its conjugated shear rotation, and its swirl gradient within `2.7e-4 ψ₀² A_grad` of `Theta ξ`. -/
private theorem fan_order0_ring_s_cyl_4_aux_err (NStar Cr Cg : ℝ → ℝ) (K : (R2 → ℝ) → (R2 → R2))
    (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hF : SolutionConstruction.FanOrder0Facts NStar T.pl) (k : ℕ) (hk : 1 ≤ k) (l' : ℕ)
    (hl1 : 1 ≤ l') (hl : l' < k)
    (t' : ℝ) (ht' : t' ∈ Ico (T.pl.t k) (T.pl.t (k + 1))) (hT' : t' < T.pl.Tstar) :
    ‖Reg.siteD T.pl l' t' - (T.conjFactor l' t' * T.pl.Omega l' t') •
      Layer.shearCLM (T.pl.xi l' t')‖ ≤
      (2.7e-4 * Real.sqrt 2) * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') ∧
    ‖Reg.siteG T.pl l' t' - T.pl.Theta l' t' • T.pl.xi l' t'‖ ≤
      2.7e-4 * (T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t') := by
  have htc : t' ∈ Icc (T.pl.t k) (T.pl.t (k + 1)) := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨hκ, _, hmono, _, _, _⟩ := SolutionConstruction.fan_order0_aux_facts T.pl hF k hk t' htc
  obtain ⟨hsz, hszS, -⟩ :=
    Tower.schedule_sizes_ring (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) T Cg
      (k + 1) (hT.state (k + 1) (by omega))
  obtain ⟨Cε, habs, hjets⟩ := hT.jets
  obtain ⟨hε, -⟩ := habs k hk
  have hj : Tower.SiteJetBoundsRing T (T.epsJRing Cε) l' t' :=
    hjets l' t' ((hmono l' k hl.le (by omega)).trans ht'.1) hT'
  have hepsEq : T.epsJRing Cε l' = T.pl.epsJ Cε l' := by
    simp [Tower.TowerData.epsJRing, Tower.TowerData.epsJ, Tower.TowerData.gaugeL,
        Tower.TowerData.gaugeJ,
        Layer.LayerParams.gauge, Tower.TowerData.N, show l' ≠ 0 by omega]
  obtain ⟨-, -, -, hσψ⟩ := SolutionConstruction.fan_order0_aux_layer T.pl hF k hk t' htc l' hl.le
  have hψi := hsz (l' + 1) (by omega) (by omega)
  have hψSi := hszS (l' + 1) (by omega) (by omega)
  have hεψ : T.pl.epsJ Cε l' ≤ 2.7e-4 * T.pl.psi0 (l' + 1) ^ 2 := by
    obtain ⟨-, hεi⟩ := hε l' (by omega)
    have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
    have hle : Real.exp (-0.05) * T.pl.psi0Sched (l' + 1) ≤ T.pl.psi0 (l' + 1) :=
      (mul_le_mul_of_nonneg_right hexp hψSi.1.le).trans hψi.2.2.1
    have hsq : (Real.exp (-0.05) * T.pl.psi0Sched (l' + 1)) ^ 2 ≤ T.pl.psi0 (l' + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hψSi.1.le) hle 2
    exact hεi.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hσ0 : 0 ≤ T.pl.sigmaFlat l' := Real.sqrt_nonneg _
  have hA0 : 0 ≤ T.pl.Agrad l' t' := by unfold TowerData.Agrad; positivity
  constructor
  · have hv := hj.vel
    rw [← SolutionConstruction.fan_order0_aux_shearCLM, hepsEq] at hv
    calc ‖Reg.siteD T.pl l' t' - (T.conjFactor l' t' * T.pl.Omega l' t') •
          Layer.shearCLM (T.pl.xi l' t')‖ ≤ T.pl.epsJ Cε l' * T.pl.sigmaFlat l' := hv
      _ ≤ 2.7e-4 * T.pl.psi0 (l' + 1) ^ 2 * T.pl.sigmaFlat l' := mul_le_mul_of_nonneg_right hεψ hσ0
      _ = 2.7e-4 * (T.pl.sigmaFlat l' * T.pl.psi0 (l' + 1) ^ 2) := by ring
      _ ≤ 2.7e-4 * (Real.sqrt 2 * (T.pl.psi0 (l' + 1) * T.pl.varpiS l')) :=
        mul_le_mul_of_nonneg_left hσψ (by norm_num)
      _ = (2.7e-4 * Real.sqrt 2) * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := by ring
  · have hθ := hj.theta
    rw [hepsEq] at hθ
    calc ‖Reg.siteG T.pl l' t' - T.pl.Theta l' t' • T.pl.xi l' t'‖ ≤
          T.pl.epsJ Cε l' * T.pl.Agrad l' t' := hθ
      _ ≤ 2.7e-4 * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' := mul_le_mul_of_nonneg_right hεψ hA0
      _ = _ := by ring

/-- The fan bounds at order zero, `FanBoundsR T 0`, for a ring tower with its thresholds and a flat
background swirl at the centre. -/
theorem fan_order0_ring (NStar Cr Cg : ℝ → ℝ)
    (K : (R2 → ℝ) → (R2 → R2)) (hK : Ring3D.KaxiFacts g.r₀ K)
    (χ₀ : R2 → ℝ) (hχ : Layer.IsCorrectorBumpN g χ₀) (η : ℝ → ℝ)
    (T : Tower.TowerData g κc Pr)
    (hT : Tower.TowerSpecRing (Tower.PDEIface.ofPDE g κc Pr K hK χ₀ hχ η b) K NStar Cr Cg b T)
    (hΘ : ThresholdsR NStar Cr Cg K hK χ₀ hχ b T)
    (hcore : ∀ u : ℝ, 0 ≤ u → u < T.pl.Tstar → HasFDerivAt T.GamBar (0 : R2 →L[ℝ] ℝ) (T.xc u)) :
    FanBoundsR T 0 := by
  have hF := fanOrder0Facts_ring NStar Cr Cg K hK χ₀ hχ η T hT hΘ hcore
  have hκ := hT.kpos
  have hFS := SolutionConstruction.fan_sched NStar T.pl hT.toCore
  have hcur : ∀ l k, l ≤ k → T.pl.psi0 (l + 1) ≤ ∑ m ∈ Finset.Icc l k,
      T.pl.psi0 (m + 1) * T.pl.varpiS m ^ 0 := by
    intro l k hlk
    simp only [pow_zero, mul_one]
    exact Finset.single_le_sum (f := fun m ↦ T.pl.psi0 (m + 1)) (fun m _ ↦ (hFS.pos m).1.le)
      (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
  have hU : ∀ l k, l ≤ k → 1 ≤ T.pl.Ufan l k 0 := by
    intro l k hlk
    unfold TowerData.Ufan
    rw [le_div_iff₀ (hFS.pos l).1, one_mul]; exact hcur l k hlk
  have hlev : ∀ k, ∀ u ∈ Icc (T.pl.t k) (T.pl.t (k + 1)), 0 <
      inner ℝ (perp (T.pl.xiN (k + 1) u)) (T.pl.xiN k u) :=
    fun k u hu ↦ (hT.drive k u hu).2.2.2.1
  refine ⟨?_, ?_, ⟨0, fun i hi hi0 ↦ by omega⟩, ⟨0, fun i hi hi0 ↦ by omega⟩, ?err, ?_,
      ?_, ?_, ?_, ?_,
    fun k hk ↦ SolutionConstruction.fan_order0_aux_smooth_field T.pl hF k hk⟩
  case err =>
    refine ⟨2.7e-4 * Real.sqrt 2, fun i hi k hk l' hl1 hl t' ht' hT' ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp only [iteratedDerivWithin_zero]
    obtain ⟨hD, hG⟩ := fan_order0_ring_s_cyl_4_aux_err NStar Cr Cg K hK χ₀ hχ η T hT hF k hk l'
        hl1 hl t' ht' hT'
    have hU1 := hU l' k hl.le
    have hψ0 : 0 ≤ T.pl.psi0 (l' + 1) := (hFS.pos l').1.le
    have hϖ0 : 0 ≤ T.pl.varpiS l' := (hFS.pos l').2.le
    have hA0 : 0 ≤ T.pl.Agrad l' t' := by unfold TowerData.Agrad; positivity
    have hs1 : 1 ≤ Real.sqrt 2 := by norm_num
    constructor
    · calc _ ≤ (2.7e-4 * Real.sqrt 2) * (T.pl.psi0 (l' + 1) * T.pl.varpiS l') := hD
        _ = (2.7e-4 * Real.sqrt 2) * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * 1 := by ring
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.pl.psi0 (l' + 1) * T.pl.varpiS l' * T.pl.Ufan l' k 0 :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
    · calc _ ≤ 2.7e-4 * (T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t') := hG
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * 1 := by
          nlinarith [hs1, mul_nonneg (sq_nonneg (T.pl.psi0 (l' + 1))) hA0]
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.pl.psi0 (l' + 1) ^ 2 * T.pl.Agrad l' t' * T.pl.Ufan l' k 0 :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
  · refine ⟨1.662, fun i hi k hk l hl t' ht' _ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    obtain ⟨-, -, hτ, -⟩ := SolutionConstruction.fan_order0_aux_layer T.pl hF k hk t'
        ⟨ht'.1, ht'.2.le⟩ l hl
    exact hτ.trans (mul_le_mul_of_nonneg_left (hcur l k hl) (by norm_num))
  · refine ⟨3.3, fun i hi k hk l hl t' ht' _ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    have h := SolutionConstruction.fan_order0_aux_shear T.pl hF k hk l hl t' ⟨ht'.1, ht'.2.le⟩
    have hσ : 0 ≤ T.pl.sigmaFlat l := Real.sqrt_nonneg _
    calc |T.pl.Omega l t'| ≤ 3.3 * T.pl.sigmaFlat l * 1 := by linarith
      _ ≤ 3.3 * T.pl.sigmaFlat l * T.pl.Ufan l k 0 :=
        mul_le_mul_of_nonneg_left (hU l k hl) (by positivity)
  · obtain ⟨Ξ, hΞ⟩ := hFS.xi_sum 1
    refine ⟨52 * Ξ, fun i hi k hk t' ht' hT' ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    exact fan_order0_ring_s_cyl_4_aux_strue NStar Cr Cg K hK χ₀ hχ η T hT hF Ξ
        (fun k ↦ by simpa using hΞ k) k hk t' ht' hT'
  · refine ⟨11, fun i hi k s hs j hj ↦ ?_⟩
    obtain ⟨hψ, hAf, hA, hΩ, hτ, hS⟩ := SolutionConstruction.fan_order0_aux_stage T.pl hF k
    have hms := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hms
    have hC : ∀ u ∈ Icc (T.pl.manStart (k + 1)) (T.pl.t (k + 1)), -1 ≤ T.pl.childC k u ∧
        T.pl.childC k u ≤ 7 := by
      intro u hu
      have hd := hT.drive k u ⟨hms.1.le.trans hu.1, hu.2⟩
      exact ⟨(hd.2.2.2.2.2.2.1 u ⟨hms.1.le.trans hu.1, le_rfl⟩).2 hu.1, hd.2.2.2.2.1 hu.1⟩
    have hdress' : ∃ d : ReducedSystem.Dressing,
        (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.Λ s| ≤ 0.00032 ∧ |d.ηadd s| ≤ 2e-4) ∧
        ReducedSystem.SolvesDressedRs (T.pl.psi0 (k + 1)) d (fun s ↦
          T.pl.tauTilt k (T.pl.ofSlow k s) / T.pl.psi0 (k + 1)) (T.pl.zOf k) 0
          (T.pl.slow k (T.pl.t (k + 1))) := by
      obtain ⟨d, -, h0, hbig, hsmall, hsol⟩ := hT.dress k
      refine ⟨d, fun s' ↦ ?_, hsol⟩
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rcases Nat.eq_zero_or_pos k with h | h
        · obtain ⟨εR, ηR, _, hε1, _, hη1, hbx⟩ := h0 h
          exact ⟨(hbx.eps1 s').trans (by linarith), by rw [hbx.lam s', abs_zero]; norm_num,
              (hbx.eta s').trans (by linarith)⟩
        · have hb := hbig (by omega)
          exact ⟨hb.eps1 s', hb.lam s', (hb.eta s').trans (by norm_num)⟩
      · have hb := hsmall hk
        exact ⟨(hb.eps1 s').trans (by norm_num), (hb.lam s').trans (by norm_num),
            (hb.eta s').trans (by norm_num)⟩
    have h := SolutionConstruction.fan_order0_aux_leverSlow T.pl hκ k _ rfl hS hψ hA hAf hΩ hC hτ
        hdress' s hs j hj
    interval_cases i
    · rw [iteratedDerivWithin_zero]; exact h.1.trans (by norm_num)
    · rw [iteratedDerivWithin_one]; exact h.2
  · refine ⟨0.0015, fun i hi k s hs ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp only [iteratedDerivWithin_zero]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hT.slotbox k s hs
    exact ⟨h1, h2, h3, h4.trans (by norm_num), h5.trans (by norm_num)⟩
  · intro k hk
    exact (SolutionConstruction.fan_order0_aux_smooth_k T.pl hF k hk
      (hlev k)).1
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨_, hrun1⟩ := hT.run 1 le_rfl
      have h12 : T.pl.t 1 ≤ T.pl.t (1 + 1) := by
        have h := (hT.state 2 (by norm_num)).1.t_mono
        exact (h.le_iff_le (by simp) (by simp)).2 (by norm_num)
      exact SolutionConstruction.fan_order0_aux_smooth_zero T.pl hF
          (hrun1.smooth.mono (Icc_subset_Icc_right h12))
        (hlev 0)
    · exact (SolutionConstruction.fan_order0_aux_smooth_k T.pl hF k hk
        (hlev k)).2

end SolutionConstruction
end Ring
end EulerBlowup
