/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Kit.SmoothODE
import BoussinesqBlowup.Original.TowerEstimates.OlderLayers.Rates
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

public import BoussinesqBlowup.Original.SolutionConstruction.TimeRegularity.FanBounds
import CAS.CEGA

/-!
# The fan at order zero

Proves the fan bounds at order zero (`fan_order0`). On each stage every layer has vorticity at most
`3.3 sigmaFlat`, nonzero wave vectors and a tilt at most `1.662 psi0 (i + 1)`, the tilts decrease
with the layer, and `|Strue k|` is bounded by the older shears and the jet errors
(`fan_order0_aux_layer`). The tilts, shears, amplitudes and wave vectors of every layer, the
stirrer speed and the child tilt are smooth on their stages (`fan_order0_aux_smooth_field`). The
facts the estimates use are packaged as `FanOrder0Facts` and provided by a planar tower
specification (`fanOrder0Facts_of_spec`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace BoussinesqBlowup
namespace SolutionConstruction

open Layer Tower

variable {κ : ℝ} {Pr : Profiles}

open Reg

/-- The facts about a planar tower that the order-zero fan estimates use, provided by both
specifications. -/
structure FanOrder0Facts (NStar : ℝ → ℝ) (T : TowerData κ Pr) : Prop where
  /-- The tower satisfies the shared specification. -/
  core : TowerSpecCore NStar T
  /-- The windows of the older layers hold during every stage. -/
  windows : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, m + 1 ≤ k → T.WindowsB m (T.tIn m) t'
  /-- The older layers satisfy `IntervalL` and, once abandoned, `Abandoned`. -/
  older : ∀ k, 1 ≤ k → ∀ t' ∈ T.I k, ∀ m, 1 ≤ m → m ≤ k →
    T.IntervalL m (T.tIn m) t' ∧ (m + 1 ≤ k → T.Abandoned m (T.t (m + 1)) t')
  /-- The tilt sizes are at most `0.0069` and close to the scheduled ones. -/
  sizes : ∀ k, 1 ≤ k → (∀ m, 1 ≤ m → m ≤ k → 0 < T.psi0 m ∧ T.psi0 m ≤ 0.0069 ∧
      Real.exp (-0.042) * T.psi0Sched m ≤ T.psi0 m ∧ T.psi0 m ≤ Real.exp 4e-7 * T.psi0Sched m) ∧
    (∀ m, 1 ≤ m → m ≤ k + 1 → 0 < T.psi0Sched m ∧ T.psi0Sched m ≤ 0.0069)
  /-- The stirrer angle is smooth up to the end of every stage. -/
  psi_smooth : ∀ k, 1 ≤ k → ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t (k + 1)))
  /-- The kinematic quantities of every layer are smooth over its life, with nonzero wave vector. -/
  kin : ∀ m k₁, 1 ≤ m → m ≤ k₁ → ∀ t' ∈ T.I k₁,
    ContDiffOn ℝ ∞ (T.xiN m) (Icc (T.tIn m) t') ∧ ContDiffOn ℝ ∞ (T.Dlt m) (Icc (T.tIn m) t') ∧
    (∀ u ∈ Icc (T.tIn m) t', T.xiN m u ≠ 0) ∧
    ContDiffOn ℝ ∞ (T.growth m) (Icc (T.tIn m) t') ∧ ContDiffOn ℝ ∞ (T.whatD m) (Icc (T.tIn m) t') ∧
    ContDiffOn ℝ ∞ (T.Omega m) (Icc (T.tIn m) t') ∧ ContDiffOn ℝ ∞ (T.Theta m) (Icc (T.tIn m) t')

/-- Bookkeeping facts on stage `k`: `κ > 0`, the time lies in the stage, increasing times, positive
flat values, entry before parking, and `t 0 = 0`. -/
theorem fan_order0_aux_facts {NStar : ℝ → ℝ} (T : TowerData κ Pr) (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (t' : ℝ) (ht' : t' ∈ Icc (T.t k) (T.t (k + 1))) :
    0 < κ ∧ t' ∈ T.I k ∧ (∀ i j, i ≤ j → j ≤ k + 1 → T.t i ≤ T.t j) ∧
    (∀ l, l ≤ k + 1 → 0 < T.Aflat l) ∧
      (∀ l, l ≤ k → T.tIn l ≤ T.t l) ∧ T.t 0 = 0 := by
  have hκ := hF.core.kpos
  have hSR := (hF.core.state (k + 1) (by omega))
  have hmono : ∀ i j, i ≤ j → j ≤ k + 1 → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  refine ⟨hκ, ht', hmono, fun l hl ↦ hSR.Aflat_pos l hl, fun l hl ↦ ?_, hSR.t_zero⟩
  change T.t (l - 1) ≤ T.t l
  exact hmono _ _ (Nat.sub_le l 1) (by omega)

/-- On stage `k` every layer up to `k` has vorticity at most `3.3 sigmaFlat`. -/
theorem fan_order0_aux_shear {NStar : ℝ → ℝ} (T : TowerData κ Pr) (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (hl : l ≤ k) (t' : ℝ) (ht' : t' ∈ Icc (T.t k) (T.t (k + 1))) :
    |T.Omega l t'| ≤ 3.3 * T.sigmaFlat l := by
  obtain ⟨hκ, hI, hmono, hAf, htIn, _⟩ := fan_order0_aux_facts T hF k hk t' ht'
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · have hW := hF.windows k hk t' hI 0 (by omega)
    have ht1 : T.t 1 ≤ t' := (hmono 1 k hk (by omega)).trans ht'.1
    have htIn0 : T.tIn 0 ≤ t' :=
      (htIn 0 (Nat.zero_le _)).trans ((hmono 0 k (Nat.zero_le _) (by omega)).trans ht'.1)
    have hclock := hW.clock t' ⟨htIn0, le_rfl⟩ (by simpa using ht1)
    have hgrad :=
      hW.grad (T.t (0 + 1)) ⟨(htIn 0 (Nat.zero_le _)).trans (hmono 0 1 (by omega) (by omega)),
      by simpa using ht1⟩ (hmono 0 (0 + 1) (by omega) (by omega))
    have h := (WindowKit.child_sweep_band_aux_Omega T hκ 0 t' (hAf 0 (by omega)) hclock hgrad).1
    have hσ : 0 ≤ T.sigmaFlat 0 := Real.sqrt_nonneg _
    linarith
  · have hL := (hF.older k hk t' hI l hl1 hl).1
    exact hL.Omega_le t' ⟨(htIn l hl).trans ((hmono l k hl (by omega)).trans ht'.1), le_rfl⟩
      ((hmono l k hl (by omega)).trans ht'.1)

/-- On stage `k` every built layer has tilt at most `1.35 psi0 (l + 1)`. -/
private theorem fan_order0_aux_tilt_pos {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (l : ℕ) (hl1 : 1 ≤ l) (hl : l ≤ k) (t' : ℝ)
    (ht' : t' ∈ Icc (T.t k) (T.t (k + 1))) :
    |T.tauTilt l t'| ≤ 1.35 * T.psi0 (l + 1) := by
  obtain ⟨_, hI, hmono, hAf, htIn, _⟩ := fan_order0_aux_facts T hF k hk t' ht'
  have hψ : 0 < T.psi0 (l + 1) :=
    ((hF.sizes (k + 1) (by omega)).1 (l + 1)
      (by omega) (by omega)).1
  rcases lt_or_eq_of_le hl with hlt | rfl
  · have hab := ((hF.older k hk t' hI l hl1 hl).2 (by omega)).tilt t'
      ⟨(hmono (l + 1) k hlt (by omega)).trans ht'.1, le_rfl⟩
    rw [abs_of_nonneg hab.1]; linarith [hab.2]
  · have h := (hF.core.state (l + 1) (by omega)).lever_tilt l le_rfl t' ht'
    by_cases hms : t' ≤ T.manStart (l + 1)
    · rw [h.1 hms, abs_zero]; positivity
    · exact h.2 (le_of_lt (not_le.1 hms))

/-- The tilt of `z` is `arg z - π / 2` when that lies in `(-π, π]`. -/
private theorem fan_order0_aux_tau (z : ℂ) (hz : z ≠ 0)
    (hφ : Complex.arg z - Real.pi / 2 ∈ Ioc (-Real.pi) Real.pi) :
    Complex.arg (z * (starRingEnd ℂ) Complex.I) = Complex.arg z - Real.pi / 2 := by
  rw [Complex.conj_I]
  have h := Complex.arg_mul hz (neg_ne_zero.2 Complex.I_ne_zero)
    (by rw [Complex.arg_neg_I, ← sub_eq_add_neg]; exact hφ)
  rw [h, Complex.arg_neg_I, sub_eq_add_neg]

/-- On stage `k` the base tilt is at most `1.662 psi0 1`. -/
private theorem fan_order0_aux_tilt_zero {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (t' : ℝ) (ht' : t' ∈ Icc (T.t k) (T.t (k + 1))) :
    |T.tauTilt 0 t'| ≤ 1.662 * T.psi0 1 := by
  obtain ⟨_, hI, hmono, hAf, htIn, _⟩ := fan_order0_aux_facts T hF k hk t' ht'
  obtain ⟨hsz, -⟩ := hF.sizes (k + 1) (by omega)
  obtain ⟨hψ1, hψ1', -⟩ := hsz 1 le_rfl (by omega)
  obtain ⟨_, hψ2', -⟩ := hsz 2 (by norm_num) (by omega)
  have h21 : T.psi0 2 ≤ T.psi0 1 := (SolutionConstruction.fan_sched NStar T hF.core).psi_mono 0
  have hτ1 : |T.tauTilt 1 t'| ≤ 1.35 * T.psi0 2 :=
    fan_order0_aux_tilt_pos T hF k hk 1 le_rfl hk t' ht'
  have hπ := Real.pi_gt_three
  have ht1 : T.t 1 ≤ t' := (hmono 1 k hk (by omega)).trans ht'.1
  have htIn0 : T.tIn 0 ≤ t' :=
    (htIn 0 (Nat.zero_le _)).trans ((hmono 0 k (Nat.zero_le _) (by omega)).trans ht'.1)
  have hδ := (hF.windows k hk t' hI 0 (by omega)).angle t' ⟨htIn0, le_rfl⟩ (by simpa using ht1)
  simp only [Nat.zero_add] at hδ
  have hx0 : T.xiN 0 t' ≠ 0 := by
    intro h
    have := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T t').1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hx1 : T.xiN 1 t' ≠ 0 := by
    intro h
    have hA :=
      ((hF.older k hk t' hI 1 le_rfl hk).1.A_window t' ⟨(htIn 1 hk).trans ht1, le_rfl⟩ ht1).1
    have hA0 : T.Agrad 1 t' = 0 := by
      unfold TowerData.Agrad TowerData.xi; rw [h, smul_zero, norm_zero, mul_zero]
    linarith [hAf 1 (by omega)]
  have hz0 : T.zc 0 t' ≠ 0 := BoussinesqBlowup.TowerEstimates.lab_angle_of_tilt_aux_ne _ hx0
  have hz1 : T.zc 1 t' ≠ 0 := BoussinesqBlowup.TowerEstimates.lab_angle_of_tilt_aux_ne _ hx1
  have hτ1' : |T.tauTilt 1 t'| < Real.pi / 2 := by linarith
  have hφ1 : Complex.arg (T.zc 1 t') = T.tauTilt 1 t' + Real.pi / 2 :=
    (TowerEstimates.lab_angle_of_tilt (T.xiN 1 t') hx1 hτ1').1
  have hτ1b := abs_le.1 hτ1
  have hφ0 : Complex.arg (T.zc 0 t') = T.delta 0 t' + (T.tauTilt 1 t' + Real.pi / 2) := by
    rw [← hφ1]
    refine BoussinesqBlowup.TowerEstimates.TowerData.fan_bookkeeping_aux_arg _ _ hz0 hz1 ?_
    change T.delta 0 t' + Complex.arg (T.zc 1 t') ∈ Ioc (-Real.pi) Real.pi
    rw [hφ1]; constructor <;> nlinarith [hδ.1, hδ.2]
  have hτ0 : T.tauTilt 0 t' = T.delta 0 t' + T.tauTilt 1 t' := by
    have h : T.tauTilt 0 t' = Complex.arg (T.zc 0 t') - Real.pi / 2 :=
      fan_order0_aux_tau (T.zc 0 t') hz0 (by rw [hφ0]; constructor <;> nlinarith [hδ.1, hδ.2])
    rw [h, hφ0]; ring
  rw [hτ0]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (by nlinarith [hδ.1] : 0 ≤ T.delta 0 t')]
  nlinarith [hδ.2]

/-- A vector with tilt below `π / 2` has unit vector within its tilt of `e_1`. -/
theorem fan_order0_aux_unit_e1 (v : R2) (hv : v ≠ 0)
    (hτ : |Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)| < Real.pi / 2) :
    ‖unitVec v‖ = 1 ∧ ‖unitVec v - e 1‖ ≤
      |Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)| := by
  set τ := Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I) with hτdef
  have hu : ‖unitVec v‖ = 1 := by
    unfold unitVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      one_div_mul_cancel (norm_ne_zero_iff.2 hv)]
  refine ⟨hu, ?_⟩
  have hrep := (TowerEstimates.lab_angle_of_tilt v hv hτ).2
  rw [← hτdef] at hrep
  have h1 : unitVec v 1 = Real.cos τ := by rw [hrep]; simp [e]
  have hsq : ‖unitVec v - e 1‖ ^ 2 = 2 - 2 * Real.cos τ := by
    rw [(chain_drive_classfacts_aux_perp (unitVec v) (unitVec v)).2.2.1 hu, h1]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := τ)
  have hle : ‖unitVec v - e 1‖ ^ 2 ≤ |τ| ^ 2 := by rw [hsq, sq_abs]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg τ) two_ne_zero).1 hle

/-- `|Strue k|` is at most the older shears times the squared distances of the unit wave vectors,
plus the jet errors. -/
private theorem fan_order0_aux_sform (T : TowerData κ Pr) (eps : ℕ → ℝ) (k : ℕ) (t : ℝ)
    (hjets : ∀ i < k, SiteJetBounds T eps i t) (hxi : ∀ i < k, T.xi i t ≠ 0) (hn0 : T.xiN k t ≠ 0) :
    |T.Strue k t| ≤ (∑ i ∈ Finset.range k, |T.Omega i t| * ‖unitVec (T.xiN k t) -
        unitVec (T.xi i t)‖ ^ 2) +
      ∑ i ∈ Finset.range k, eps i * T.sigmaFlat i := by
  set n : R2 := T.xiN k t with hn
  have hErr := (TowerEstimates.TowerData.site_coefficients_perturbed T eps k t hjets).1
  have hPi : ∀ v : R2, inner ℝ n ((ContinuousLinearMap.smulRight (innerSL ℝ v) (perp v)) (perp n)) =
      -(inner ℝ n (perp v)) ^ 2 := by
    intro v
    rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, real_inner_smul_right,
      (chain_drive_classfacts_aux_perp v n).1]
    have : inner ℝ (perp v) n = inner ℝ n (perp v) := real_inner_comm _ _
    rw [this]; ring
  have hclassM : inner ℝ n ((TowerEstimates.TowerData.DM T k t - deriv T.ψ t • Jop) (perp n)) =
      -∑ i' ∈ Finset.range k, T.Omega i' t * inner ℝ n (perp (unitVec (T.xi i' t))) ^ 2 := by
    simp only [TowerEstimates.TowerData.DM, classMGradient, TowerEstimates.TowerData.OmegaS,
        add_sub_cancel_left,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, inner_sum, real_inner_smul_right, hPi]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS : T.Strue k t = (∑ i' ∈ Finset.range k,
      T.Omega i' t * inner ℝ n (perp (unitVec (T.xi i' t))) ^ 2 -
      inner ℝ n ((T.Dlt k t - TowerEstimates.TowerData.DM T k t) (perp n))) / ‖n‖ ^ 2 := by
    unfold TowerData.Strue
    rw [← hn]
    have : (T.Dlt k t) (perp n) - deriv T.ψ t • perp (perp n) =
        (TowerEstimates.TowerData.DM T k t - deriv T.ψ t • Jop) (perp n) +
          (T.Dlt k t - TowerEstimates.TowerData.DM T k t) (perp n) := by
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
  have hunit : ∀ i' ∈ Finset.range k, ‖unitVec (T.xi i' t)‖ = 1 := by
    intro i' hi'
    have hne : T.xi i' t ≠ 0 := hxi i' (Finset.mem_range.1 hi')
    unfold unitVec
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      one_div_mul_cancel (norm_ne_zero_iff.2 hne)]
  have hpn : ‖perp n‖ = ‖n‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [perp, e]
    ring_nf
  rw [hS, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ‖n‖ ^ 2), div_le_iff₀ (by positivity)]
  refine (abs_sub _ _).trans ?_
  rw [add_mul, Finset.sum_mul]
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i' hi' ↦ ?_)) ?_
  · rw [abs_mul, abs_pow, sq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnhat _ (hunit i' hi')) (abs_nonneg _)
  · refine (abs_real_inner_le_norm _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
    rw [hpn]
    have : ‖n‖ * (‖T.Dlt k t - TowerEstimates.TowerData.DM T k t‖ * ‖n‖) =
        ‖T.Dlt k t - TowerEstimates.TowerData.DM T k t‖ * ‖n‖ ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hErr (sq_nonneg _)

/-- The tilts decrease with the layer. -/
theorem fan_order0_aux_psi_anti (T : TowerData κ Pr) (hFS : FanSched T) (i k : ℕ) (hik : i ≤ k) :
    T.psi0 (k + 1) ≤ T.psi0 (i + 1) := by
  induction k with
  | zero => rw [Nat.le_zero.1 hik]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hik with h | h
    · exact (hFS.psi_mono n).trans (ih (Nat.lt_succ_iff.1 h))
    · rw [h]

/-- On stage `k` each layer `i ≤ k` has nonzero wave vectors, tilt at most `1.662 psi0 (i + 1)`, and
`sigmaFlat psi0^2 ≤ sqrt 2 psi0 varpi`. -/
theorem fan_order0_aux_layer {NStar : ℝ → ℝ} (T : TowerData κ Pr) (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (t' : ℝ) (ht' : t' ∈ Icc (T.t k) (T.t (k + 1))) (i : ℕ) (hi : i ≤ k) :
    T.xiN i t' ≠ 0 ∧ T.xi i t' ≠ 0 ∧ |T.tauTilt i t'| ≤ 1.662 * T.psi0 (i + 1) ∧
      T.sigmaFlat i * T.psi0 (i + 1) ^ 2 ≤ Real.sqrt 2 * (T.psi0 (i + 1) * T.varpiS i) := by
  obtain ⟨hκ, hI, hmono, hAf, htIn, _⟩ := fan_order0_aux_facts T hF k hk t' ht'
  have hSR := (hF.core.state (k + 1) (by omega))
  have hψ : 0 < T.psi0 (i + 1) :=
    ((hF.sizes (k + 1) (by omega)).1 (i + 1)
      (by omega) (by omega)).1
  have hN := TowerEstimates.TowerData.amp_ode_aux_N_pos T i
  have hms := hSR.man_mem (i + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hms
  have hAwin : ∀ u, T.t i ≤ u → u ≤ T.t (i + 1) ∨ u = t' → T.Aflat i / 2 ≤ T.Agrad i u := by
    intro u hu1 hu2
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T (T.t 0)).2.2.1
      have : T.Aflat 0 = T.Agrad 0 u := by unfold TowerData.Aflat; rw [h2, h1]
      linarith [hAf 0 (by omega)]
    · rcases hu2 with hu2 | rfl
      · have huI : u ∈ T.I i := ⟨hu1, hu2⟩
        exact ((hF.older i hi1 u huI i hi1 le_rfl).1.A_window u
            ⟨(htIn i hi).trans hu1, le_rfl⟩ hu1).1
      · exact ((hF.older k hk u hI i hi1 hi).1.A_window u ⟨(htIn i hi).trans hu1, le_rfl⟩ hu1).1
  have hti : T.t i ≤ t' := (hmono i k hi (by omega)).trans ht'.1
  have hAt := hAwin t' hti (Or.inr rfl)
  have hAms := hAwin (T.manStart (i + 1)) hms.1.le (Or.inl hms.2.le)
  have hxi : T.xi i t' ≠ 0 := by
    intro h
    have : T.Agrad i t' = 0 := by unfold TowerData.Agrad; rw [h, norm_zero, mul_zero]
    linarith [hAf i (by omega)]
  have hxiN : T.xiN i t' ≠ 0 := by
    intro h; apply hxi; unfold TowerData.xi; rw [h, smul_zero]
  have hτ : |T.tauTilt i t'| ≤ 1.662 * T.psi0 (i + 1) := by
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · exact fan_order0_aux_tilt_zero T hF k hk t' ht'
    · exact (fan_order0_aux_tilt_pos T hF k hk i hi1 hi t' ht').trans (by nlinarith)
  refine ⟨hxiN, hxi, hτ, ?_⟩
  have hσ : T.sigmaFlat i ≤ Real.sqrt 2 * Real.sqrt (κ * T.Agrad i (T.manStart (i + 1))) := by
    unfold TowerData.sigmaFlat
    rw [← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  unfold TowerData.varpiS
  have h0 : 0 ≤ T.psi0 (i + 1) ^ 2 := sq_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hσ h0]

/-- A derivative bound inside an interval gives the bound on the derivative within the interval. -/
private theorem fan_order0_aux_dwbound (f f' : ℝ → ℝ) (a b M : ℝ) (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt f (f' x) x) (hM : ∀ x ∈ Ioo a b, |f' x| ≤ M) :
    ∀ x ∈ Icc a b, |derivWithin f (Icc a b) x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ((a + b) / 2) ⟨by linarith, by linarith⟩)
  have hslope' : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → |slope f x y| ≤ M := by
    intro x hx y hy hlt
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' hlt (hf.mono (Icc_subset_Icc hx.1 hy.2))
      (fun z hz ↦ hd z ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩)
    rw [slope_def_field, ← hc']
    exact hM c ⟨lt_of_le_of_lt hx.1 hc.1, lt_of_lt_of_le hc.2 hy.2⟩
  have hslope : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, y ≠ x → |slope f x y| ≤ M := by
    intro x hx y hy hxy
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · rw [slope_comm]; exact hslope' y hy x hx hlt
    · exact hslope' x hx y hy hlt
  intro x hx
  by_cases hdiff : DifferentiableWithinAt ℝ f (Icc a b) x
  · have h := hdiff.hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at h
    have hcl : x ∈ closure (Icc a b \ {x}) := by
      rcases lt_or_eq_of_le hx.2 with hxb | hxb
      · have : x ∈ closure (Ioo x b) := by rw [closure_Ioo hxb.ne]; exact ⟨le_rfl, hxb.le⟩
        refine closure_mono (fun y hy ↦ ?_) this
        exact ⟨⟨hx.1.trans hy.1.le, hy.2.le⟩, fun h ↦ by grind⟩
      · have hax : a < x := hxb ▸ hab
        have : x ∈ closure (Ioo a x) := by rw [closure_Ioo hax.ne]; exact ⟨hax.le, le_rfl⟩
        refine closure_mono (fun y hy ↦ ?_) this
        exact ⟨⟨hy.1.le, hy.2.le.trans hx.2⟩, fun h ↦ by grind⟩
    have : (𝓝[Icc a b \ {x}] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have hev : ∀ᶠ y in 𝓝[Icc a b \ {x}] x, |slope f x y| ≤ M :=
      eventually_nhdsWithin_of_forall fun y hy ↦ hslope x hx y hy.1 hy.2
    exact le_of_tendsto h.abs hev
  · rw [derivWithin_zero_of_not_differentiableWithinAt hdiff, abs_zero]; exact hM0

/-- The lever coordinates `C` and `Φ` are at most `10` with slow derivatives at most `11`. -/
theorem fan_order0_aux_leverSlow (T : TowerData κ Pr) (hκ : 0 < κ) (k : ℕ) (S : ℝ)
    (hS : S = T.slow k (T.t (k + 1))) (hSpos : 0 < S)
    (hψ : 0 < T.psi0 (k + 1))
    (hA : T.Aflat k / 2 ≤ T.Agrad k (T.manStart (k + 1))) (hAf : 0 < T.Aflat k)
    (hΩ : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), |T.Omega k u| ≤ 3.3 * T.sigmaFlat k)
    (hC : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), -1 ≤ T.childC k u ∧ T.childC k u ≤ 7)
    (hτ : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), |T.tauTilt k u| ≤ 1.35 * T.psi0 (k + 1))
    (hdress : ∃ d : ReducedSystem.Dressing,
      (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.Λ s| ≤ 0.00032 ∧ |d.ηadd s| ≤ 2e-4) ∧
      ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
        T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1))
        (T.zOf k) 0 S) :
    ∀ s ∈ Icc 0 S, ∀ j : Fin 4, (j = 0 ∨ j = 1) →
      |T.zOf k s j| ≤ 10 ∧ |derivWithin (fun s' ↦ T.zOf k s' j) (Icc 0 S) s| ≤ 11 := by
  obtain ⟨d, hbox, hcont, hode⟩ := hdress
  set ms := T.manStart (k + 1)
  set ψ₀ := T.psi0 (k + 1)
  set σ := Real.sqrt (κ * T.Agrad k ms) with hσ
  have hϖ : T.varpiS k = ψ₀ * σ := rfl
  have hσfl : T.sigmaFlat k ≤ Real.sqrt 2 * σ := by
    unfold TowerData.sigmaFlat; rw [hσ, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hσflpos : 0 < T.sigmaFlat k := Real.sqrt_pos.2 (mul_pos hκ hAf)
  have hσpos : 0 < σ := by cas
  have hϖpos : 0 < T.varpiS k := by rw [hϖ]; exact mul_pos hψ hσpos
  have hmem : ∀ s ∈ Icc 0 S, T.ofSlow k s ∈ Icc ms (T.t (k + 1)) := by
    intro s hs
    have h1 : 0 ≤ s / T.varpiS k := div_nonneg hs.1 hϖpos.le
    have h2 : s / T.varpiS k ≤ T.t (k + 1) - ms := by
      rw [div_le_iff₀ hϖpos]
      rw [hS] at hs
      unfold TowerData.slow at hs
      rw [← hϖ] at hs
      linarith [hs.2]
    unfold TowerData.ofSlow; exact ⟨by linarith, by linarith⟩
  have hsq2 : Real.sqrt 2 < 1.4143 := by cas
  have h0C : ∀ s ∈ Icc 0 S, |T.zOf k s 0| ≤ 7 := by
    intro s hs
    have h := hC _ (hmem s hs)
    simp only [TowerData.zOf, Matrix.cons_val_zero]
    exact abs_le.2 ⟨by linarith [h.1], h.2⟩
  have h0Φ : ∀ s ∈ Icc 0 S, |T.zOf k s 1| ≤ 9.4 := by
    intro s hs
    have h1 := hΩ _ (hmem s hs)
    have h2 := hΩ ms ⟨le_rfl, (hmem s hs).1.trans (hmem s hs).2⟩
    simp only [TowerData.zOf, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [← hσ, abs_div, abs_of_pos hσpos, div_le_iff₀ hσpos]
    refine (abs_sub _ _).trans ?_
    nlinarith
  have hder : ∀ s ∈ Ioo 0 S, ∀ j : Fin 4,
      HasDerivAt (fun s' ↦ T.zOf k s' j)
        (ReducedSystem.dressedRsField ψ₀ d s (T.tauTilt k (T.ofSlow k s) / ψ₀) (T.zOf k s) j) s :=
    fun s hs j ↦ (hasDerivAt_pi.1 (hode s hs)) j
  have hF0 : ∀ s ∈ Ioo 0 S, |ReducedSystem.dressedRsField ψ₀ d s (T.tauTilt k (T.ofSlow k s) / ψ₀)
      (T.zOf k s) 0| ≤ 11 := by
    intro s hs
    have hs' : s ∈ Icc 0 S := Ioo_subset_Icc_self hs
    obtain ⟨-, hΛ, hη⟩ := hbox s
    have hc := h0C s hs'; have hφ := h0Φ s hs'
    simp only [ReducedSystem.dressedRsField, ReducedSystem.Dressing.η, St.Φ, St.C,
        Matrix.cons_val_zero]
    have := abs_le.1 hΛ; have := abs_le.1 hη; have := abs_le.1 hc; have := abs_le.1 hφ
    refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith
  have hF1 : ∀ s ∈ Ioo 0 S, |ReducedSystem.dressedRsField ψ₀ d s (T.tauTilt k (T.ofSlow k s) / ψ₀)
      (T.zOf k s) 1| ≤ 11 := by
    intro s hs
    have hs' : s ∈ Icc 0 S := Ioo_subset_Icc_self hs
    obtain ⟨hε, -, -⟩ := hbox s
    have hτs := hτ _ (hmem s hs')
    simp only [ReducedSystem.dressedRsField, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [mul_div_cancel₀ _ hψ.ne']
    have hsin : |Real.sin (T.tauTilt k (T.ofSlow k s))| ≤ 1.35 * ψ₀ :=
      (Real.abs_sin_le_abs).trans hτs
    rw [abs_mul, abs_div, abs_of_pos hψ]
    have h1 : |1 + d.ε₁ s| ≤ 1.0015 := (abs_add_le _ _).trans (by rw [abs_one]; linarith)
    have h2 : |Real.sin (T.tauTilt k (T.ofSlow k s))| / ψ₀ ≤ 1.35 := by
      rw [div_le_iff₀ hψ]; exact hsin
    calc |1 + d.ε₁ s| * (|Real.sin (T.tauTilt k (T.ofSlow k s))| / ψ₀) ≤ 1.0015 * 1.35 :=
          mul_le_mul h1 h2 (by positivity) (by norm_num)
      _ ≤ 11 := by norm_num
  intro s hs j hj
  have hcontj : ContinuousOn (fun s' ↦ T.zOf k s' j) (Icc 0 S) :=
    (continuous_apply j).comp_continuousOn hcont
  rcases hj with rfl | rfl
  · exact ⟨(h0C s hs).trans (by norm_num),
      fan_order0_aux_dwbound _ _ 0 S 11 hSpos hcontj (fun x hx ↦ hder x hx 0) hF0 s hs⟩
  · exact ⟨(h0Φ s hs).trans (by norm_num),
      fan_order0_aux_dwbound _ _ 0 S 11 hSpos hcontj (fun x hx ↦ hder x hx 1) hF1 s hs⟩

/-- Taking the adjoint is smooth. -/
theorem fan_order0_aux_adjoint_smooth :
    ContDiff ℝ ∞ (fun B : R2 →L[ℝ] R2 ↦ ContinuousLinearMap.adjoint B) := by
  have h : IsBoundedLinearMap ℝ (fun B : R2 →L[ℝ] R2 ↦ ContinuousLinearMap.adjoint B) :=
    { map_add := fun x y ↦ map_add _ x y
      map_smul := fun c x ↦ by rw [map_smulₛₗ]; simp
      bound := ⟨1, one_pos, fun x ↦ by norm_num⟩ }
  exact h.contDiff

/-- The perpendicular is smooth. -/
theorem fan_order0_aux_perp_smooth : ContDiff ℝ ∞ (perp : R2 → R2) := by
  have : (perp : R2 → R2) = fun v ↦ (-(v 1)) • e 0 + (v 0) • e 1 := rfl
  rw [this]
  have h1 : ContDiff ℝ ∞ (fun v : R2 ↦ v 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  have h0 : ContDiff ℝ ∞ (fun v : R2 ↦ v 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff
  exact (h1.neg.smul contDiff_const).add (h0.smul contDiff_const)

/-- A layer's unit frequency wave vector and background gradient are smooth on its stage, with the
wave vector nonzero. -/
theorem fan_order0_aux_xiN_smooth (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hwf : (T.bg m τ').WellFormed)
    (hD : ContDiffOn ℝ ∞ (fun s ↦ (T.bg m τ').D s) (Icc (T.tIn m) τ')) :
    ContDiffOn ℝ ∞ (T.xiN m) (Icc (T.tIn m) τ') ∧ ContDiffOn ℝ ∞ (T.Dlt m) (Icc (T.tIn m) τ') ∧
      ∀ u ∈ Icc (T.tIn m) τ', T.xiN m u ≠ 0 := by
  obtain ⟨htr, -, hne⟩ := TowerEstimates.TowerData.xiN_transport T m hm τ' R hK hwf
  have hDeq : ∀ u ∈ Icc (T.tIn m) τ', (T.bg m τ').D u = T.Dlt m u := by
    intro u hu; simp only [TowerData.Dlt, Background.D, TowerData.bg, min_self, min_eq_left hu.2]
  have hD' : ContDiffOn ℝ ∞ (T.Dlt m) (Icc (T.tIn m) τ') := hD.congr fun u hu ↦ (hDeq u hu).symm
  have hA : ContDiffOn ℝ ∞ (fun u ↦ -ContinuousLinearMap.adjoint (T.Dlt m u)) (Icc (T.tIn m) τ') :=
    (fan_order0_aux_adjoint_smooth.comp_contDiffOn hD').neg
  refine ⟨?_, hD', hne⟩
  refine Kit.linearODE_contDiffOn (fun u ↦ -ContinuousLinearMap.adjoint (T.Dlt m u))
      (fun _ ↦ 0) _ _ hA
    contDiffOn_const (T.xiN m) (fun t ht ↦ ?_)
  simpa using htr t ht

/-- `Strue k` is smooth where the wave vector, the background gradient and the stirrer speed are. -/
private theorem fan_order0_aux_strue_smooth (T : TowerData κ Pr) (k : ℕ) (a b : ℝ)
    (hxi : ContDiffOn ℝ ∞ (T.xiN k) (Icc a b)) (hDl : ContDiffOn ℝ ∞ (T.Dlt k) (Icc a b))
    (hne : ∀ u ∈ Icc a b, T.xiN k u ≠ 0) (hψ : ContDiffOn ℝ ∞ (deriv T.ψ) (Icc a b)) :
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a b) := by
  have hp : ContDiffOn ℝ ∞ (fun u ↦ perp (T.xiN k u)) (Icc a b) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hxi
  have hpp : ContDiffOn ℝ ∞ (fun u ↦ perp (perp (T.xiN k u))) (Icc a b) :=
    fan_order0_aux_perp_smooth.comp_contDiffOn hp
  have h1 : ContDiffOn ℝ ∞ (fun u ↦ (T.Dlt k u) (perp (T.xiN k u))) (Icc a b) := hDl.clm_apply hp
  have h2 : ContDiffOn ℝ ∞ (fun u ↦
      (T.Dlt k u) (perp (T.xiN k u)) - deriv T.ψ u • perp (perp (T.xiN k u)))
      (Icc a b) := h1.sub (hψ.smul hpp)
  have h3 : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN k u‖ ^ 2) (Icc a b) := hxi.norm_sq ℝ
  have h4 := ((hxi.inner ℝ h2).neg).div h3 (fun u hu ↦ by cas)
  exact h4.congr fun u _ ↦ by unfold TowerData.Strue; rfl

/-- The child tilt is smooth in slow time. -/
private theorem fan_order0_aux_childC_smooth (T : TowerData κ Pr) (k : ℕ) (a b S : ℝ)
    (hxi : ContDiffOn ℝ ∞ (T.xiN k) (Icc a b)) (hxi1 : ContDiffOn ℝ ∞ (T.xiN (k + 1)) (Icc a b))
    (hne : ∀ u ∈ Icc a b, T.xiN k u ≠ 0)
    (hlev : ∀ u ∈ Icc a b, 0 < inner ℝ (perp (T.xiN (k + 1) u)) (T.xiN k u))
    (hmaps : MapsTo (T.ofSlow k) (Icc 0 S) (Icc a b)) :
    ContDiffOn ℝ ∞ (fun s ↦ T.childC k (T.ofSlow k s)) (Icc 0 S) := by
  have hnorm : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN k u‖) (Icc a b) := hxi.norm ℝ fun u hu ↦ hne u hu
  have hunit : ContDiffOn ℝ ∞ (fun u ↦ (‖T.xiN k u‖)⁻¹ • T.xiN k u) (Icc a b) :=
    (hnorm.inv fun u hu ↦ norm_ne_zero_iff.2 (hne u hu)).smul hxi
  have hnum : ContDiffOn ℝ ∞ (fun u ↦
      inner ℝ (T.xiN (k + 1) u) ((‖T.xiN k u‖)⁻¹ • T.xiN k u)) (Icc a b) :=
    hxi1.inner ℝ hunit
  have hden : ContDiffOn ℝ ∞ (fun u ↦
      inner ℝ (perp (T.xiN (k + 1) u)) ((‖T.xiN k u‖)⁻¹ • T.xiN k u)) (Icc a b) :=
    (fan_order0_aux_perp_smooth.comp_contDiffOn hxi1).inner ℝ hunit
  have hden0 : ∀ u ∈ Icc a b,
      inner ℝ (perp (T.xiN (k + 1) u)) ((‖T.xiN k u‖)⁻¹ • T.xiN k u) ≠ 0 := by
    intro u hu
    rw [real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 (hne u hu))) (hlev u hu).ne'
  have hC : ContDiffOn ℝ ∞ (T.childC k) (Icc a b) := by
    have := ((contDiffOn_const (c := T.psi0 (k + 1))).mul hnum).div hden hden0
    exact this.congr fun u _ ↦ by unfold TowerData.childC; rfl
  have hof : ContDiff ℝ ∞ (T.ofSlow k) := by
    have : T.ofSlow k = fun s ↦ T.manStart (k + 1) + s / T.varpiS k := rfl
    rw [this]; exact contDiff_const.add (contDiff_id.div_const _)
  exact hC.comp hof.contDiffOn hmaps

/-- The stirrer speed is smooth on each stage. -/
private theorem fan_order0_aux_dpsi_smooth {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) : ContDiffOn ℝ ∞ (deriv T.ψ) (Icc (T.t k) (T.t (k + 1))) := by
  have hsm : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t (k + 1 + 1))) := hF.psi_smooth (k + 1) (by omega)
  have hSR := (hF.core.state (k + 2) (by omega))
  have hmono : StrictMonoOn T.t {i | i ≤ k + 2} := hSR.t_mono
  have h0k : T.t 0 < T.t k := hmono (by simp) (by simp) (by omega)
  have hk2 : T.t (k + 1) < T.t (k + 2) := hmono (by simp) (by simp) (by omega)
  rw [hSR.t_zero] at h0k
  have hopen : ContDiffOn ℝ ∞ T.ψ (Ioo 0 (T.t (k + 2))) := hsm.mono Ioo_subset_Icc_self
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hopen).2
  exact hd.mono fun u hu ↦ ⟨h0k.trans_le hu.1, lt_of_le_of_lt hu.2 hk2⟩

/-- Every built layer has a matching recipe and a well formed background on each later stage. -/
theorem fan_order0_aux_kin (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.I k₁) :
    ∃ R : RecipeKin κ (T.P m).M (T.bg m t'), T.IsKinOn m t' R ∧ (T.bg m t').WellFormed := by
  obtain ⟨-, -, ⟨R, hK, -, K, hS4, -, -⟩, -⟩ := hT.older k₁ (hm.trans hmk) t' ht' m hm hmk
  exact ⟨R, hK, hS4.wf⟩

/-- `Strue k` and the child tilt are smooth on stage `k`. -/
theorem fan_order0_aux_smooth_k {NStar : ℝ → ℝ} (T : TowerData κ Pr) (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k)
    (hlev : ∀ u ∈ Icc (T.t k) (T.t (k + 1)), 0 < inner ℝ (perp (T.xiN (k + 1) u)) (T.xiN k u)) :
    ContDiffOn ℝ ∞ (T.Strue k) (Icc (T.t k) (T.t (k + 1))) ∧
    ContDiffOn ℝ ∞ (fun s ↦ T.childC k (T.ofSlow k s)) (Icc 0 (T.slow k (T.t (k + 1)))) := by
  have hSR := (hF.core.state (k + 1) (by omega))
  have hmono : ∀ i j, i ≤ j → j ≤ k + 1 → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hI : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, by
    have h := (hF.core.state (k + 2) (by omega)).t_mono
    exact (h.le_iff_le (by simp) (by simp)).2 (by omega)⟩
  obtain ⟨hxk, hDl, hnek, -⟩ := hF.kin k (k + 1) hk (by omega) _ hI
  obtain ⟨hxc, -⟩ := hF.kin (k + 1) (k + 1) (by omega) le_rfl _ hI
  have hsub : Icc (T.t k) (T.t (k + 1)) ⊆ Icc (T.tIn k) (T.t (k + 1)) :=
    Icc_subset_Icc_left (show T.t (k - 1) ≤ T.t k from hmono _ _ (Nat.sub_le k 1) (by omega))
  have htIn1 : T.tIn (k + 1) = T.t k := rfl
  rw [htIn1] at hxc
  refine ⟨fan_order0_aux_strue_smooth T k _ _ (hxk.mono hsub) (hDl.mono hsub)
      (fun u hu ↦ hnek u (hsub hu))
      (fan_order0_aux_dpsi_smooth T hF k hk), ?_⟩
  have hms := hSR.man_mem (k + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hms
  have hκ := hF.core.kpos
  have hAms : 0 < T.Agrad k (T.manStart (k + 1)) := by
    have := ((hF.older k hk _ ⟨hms.1.le, hms.2.le⟩ k hk le_rfl).1.A_window _
      ⟨(show T.t (k - 1) ≤ T.manStart
        (k + 1) from (hmono _ _ (Nat.sub_le k 1) (by omega)).trans hms.1.le), le_rfl⟩
      hms.1.le).1
    linarith [hSR.Aflat_pos k (by omega)]
  have hϖ : 0 < T.varpiS k := by
    unfold TowerData.varpiS
    exact mul_pos ((hF.sizes (k + 1) (by omega)).1
      (k + 1) (by omega) le_rfl).1 (Real.sqrt_pos.2 (mul_pos hκ hAms))
  have hmaps : MapsTo (T.ofSlow k) (Icc 0 (T.slow k (T.t (k + 1))))
      (Icc (T.t k) (T.t (k + 1))) := by
    intro s hs
    have h1 : 0 ≤ s / T.varpiS k := div_nonneg hs.1 hϖ.le
    have h2 : s / T.varpiS k ≤ T.t (k + 1) - T.manStart (k + 1) := by
      rw [div_le_iff₀ hϖ]; unfold TowerData.slow at hs
      have : T.varpiS k = T.psi0 (k + 1) * Real.sqrt (κ * T.Agrad k (T.manStart (k + 1))) := rfl
      rw [← this] at hs; linarith [hs.2]
    unfold TowerData.ofSlow; exact ⟨by linarith [hms.1], by linarith⟩
  exact fan_order0_aux_childC_smooth T k _ _ _ (hxk.mono hsub) hxc
      (fun u hu ↦ hnek u (hsub hu)) hlev hmaps

/-- The child tilt of the base stage is smooth in slow time. -/
theorem fan_order0_aux_smooth_zero {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t 1)))
    (hlev : ∀ u ∈ Icc (T.t 0) (T.t 1), 0 < inner ℝ (perp (T.xiN 1 u)) (T.xiN 0 u)) :
    ContDiffOn ℝ ∞ (fun s ↦ T.childC 0 (T.ofSlow 0 s)) (Icc 0 (T.slow 0 (T.t 1))) := by
  have hSR := (hF.core.state 1 le_rfl)
  have ht0 := hSR.t_zero
  have hI : T.t 1 ∈ T.I 1 := ⟨le_rfl, by
    have h := (hF.core.state 2 (by norm_num)).t_mono
    exact (h.le_iff_le (by simp) (by simp)).2 (by norm_num)⟩
  obtain ⟨hxc, -⟩ := hF.kin 1 1 le_rfl le_rfl _ hI
  have htIn1 : T.tIn 1 = T.t 0 := rfl
  rw [htIn1] at hxc
  have hx0 : ContDiffOn ℝ ∞ (T.xiN 0) (Icc (T.t 0) (T.t 1)) := by
    have heq : T.xiN 0 = fun u ↦ frameE2 (T.ψ u) := by funext u; simp [TowerData.xiN]
    have hfr : ContDiff ℝ ∞ (fun θ : ℝ ↦ frameE2 θ) := by
      unfold frameE2
      exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
    rw [heq, ht0]; exact hfr.comp_contDiffOn hψ
  have hne : ∀ u ∈ Icc (T.t 0) (T.t 1), T.xiN 0 u ≠ 0 := by
    intro u _ h
    have := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hms := hSR.man_mem 1 le_rfl le_rfl
  simp only [Nat.sub_self] at hms
  have hκ := hF.core.kpos
  have hAms : 0 < T.Agrad 0 (T.manStart (0 + 1)) := by
    rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1]
    have h := hSR.Aflat_pos 0 (by norm_num)
    unfold TowerData.Aflat at h;
        rwa [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1] at h
  have hϖ : 0 < T.varpiS 0 := by
    unfold TowerData.varpiS
    exact mul_pos ((hF.sizes 1 le_rfl).1 1 le_rfl le_rfl).1
      (Real.sqrt_pos.2 (mul_pos hκ hAms))
  have hmaps : MapsTo (T.ofSlow 0) (Icc 0 (T.slow 0 (T.t 1))) (Icc (T.t 0) (T.t 1)) := by
    intro s hs
    have h1 : 0 ≤ s / T.varpiS 0 := div_nonneg hs.1 hϖ.le
    have h2 : s / T.varpiS 0 ≤ T.t 1 - T.manStart (0 + 1) := by
      rw [div_le_iff₀ hϖ]; unfold TowerData.slow at hs
      have : T.varpiS 0 = T.psi0 (0 + 1) * Real.sqrt (κ * T.Agrad 0 (T.manStart (0 + 1))) := rfl
      rw [← this] at hs; linarith [hs.2]
    unfold TowerData.ofSlow
    simp only [Nat.zero_add] at hms ⊢
    exact ⟨by linarith [hms.1], by linarith⟩
  exact fan_order0_aux_childC_smooth T 0 _ _ _ hx0 hxc hne hlev hmaps

/-- The facts of the manoeuvre of stage `k`: positive tilt and flat value, the parent's gradient at
least half its flat value, vorticity and tilt bounds, and positive slow length. -/
theorem fan_order0_aux_stage {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T) (k : ℕ) :
    0 < T.psi0 (k + 1) ∧ 0 < T.Aflat k ∧ T.Aflat k / 2 ≤ T.Agrad k (T.manStart (k + 1)) ∧
    (∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), |T.Omega k u| ≤ 3.3 * T.sigmaFlat k) ∧
    (∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), |T.tauTilt k u| ≤ 1.35 * T.psi0 (k + 1)) ∧
    0 < T.slow k (T.t (k + 1)) := by
  have hκ := hF.core.kpos
  have hSR := (hF.core.state (k + 1) (by omega))
  have hmono : ∀ i j, i ≤ j → j ≤ k + 1 → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hψ : 0 < T.psi0 (k + 1) :=
    ((hF.sizes (k + 1) (by omega)).1 (k + 1) (by omega) le_rfl).1
  have hAf : 0 < T.Aflat k := hSR.Aflat_pos k (by omega)
  have hms := hSR.man_mem (k + 1) (by omega) le_rfl
  simp only [Nat.add_sub_cancel] at hms
  have htk : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), u ∈ Icc (T.t k) (T.t (k + 1)) :=
    fun u hu ↦ ⟨hms.1.le.trans hu.1, hu.2⟩
  have hτ : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), |T.tauTilt k u| ≤ 1.35 * T.psi0 (k + 1) :=
    fun u hu ↦ (hSR.lever_tilt k le_rfl u (htk u hu)).2 hu.1
  have hA : ∀ u ∈ Icc (T.t k) (T.t (k + 1)), T.Aflat k / 2 ≤ T.Agrad k u ∧
      |T.Omega k u| ≤ 3.3 * T.sigmaFlat k := by
    intro u hu
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1
      have h2 := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T (T.t 0)).2.2.1
      have hAeq : T.Aflat 0 = T.base.A0 := by unfold TowerData.Aflat; rw [h2]
      refine ⟨by rw [h1, hAeq]; linarith [hAf], ?_⟩
      have hL := hSR.abs_Om0_le u ⟨by rw [← hSR.t_zero]; exact hu.1, hu.2⟩
      have hΩ : T.Omega 0 u = T.Om0 u := by simp [TowerData.Omega]
      rw [hΩ]; unfold TowerData.sigmaFlat; rw [hAeq]; exact hL
    · have hL := (hF.older k hk u hu k hk le_rfl).1
      have htIn : T.tIn k ≤ u :=
        (show T.t (k - 1) ≤ T.t k from hmono _ _ (Nat.sub_le k 1) (by omega)).trans hu.1
      exact ⟨(hL.A_window u ⟨htIn, le_rfl⟩ hu.1).1, hL.Omega_le u ⟨htIn, le_rfl⟩ hu.1⟩
  have hAms := (hA _ ⟨hms.1.le, hms.2.le⟩).1
  refine ⟨hψ, hAf, hAms, fun u hu ↦ (hA u (htk u hu)).2, hτ, ?_⟩
  unfold TowerData.slow
  exact mul_pos (mul_pos hψ (Real.sqrt_pos.2 (mul_pos hκ (by linarith)))) (by linarith [hms.2])

/-- The unit shear as a rank one map. -/
theorem fan_order0_aux_shearCLM (ξ : R2) :
    Layer.shearCLM ξ = ContinuousLinearMap.smulRight (innerSL ℝ (‖ξ‖⁻¹ • ξ))
      (perp (‖ξ‖⁻¹ • ξ)) := by
  ext v i
  have hp : perp (‖ξ‖⁻¹ • ξ) = ‖ξ‖⁻¹ • perp ξ := by
    ext j; fin_cases j <;> simp [perp, e]
  simp only [Layer.shearCLM, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    hp, real_inner_smul_left, PiLp.smul_apply, smul_eq_mul, smul_smul]
  rw [← inv_pow, sq]
  ring

/-- The argument is smooth on the right half plane. -/
private theorem fan_order0_aux_arg_smooth (z : ℂ) (hz : 0 < z.re) :
    ContDiffAt ℝ ∞ Complex.arg z := by
  have hslit : z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.2 (Or.inl hz)
  have hlog : ContDiffAt ℝ ∞ Complex.log z := (Complex.contDiffAt_log hslit).restrict_scalars ℝ
  have h := (Complex.imCLM.contDiff.contDiffAt (x := Complex.log z)).comp z hlog
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  simp [Complex.log_im]

/-- The tilt is smooth while the wave vector points upward. -/
private theorem fan_order0_aux_tau_smooth (T : TowerData κ Pr) (m : ℕ) (a b : ℝ)
    (hxi : ContDiffOn ℝ ∞ (T.xiN m) (Icc a b)) (hup : ∀ u ∈ Icc a b, 0 < T.xiN m u 1) :
    ContDiffOn ℝ ∞ (T.tauTilt m) (Icc a b) := by
  have h0 : ContDiffOn ℝ ∞ (fun u ↦ T.xiN m u 0) (Icc a b) :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxi
  have h1 : ContDiffOn ℝ ∞ (fun u ↦ T.xiN m u 1) (Icc a b) :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxi
  set g : ℝ → ℂ := fun u ↦ Complex.equivRealProdCLM.symm (T.xiN m u 1, -T.xiN m u 0) with hg
  have hgs : ContDiffOn ℝ ∞ g (Icc a b) :=
    Complex.equivRealProdCLM.symm.contDiff.comp_contDiffOn (h1.prodMk h0.neg)
  have heq : ∀ u, T.tauTilt m u = Complex.arg (g u) := by
    intro u
    unfold TowerData.tauTilt TowerData.zc
    congr 1
    apply Complex.ext <;> simp [hg, Complex.conj_I]
  have harg : ∀ u ∈ Icc a b, ContDiffAt ℝ ∞ Complex.arg (g u) := fun u hu ↦
    fan_order0_aux_arg_smooth _ (by simpa [hg] using hup u hu)
  have h : ContDiffOn ℝ ∞ (fun u ↦ Complex.arg (g u)) (Icc a b) := fun u hu ↦
    (harg u hu).comp_contDiffWithinAt u (hgs u hu)
  exact h.congr fun u _ ↦ heq u

/-- The recipe facts with flat value at least `1` and wave vector length at least `1 / sqrt 2`. -/
theorem fan_order0_aux_kin2 (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.I k₁) :
    ∃ R : RecipeKin κ (T.P m).M (T.bg m t'), T.IsKinOn m t' R ∧ (T.bg m t').WellFormed ∧
    1 ≤ (T.bg m t').Aflat ∧
      ∀ t ∈ Icc (T.tIn m) t', (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖ := by
  obtain ⟨-, -, ⟨R, hK, -, K, hS4, hG, -⟩, -⟩ := hT.older k₁ (hm.trans hmk) t' ht' m hm hmk
  exact ⟨R, hK, hS4.wf, hG.Aflat.1, fun t ht ↦ (hS4.stretch t ht).1⟩

/-- The gradient of a well formed background is smooth. -/
theorem fan_order0_aux_bgD_smooth (B : Background) (hwf : B.WellFormed) :
    ContDiffOn ℝ ∞ (fun t ↦ B.D t) (Icc B.tIn B.τ) :=
  (Kit.fderiv_slice_contDiffOn B.U B.tIn B.τ hwf.smoothU).2.comp
    (contDiffOn_id.prodMk contDiffOn_const)
    (fun _t ht ↦ mk_mem_prod ht (mem_univ (0 : R2)))

/-- A layer's growth, `whatD`, vorticity and temperature amplitudes are smooth on its stage. -/
theorem fan_order0_aux_amp_smooth (T : TowerData κ Pr) (m : ℕ) (hm : 1 ≤ m) (τ' : ℝ)
    (R : RecipeKin κ (T.P m).M (T.bg m τ')) (hK : T.IsKinOn m τ' R) (hwf : (T.bg m τ').WellFormed)
    (hA1 : 1 ≤ (T.bg m τ').Aflat)
    (hst : ∀ t ∈ Icc (T.tIn m) τ', (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ‖R.xiN t‖) :
    ContDiffOn ℝ ∞ (T.growth m) (Icc (T.tIn m) τ') ∧ ContDiffOn ℝ ∞ (T.whatD m) (Icc (T.tIn m) τ') ∧
    ContDiffOn ℝ ∞ (T.Omega m) (Icc (T.tIn m) τ') ∧
    ContDiffOn ℝ ∞ (T.Theta m) (Icc (T.tIn m) τ') := by
  have hIcc : Icc (T.bg m τ').tIn (T.bg m τ').τ = Icc (T.tIn m) τ' := rfl
  have hjoint := (Layer.piece_jointSmooth_auxProps R hwf hA1 (by rw [hIcc]; exact hst)).2
  rw [hIcc] at hjoint
  have htIn : T.tIn m ≤ τ' := by have := hwf.tIn_lt; exact le_of_lt this
  have hmem : T.tIn m ∈ Icc (T.tIn m) τ' := ⟨le_rfl, htIn⟩
  have hslice : ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t (T.tIn m)) (Icc (T.tIn m) τ') :=
    hjoint.comp (contDiffOn_id.prodMk contDiffOn_const) (fun t ht ↦ mk_mem_prod ht hmem)
  have hvec : ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t (T.tIn m) (e 0)) (Icc (T.tIn m) τ') :=
    hslice.clm_apply contDiffOn_const
  have hc0 : ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t (T.tIn m) (e 0) 0) (Icc (T.tIn m) τ') :=
    (EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvec
  have hc1 : ContDiffOn ℝ ∞ (fun t ↦ R.Rhat t (T.tIn m) (e 0) 1) (Icc (T.tIn m) τ') :=
    (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hvec
  have hReq : ∀ t ∈ Icc (T.tIn m) τ', R.Rhat t (T.tIn m) = T.Rhat m t (T.tIn m) :=
    fun t ht ↦ hK.Rhat_eq _ hmem t ht
  have hgr : ContDiffOn ℝ ∞ (T.growth m) (Icc (T.tIn m) τ') :=
    hc0.congr fun t ht ↦ by unfold TowerData.growth; rw [← hReq t ht]
  have hwd : ContDiffOn ℝ ∞ (T.whatD m) (Icc (T.tIn m) τ') :=
    hc1.congr fun t ht ↦ by unfold TowerData.whatD; rw [← hReq t ht]
  have hramp : ContDiff ℝ ∞ (T.ramp m) := by
    have : T.ramp m = fun t ↦ Pr.wb (T.N (m - 1) * (t - T.tIn m)) := rfl
    rw [this]; exact Pr.hw.smooth.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  have hm0 : m ≠ 0 := by omega
  refine ⟨hgr, hwd, ?_, ?_⟩
  · have : T.Omega m = fun t ↦
        TowerData.sgnAmp * (T.nu m * (T.ramp m t * (T.P m).thetaSeed * T.whatD m t)) := by
      funext t; simp [TowerData.Omega, hm0]
    rw [this]
    exact contDiffOn_const.mul
        (contDiffOn_const.mul ((hramp.contDiffOn.mul contDiffOn_const).mul hwd))
  · have : T.Theta m = fun t ↦
        TowerData.sgnAmp * (T.ramp m t * (T.P m).thetaSeed * T.growth m t) := by
      funext t; simp [TowerData.Theta, hm0]
    rw [this]
    exact contDiffOn_const.mul ((hramp.contDiffOn.mul contDiffOn_const).mul hgr)

/-- A planar tower specification gives the order-zero fan facts. -/
theorem fanOrder0Facts_of_spec (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    FanOrder0Facts NStar T where
  core := hT.toCore
  windows := hT.windows
  older := fun k hk t' ht m h1 h2 ↦
    ⟨(hT.older k hk t' ht m h1 h2).1, (hT.older k hk t' ht m h1 h2).2.1⟩
  sizes := fun k hk ↦
    let h := TowerEstimates.TowerData.schedule_sizes T k Cg (hT.state k hk)
    ⟨h.1, h.2.1⟩
  psi_smooth := fun k hk ↦ by
    obtain ⟨_, hrun⟩ := hT.run k hk; exact hrun.smooth
  kin := fun m k₁ hm hmk t' ht' ↦ by
    obtain ⟨R, hK, hwf, hA1, hst⟩ := fan_order0_aux_kin2 NStar Cg T hT m k₁ hm hmk t' ht'
    obtain ⟨hx, hD, hne⟩ := fan_order0_aux_xiN_smooth T m hm t' R hK hwf
        (fan_order0_aux_bgD_smooth _ hwf)
    obtain ⟨hgr, hwd, hΩ, hΘ⟩ := fan_order0_aux_amp_smooth T m hm t' R hK hwf hA1 hst
    exact ⟨hx, hD, hne, hgr, hwd, hΩ, hΘ⟩

/-- `|Strue k| ≤ 52 Ξ` with `Ξ` a bound on the sums `∑ psi0 varpi`. -/
private theorem fan_order0_aux_strue (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T) (Ξ : ℝ)
    (hΞ : ∀ k, ∑ m ∈ Finset.range k, T.psi0 (m + 1) * T.varpiS m ≤ Ξ)
    (k : ℕ) (hk : 1 ≤ k) (t' : ℝ) (ht' : t' ∈ Ico (T.t k) (T.t (k + 1))) (hT' : t' < T.Tstar) :
    |T.Strue k t'| ≤ 52 * Ξ := by
  have hF := fanOrder0Facts_of_spec NStar Cg T hT
  have htc : t' ∈ Icc (T.t k) (T.t (k + 1)) := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨hκ, _, hmono, _, _, _⟩ := fan_order0_aux_facts T hF k hk t' htc
  have hFS := fan_sched NStar T hT.toCore
  obtain ⟨hsz, hszS, -⟩ := TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg
      (hT.state (k + 1) (by omega))
  obtain ⟨Cε, habs, hjets⟩ := hT.jets
  obtain ⟨hε, -⟩ := habs k hk
  have hlay := fan_order0_aux_layer T hF k hk t' htc
  have hSJ : ∀ i < k, SiteJetBounds T (T.epsJ Cε) i t' := fun i hi ↦
    hjets i t' ((hmono i k hi.le (by omega)).trans ht'.1) hT'
  have hS := fan_order0_aux_sform T (T.epsJ Cε) k t' hSJ (fun i hi ↦ (hlay i hi.le).2.1)
      (hlay k le_rfl).1
  obtain ⟨hxk, -, hτk, -⟩ := hlay k le_rfl
  have hψk := (hsz (k + 1) (by omega) le_rfl)
  have hτk' : |T.tauTilt k t'| < Real.pi / 2 :=
    hτk.trans_lt (by nlinarith [Real.pi_gt_three, hψk.2.1])
  obtain ⟨-, hek⟩ := fan_order0_aux_unit_e1 (T.xiN k t') hxk hτk'
  have hterm : ∀ i ∈ Finset.range k,
      |T.Omega i t'| * ‖unitVec (T.xiN k t') - unitVec (T.xi i t')‖ ^ 2 +
          T.epsJ Cε i * T.sigmaFlat i ≤
        52 * (T.psi0 (i + 1) * T.varpiS i) := by
    intro i hi'
    have hi := Finset.mem_range.1 hi'
    obtain ⟨hxi, -, hτi, hσψ⟩ := hlay i hi.le
    have hψi := hsz (i + 1) (by omega) (by omega)
    have hψSi := hszS (i + 1) (by omega) (by omega)
    have hanti := fan_order0_aux_psi_anti T hFS i k hi.le
    have hτi' : |T.tauTilt i t'| < Real.pi / 2 :=
      hτi.trans_lt (by nlinarith [Real.pi_gt_three, hψi.2.1])
    obtain ⟨-, hei⟩ := fan_order0_aux_unit_e1 (T.xiN i t') hxi hτi'
    have hui : unitVec (T.xi i t') = unitVec (T.xiN i t') :=
      TowerEstimates.TowerData.logAgrad_hasDeriv_aux_unitVec_smul _
        (TowerEstimates.TowerData.amp_ode_aux_N_pos T i) _
    have hdiff : ‖unitVec (T.xiN k t') - unitVec (T.xi i t')‖ ≤ 3.33 * T.psi0 (i + 1) := by
      rw [hui]
      calc ‖unitVec (T.xiN k t') - unitVec (T.xiN i t')‖
          = ‖(unitVec (T.xiN k t') - e 1) - (unitVec (T.xiN i t') - e 1)‖ := by congr 1; abel
        _ ≤ ‖unitVec (T.xiN k t') - e 1‖ + ‖unitVec (T.xiN i t') - e 1‖ := norm_sub_le _ _
        _ ≤ |T.tauTilt k t'| + |T.tauTilt i t'| := add_le_add hek hei
        _ ≤ 1.662 * T.psi0 (k + 1) + 1.662 * T.psi0 (i + 1) := add_le_add hτk hτi
        _ ≤ 3.33 * T.psi0 (i + 1) := by nlinarith [hψi.1, hanti]
    have hΩ := fan_order0_aux_shear T hF k hk i hi.le t' htc
    have hσ0 : 0 ≤ T.sigmaFlat i := Real.sqrt_nonneg _
    have h1 : |T.Omega i t'| * ‖unitVec (T.xiN k t') - unitVec (T.xi i t')‖ ^ 2 ≤
        36.6 * (T.sigmaFlat i * T.psi0 (i + 1) ^ 2) := by
      have hsq : ‖unitVec (T.xiN k t') - unitVec (T.xi i t')‖ ^ 2 ≤ (3.33 * T.psi0 (i + 1)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      calc |T.Omega i t'| * ‖unitVec (T.xiN k t') - unitVec (T.xi i t')‖ ^ 2
          ≤ (3.3 * T.sigmaFlat i) * (3.33 * T.psi0 (i + 1)) ^ 2 :=
            mul_le_mul hΩ hsq (sq_nonneg _) (by positivity)
        _ = 36.59337 * (T.sigmaFlat i * T.psi0 (i + 1) ^ 2) := by ring
        _ ≤ 36.6 * (T.sigmaFlat i * T.psi0 (i + 1) ^ 2) := by
          nlinarith [mul_nonneg hσ0 (sq_nonneg (T.psi0 (i + 1)))]
    have h2 : T.epsJ Cε i * T.sigmaFlat i ≤ 2.7e-4 * (T.sigmaFlat i * T.psi0 (i + 1) ^ 2) := by
      obtain ⟨-, hεi⟩ := hε i (by omega)
      have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
      have hle : Real.exp (-0.05) * T.psi0Sched (i + 1) ≤ T.psi0 (i + 1) :=
        (mul_le_mul_of_nonneg_right hexp hψSi.1.le).trans hψi.2.2.1
      have hsq : (Real.exp (-0.05) * T.psi0Sched (i + 1)) ^ 2 ≤ T.psi0 (i + 1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hψSi.1.le) hle 2
      nlinarith [mul_le_mul_of_nonneg_right
          (hεi.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))) hσ0]
    nlinarith [hσψ, Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
      mul_nonneg hσ0 (sq_nonneg (T.psi0 (i + 1))),
        Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) < 2.0164 by norm_num)]
  refine hS.trans ?_
  rw [← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hΞ k) (by norm_num)

/-- The site gradient errors of the older layers at order zero: at most `2.7e-4 sqrt 2 psi0 varpi`
and `2.7e-4 psi0^2 Agrad`. -/
private theorem fan_order0_aux_err (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr)
    (hT : TowerSpec NStar Cg T)
    (k : ℕ) (hk : 1 ≤ k) (l' : ℕ) (hl : l' < k) (t' : ℝ) (ht' : t' ∈ Ico (T.t k) (T.t (k + 1)))
    (hT' : t' < T.Tstar) :
    ‖Reg.siteD T l' t' - T.Omega l' t' • Layer.shearCLM (T.xi l' t')‖ ≤
      (2.7e-4 * Real.sqrt 2) * (T.psi0 (l' + 1) * T.varpiS l') ∧
    ‖Reg.siteG T l' t' - T.Theta l' t' • T.xi l' t'‖ ≤
      2.7e-4 * (T.psi0 (l' + 1) ^ 2 * T.Agrad l' t') := by
  have hF := fanOrder0Facts_of_spec NStar Cg T hT
  have htc : t' ∈ Icc (T.t k) (T.t (k + 1)) := ⟨ht'.1, ht'.2.le⟩
  obtain ⟨hκ, _, hmono, _, _, _⟩ := fan_order0_aux_facts T hF k hk t' htc
  obtain ⟨hsz, hszS, -⟩ := TowerEstimates.TowerData.schedule_sizes T (k + 1) Cg
      (hT.state (k + 1) (by omega))
  obtain ⟨Cε, habs, hjets⟩ := hT.jets
  obtain ⟨hε, -⟩ := habs k hk
  have hj : SiteJetBounds T (T.epsJ Cε) l' t' :=
    hjets l' t' ((hmono l' k hl.le (by omega)).trans ht'.1) hT'
  obtain ⟨-, -, -, hσψ⟩ := fan_order0_aux_layer T hF k hk t' htc l' hl.le
  have hψi := hsz (l' + 1) (by omega) (by omega)
  have hψSi := hszS (l' + 1) (by omega) (by omega)
  have hεψ : T.epsJ Cε l' ≤ 2.7e-4 * T.psi0 (l' + 1) ^ 2 := by
    obtain ⟨-, hεi⟩ := hε l' (by omega)
    have hexp : Real.exp (-0.05) ≤ Real.exp (-0.042) := Real.exp_le_exp.2 (by norm_num)
    have hle : Real.exp (-0.05) * T.psi0Sched (l' + 1) ≤ T.psi0 (l' + 1) :=
      (mul_le_mul_of_nonneg_right hexp hψSi.1.le).trans hψi.2.2.1
    have hsq : (Real.exp (-0.05) * T.psi0Sched (l' + 1)) ^ 2 ≤ T.psi0 (l' + 1) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le hψSi.1.le) hle 2
    exact hεi.trans (mul_le_mul_of_nonneg_left hsq (by norm_num))
  have hσ0 : 0 ≤ T.sigmaFlat l' := Real.sqrt_nonneg _
  have hA0 : 0 ≤ T.Agrad l' t' := by unfold TowerData.Agrad; positivity
  constructor
  · have hv := hj.vel
    rw [← fan_order0_aux_shearCLM] at hv
    calc ‖Reg.siteD T l' t' - T.Omega l' t' • Layer.shearCLM (T.xi l' t')‖ ≤
          T.epsJ Cε l' * T.sigmaFlat l' := hv
      _ ≤ 2.7e-4 * T.psi0 (l' + 1) ^ 2 * T.sigmaFlat l' := mul_le_mul_of_nonneg_right hεψ hσ0
      _ = 2.7e-4 * (T.sigmaFlat l' * T.psi0 (l' + 1) ^ 2) := by ring
      _ ≤ 2.7e-4 * (Real.sqrt 2 * (T.psi0 (l' + 1) * T.varpiS l')) :=
        mul_le_mul_of_nonneg_left hσψ (by norm_num)
      _ = (2.7e-4 * Real.sqrt 2) * (T.psi0 (l' + 1) * T.varpiS l') := by ring
  · have hθ := hj.theta
    calc ‖Reg.siteG T l' t' - T.Theta l' t' • T.xi l' t'‖ ≤ T.epsJ Cε l' * T.Agrad l' t' := hθ
      _ ≤ 2.7e-4 * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' := mul_le_mul_of_nonneg_right hεψ hA0
      _ = _ := by ring

/-- The gradient size and the wave vector length are smooth where the amplitude and wave vector are.
-/
private theorem fan_order0_aux_agrad_smooth (T : TowerData κ Pr) (m : ℕ) (a b : ℝ)
    (hΘ : ContDiffOn ℝ ∞ (T.Theta m) (Icc a b)) (hxi : ContDiffOn ℝ ∞ (T.xiN m) (Icc a b))
    (hA : ∀ u ∈ Icc a b, 0 < T.Agrad m u) :
    ContDiffOn ℝ ∞ (T.Agrad m) (Icc a b) ∧ ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN m u‖) (Icc a b) := by
  have hne : ∀ u ∈ Icc a b, T.Theta m u ≠ 0 ∧ T.xiN m u ≠ 0 := by
    intro u hu
    have h := hA u hu
    constructor
    · intro h0; unfold TowerData.Agrad at h; rw [h0, abs_zero, zero_mul] at h; exact lt_irrefl _ h
    · intro h0; unfold TowerData.Agrad TowerData.xi at h; rw [h0,
          smul_zero, norm_zero, mul_zero] at h; exact lt_irrefl _ h
  have hxin : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xiN m u‖) (Icc a b) := hxi.norm ℝ fun u hu ↦ (hne u hu).2
  refine ⟨?_, hxin⟩
  have hxi' : ContDiffOn ℝ ∞ (fun u ↦ ‖T.xi m u‖) (Icc a b) := by
    have h : ContDiffOn ℝ ∞ (fun u ↦ |T.N m| * ‖T.xiN m u‖) (Icc a b) := contDiffOn_const.mul hxin
    exact h.congr fun u _ ↦ by unfold TowerData.xi; rw [norm_smul, Real.norm_eq_abs]
  have h := (hΘ.abs fun u hu ↦ (hne u hu).1).mul hxi'
  exact h.congr fun u _ ↦ by unfold TowerData.Agrad; rfl

/-- A vector with tilt below `π / 2` has positive second coordinate. -/
private theorem fan_order0_aux_upward (v : R2) (hv : v ≠ 0)
    (hτ : |Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)| < Real.pi / 2) : 0 < v 1 := by
  have hrep := (TowerEstimates.lab_angle_of_tilt v hv hτ).2
  have hcos : 0 < Real.cos (Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 hτ).1], (abs_lt.1 hτ).2⟩
  have h1 : unitVec v 1 = Real.cos (Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)) := by
    rw [hrep]; simp [e]
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have : unitVec v 1 = (1 / ‖v‖) * v 1 := by simp [unitVec]
  rw [this] at h1
  have h2 : v 1 = ‖v‖ * Real.cos (Complex.arg (⟨v 0, v 1⟩ * (starRingEnd ℂ) Complex.I)) := by grind
  rw [h2]; exact mul_pos hn hcos

/-- The stirrer and its speed are smooth on `[0, t (K + 1)]` and its interior pieces. -/
private theorem fan_order0_aux_dpsi_smooth' {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (K : ℕ) (hK : 1 ≤ K) (a b : ℝ) (ha : 0 < a) (hb : b < T.t (K + 1)) :
    ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t (K + 1))) ∧ ContDiffOn ℝ ∞ (deriv T.ψ) (Icc a b) := by
  have hsm : ContDiffOn ℝ ∞ T.ψ (Icc 0 (T.t (K + 1))) := hF.psi_smooth K hK
  have hopen : ContDiffOn ℝ ∞ T.ψ (Ioo 0 (T.t (K + 1))) := hsm.mono Ioo_subset_Icc_self
  have hd := ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 hopen).2
  exact ⟨hsm, hd.mono fun u hu ↦ ⟨ha.trans_le hu.1, lt_of_le_of_lt hu.2 hb⟩⟩

/-- The base readings are smooth where the base wave vector points upward. -/
private theorem fan_order0_aux_base_smooth (T : TowerData κ Pr) (a b c : ℝ)
    (ha : 0 < a) (hbc : b < c)
    (hψ : ContDiffOn ℝ ∞ T.ψ (Icc 0 c))
    (hup : ∀ u ∈ Icc a b, 0 < T.xiN 0 u 1) :
    ContDiffOn ℝ ∞ (T.xiN 0) (Icc a b) ∧ ContDiffOn ℝ ∞ (T.tauTilt 0) (Icc a b) ∧
    ContDiffOn ℝ ∞ (T.Omega 0) (Icc a b) ∧ ContDiffOn ℝ ∞ (T.Agrad 0) (Icc a b) ∧
    ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN 0 x‖) (Icc a b) := by
  have hsub : Icc a b ⊆ Icc 0 c := Icc_subset_Icc ha.le hbc.le
  have hfr : ContDiff ℝ ∞ (fun θ : ℝ ↦ frameE2 θ) := by
    unfold frameE2
    exact (Real.contDiff_sin.neg.smul contDiff_const).add (Real.contDiff_cos.smul contDiff_const)
  have hx0 : ContDiffOn ℝ ∞ (T.xiN 0) (Icc a b) := by
    have heq : T.xiN 0 = fun u ↦ frameE2 (T.ψ u) := by funext u; simp [TowerData.xiN]
    rw [heq]; exact hfr.comp_contDiffOn (hψ.mono hsub)
  have hbd := TowerEstimates.TowerData.RInputs.prelim_aux_base_data T
  refine ⟨hx0, fan_order0_aux_tau_smooth T 0 a b hx0 hup, ?_,
    contDiffOn_const.congr fun u _ ↦ (hbd u).2.2.1, contDiffOn_const.congr fun u _ ↦ (hbd u).1⟩
  set f : ℝ → ℝ := fun τ ↦ Real.sin (T.ψ τ)
  have hfc : ContinuousOn f (Icc 0 c) := Real.continuous_sin.comp_continuousOn hψ.continuousOn
  have hder : ∀ u ∈ Ioo 0 c, HasDerivAt (fun x ↦ ∫ τ in (0 : ℝ)..x, f τ) (f u) u := by
    intro u hu
    have hint : IntervalIntegrable f volume 0 u :=
      (hfc.mono
        (by rw [Set.uIcc_of_le hu.1.le]; exact Icc_subset_Icc_right hu.2.le)).intervalIntegrable
    have hco : ContinuousOn f (Ioo 0 c) := hfc.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right hint
        (hco.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (hco.continuousAt (isOpen_Ioo.mem_nhds hu))
  have hfs : ContDiffOn ℝ ∞ (fun u ↦ κ * T.base.A0 * f u) (Icc a b) :=
    contDiffOn_const.mul (Real.contDiff_sin.comp_contDiffOn (hψ.mono hsub))
  have hY : ∀ t ∈ Icc a b, HasDerivWithinAt (T.Omega 0)
      ((0 : ℝ →L[ℝ] ℝ) (T.Omega 0 t) + κ * T.base.A0 * f t) (Icc a b) t := by
    intro t ht
    have h :=
      ((hder t ⟨ha.trans_le ht.1, lt_of_le_of_lt ht.2 hbc⟩).const_mul
          (κ * T.base.A0)).hasDerivWithinAt (s := Icc a b)
    have heq : T.Omega 0 = fun x ↦ κ * T.base.A0 * ∫ τ in (0 : ℝ)..x, f τ := by rfl
    rw [heq]; simpa using h
  exact Kit.linearODE_contDiffOn (fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) (fun u ↦ κ * T.base.A0 * f u) a b
      contDiffOn_const hfs
    (T.Omega 0) hY

/-- On stage `k` every layer up to `k` points upward and has positive gradient size. -/
theorem fan_order0_aux_up_stage {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) (u : ℝ) (hu : u ∈ Icc (T.t k) (T.t (k + 1))) (l : ℕ) (hl : l ≤ k) :
    0 < T.xiN l u 1 ∧ 0 < T.Agrad l u := by
  obtain ⟨_, hI, hmono, hAf, htIn, _⟩ := fan_order0_aux_facts T hF k hk u hu
  obtain ⟨hne, -, hτ, -⟩ := fan_order0_aux_layer T hF k hk u hu l hl
  have hψ := (hF.sizes (k + 1) (by omega)).1 (l + 1)
    (by omega) (by omega)
  have hτ' : |T.tauTilt l u| < Real.pi / 2 := hτ.trans_lt (by nlinarith [Real.pi_gt_three, hψ.2.1])
  refine ⟨fan_order0_aux_upward (T.xiN l u) hne hτ', ?_⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1]
    have h := hAf 0 (by omega); unfold TowerData.Aflat at h
    rwa [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1] at h
  · have h :=
      ((hF.older k hk u hI l hl1 hl).1.A_window u
          ⟨(htIn l hl).trans ((hmono l k hl (by omega)).trans hu.1),
      le_rfl⟩ ((hmono l k hl (by omega)).trans hu.1)).1
    linarith [hAf l (by omega)]

/-- On the base manoeuvre the base wave vector points upward with positive gradient size. -/
private theorem fan_order0_aux_up_base {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (u : ℝ) (hu : u ∈ Icc (T.manStart 1) (T.t 1)) : 0 < T.xiN 0 u 1 ∧ 0 < T.Agrad 0 u := by
  have hSR := (hF.core.state 1 le_rfl)
  have hms := hSR.man_mem 1 le_rfl le_rfl
  simp only [Nat.sub_self] at hms
  have hτ := ((hSR.lever_tilt 0 le_rfl u ⟨hms.1.le.trans hu.1, hu.2⟩).2 hu.1)
  have hψ := (hF.sizes 1 le_rfl).1 1 le_rfl le_rfl
  have hτ' : |T.tauTilt 0 u| < Real.pi / 2 := hτ.trans_lt (by nlinarith [Real.pi_gt_three, hψ.2.1])
  have hne : T.xiN 0 u ≠ 0 := by
    intro h
    have := (TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).1
    rw [h, norm_zero] at this
    exact zero_ne_one this
  refine ⟨fan_order0_aux_upward (T.xiN 0 u) hne hτ', ?_⟩
  rw [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T u).2.2.1]
  have h := hSR.Aflat_pos 0 (by omega); unfold TowerData.Aflat at h
  rwa [(TowerEstimates.TowerData.RInputs.prelim_aux_base_data T _).2.2.1] at h

/-- The readings of all layers and `Strue k` are smooth on a neighbourhood of stage `k`. -/
theorem fan_order0_aux_smooth_field {NStar : ℝ → ℝ} (T : TowerData κ Pr)
    (hF : FanOrder0Facts NStar T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ a < T.t k, (∀ l, l ≤ k →
      ContDiffOn ℝ ∞ (T.tauTilt l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Omega l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (T.Agrad l) (Icc a (T.t (k + 1))) ∧
      ContDiffOn ℝ ∞ (fun x ↦ ‖T.xiN l x‖) (Icc a (T.t (k + 1)))) ∧
    ContDiffOn ℝ ∞ (T.Strue k) (Icc a (T.t (k + 1))) := by
  have hSR := (hF.core.state (k + 1) (by omega))
  have hmono : ∀ i j, i ≤ j → j ≤ k + 1 → T.t i ≤ T.t j := fun i j hij hjk ↦
    (hSR.t_mono.le_iff_le (by simpa using hij.trans hjk) (by simpa using hjk)).2 hij
  have hk12 : T.t (k + 1) < T.t (k + 2) := by
    have h := (hF.core.state (k + 2) (by omega)).t_mono
    exact h (by simp) (by simp) (by omega)
  have hIk1 : T.t (k + 1) ∈ T.I (k + 1) := ⟨le_rfl, hk12.le⟩
  have hms := hSR.man_mem k hk (by omega)
  have ht0 : 0 ≤ T.t (k - 1) := by
    rw [← hSR.t_zero]; exact hmono 0 (k - 1) (Nat.zero_le _) (by omega)
  have htkk : T.t (k - 1) ≤ T.t k := hmono _ _ (Nat.sub_le k 1) (by omega)
  obtain ⟨hxk, hDk, hnek, -, -, hΩk, hΘk⟩ := hF.kin k (k + 1) hk (by omega) _ hIk1
  have htInk : T.tIn k = T.t (k - 1) := rfl
  rw [htInk] at hxk hDk hnek hΩk hΘk
  have hf : ContinuousOn (fun u ↦ T.xiN k u 1) (Icc (T.t (k - 1)) (T.t (k + 1))) :=
    ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hxk).continuousOn
  have hg : ContinuousOn (T.Agrad k) (Icc (T.t (k - 1)) (T.t (k + 1))) := by
    have h : ContinuousOn (fun u ↦ |T.Theta k u| * ‖T.N k • T.xiN k u‖)
        (Icc (T.t (k - 1)) (T.t (k + 1))) :=
      (continuous_abs.comp_continuousOn hΘk.continuousOn).mul
        ((hxk.continuousOn.const_smul (T.N k)).norm)
    exact h.congr fun u _ ↦ by unfold TowerData.Agrad TowerData.xi; rfl
  have htk : T.t k ∈ Icc (T.t (k - 1)) (T.t (k + 1)) := ⟨htkk, hmono _ _ (by omega) le_rfl⟩
  have hf0 : 0 < T.xiN k (T.t k) 1 := by
    have hne := hnek _ htk
    have hvert := (hF.core.state k hk).S1_vertical
    have h1 := (TowerEstimates.relAngle_eq_sub_aux_unit (T.xiN k (T.t k)) hne).2
    have hsin : Real.sin (Complex.arg (⟨T.xiN k (T.t k) 0, T.xiN k (T.t k) 1⟩ : ℂ)) = 1 := by
      have : Complex.arg (⟨T.xiN k (T.t k) 0, T.xiN k (T.t k) 1⟩ : ℂ) = Real.pi / 2 := hvert
      rw [this, Real.sin_pi_div_two]
    rw [hsin] at h1
    have hn : 0 < ‖T.xiN k (T.t k)‖ := norm_pos_iff.2 hne
    have : unitVec (T.xiN k (T.t k)) 1 = (1 / ‖T.xiN k (T.t k)‖) * T.xiN k (T.t k) 1 := by
      simp [unitVec]
    rw [this] at h1
    field_simp at h1; linarith
  have hg0 : 0 < T.Agrad k (T.t k) := by
    have := hSR.Aflat_pos k (by omega); unfold TowerData.Aflat at this; exact this
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := (Metric.continuousWithinAt_iff.1 (hf _ htk)) _ hf0
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := (Metric.continuousWithinAt_iff.1 (hg _ htk)) _ hg0
  set δ := min δ₁ δ₂
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂
  set a := max (T.manStart k) (T.t k - δ / 2) with ha
  have ha_lt : a < T.t k := max_lt hms.2 (by linarith)
  have ha_ge : T.t (k - 1) ≤ a := hms.1.le.trans (le_max_left _ _)
  have ha_pos : 0 < a := lt_of_le_of_lt ht0 (hms.1.trans_le (le_max_left _ _))
  have hsub : Icc a (T.t (k + 1)) ⊆ Icc (T.t (k - 1)) (T.t (k + 1)) := Icc_subset_Icc_left ha_ge
  have hleft : ∀ u ∈ Icc a (T.t k), 0 < T.xiN k u 1 ∧ 0 < T.Agrad k u := by
    intro u hu
    have huI : u ∈ Icc (T.t (k - 1)) (T.t (k + 1)) :=
      ⟨ha_ge.trans hu.1, hu.2.trans (hmono _ _ (by omega) le_rfl)⟩
    have hdist : dist u (T.t k) < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [hu.2])]
      have : T.t k - δ / 2 ≤ u := (le_max_right _ _).trans hu.1
      linarith
    have h1 := hδ₁' huI (hdist.trans_le (min_le_left _ _))
    have h2 := hδ₂' huI (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    constructor
    · by_contra hle; push Not at hle
      have := abs_lt.1 h1; linarith
    · by_contra hle; push Not at hle
      have := abs_lt.1 h2; linarith
  have hup : ∀ l, l ≤ k → ∀ u ∈ Icc a (T.t (k + 1)), 0 < T.xiN l u 1 ∧ 0 < T.Agrad l u := by
    intro l hl u hu
    by_cases hut : T.t k ≤ u
    · exact fan_order0_aux_up_stage T hF k hk u ⟨hut, hu.2⟩ l hl
    · push Not at hut
      rcases lt_or_eq_of_le hl with hlk | rfl
      · rcases Nat.eq_or_lt_of_le hk with h1 | h2
        · have hk1 : k = 1 := h1.symm
          have hl0 : l = 0 := by omega
          have hu' : u ∈ Icc (T.manStart k) (T.t k) := ⟨(le_max_left _ _).trans hu.1, hut.le⟩
          rw [hk1] at hu'; rw [hl0]
          exact fan_order0_aux_up_base T hF u hu'
        · have := fan_order0_aux_up_stage T hF (k - 1) (by omega) u
            ⟨ha_ge.trans hu.1, by rw [Nat.sub_add_cancel hk]; exact hut.le⟩ l (by omega)
          exact this
      · exact hleft u ⟨hu.1, hut.le⟩
  obtain ⟨hψ, hdψ⟩ := fan_order0_aux_dpsi_smooth' T hF (k + 1) (by omega) a
      (T.t (k + 1)) ha_pos hk12
  refine ⟨a, ha_lt, fun l hl ↦ ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos l with rfl | hl1
    · obtain ⟨-, hτ, hΩ, hA, hn⟩ :=
        fan_order0_aux_base_smooth T a (T.t (k + 1)) (T.t (k + 2)) ha_pos
        hk12 hψ (fun u hu ↦ (hup 0 hl u hu).1)
      exact ⟨hτ, hΩ, hA, hn⟩
    · obtain ⟨hxl, -, -, -, -, hΩl, hΘl⟩ := hF.kin l (k + 1) hl1 (by omega) _ hIk1
      have hsubl : Icc a (T.t (k + 1)) ⊆ Icc (T.tIn l) (T.t (k + 1)) :=
        Icc_subset_Icc_left ((show T.t (l - 1) ≤
          T.t (k - 1) from hmono _ _ (by omega) (by omega)).trans ha_ge)
      have hxl' := hxl.mono hsubl
      obtain ⟨hA, hn⟩ := fan_order0_aux_agrad_smooth T l a (T.t (k + 1)) (hΘl.mono hsubl) hxl'
        (fun u hu ↦ (hup l hl u hu).2)
      exact ⟨fan_order0_aux_tau_smooth T l a (T.t (k + 1)) hxl' (fun u hu ↦ (hup l hl u hu).1),
          hΩl.mono hsubl, hA, hn⟩
  · exact fan_order0_aux_strue_smooth T k a (T.t (k + 1)) (hxk.mono hsub) (hDk.mono hsub)
        (fun u hu ↦ hnek u (hsub hu)) hdψ

/-- The background gradient of a built layer is smooth on its stage. -/
theorem fan_order0_aux_bgD (NStar Cg : ℝ → ℝ) (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T)
    (m k₁ : ℕ) (hm : 1 ≤ m) (hmk : m ≤ k₁) (t' : ℝ) (ht' : t' ∈ T.I k₁) :
    ContDiffOn ℝ ∞ (fun s ↦ (T.bg m t').D s) (Icc (T.tIn m) t') := by
  obtain ⟨R, _, hwf⟩ := fan_order0_aux_kin NStar Cg T hT m k₁ hm hmk t' ht'
  exact fan_order0_aux_bgD_smooth _ hwf

/-- The fan bounds at order zero. -/
theorem fan_order0 (NStar Cg : ℝ → ℝ)
    (T : TowerData κ Pr) (hT : TowerSpec NStar Cg T) :
    FanBounds T 0 := by
  have hF := fanOrder0Facts_of_spec NStar Cg T hT
  have hκ := hT.klog.1
  have hFS := fan_sched NStar T hT.toCore
  have hcur : ∀ l k, l ≤ k → T.psi0 (l + 1) ≤ ∑ m ∈ Finset.Icc l k,
      T.psi0 (m + 1) * T.varpiS m ^ 0 := by
    intro l k hlk
    simp only [pow_zero, mul_one]
    exact Finset.single_le_sum (f := fun m ↦ T.psi0 (m + 1)) (fun m _ ↦ (hFS.pos m).1.le)
      (Finset.mem_Icc.2 ⟨le_rfl, hlk⟩)
  have hU : ∀ l k, l ≤ k → 1 ≤ T.Ufan l k 0 := by
    intro l k hlk
    unfold TowerData.Ufan
    rw [le_div_iff₀ (hFS.pos l).1, one_mul]; exact hcur l k hlk
  have hlev : ∀ k, ∀ u ∈ Icc (T.t k) (T.t (k + 1)), 0 <
      inner ℝ (perp (T.xiN (k + 1) u)) (T.xiN k u) :=
    fun k u hu ↦ (hT.drive k u hu).2.2.2.1
  refine ⟨?_, ?_, ⟨0, fun i hi hi0 ↦ by omega⟩, ⟨0, fun i hi hi0 ↦ by omega⟩, ?err, ?_,
      ?_, ?_, ?_, ?_,
    fun k hk ↦ fan_order0_aux_smooth_field T hF k hk⟩
  case err =>
    refine ⟨2.7e-4 * Real.sqrt 2, fun i hi k hk l' _ hl t' ht' hT' ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp only [iteratedDerivWithin_zero]
    obtain ⟨hD, hG⟩ := fan_order0_aux_err NStar Cg T hT k hk l' hl t' ht' hT'
    have hU1 := hU l' k hl.le
    have hψ0 : 0 ≤ T.psi0 (l' + 1) := (hFS.pos l').1.le
    have hϖ0 : 0 ≤ T.varpiS l' := (hFS.pos l').2.le
    have hA0 : 0 ≤ T.Agrad l' t' := by unfold TowerData.Agrad; positivity
    have hs1 : 1 ≤ Real.sqrt 2 := by norm_num
    constructor
    · calc _ ≤ (2.7e-4 * Real.sqrt 2) * (T.psi0 (l' + 1) * T.varpiS l') := hD
        _ = (2.7e-4 * Real.sqrt 2) * T.psi0 (l' + 1) * T.varpiS l' * 1 := by ring
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.psi0 (l' + 1) * T.varpiS l' * T.Ufan l' k 0 :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
    · calc _ ≤ 2.7e-4 * (T.psi0 (l' + 1) ^ 2 * T.Agrad l' t') := hG
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * 1 := by
          nlinarith [hs1, mul_nonneg (sq_nonneg (T.psi0 (l' + 1))) hA0]
        _ ≤ (2.7e-4 * Real.sqrt 2) * T.psi0 (l' + 1) ^ 2 * T.Agrad l' t' * T.Ufan l' k 0 :=
          mul_le_mul_of_nonneg_left hU1 (by positivity)
  · refine ⟨1.662, fun i hi k hk l hl t' ht' _ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    obtain ⟨-, -, hτ, -⟩ := fan_order0_aux_layer T hF k hk t' ⟨ht'.1, ht'.2.le⟩ l hl
    exact hτ.trans (mul_le_mul_of_nonneg_left (hcur l k hl) (by norm_num))
  · refine ⟨3.3, fun i hi k hk l hl t' ht' _ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    have h := fan_order0_aux_shear T hF k hk l hl t' ⟨ht'.1, ht'.2.le⟩
    have hσ : 0 ≤ T.sigmaFlat l := Real.sqrt_nonneg _
    calc |T.Omega l t'| ≤ 3.3 * T.sigmaFlat l * 1 := by linarith
      _ ≤ 3.3 * T.sigmaFlat l * T.Ufan l k 0 :=
        mul_le_mul_of_nonneg_left (hU l k hl) (by positivity)
  · obtain ⟨Ξ, hΞ⟩ := hFS.xi_sum 1
    refine ⟨52 * Ξ, fun i hi k hk t' ht' hT' ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    rw [iteratedDerivWithin_zero]
    exact fan_order0_aux_strue NStar Cg T hT Ξ (fun k ↦ by simpa using hΞ k) k hk t' ht' hT'
  · refine ⟨11, fun i hi k s hs j hj ↦ ?_⟩
    obtain ⟨hψ, hAf, hA, hΩ, hτ, hS⟩ := fan_order0_aux_stage T hF k
    have hms := (hT.state (k + 1) (by omega)).1.man_mem (k + 1) (by omega) le_rfl
    simp only [Nat.add_sub_cancel] at hms
    have hC : ∀ u ∈ Icc (T.manStart (k + 1)) (T.t (k + 1)), -1 ≤ T.childC k u ∧
        T.childC k u ≤ 7 := by
      intro u hu
      have hd := hT.drive k u ⟨hms.1.le.trans hu.1, hu.2⟩
      exact ⟨(hd.2.2.2.2.2.2.1 u ⟨hms.1.le.trans hu.1, le_rfl⟩).2 hu.1, hd.2.2.2.2.1 hu.1⟩
    have hdress' : ∃ d : ReducedSystem.Dressing,
        (∀ s, |d.ε₁ s| ≤ 0.0015 ∧ |d.Λ s| ≤ 0.00032 ∧ |d.ηadd s| ≤ 2e-4) ∧
        ReducedSystem.SolvesDressedRs (T.psi0 (k + 1)) d (fun s ↦
          T.tauTilt k (T.ofSlow k s) / T.psi0 (k + 1)) (T.zOf k) 0
          (T.slow k (T.t (k + 1))) := by
      obtain ⟨d, -, h0, hbig, hsmall, hsol⟩ := hT.dress k
      refine ⟨d, fun s' ↦ ?_, hsol⟩
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rcases Nat.eq_zero_or_pos k with h | h
        · rw [h0 h]; simp only [ReducedSystem.Dressing.trivial, abs_zero]; norm_num
        · have hb := hbig (by omega)
          exact ⟨hb.eps1 s', hb.lam s', (hb.eta s').trans (by norm_num)⟩
      · have hb := hsmall hk
        exact ⟨(hb.eps1 s').trans (by norm_num), (hb.lam s').trans (by norm_num),
            (hb.eta s').trans (by norm_num)⟩
    have h := fan_order0_aux_leverSlow T hκ k _ rfl hS hψ hA hAf hΩ hC hτ hdress' s hs j hj
    interval_cases i
    · rw [iteratedDerivWithin_zero]; exact h.1.trans (by norm_num)
    · rw [iteratedDerivWithin_one]; exact h.2
  · refine ⟨0.0015, fun i hi k s hs ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp only [iteratedDerivWithin_zero]
    obtain ⟨h1, h2, h3, h4, h5⟩ := hT.slotbox k s hs
    exact ⟨h1, h2, h3, h4.trans (by norm_num), h5.trans (by norm_num)⟩
  · intro k hk
    exact (fan_order0_aux_smooth_k T hF k hk (hlev k)).1
  · intro k
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · obtain ⟨_, hrun1⟩ := hT.run 1 le_rfl
      have h12 : T.t 1 ≤ T.t (1 + 1) := by
        have h := (hT.state 2 (by norm_num)).1.t_mono
        exact (h.le_iff_le (by simp) (by simp)).2 (by norm_num)
      exact fan_order0_aux_smooth_zero T hF (hrun1.smooth.mono (Icc_subset_Icc_right h12)) (hlev 0)
    · exact (fan_order0_aux_smooth_k T hF k hk (hlev k)).2

end SolutionConstruction
end BoussinesqBlowup
