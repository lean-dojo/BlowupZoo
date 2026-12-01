/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

public import BoussinesqBlowup.Lit.CalderonZygmund.Bogovskii.VariableKernel.Fourier

/-!
# Splitting the derivative of Bogovskii's operator

Bogovskii's weight is a sum of ray moments (`bogPhi_eq_sum_rayMoment`), which are jointly smooth
away from `z = 0` (`contDiffOn_rayMoment`). The kernel `bogCZ` is smooth, homogeneous of degree
`-n` and has mean zero on shells (`bogTop_bogCZ_smooth_hom`, `bogCZ_shellMean`), its localisation
is a variable kernel (`varKernel_bogCZloc`), and the remainder `bogWeak` has size `|z|^(1-n)`
(`abs_bogWeak_le`). The truncated derivative splits as `bogTruncD = bogWeakOp + bogCZOp - bogBdry`
(`bogTruncD_eq`), and the weakly singular part and the boundary term are bounded on `L^p`
(`eLpNorm_bogWeakOp_le`, `eLpNorm_bogBdry_le`).
-/

public section

set_option maxSynthPendingDepth 3
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution FourierTransform RealInnerProductSpace
noncomputable section
namespace BoussinesqBlowup.Lit.CalderonZygmund
variable {n : ℕ}

/-- `r ↦ η (x + r θ) p r` is integrable for continuous `p` and `θ ≠ 0`. -/
private theorem bogPhi_eq_sum_rayMoment_aux1 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (x θ : En n) (hθ : θ ≠ 0) (p : ℝ → ℝ) (hp : Continuous p) :
    Integrable (fun r : ℝ ↦ η (x + r • θ) * p r) := by
  obtain ⟨Rη, hR⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  have hθn : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  set T : ℝ := (|Rη| + ‖x‖) / ‖θ‖
  have hzero : ∀ r : ℝ, T < |r| → η (x + r • θ) = 0 := by
    intro r hr
    have hbig : |Rη| + ‖x‖ < |r| * ‖θ‖ := by
      have h1 : T * ‖θ‖ = |Rη| + ‖x‖ := by simp only [T]; field_simp
      nlinarith
    have hnorm : Rη < ‖x + r • θ‖ := by
      have h1 : ‖r • θ‖ = |r| * ‖θ‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖r • θ‖ ≤ ‖x + r • θ‖ + ‖x‖ := by
        calc ‖r • θ‖ = ‖(x + r • θ) - x‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖x + r • θ‖ + ‖x‖ := norm_sub_le _ _
      have h3 : Rη ≤ |Rη| := le_abs_self _
      linarith
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have := hR hmem
    rw [mem_closedBall, dist_zero_right] at this
    linarith
  have hcont : Continuous (fun r : ℝ ↦ η (x + r • θ) * p r) :=
    (hη.continuous.comp (by fun_prop)).mul hp
  apply hcont.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (isCompact_Icc : IsCompact (Icc (-T) T))
  intro r hr
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  have : η (x + r • θ) = 0 := by grind
  simp [this]

/-- There is no nonzero vector in dimension zero. -/
private theorem bogPhi_eq_sum_rayMoment_aux2 (z : En n) (hz : z ≠ 0) (hn : n = 0) : False := by
  subst hn
  apply hz
  have h : ‖z‖ = 0 := by
    rw [EuclideanSpace.norm_eq]
    simp
  exact norm_eq_zero.mp h

/-- Bogovskii's weight as a sum of ray moments:
`Φ(x, z) = Σ_{k < n} (n - 1 choose k) |z|^(-(k+1)) rayMoment η k x (z / |z|)`. -/
private theorem bogPhi_eq_sum_rayMoment {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (x z : En n) (hz : z ≠ 0) :
    bogPhi η x z = ∑ k ∈ Finset.range n,
      ((n - 1).choose k : ℝ) * (‖z‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖z‖⁻¹ • z) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exact (bogPhi_eq_sum_rayMoment_aux2 z hz hn).elim
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set a : ℝ := ‖z‖
  set θ : En (m + 1) := a⁻¹ • z with hθ_def
  have hapos : 0 < a := norm_pos_iff.mpr hz
  have ha0 : a ≠ 0 := hapos.ne'
  have hθ : θ ≠ 0 := by cas
  set G : ℝ → ℝ := fun r ↦ η (x + r • θ) * (1 + a⁻¹ * r) ^ m with hG
  have hstep1 : bogPhi η x z = ∫ t in Ioi (0 : ℝ), G (a * t) := by
    unfold bogPhi
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ ?_)
    simp only [hG, hθ_def, smul_smul, Nat.add_sub_cancel]
    congr 2
    · congr 1
      rw [show a * t * a⁻¹ = t by field_simp]
    · field_simp
  rw [hstep1, integral_comp_mul_left_Ioi G 0 hapos, mul_zero, smul_eq_mul]
  have hGsum : ∀ r, G r = ∑ k ∈ Finset.range (m + 1),
      ((m.choose k : ℝ) * (a ^ k)⁻¹) * (η (x + r • θ) * r ^ k) := by
    intro r
    simp only [hG]
    rw [add_comm (1 : ℝ) (a⁻¹ * r), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    rw [one_pow, mul_one, mul_pow, inv_pow]
    ring
  have hint : ∀ k, Integrable (fun r : ℝ ↦ ((m.choose k : ℝ) * (a ^ k)⁻¹) * (η (x + r • θ) * r ^ k))
      (volume.restrict (Ioi 0)) := fun k ↦
    ((bogPhi_eq_sum_rayMoment_aux1 hη hηc x θ hθ (fun r ↦ r ^ k) (continuous_id.pow k)).const_mul
      _).integrableOn
  simp_rw [hGsum]
  rw [integral_finsetSum _ (fun k _ ↦ hint k), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ ↦ ?_)
  rw [integral_const_mul]
  simp only [rayMoment]
  rw [pow_succ]
  field_simp

/-- An integral over a fixed set of a family jointly smooth on `s × ℝ` and vanishing outside a
compact set of `ℝ` is smooth in the parameter. -/
private theorem contDiffOn_rayMoment_aux1 {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : P → ℝ → E) (S : Set ℝ) (hS : MeasurableSet S) (s : Set P) (hs : IsOpen s)
    (k : Set ℝ) (hk : IsCompact k) (hF0 : ∀ p ∈ s, ∀ t, t ∉ k → F p t = 0)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (s ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun p ↦ ∫ t in S, F p t) s := by
  have hf : LocallyIntegrable (S.indicator fun _ : ℝ ↦ (1 : ℝ)) volume :=
    (locallyIntegrable_const (1 : ℝ)).indicator hS
  open scoped Pointwise in
  have hgs : ∀ (p : P) (x : ℝ), p ∈ s → x ∉ -k → (fun (p : P) (t : ℝ) ↦ F p (-t)) p x = 0 := by
    intro p x hp hx
    exact hF0 p hp (-x) (fun h ↦ hx (by simpa using h))
  have hg : ContDiffOn ℝ ∞ (↿(fun (p : P) (t : ℝ) ↦ F p (-t)) : P × ℝ → E) (s ×ˢ univ) := by
    have h1 : ContDiffOn ℝ ∞ (fun q : P × ℝ ↦ (q.1, -q.2)) (s ×ˢ univ) :=
      (contDiff_fst.prodMk contDiff_snd.neg).contDiffOn
    refine (hF.comp h1 (fun q hq ↦ ⟨hq.1, mem_univ _⟩)).congr (fun q _ ↦ rfl)
  have key := contDiffOn_convolution_right_with_param_comp (ContinuousLinearMap.lsmul ℝ ℝ)
    (v := fun _ : P ↦ (0 : ℝ)) contDiffOn_const (μ := volume) hs hk.neg hgs hf hg
  refine key.congr (fun p _ ↦ ?_)
  rw [convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, zero_sub, neg_neg]
  rw [← integral_indicator hS]
  congr 1
  ext t
  by_cases ht : t ∈ S
  · rw [indicator_of_mem ht, indicator_of_mem ht, one_smul]
  · rw [indicator_of_notMem ht, indicator_of_notMem ht, zero_smul]

/-- A ray integral of a smooth compactly supported function against a smooth weight is smooth
near any point whose direction is nonzero. -/
private theorem contDiffOn_rayIntegral_ball {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (x₀ θ₀ : En n) (hθ₀ : θ₀ ≠ 0) :
    ContDiffOn ℝ ∞ (fun p : En n × En n ↦ ∫ r in Ioi 0, η (p.1 + r • p.2) * g r)
      (ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2)) := by
  obtain ⟨Rη, hR⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  have hvn : 0 < ‖θ₀‖ := norm_pos_iff.mpr hθ₀
  set T : ℝ := (|Rη| + (‖x₀‖ + 1)) / (‖θ₀‖ / 2)
  have h := contDiffOn_rayMoment_aux1 (P := En n × En n) (fun p r ↦ η (p.1 + r • p.2) * g r)
    (Ioi 0) measurableSet_Ioi (ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2)) (isOpen_ball.prod isOpen_ball)
    (Icc (-T) T) isCompact_Icc ?_ ?_
  · exact h
  · rintro ⟨y, w⟩ ⟨hy, hw⟩ r hr
    have hy' : ‖y‖ ≤ ‖x₀‖ + 1 := by
      have hd : ‖y - x₀‖ < 1 := by rw [← dist_eq_norm]; exact mem_ball.mp hy
      calc ‖y‖ = ‖(y - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + 1 := by linarith
    have hw' : ‖θ₀‖ / 2 ≤ ‖w‖ := by
      have hd : ‖w - θ₀‖ < ‖θ₀‖ / 2 := by rw [← dist_eq_norm]; exact mem_ball.mp hw
      have : ‖θ₀‖ ≤ ‖w - θ₀‖ + ‖w‖ := by
        calc ‖θ₀‖ = ‖w - (w - θ₀)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖w‖ + ‖w - θ₀‖ := norm_sub_le _ _
          _ = ‖w - θ₀‖ + ‖w‖ := add_comm _ _
      linarith
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    have hr' : T < |r| := by grind
    have hbig : |Rη| + (‖x₀‖ + 1) < |r| * ‖w‖ := by
      have h1 : T * (‖θ₀‖ / 2) = |Rη| + (‖x₀‖ + 1) := by grind
      have h2 : T * (‖θ₀‖ / 2) ≤ T * ‖w‖ := by
        apply mul_le_mul_of_nonneg_left hw'
        positivity
      nlinarith
    have hnorm : Rη < ‖y + r • w‖ := by
      have h1 : ‖r • w‖ = |r| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
      have h2 : ‖r • w‖ ≤ ‖y + r • w‖ + ‖y‖ := by
        calc ‖r • w‖ = ‖(y + r • w) - y‖ := by rw [add_sub_cancel_left]
          _ ≤ ‖y + r • w‖ + ‖y‖ := norm_sub_le _ _
      have h3 : Rη ≤ |Rη| := le_abs_self _
      linarith
    have hzero : η (y + r • w) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have := hR hmem
      rw [mem_closedBall, dist_zero_right] at this
      linarith
    simp [hzero]
  · apply ContDiff.contDiffOn
    exact (hη.comp (contDiff_fst.fst.add (contDiff_snd.smul contDiff_fst.snd))).mul
      (hg.comp contDiff_snd)

/-- The ray moments are jointly smooth near a point with `θ₀ ≠ 0`. -/
private theorem contDiffOn_rayMoment_aux2 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (k : ℕ) (x₀ θ₀ : En n) (hθ₀ : θ₀ ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (rayMoment η k)) (ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2)) := by
  exact contDiffOn_rayIntegral_ball hη hηc (contDiff_id.pow k) x₀ θ₀ hθ₀

/-- The ray moments are jointly smooth on `ℝ^n × {θ ≠ 0}`. -/
theorem contDiffOn_rayMoment {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (k : ℕ) : ContDiffOn ℝ ∞ (Function.uncurry (rayMoment η k)) (univ ×ˢ {θ : En n | θ ≠ 0}) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨x₀, θ₀⟩ ⟨-, hθ₀⟩
  refine ⟨ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2), isOpen_ball.prod isOpen_ball,
    ⟨mem_ball_self zero_lt_one, mem_ball_self (by simpa using norm_pos_iff.mpr hθ₀)⟩, ?_⟩
  exact (contDiffOn_rayMoment_aux2 hη hηc k x₀ θ₀ hθ₀).mono inter_subset_right

/-- Bogovskii's weight is jointly smooth near a point with `θ₀ ≠ 0`. -/
private theorem contDiffOn_bogPhi_aux {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (x₀ θ₀ : En n) (hθ₀ : θ₀ ≠ 0) :
    ContDiffOn ℝ ∞ (Function.uncurry (bogPhi η)) (ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2)) := by
  exact contDiffOn_rayIntegral_ball hη hηc ((contDiff_const.add contDiff_id).pow (n - 1)) x₀ θ₀ hθ₀

/-- Bogovskii's weight is jointly smooth on `ℝ^n × {z ≠ 0}`. -/
private theorem contDiffOn_bogPhi {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ContDiffOn ℝ ∞ (Function.uncurry (bogPhi η)) (univ ×ˢ {z : En n | z ≠ 0}) := by
  apply contDiffOn_of_locally_contDiffOn
  rintro ⟨x₀, θ₀⟩ ⟨-, hθ₀⟩
  refine ⟨ball x₀ 1 ×ˢ ball θ₀ (‖θ₀‖ / 2), isOpen_ball.prod isOpen_ball,
    ⟨mem_ball_self zero_lt_one, mem_ball_self (by simpa using norm_pos_iff.mpr hθ₀)⟩, ?_⟩
  exact (contDiffOn_bogPhi_aux hη hηc x₀ θ₀ hθ₀).mono inter_subset_right

/-- A nonzero vector exists only in positive dimension. -/
private theorem bogTop_bogCZ_smooth_hom_aux1 (z : En n) (hz : z ≠ 0) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    subst hn
    apply hz
    have h : ‖z‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp
    exact norm_eq_zero.mp h
  · exact hn

/-- `(x, w) ↦ wᵢ |w|^(-m) rayMoment η k x (w / |w|)` is jointly smooth away from `w = 0`. -/
private theorem abs_bogWeak_le_aux1 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i : Fin n) (k m : ℕ) :
    ContDiffOn ℝ ∞ (Function.uncurry (fun (x w : En n) ↦
      w i * (‖w‖ ^ m)⁻¹ * rayMoment η k x (‖w‖⁻¹ • w))) (univ ×ˢ {z : En n | z ≠ 0}) := by
  have hU : ∀ p ∈ (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)), p.2 ≠ 0 := fun p hp ↦ hp.2
  have hproj : ContDiff ℝ ∞ (fun z : En n ↦ z i) := (EuclideanSpace.proj i : En n →L[ℝ] ℝ).contDiff
  have h1 : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ p.2 i) (univ ×ˢ {z : En n | z ≠ 0}) :=
    (hproj.comp contDiff_snd).contDiffOn
  have hnorm : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ ‖p.2‖) (univ ×ˢ {z : En n | z ≠ 0}) :=
    contDiffOn_snd.norm ℝ hU
  have hn0 : ∀ p ∈ (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)), ‖p.2‖ ≠ 0 :=
    fun p hp ↦ norm_ne_zero_iff.mpr hp.2
  have h2 : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ (‖p.2‖ ^ m)⁻¹) (univ ×ˢ {z : En n | z ≠ 0}) :=
    (hnorm.pow m).inv (fun p hp ↦ pow_ne_zero _ (hn0 p hp))
  have hg : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ (p.1, ‖p.2‖⁻¹ • p.2))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    contDiffOn_fst.prodMk ((hnorm.inv hn0).smul contDiffOn_snd)
  have hmaps : MapsTo (fun p : En n × En n ↦ (p.1, ‖p.2‖⁻¹ • p.2))
      (univ ×ˢ {z : En n | z ≠ 0}) (univ ×ˢ {θ : En n | θ ≠ 0}) := by
    intro p hp
    exact ⟨mem_univ _, smul_ne_zero (inv_ne_zero (hn0 p hp)) hp.2⟩
  have h3 : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ rayMoment η k p.1 (‖p.2‖⁻¹ • p.2))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    (contDiffOn_rayMoment hη hηc k).comp hg hmaps
  exact ((h1.mul h2).mul h3).congr (fun p _ ↦ rfl)

/-- `bogTop η i` is jointly smooth away from `z = 0`. -/
private theorem bogTop_bogCZ_smooth_hom_aux2 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin n) :
    ContDiffOn ℝ ∞ (Function.uncurry (bogTop η i)) (univ ×ˢ {z : En n | z ≠ 0}) :=
  abs_bogWeak_le_aux1 hη hηc i (n - 1) n

/-- A family jointly smooth away from `z = 0` is differentiable in `z`, with the derivative read off
the joint derivative. -/
private theorem abs_bogWeak_le_aux2 {P : En n → En n → ℝ}
    (hP : ContDiffOn ℝ ∞ (Function.uncurry P) (univ ×ˢ {z : En n | z ≠ 0}))
    (x z : En n) (hz : z ≠ 0) :
    DifferentiableAt ℝ (P x) z ∧ ∀ v : En n,
      fderiv ℝ (P x) z v = fderiv ℝ (Function.uncurry P) (x, z) (0, v) := by
  have hopen : IsOpen (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)) :=
    isOpen_univ.prod isOpen_ne
  have hmem : (x, z) ∈ (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)) := ⟨mem_univ _, hz⟩
  have hF : DifferentiableAt ℝ (Function.uncurry P) (x, z) :=
    (hP.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  have hcomp : HasFDerivAt (P x)
      ((fderiv ℝ (Function.uncurry P) (x, z)).comp (ContinuousLinearMap.inr ℝ (En n) (En n))) z :=
    hF.hasFDerivAt.comp z (hasFDerivAt_prodMk_right x z)
  refine ⟨hcomp.differentiableAt, fun v ↦ ?_⟩
  rw [hcomp.fderiv]
  rfl

/-- `bogCZ η i j` is jointly smooth away from `z = 0`. -/
private theorem bogTop_bogCZ_smooth_hom_aux4 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i j : Fin n) :
    ContDiffOn ℝ ∞ (Function.uncurry (bogCZ η i j)) (univ ×ˢ {z : En n | z ≠ 0}) := by
  have hopen : IsOpen (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)) :=
    isOpen_univ.prod isOpen_ne
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry (bogTop η i)))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    (bogTop_bogCZ_smooth_hom_aux2 hη hηc i).fderiv_of_isOpen hopen (by simp)
  have happ : ContDiffOn ℝ ∞ (fun p : En n × En n ↦
      fderiv ℝ (Function.uncurry (bogTop η i)) p ((0 : En n), EuclideanSpace.single j (1 : ℝ)))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : En n),
      EuclideanSpace.single j (1 : ℝ))).contDiff.comp_contDiffOn hD
  refine happ.congr (fun p hp ↦ ?_)
  change bogCZ η i j p.1 p.2 = _
  unfold bogCZ
  exact (abs_bogWeak_le_aux2 (bogTop_bogCZ_smooth_hom_aux2 hη hηc i) p.1 p.2 hp.2).2 _

/-- `bogTop η i x` is homogeneous of degree `1 - n`. -/
private theorem bogTop_bogCZ_smooth_hom_aux5 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i : Fin n) (x z : En n) (hz : z ≠ 0) (t : ℝ) (ht : 0 < t) :
    bogTop η i x (t • z) = (t ^ (n - 1))⁻¹ * bogTop η i x z := by
  have hn := bogTop_bogCZ_smooth_hom_aux1 z hz
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have htn : ‖t • z‖ = t * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hunit : ‖t • z‖⁻¹ • (t • z) = ‖z‖⁻¹ • z := by
    rw [htn, smul_smul]
    congr 1
    field_simp
  unfold bogTop
  rw [hunit, htn, PiLp.smul_apply, smul_eq_mul, mul_pow, pow_succ t m]
  field_simp

/-- `bogTop` and `bogCZ` are jointly smooth away from `z = 0`, of degrees `1 - n` and `-n`. -/
private theorem bogTop_bogCZ_smooth_hom {η : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (i j : Fin n) :
    ContDiffOn ℝ ∞ (Function.uncurry (bogTop η i)) (univ ×ˢ {z : En n | z ≠ 0}) ∧
      ContDiffOn ℝ ∞ (Function.uncurry (bogCZ η i j)) (univ ×ˢ {z : En n | z ≠ 0}) ∧
      (∀ x z : En n, z ≠ 0 → ∀ t : ℝ, 0 < t →
        bogTop η i x (t • z) = (t ^ (n - 1))⁻¹ * bogTop η i x z) ∧
      (∀ x z : En n, z ≠ 0 → ∀ t : ℝ, 0 < t →
        bogCZ η i j x (t • z) = (t ^ n)⁻¹ * bogCZ η i j x z) := by
  refine ⟨bogTop_bogCZ_smooth_hom_aux2 hη hηc i, bogTop_bogCZ_smooth_hom_aux4 hη hηc i j,
    fun x z hz t ht ↦ bogTop_bogCZ_smooth_hom_aux5 hη hηc i x z hz t ht, fun x z hz t ht ↦ ?_⟩
  have hn := bogTop_bogCZ_smooth_hom_aux1 z hz
  have h := fderiv_of_homogeneous (X := En n) (F := bogTop η i) (d := n - 1)
    (fun x z hz ↦ (abs_bogWeak_le_aux2 (bogTop_bogCZ_smooth_hom_aux2 hη hηc i) x z hz).1)
    (fun x z hz t ht ↦ by
      rw [smul_eq_mul]; exact bogTop_bogCZ_smooth_hom_aux5 hη hηc i x z hz t ht)
    x z hz t ht (EuclideanSpace.single j (1 : ℝ))
  unfold bogCZ
  rw [h, smul_eq_mul, Nat.sub_add_cancel hn]

/-- In dimension zero the shell is empty. -/
private theorem bogCZ_shellMean_aux1 (hn : n = 0) : {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} = ∅ := by
  subst hn
  ext z
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h1
  have : ‖z‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
  linarith

/-- The shell `1 < |z| < 2` is measurable. -/
private theorem bogCZ_shellMean_aux2 : MeasurableSet {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} := by
  have : {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2} = {z : En n | 1 < ‖z‖} ∩ {z : En n | ‖z‖ < 2} := by rfl
  rw [this]
  exact ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)).measurableSet

/-- The Calderón-Zygmund kernel has mean zero on the shell `1 < |z| < 2`, being the derivative of a
kernel of degree `1 - n`. -/
private theorem bogCZ_shellMean {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (x : En n) :
    ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2}, bogCZ η i j x z = 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · rw [bogCZ_shellMean_aux1 hn]
    simp
  obtain ⟨htop, -, hhom, -⟩ := bogTop_bogCZ_smooth_hom hη hηc i j
  have hdiff : ∀ z : En n, z ≠ 0 → DifferentiableAt ℝ (bogTop η i x) z :=
    fun z hz ↦ (abs_bogWeak_le_aux2 htop x z hz).1
  have hF1 : ContDiffOn ℝ 1 (fun z ↦ (bogTop η i x z : ℂ)) {z : En n | z ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ (bogTop η i x) {z : En n | z ≠ 0} :=
      htop.comp (contDiffOn_const.prodMk contDiffOn_id) (fun z hz ↦ ⟨mem_univ _, hz⟩)
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).of_le (by exact_mod_cast le_top)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hhomC : ∀ z : En (m + 1), z ≠ 0 → ∀ t : ℝ, 0 < t →
      (fun z ↦ (bogTop η i x z : ℂ)) (t • z)
        = (t ^ (1 - ((m + 1 : ℕ) : ℝ)) : ℝ) • (fun z ↦ (bogTop η i x z : ℂ)) z := by
    intro z hz t ht
    have hr : (t : ℝ) ^ (1 - ((m + 1 : ℕ) : ℝ)) = (t ^ m)⁻¹ := by norm_num
    simp only
    rw [hhom x z hz t ht, Complex.ofReal_mul, Complex.real_smul, hr, Nat.add_sub_cancel]
  have key := shell_integral_fderiv_homogeneous_eq_zero hF1 hhomC
    (EuclideanSpace.single j (1 : ℝ))
  have hptw : ∀ z ∈ {z : En (m + 1) | 1 < ‖z‖ ∧ ‖z‖ < 2},
      fderiv ℝ (fun z ↦ (bogTop η i x z : ℂ)) z (EuclideanSpace.single j (1 : ℝ))
        = ((bogCZ η i j x z : ℝ) : ℂ) := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h
      have h1 := hz.1
      rw [h, norm_zero] at h1
      linarith
    have hd : HasFDerivAt (fun z ↦ (bogTop η i x z : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (bogTop η i x) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z (hdiff z hz0).hasFDerivAt
    rw [hd.fderiv]
    simp [bogCZ]
  rw [setIntegral_congr_fun bogCZ_shellMean_aux2 hptw, integral_complex_ofReal] at key
  exact_mod_cast key

/-- The derivatives in `z` of such a family are jointly continuous on `K × {z ≠ 0}`. -/
private theorem abs_bogWeak_le_aux3 {P : En n → En n → ℝ}
    (hP : ContDiffOn ℝ ∞ (Function.uncurry P) (univ ×ˢ {z : En n | z ≠ 0})) (v : En n)
    (K : Set (En n)) :
    ContinuousOn (Function.uncurry (fun x z ↦ fderiv ℝ (P x) z v)) (K ×ˢ {z : En n | z ≠ 0}) := by
  have hopen : IsOpen (univ ×ˢ {z : En n | z ≠ 0} : Set (En n × En n)) :=
    isOpen_univ.prod isOpen_ne
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry P)) (univ ×ˢ {z : En n | z ≠ 0}) :=
    hP.fderiv_of_isOpen hopen (by simp)
  have happ : ContDiffOn ℝ ∞ (fun p : En n × En n ↦ fderiv ℝ (Function.uncurry P) p ((0 : En n), v))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : En n), v)).contDiff.comp_contDiffOn hD
  have hcont := (happ.congr (fun p hp ↦ ((abs_bogWeak_le_aux2 hP p.1 p.2 hp.2).2 v))).continuousOn
  exact hcont.mono (prod_mono (subset_univ _) le_rfl)

/-- `wᵢ |w|^(-(k+1)) rayMoment η k x (w / |w|)` is homogeneous of degree `-k`. -/
private theorem abs_bogWeak_le_aux4 {η : En n → ℝ} (i : Fin n) (k : ℕ) (x w : En n) (hw : w ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    (fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x (t • w)
      = (t ^ k)⁻¹ • (fun (x w : En n) ↦
        w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x w := by
  have hwn : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have htn : ‖t • w‖ = t * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  have hunit : ‖t • w‖⁻¹ • (t • w) = ‖w‖⁻¹ • w := by
    rw [htn, smul_smul]
    congr 1
    field_simp
  have htne : t ≠ 0 := ht.ne'
  beta_reduce
  rw [hunit, htn, PiLp.smul_apply, smul_eq_mul, smul_eq_mul, mul_pow, pow_succ]
  field_simp

/-- Its derivative in the direction `eⱼ` is at most `B |z|^(-(k+1))` for `|x| ≤ R₁`. -/
private theorem abs_bogWeak_le_aux5 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (k : ℕ) (R₁ : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ x ∈ closedBall (0 : En n) R₁, ∀ z : En n, z ≠ 0 →
      ‖fderiv ℝ ((fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x) z
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ B * (‖z‖ ^ (k + 1))⁻¹ := by
  have hP := abs_bogWeak_le_aux1 hη hηc i k (k + 1)
  apply norm_le_of_homogeneous (isCompact_closedBall 0 R₁)
    (abs_bogWeak_le_aux3 hP (EuclideanSpace.single j (1 : ℝ)) (closedBall 0 R₁))
  intro x z hz t ht
  exact fderiv_of_homogeneous (X := En n) (d := k)
    (fun x z hz ↦ (abs_bogWeak_le_aux2 hP x z hz).1)
    (fun x w hw t ht ↦ abs_bogWeak_le_aux4 i k x w hw t ht) x z hz t ht _

/-- The weakly singular remainder as a sum over `k < n - 1` of derivatives of lower-order ray terms.
-/
private theorem abs_bogWeak_le_aux6 {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (x z : En n) (hz : z ≠ 0) :
    bogWeak η i j x z = ∑ k ∈ Finset.range (n - 1), ((n - 1).choose k : ℝ) *
      fderiv ℝ ((fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x) z
        (EuclideanSpace.single j (1 : ℝ)) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exfalso; subst hn; apply hz
      have h : ‖z‖ = 0 := by rw [EuclideanSpace.norm_eq]; simp
      exact norm_eq_zero.mp h
    · exact hn
  have hdiff : ∀ k, DifferentiableAt ℝ
      ((fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x) z :=
    fun k ↦ (abs_bogWeak_le_aux2 (abs_bogWeak_le_aux1 hη hηc i k (k + 1)) x z hz).1
  have hloc : (fun w ↦ (bogKer η x w) i) =ᶠ[𝓝 z] (fun w ↦ ∑ k ∈ Finset.range n,
      ((n - 1).choose k : ℝ) *
        (fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x w) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    simp only [bogKer, PiLp.smul_apply, smul_eq_mul]
    rw [bogPhi_eq_sum_rayMoment hη hηc x w hw, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ ↦ ?_)
    ring
  have htop : bogTop η i x = (fun (x w : En n) ↦ w i * (‖w‖ ^ (n - 1 + 1))⁻¹ *
      rayMoment η (n - 1) x (‖w‖⁻¹ • w)) x := by unfold bogTop; cas
  unfold bogWeak bogCZ
  rw [hloc.fderiv_eq, htop, fderiv_fun_sum (fun k _ ↦ (hdiff k).const_mul _)]
  simp only [fderiv_const_mul (hdiff _), sum_apply,
    smul_apply, smul_eq_mul]
  have hr : Finset.range n = Finset.range (n - 1 + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hn).symm
  rw [hr, Finset.sum_range_succ, Nat.choose_self]
  simp

/-- The weakly singular remainder is at most `C |z|^(1-n)` for `|x| ≤ R₁` and `|z| ≤ R₂`. -/
private theorem abs_bogWeak_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (R₁ R₂ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ x z : En n, ‖x‖ ≤ R₁ → z ≠ 0 → ‖z‖ ≤ R₂ →
      |bogWeak η i j x z| ≤ C * (‖z‖ ^ (n - 1))⁻¹ := by
  choose B hB0 hB using fun k ↦ abs_bogWeak_le_aux5 hη hηc i j k R₁
  set M : ℝ := max R₂ 1
  have hM1 : 1 ≤ M := le_max_right _ _
  refine ⟨M ^ n * ∑ k ∈ Finset.range (n - 1), ((n - 1).choose k : ℝ) * B k, ?_, ?_⟩
  · apply mul_nonneg (pow_nonneg (by linarith) _)
    exact Finset.sum_nonneg (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB0 k))
  intro x z hx hz hzR
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hxK : x ∈ closedBall (0 : En n) R₁ := by simpa using hx
  rw [abs_bogWeak_le_aux6 hη hηc i j x z hz]
  have hterm : ∀ k ∈ Finset.range (n - 1),
      |((n - 1).choose k : ℝ) * fderiv ℝ ((fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ *
        rayMoment η k x (‖w‖⁻¹ • w)) x) z (EuclideanSpace.single j (1 : ℝ))|
        ≤ M ^ n * (((n - 1).choose k : ℝ) * B k) * (‖z‖ ^ (n - 1))⁻¹ := by
    intro k hk
    have hk' : k + 1 ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
    rw [abs_mul, Nat.abs_cast]
    have h1 := hB k x hxK z hz
    rw [Real.norm_eq_abs] at h1
    have h2 : (‖z‖ ^ (k + 1))⁻¹ ≤ M ^ n * (‖z‖ ^ (n - 1))⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ (pow_pos hzpos _)]
      have h3 : ‖z‖ ^ (n - 1) = ‖z‖ ^ (k + 1) * ‖z‖ ^ (n - 1 - (k + 1)) := by
        rw [← pow_add]; congr 1; omega
      have h4 : ‖z‖ ^ (n - 1 - (k + 1)) ≤ M ^ (n - 1 - (k + 1)) :=
        pow_le_pow_left₀ (norm_nonneg _) (hzR.trans (le_max_left _ _)) _
      have h5 : M ^ (n - 1 - (k + 1)) ≤ M ^ n := pow_le_pow_right₀ hM1 (by omega)
      calc (1 : ℝ) = (‖z‖ ^ (n - 1))⁻¹ * (‖z‖ ^ (k + 1) * ‖z‖ ^ (n - 1 - (k + 1))) := by cas
        _ ≤ (‖z‖ ^ (n - 1))⁻¹ * (‖z‖ ^ (k + 1) * M ^ n) := by
            gcongr
            exact h4.trans h5
        _ = M ^ n * (‖z‖ ^ (n - 1))⁻¹ * ‖z‖ ^ (k + 1) := by ring
    calc ((n - 1).choose k : ℝ) * |fderiv ℝ ((fun (x w : En n) ↦ w i * (‖w‖ ^ (k + 1))⁻¹ *
          rayMoment η k x (‖w‖⁻¹ • w)) x) z (EuclideanSpace.single j (1 : ℝ))|
        ≤ ((n - 1).choose k : ℝ) * (B k * (‖z‖ ^ (k + 1))⁻¹) := by gcongr
      _ ≤ ((n - 1).choose k : ℝ) * (B k * (M ^ n * (‖z‖ ^ (n - 1))⁻¹)) := by
          gcongr
          exact hB0 k
      _ = M ^ n * (((n - 1).choose k : ℝ) * B k) * (‖z‖ ^ (n - 1))⁻¹ := by ring
  calc |∑ k ∈ Finset.range (n - 1), ((n - 1).choose k : ℝ) * _|
      ≤ ∑ k ∈ Finset.range (n - 1), |((n - 1).choose k : ℝ) * fderiv ℝ ((fun (x w : En n) ↦
          w i * (‖w‖ ^ (k + 1))⁻¹ * rayMoment η k x (‖w‖⁻¹ • w)) x) z
            (EuclideanSpace.single j (1 : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (n - 1), M ^ n * (((n - 1).choose k : ℝ) * B k) * (‖z‖ ^ (n - 1))⁻¹ :=
        Finset.sum_le_sum hterm
    _ = M ^ n * (∑ k ∈ Finset.range (n - 1), ((n - 1).choose k : ℝ) * B k) * (‖z‖ ^ (n - 1))⁻¹ := by
        rw [Finset.mul_sum, Finset.sum_mul]

/-- The derivative in `z` of a family jointly smooth on `ℝ^n × U`, read off the joint derivative. -/
private theorem varKernel_bogCZloc_aux_fderiv {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    (F : En n → En n → E') {U : Set (En n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ U)) (x z : En n) (hz : z ∈ U) (v : En n) :
    fderiv ℝ (F x) z v = fderiv ℝ (Function.uncurry F) (x, z) ((0 : En n), v) := by
  have hS : IsOpen (univ ×ˢ U : Set (En n × En n)) := isOpen_univ.prod hU
  have hmem : (x, z) ∈ (univ ×ˢ U : Set (En n × En n)) := ⟨mem_univ _, hz⟩
  have hd : DifferentiableAt ℝ (Function.uncurry F) (x, z) :=
    (hF.contDiffAt (hS.mem_nhds hmem)).differentiableAt (by simp)
  have hcomp : F x = Function.uncurry F ∘ fun w ↦ (x, w) := by rfl
  have hpr : HasFDerivAt (fun w : En n ↦ (x, w)) (ContinuousLinearMap.inr ℝ (En n) (En n)) z :=
    hasFDerivAt_prodMk_right x z
  rw [hcomp, fderiv_comp z hd hpr.differentiableAt, hpr.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inr_apply]

/-- The directional derivatives in `z` of such a family are jointly smooth. -/
private theorem varKernel_bogCZloc_aux_contDiffOn {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E']
    (F : En n → En n → E') {U : Set (En n)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (univ ×ˢ U)) (v : En n) :
    ContDiffOn ℝ ∞ (Function.uncurry fun x z ↦ fderiv ℝ (F x) z v) (univ ×ˢ U) := by
  have hS : IsOpen (univ ×ˢ U : Set (En n × En n)) := isOpen_univ.prod hU
  have h1 : ContDiffOn ℝ ∞
      (fun p : En n × En n ↦ fderiv ℝ (Function.uncurry F) p ((0 : En n), v)) (univ ×ˢ U) :=
    (hF.fderiv_of_isOpen hS (by simp)).clm_apply contDiffOn_const
  refine h1.congr fun p hp ↦ ?_
  obtain ⟨x, z⟩ := p
  exact varKernel_bogCZloc_aux_fderiv F hU hF x z hp.2 v

/-- A function supported in `B_R` has all derivatives zero for `|x| > R`. -/
private theorem varKernel_bogCZloc_aux_zero {f : En n → ℂ} {R : ℝ}
    (hf : Function.support f ⊆ ball (0 : En n) R) (m : ℕ) (x : En n) (hx : R < ‖x‖) :
    iteratedFDeriv ℝ m f x = 0 := by
  have hts : tsupport f ⊆ closedBall (0 : En n) R :=
    (closure_mono hf).trans closure_ball_subset_closedBall
  have hx' : x ∉ tsupport f := fun h ↦ by
    have h2 := hts h
    rw [mem_closedBall, dist_zero_right] at h2
    linarith
  exact Function.notMem_support.mp fun h ↦ hx' (support_iteratedFDeriv_subset m h)

/-- The localised Calderón-Zygmund kernel is a variable kernel for some constant `L`, with radius
`|R₁| + 2`. -/
theorem varKernel_bogCZloc {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (R₁ : ℝ) (i j : Fin n) : ∃ L, 0 ≤ L ∧ VarKernel L (|R₁| + 2) (bogCZloc η R₁ i j) := by
  obtain ⟨-, hCZs, -, hCZhom⟩ := bogTop_bogCZ_smooth_hom hη hηc i j
  set N : En n → En n → ℂ := bogCZloc η R₁ i j
  set φ : ContDiffBump (0 : En n) := plateau R₁ with hφ
  have hφout : φ.rOut = |R₁| + 2 := rfl
  have hU : IsOpen {z : En n | z ≠ 0} := isOpen_ne
  have hNs : ContDiffOn ℝ ∞ (Function.uncurry N) (univ ×ˢ {z : En n | z ≠ 0}) := by
    have h1 : ContDiffOn ℝ ∞
        (fun p : En n × En n ↦ (φ : En n → ℝ) p.1 * Function.uncurry (bogCZ η i j) p)
        (univ ×ˢ {z : En n | z ≠ 0}) :=
      ((φ.contDiff (n := ⊤)).comp contDiff_fst).contDiffOn.mul hCZs
    refine (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).congr fun p _ ↦ ?_
    obtain ⟨x, z⟩ := p
    rfl
  have hNzero : ∀ x z, |R₁| + 2 ≤ ‖x‖ → N x z = 0 := by
    intro x z hx
    have hφx : (φ : En n → ℝ) x = 0 :=
      φ.zero_of_le_dist (by rw [hφout, dist_zero_right]; exact hx)
    change ((((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZ η i j x z : ℝ)) : ℂ) = 0
    rw [← hφ, hφx, zero_mul, Complex.ofReal_zero]
  have hsuppN : ∀ z, Function.support (fun y ↦ N y z) ⊆ ball (0 : En n) (|R₁| + 2) := by
    intro z y hy
    rw [mem_ball, dist_zero_right]
    by_contra hlt
    exact hy (hNzero y z (not_lt.mp hlt))
  have hGzero : ∀ (j' : Fin n) (x z : En n), |R₁| + 2 ≤ ‖x‖ →
      fderiv ℝ (fun w ↦ N x w) z (EuclideanSpace.single j' (1 : ℝ)) = 0 := by
    intro j' x z hx
    have hfun : (fun w ↦ N x w) = fun _ ↦ (0 : ℂ) := funext fun w ↦ hNzero x w hx
    rw [hfun, fderiv_fun_const]
    rfl
  have hsuppG : ∀ (j' : Fin n) (z : En n),
      Function.support (fun y ↦ fderiv ℝ (fun w ↦ N y w) z (EuclideanSpace.single j' (1 : ℝ)))
        ⊆ ball (0 : En n) (|R₁| + 2) := by
    intro j' z y hy
    rw [mem_ball, dist_zero_right]
    by_contra hlt
    exact hy (hGzero j' y z (not_lt.mp hlt))
  set K : Set (En n × En n) := closedBall (0 : En n) (|R₁| + 2) ×ˢ sphere (0 : En n) 1
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hKsub : K ⊆ univ ×ˢ {z : En n | z ≠ 0} := by
    rintro ⟨x, z⟩ ⟨-, hz⟩
    refine ⟨mem_univ _, fun h0 ↦ ?_⟩
    rw [mem_sphere_zero_iff_norm] at hz
    have h0' : z = 0 := h0
    rw [h0', norm_zero] at hz
    exact zero_ne_one hz
  have hbdN : ∀ m : ℕ, ∃ C : ℝ, ∀ q ∈ K, ‖iteratedFDeriv ℝ m (fun y ↦ N y q.2) q.1‖ ≤ C :=
    fun m ↦ hKc.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_partial hU hNs m).mono hKsub)
  have hGs : ∀ j' : Fin n, ContDiffOn ℝ ∞
      (Function.uncurry fun x z ↦ fderiv ℝ (fun w ↦ N x w) z (EuclideanSpace.single j' (1 : ℝ)))
      (univ ×ˢ {z : En n | z ≠ 0}) :=
    fun j' ↦ varKernel_bogCZloc_aux_contDiffOn N hU hNs _
  have hbdG : ∀ (m : ℕ) (j' : Fin n), ∃ D : ℝ, ∀ q ∈ K,
      ‖iteratedFDeriv ℝ m
        (fun y ↦ fderiv ℝ (fun w ↦ N y w) q.2 (EuclideanSpace.single j' (1 : ℝ))) q.1‖ ≤ D :=
    fun m j' ↦ hKc.exists_bound_of_continuousOn
      ((continuousOn_iteratedFDeriv_partial hU (hGs j') m).mono hKsub)
  choose C hC using hbdN
  choose D hD using hbdG
  have hmemK : ∀ x z : En n, ¬ (|R₁| + 2 < ‖x‖) → ‖z‖ = 1 → (x, z) ∈ K := fun x z hx hz ↦
    ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact not_lt.mp hx),
      mem_sphere_zero_iff_norm.mpr hz⟩
  refine ⟨∑ m ∈ Finset.range (n + 2), (|C m| + ∑ j', |D m j'|), by positivity, ?_⟩
  have hLm : ∀ m ≤ n + 1, |C m| + ∑ j', |D m j'|
      ≤ ∑ m ∈ Finset.range (n + 2), (|C m| + ∑ j', |D m j'|) := fun m hm ↦
    Finset.single_le_sum (f := fun m ↦ |C m| + ∑ j', |D m j'|) (fun _ _ ↦ by positivity)
      (Finset.mem_range.mpr (by omega))
  exact
  { smooth := hNs
    supp := fun x z hx ↦ hNzero x z hx.le
    hom := by
      intro x z hz t ht
      change ((((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZ η i j x (t • z) : ℝ)) : ℂ)
        = (((t ^ n)⁻¹ : ℝ) : ℂ) *
          ((((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZ η i j x z : ℝ)) : ℂ)
      rw [hCZhom x z hz t ht]
      push_cast
      ring
    meanZero := by
      intro x
      change ∫ z in {z : En n | 1 < ‖z‖ ∧ ‖z‖ < 2},
        ((((plateau R₁ : ContDiffBump (0 : En n)) x * bogCZ η i j x z : ℝ)) : ℂ) = 0
      rw [integral_complex_ofReal, integral_const_mul, bogCZ_shellMean hη hηc i j x, mul_zero,
        Complex.ofReal_zero]
    bound := by
      intro m hm x z hz
      by_cases hx : |R₁| + 2 < ‖x‖
      · rw [varKernel_bogCZloc_aux_zero (hsuppN z) m x hx, norm_zero]
        positivity
      · have h1 := hC m (x, z) (hmemK x z hx hz)
        calc ‖iteratedFDeriv ℝ m (fun y ↦ N y z) x‖ ≤ C m := h1
          _ ≤ |C m| + ∑ j', |D m j'| :=
            (le_abs_self _).trans (le_add_of_nonneg_right (by positivity))
          _ ≤ _ := hLm m hm
    dbound := by
      intro m hm x z hz j'
      by_cases hx : |R₁| + 2 < ‖x‖
      · rw [varKernel_bogCZloc_aux_zero (hsuppG j' z) m x hx, norm_zero]
        positivity
      · have h1 := hD m j' (x, z) (hmemK x z hx hz)
        calc ‖iteratedFDeriv ℝ m
              (fun y ↦ fderiv ℝ (fun w ↦ N y w) z (EuclideanSpace.single j' (1 : ℝ))) x‖
            ≤ D m j' := h1
          _ ≤ |C m| + ∑ j'', |D m j''| :=
              (le_abs_self _).trans ((Finset.single_le_sum (f := fun j'' ↦ |D m j''|)
                (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j')).trans
                (le_add_of_nonneg_left (abs_nonneg _)))
          _ ≤ _ := hLm m hm }

/-- `x ↦ ∫ Φ x z dz` is continuous for a continuous `Φ` vanishing for `|z| > |x| + R`. -/
private theorem continuous_bogTrunc_pieces_aux1 {Φ : En n → En n → ℝ}
    (hΦ : Continuous (Function.uncurry Φ)) (R : ℝ)
    (hsupp : ∀ x z, ‖x‖ + R < ‖z‖ → Φ x z = 0) : Continuous fun x ↦ ∫ z, Φ x z := by
  rw [continuous_iff_continuousAt]
  intro x₀
  set s : Set (En n) := closedBall (0 : En n) (‖x₀‖ + 1 + R) with hs
  have hK : IsCompact (closedBall x₀ 1 ×ˢ s) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := s.indicator fun _ ↦ max M 0) ?_ ?_ ?_ ?_
  · filter_upwards with x
    exact (hΦ.comp (by fun_prop : Continuous fun z : En n ↦ (x, z))).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with x hx
    refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z ∈ s
    · rw [Set.indicator_of_mem hz]
      exact (hM (x, z) ⟨hx, hz⟩).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem hz]
      have hxz : ‖x‖ + R < ‖z‖ := by
        rw [hs, mem_closedBall_zero_iff, not_le] at hz
        rw [mem_closedBall] at hx
        have : ‖x‖ ≤ ‖x₀‖ + 1 := by
          calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
            _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
            _ ≤ ‖x₀‖ + 1 := by rw [← dist_eq_norm]; linarith
        linarith
      have h0 : Φ x z = 0 := hsupp x z hxz
      change ‖Function.uncurry Φ (x, z)‖ ≤ 0
      simp [Function.uncurry, h0]
  · exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  · filter_upwards with z
    exact (hΦ.comp (by fun_prop : Continuous fun x : En n ↦ (x, z))).continuousAt

/-- A function continuous away from `z = 0` times a continuous cutoff vanishing near `0` is
continuous. -/
private theorem continuous_bogTrunc_pieces_aux2 {F : En n × En n → ℝ}
    (hF : ContinuousOn F (univ ×ˢ {z : En n | z ≠ 0})) {c : En n → ℝ} (hc : Continuous c)
    {δ : ℝ} (hδ : 0 < δ) (hc0 : ∀ z, ‖z‖ < δ → c z = 0) :
    Continuous fun q : En n × En n ↦ F q * c q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨x, z⟩
  by_cases hz : z = 0
  · subst hz
    have hmem : {q : En n × En n | ‖q.2‖ < δ} ∈ 𝓝 (x, (0 : En n)) :=
      (isOpen_lt (continuous_norm.comp (continuous_snd : Continuous fun q : En n × En n ↦ q.2))
        continuous_const).mem_nhds (by simpa using hδ)
    have hev : (fun _ : En n × En n ↦ (0 : ℝ)) =ᶠ[𝓝 (x, (0 : En n))] fun q ↦ F q * c q.2 := by
      filter_upwards [hmem] with q hq
      rw [hc0 q.2 hq, mul_zero]
    exact continuousAt_const.congr hev
  · have hq : (x, z) ∈ univ ×ˢ {z : En n | z ≠ 0} := ⟨Set.mem_univ _, hz⟩
    have hopen : IsOpen (univ ×ˢ {z : En n | z ≠ 0}) :=
      (isOpen_univ : IsOpen (Set.univ : Set (En n))).prod
      (isOpen_ne : IsOpen {z : En n | z ≠ (0 : En n)})
    exact (hF.continuousAt (hopen.mem_nhds hq)).mul
      (hc.comp (continuous_snd : Continuous fun q : En n × En n ↦ q.2)).continuousAt

/-- The four truncated pieces are continuous in `x`. -/
theorem continuous_bogTrunc_pieces {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin n) {ε : ℝ} (hε : 0 < ε) :
    Continuous (bogTruncD η i j ε g) ∧ Continuous (bogWeakOp η i j ε g) ∧
      Continuous (bogCZOp η i j ε g) ∧ Continuous (bogBdry η i j ε g) := by
  obtain ⟨Rg, hgR⟩ := hgc.isCompact.isBounded.subset_closedBall (0 : En n)
  obtain ⟨hh, _, -⟩ := smoothCpt_fderiv_apply hg hgc (EuclideanSpace.single j (1 : ℝ))
  have hcut : Continuous (rcut : En n → ℝ) := rcut_contDiff.continuous
  have hgsupp : ∀ (φ : En n → ℝ), tsupport φ ⊆ closedBall (0 : En n) Rg →
      ∀ x z : En n, ‖x‖ + Rg < ‖z‖ → φ (x - z) = 0 := by
    intro φ hφ x z hxz
    by_contra hne
    have hmem : x - z ∈ closedBall (0 : En n) Rg :=
      hφ (subset_tsupport _ (Function.mem_support.mpr hne))
    rw [mem_closedBall_zero_iff] at hmem
    have : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
    linarith
  have hgsupp' : tsupport (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) ⊆
      closedBall (0 : En n) Rg :=
    (tsupport_fderiv_apply_subset ℝ (EuclideanSpace.single j (1 : ℝ))).trans hgR
  have hc_cont : Continuous fun z : En n ↦ (1 : ℝ) - rcut (ε⁻¹ • z) :=
    continuous_const.sub (hcut.comp (continuous_id.const_smul ε⁻¹))
  have hc_zero : ∀ z : En n, ‖z‖ < ε / 2 → (1 : ℝ) - rcut (ε⁻¹ • z) = 0 := by
    intro z hz
    have : ‖ε⁻¹ • z‖ ≤ 1 / 2 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
      rw [inv_mul_le_iff₀ hε]
      linarith
    rw [rcut_eq_one_of_le this, sub_self]
  have hPhi := contDiffOn_bogPhi hη hηc
  have hKi : ContDiffOn ℝ ∞ (Function.uncurry fun x w ↦ (bogKer η x w) i)
      (univ ×ˢ {z : En n | z ≠ 0}) := by fun_prop [bogKer]
  have hKi_cont : ContinuousOn (fun q : En n × En n ↦ (bogKer η q.1 q.2) i)
      (univ ×ˢ {z : En n | z ≠ 0}) := by
    have := hKi.continuousOn
    refine this.congr ?_
    rintro ⟨x, w⟩ _; rfl
  obtain ⟨_, hCZ, -, -⟩ := bogTop_bogCZ_smooth_hom hη hηc i j
  have hCZ_cont : ContinuousOn (fun q : En n × En n ↦ bogCZ η i j q.1 q.2)
      (univ ×ˢ {z : En n | z ≠ 0}) := by
    refine hCZ.continuousOn.congr ?_
    rintro ⟨x, w⟩ _; rfl
  have hW_cont : ContinuousOn (fun q : En n × En n ↦ bogWeak η i j q.1 q.2)
      (univ ×ˢ {z : En n | z ≠ 0}) := by
    have h1 := abs_bogWeak_le_aux3 hKi (EuclideanSpace.single j (1 : ℝ)) univ
    refine (h1.sub hCZ_cont).congr ?_
    rintro ⟨x, w⟩ _; rfl
  have hg2 : Continuous fun q : En n × En n ↦ g (q.1 - q.2) :=
    hg.continuous.comp (continuous_fst.sub continuous_snd)
  have hh2 : Continuous fun q : En n × En n ↦
      fderiv ℝ g (q.1 - q.2) (EuclideanSpace.single j (1 : ℝ)) :=
    hh.continuous.comp (continuous_fst.sub continuous_snd)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hj : Continuous (Function.uncurry fun x z ↦
        fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i *
          (1 - rcut (ε⁻¹ • z))) := by
      have h1 := continuous_bogTrunc_pieces_aux2 hKi_cont hc_cont (half_pos hε) hc_zero
      have := hh2.mul h1
      refine this.congr ?_
      intro q; simp only [Function.uncurry, Pi.mul_apply, mul_assoc]
    have := continuous_bogTrunc_pieces_aux1 hj Rg (fun x z hxz ↦ by grind)
    exact this
  · have hj : Continuous (Function.uncurry fun x z ↦
        g (x - z) * bogWeak η i j x z * (1 - rcut (ε⁻¹ • z))) := by
      have h1 := continuous_bogTrunc_pieces_aux2 hW_cont hc_cont (half_pos hε) hc_zero
      have := hg2.mul h1
      refine this.congr ?_
      intro q; simp only [Function.uncurry, Pi.mul_apply, mul_assoc]
    exact continuous_bogTrunc_pieces_aux1 hj Rg (fun x z hxz ↦ by grind)
  · have hj : Continuous (Function.uncurry fun x z ↦
        g (x - z) * bogCZ η i j x z * (1 - rcut (ε⁻¹ • z))) := by
      have h1 := continuous_bogTrunc_pieces_aux2 hCZ_cont hc_cont (half_pos hε) hc_zero
      have := hg2.mul h1
      refine this.congr ?_
      intro q; simp only [Function.uncurry, Pi.mul_apply, mul_assoc]
    exact continuous_bogTrunc_pieces_aux1 hj Rg (fun x z hxz ↦ by grind)
  · have hd_cont : Continuous fun w : En n ↦ fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ)) :=
      (rcut_contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have hd_zero : ∀ w : En n, ‖w‖ < 1 / 2 →
        fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      intro w hw
      have hev : (rcut : En n → ℝ) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
        have hmem : Metric.ball (0 : En n) (1 / 2) ∈ 𝓝 w :=
          Metric.isOpen_ball.mem_nhds (by simpa using hw)
        filter_upwards [hmem] with u hu
        exact rcut_eq_one_of_le (le_of_lt (by simpa using hu))
      rw [hev.fderiv_eq]; simp
    have hd_zero' : ∀ w : En n, 1 < ‖w‖ →
        fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      intro w hw
      have hev : (rcut : En n → ℝ) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        have hmem : {u : En n | 1 < ‖u‖} ∈ 𝓝 w :=
          (isOpen_lt continuous_const continuous_norm).mem_nhds hw
        filter_upwards [hmem] with u hu
        exact rcut_eq_zero_of_le (le_of_lt hu)
      rw [hev.fderiv_eq]; simp
    have hF : ContinuousOn (fun q : En n × En n ↦
        g (q.1 - ε • q.2) * (ε ^ (n - 1) * (bogKer η q.1 (ε • q.2)) i))
        (univ ×ˢ {z : En n | z ≠ 0}) := by
      have hmap : Set.MapsTo (fun q : En n × En n ↦ (q.1, ε • q.2))
          (univ ×ˢ {z : En n | z ≠ 0}) (univ ×ˢ {z : En n | z ≠ 0}) := by
        rintro ⟨x, w⟩ ⟨_, hw⟩
        exact ⟨Set.mem_univ _, smul_ne_zero hε.ne' hw⟩
      have hφ : Continuous fun q : En n × En n ↦ (q.1, ε • q.2) :=
        continuous_fst.prodMk (continuous_snd.const_smul ε)
      have h1 : ContinuousOn ((fun q : En n × En n ↦ (bogKer η q.1 q.2) i) ∘
          (fun q : En n × En n ↦ (q.1, ε • q.2))) (univ ×ˢ {z : En n | z ≠ 0}) :=
        hKi_cont.comp hφ.continuousOn hmap
      have h0 : Continuous fun q : En n × En n ↦ g (q.1 - ε • q.2) :=
        hg.continuous.comp (continuous_fst.sub (continuous_snd.const_smul ε))
      have h3 := h0.continuousOn.mul (continuousOn_const (c := ε ^ (n - 1)) |>.mul h1)
      refine h3.congr ?_
      intro q _
      simp only [Function.comp_apply, Pi.mul_apply]
    have hj : Continuous (Function.uncurry fun x w ↦
        g (x - ε • w) * (ε ^ (n - 1) * (bogKer η x (ε • w)) i) *
          fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ))) := by
      have := continuous_bogTrunc_pieces_aux2 hF hd_cont (by norm_num : (0 : ℝ) < 1 / 2) hd_zero
      refine this.congr ?_
      intro q; simp only [Function.uncurry]
    exact continuous_bogTrunc_pieces_aux1 hj 1 (fun x w hxw ↦ by
      show g (x - ε • w) * (ε ^ (n - 1) * (bogKer η x (ε • w)) i) *
          fderiv ℝ rcut w (EuclideanSpace.single j (1 : ℝ)) = 0
      have : 1 < ‖w‖ := by linarith [norm_nonneg x]
      rw [hd_zero' w this, mul_zero])

/-- A function continuous away from the origin times a continuous function vanishing near the
origin is continuous. -/
private theorem bogTruncD_eq_aux {f c : En n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f {z : En n | z ≠ 0}) (hc : Continuous c) (h0 : ∀ z, ‖z‖ < δ → c z = 0) :
    Continuous (fun z ↦ f z * c z) := by
  rw [continuous_iff_continuousAt]; intro z
  by_cases hz : z = 0
  · subst hz
    have hev : (fun z ↦ f z * c z) =ᶠ[𝓝 (0 : En n)] fun _ ↦ 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : En n) hδ] with w hw
      rw [h0 w (by simpa using hw), mul_zero]
    exact continuousAt_const.congr_of_eventuallyEq hev
  · exact ((hf.continuousAt (isOpen_ne.mem_nhds hz)).mul hc.continuousAt)

/-- The splitting of the truncated derivative: `bogTruncD = bogWeakOp + bogCZOp - bogBdry`. -/
theorem bogTruncD_eq {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin n) {ε : ℝ}
    (hε : 0 < ε) (x : En n) :
    bogTruncD η i j ε g x = bogWeakOp η i j ε g x + bogCZOp η i j ε g x - bogBdry η i j ε g x := by
  classical
  have hn : 0 < n := i.pos
  have : Nontrivial (En n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  set ej : En n := EuclideanSpace.single j (1 : ℝ) with hej
  set u : En n → ℝ := fun z ↦ g (x - z) with hu
  set Ki : En n → ℝ := fun z ↦ (bogKer η x z) i with hKi
  set cut : En n → ℝ := fun z ↦ 1 - rcut (ε⁻¹ • z) with hcut
  set V : En n → ℝ := fun z ↦ Ki z * cut z with hV
  have hcut_smooth : ContDiff ℝ ∞ cut :=
    contDiff_const.sub (rcut_contDiff.comp (contDiff_const_smul ε⁻¹))
  have hsmall : ∀ z : En n, ‖z‖ < ε / 2 → ‖ε⁻¹ • z‖ < 1 / 2 := by
    intro z hz
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hε]
    rw [inv_mul_lt_iff₀ hε]; linarith
  have hcut_zero : ∀ z : En n, ‖z‖ < ε / 2 → cut z = 0 := by
    intro z hz
    simp only [hcut, rcut_eq_one_of_le (hsmall z hz).le, sub_self]
  have hrcut_fderiv_zero : ∀ w : En n, ‖w‖ < 1 / 2 → fderiv ℝ rcut w = 0 := by
    intro w hw
    have hev : (rcut : En n → ℝ) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
      have ho : IsOpen {w' : En n | ‖w'‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
      filter_upwards [ho.mem_nhds hw] with w' hw'
      exact rcut_eq_one_of_le (le_of_lt hw')
    rw [hev.fderiv_eq]; exact fderiv_const_apply _
  have hKi_eq : Ki = fun z ↦ bogPhi η x z * z i := by rfl
  have hKi_smooth : ContDiffOn ℝ ∞ Ki {z : En n | z ≠ 0} := by
    have h1 : ContDiffOn ℝ ∞ (fun z : En n ↦ bogPhi η x z) {z | z ≠ 0} :=
      (contDiffOn_bogPhi hη hηc).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun z hz ↦ ⟨mem_univ _, hz⟩)
    have h2 : ContDiffOn ℝ ∞ (fun z : En n ↦ z i) {z | z ≠ 0} :=
      (EuclideanSpace.proj i : En n →L[ℝ] ℝ).contDiff.contDiffOn
    rw [hKi_eq]; exact h1.mul h2
  have hglue : ∀ {f c : En n → ℝ}, ContinuousOn f {z : En n | z ≠ 0} → Continuous c →
      (∀ z, ‖z‖ < ε / 2 → c z = 0) → Continuous (fun z ↦ f z * c z) :=
    fun hf hc h0 ↦ bogTruncD_eq_aux (half_pos hε) hf hc h0
  have hV_smooth : ContDiff ℝ ∞ V := by
    rw [contDiff_iff_contDiffAt]; intro z
    by_cases hz : z = 0
    · subst hz
      have hev : V =ᶠ[𝓝 (0 : En n)] fun _ ↦ 0 := by
        filter_upwards [Metric.ball_mem_nhds (0 : En n) (half_pos hε)] with w hw
        simp only [hV, hcut_zero w (by simpa using hw), mul_zero]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · exact (hKi_smooth.contDiffAt (isOpen_ne.mem_nhds hz)).mul hcut_smooth.contDiffAt
  have hcut_fderiv : ∀ z : En n, fderiv ℝ cut z ej = -(ε⁻¹ * fderiv ℝ rcut (ε⁻¹ • z) ej) := by
    intro z
    have h1 : HasFDerivAt (fun w : En n ↦ ε⁻¹ • w) (ε⁻¹ • ContinuousLinearMap.id ℝ (En n)) z :=
      (hasFDerivAt_id z).const_smul ε⁻¹
    have h2 : HasFDerivAt rcut (fderiv ℝ rcut (ε⁻¹ • z)) (ε⁻¹ • z) :=
      (rcut_contDiff.differentiable (by simp) _).hasFDerivAt
    have h3 :
        HasFDerivAt cut
        (-((fderiv ℝ rcut (ε⁻¹ • z)).comp (ε⁻¹ • ContinuousLinearMap.id ℝ (En n)))) z :=
      (h2.comp z h1).const_sub 1
    rw [h3.fderiv]
    simp [smul_eq_mul]
  have hV_fderiv : ∀ z : En n, z ≠ 0 → fderiv ℝ V z ej
      = (bogWeak η i j x z + bogCZ η i j x z) * cut z +
        Ki z * (-(ε⁻¹ * fderiv ℝ rcut (ε⁻¹ • z) ej)) := by
    intro z hz
    have hdK : DifferentiableAt ℝ Ki z :=
      (hKi_smooth.contDiffAt (isOpen_ne.mem_nhds hz)).differentiableAt (by simp)
    have hdc : DifferentiableAt ℝ cut z := hcut_smooth.differentiable (by simp) z
    have hprod : fderiv ℝ V z = Ki z • fderiv ℝ cut z + cut z • fderiv ℝ Ki z := fderiv_mul hdK hdc
    rw [hprod]
    simp only [add_apply, smul_apply, smul_eq_mul, hcut_fderiv]
    have hW : fderiv ℝ Ki z ej = bogWeak η i j x z + bogCZ η i j x z := by unfold bogWeak; cas
    rw [hW]; ring
  have hu_diff : ∀ z, DifferentiableAt ℝ u z := fun z ↦
    ((hdg (x - z)).comp z ((differentiableAt_id).const_sub x))
  have hu_fderiv : ∀ z, fderiv ℝ u z ej = -fderiv ℝ g (x - z) ej := by
    intro z
    have h : HasFDerivAt u ((fderiv ℝ g (x - z)).comp (-(ContinuousLinearMap.id ℝ (En n)))) z :=
      (hdg (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
    rw [h.fderiv]; simp
  have huc : HasCompactSupport u := hgc.comp_homeomorph (Homeomorph.subLeft x)
  have hu_cont : Continuous u := hg.continuous.comp (continuous_const.sub continuous_id)
  have hV_cont : Continuous V := hV_smooth.continuous
  have hV_diff : ∀ z, DifferentiableAt ℝ V z := fun z ↦ hV_smooth.differentiable (by simp) z
  have hu'_cont : Continuous (fun z ↦ fderiv ℝ u z ej) := by
    have hus : ContDiff ℝ ∞ u := hg.comp (contDiff_const.sub contDiff_id)
    exact (hus.continuous_fderiv (by simp)).clm_apply continuous_const
  have hV'_cont : Continuous (fun z ↦ fderiv ℝ V z ej) :=
    (hV_smooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hf'g : Integrable (fun z ↦ fderiv ℝ u z ej * V z) volume :=
    (hu'_cont.mul hV_cont).integrable_of_hasCompactSupport ((huc.fderiv_apply ℝ ej).mul_right)
  have hfg' : Integrable (fun z ↦ u z * fderiv ℝ V z ej) volume :=
    (hu_cont.mul hV'_cont).integrable_of_hasCompactSupport huc.mul_right
  have hfg : Integrable (fun z ↦ u z * V z) volume :=
    (hu_cont.mul hV_cont).integrable_of_hasCompactSupport huc.mul_right
  have hIBP := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun z _ ↦ hu_diff z) (fun z _ ↦ hV_diff z)
  have hL : bogTruncD η i j ε g x = ∫ z, fderiv ℝ g (x - z) ej * V z := by
    simp only [bogTruncD, hV, hKi, hcut, hej]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  have hR : ∫ z, fderiv ℝ u z ej * V z = -∫ z, fderiv ℝ g (x - z) ej * V z := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change fderiv ℝ u z ej * V z = -(fderiv ℝ g (x - z) ej * V z)
    rw [hu_fderiv]; ring
  have step1 : bogTruncD η i j ε g x = ∫ z, u z * fderiv ℝ V z ej := by linarith
  have hae0 : ∀ᵐ z ∂(volume : Measure (En n)), z ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : En n))] with z hz
    simpa using hz
  have step2 : ∫ z, u z * fderiv ℝ V z ej
      = ∫ z, (g (x - z) * bogWeak η i j x z * cut z + g (x - z) * bogCZ η i j x z * cut z)
          - ε⁻¹ * (g (x - z) * (Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej)) := by
    refine integral_congr_ae ?_
    filter_upwards [hae0] with z hz
    rw [hV_fderiv z hz]; simp only [hu]; ring
  have hpair : ContinuousOn (fun z : En n ↦ (x, z)) {z : En n | z ≠ 0} :=
    (continuous_const.prodMk continuous_id).continuousOn
  have hNc' : ContinuousOn (Function.uncurry (bogCZ η i j) ∘ fun z : En n ↦ (x, z))
      {z : En n | z ≠ 0} :=
    (bogTop_bogCZ_smooth_hom hη hηc i j).2.1.continuousOn.comp hpair (fun z hz ↦ ⟨mem_univ _, hz⟩)
  have hNc : ContinuousOn (fun z ↦ bogCZ η i j x z) {z : En n | z ≠ 0} := hNc'
  have hWc : ContinuousOn (fun z ↦ bogWeak η i j x z) {z : En n | z ≠ 0} := by
    have h1 : ContinuousOn (fun z ↦ fderiv ℝ Ki z ej) {z : En n | z ≠ 0} :=
      (hKi_smooth.continuousOn_fderiv_of_isOpen isOpen_ne (by simp)).clm_apply continuousOn_const
    have : (fun z ↦ bogWeak η i j x z) = fun z ↦ fderiv ℝ Ki z ej - bogCZ η i j x z := by rfl
    rw [this]; exact h1.sub hNc
  have hIW : Integrable (fun z ↦ g (x - z) * bogWeak η i j x z * cut z) volume := by
    have hc : Continuous (fun z ↦ bogWeak η i j x z * cut z) :=
      hglue hWc hcut_smooth.continuous hcut_zero
    have := (hu_cont.mul hc).integrable_of_hasCompactSupport (μ := volume) huc.mul_right
    refine this.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [hu, Pi.mul_apply]; ring
  have hIN : Integrable (fun z ↦ g (x - z) * bogCZ η i j x z * cut z) volume := by
    have hc : Continuous (fun z ↦ bogCZ η i j x z * cut z) :=
      hglue hNc hcut_smooth.continuous hcut_zero
    have := (hu_cont.mul hc).integrable_of_hasCompactSupport (μ := volume) huc.mul_right
    refine this.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    simp only [hu, Pi.mul_apply]; ring
  have hIB : Integrable (fun z ↦ g (x - z) * (Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej)) volume := by
    have hc : Continuous (fun z ↦ Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej) := by
      refine hglue hKi_smooth.continuousOn ?_ ?_
      · exact ((rcut_contDiff.continuous_fderiv (by simp)).comp
            (continuous_const_smul ε⁻¹)).clm_apply
          continuous_const
      · intro z hz
        rw [hrcut_fderiv_zero _ (hsmall z hz), zero_apply]
    exact (hu_cont.mul hc).integrable_of_hasCompactSupport huc.mul_right
  have hB : ε⁻¹ * ∫ z, g (x - z) * (Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej) = bogBdry η i j ε g x := by
    have hsub := Measure.integral_comp_smul (volume : Measure (En n))
      (fun z ↦ g (x - z) * (Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej)) ε
    simp only [finrank_euclideanSpace_fin, inv_smul_smul₀ hε.ne', smul_eq_mul] at hsub
    rw [abs_of_nonneg (by positivity)] at hsub
    have hεn : (ε ^ n) ≠ 0 := pow_ne_zero _ hε.ne'
    have heq : ∫ z, g (x - z) * (Ki z * fderiv ℝ rcut (ε⁻¹ • z) ej)
        = ε ^ n * ∫ w, g (x - ε • w) * (Ki (ε • w) * fderiv ℝ rcut w ej) := by grind
    have hpow : ε⁻¹ * ε ^ n = ε ^ (n - 1) := by
      rw [← Nat.sub_add_cancel hn, pow_succ']
      simp only [Nat.add_sub_cancel]
      rw [inv_mul_cancel_left₀ hε.ne']
    rw [heq, ← mul_assoc, hpow, ← integral_const_mul]
    simp only [bogBdry, hKi, hej]
    exact integral_congr_ae (Filter.Eventually.of_forall fun w ↦ by ring)
  have hIWN : Integrable (fun z ↦ g (x - z) * bogWeak η i j x z * cut z
      + g (x - z) * bogCZ η i j x z * cut z) volume := hIW.add hIN
  rw [step1, step2, integral_sub hIWN (hIB.const_mul _), integral_add hIW hIN,
    integral_const_mul, hB]
  simp only [bogWeakOp, bogCZOp, hcut]

/-- As `ε → 0⁺` the truncations tend to the component `i` of `bogOp η (∂ⱼ g)`. -/
theorem tendsto_bogTruncD {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (i j : Fin n) (x : En n) :
    Tendsto (fun ε ↦ bogTruncD η i j ε g x) (𝓝[>] 0)
      (𝓝 ((bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) i)) := by
  obtain ⟨hh, hhc, -⟩ := smoothCpt_fderiv_apply hg hgc (EuclideanSpace.single j (1 : ℝ))
  have hF : Integrable (fun z ↦
      fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) • bogKer η x z) volume :=
    bogOp_integrable hη hηc hh.continuous hhc x
  have hG : Integrable (fun z ↦
      fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i) volume := by
    have := hF.eval_piLp i
    simpa only [PiLp.smul_apply, smul_eq_mul] using this
  have hlim_eq : (bogOp η (fun y ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))) x) i
      = ∫ z, fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i := by
    unfold bogOp
    rw [MeasureTheory.eval_integral_piLp hF.eval_piLp i]
    simp only [PiLp.smul_apply, smul_eq_mul]
  rw [hlim_eq]
  unfold bogTruncD
  have hcut : Continuous (rcut : En n → ℝ) := rcut_contDiff.continuous
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (F := fun (ε : ℝ) (z : En n) ↦
      fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i *
      (1 - rcut (ε⁻¹ • z)))
    (fun z ↦ ‖fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i‖)
      ?_ ?_ hG.norm ?_
  · refine Filter.Eventually.of_forall fun ε ↦ ?_
    have h1 : Continuous fun z : En n ↦ (1 : ℝ) - rcut (ε⁻¹ • z) :=
      continuous_const.sub (hcut.comp (continuous_id.const_smul ε⁻¹))
    exact hG.aestronglyMeasurable.mul h1.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun z ↦ ?_
    have h2 : ‖(1 : ℝ) - rcut (ε⁻¹ • z)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · linarith [rcut_le_one (ε⁻¹ • z)]
      · linarith [rcut_nonneg (ε⁻¹ • z)]
    calc ‖fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i *
          (1 - rcut (ε⁻¹ • z))‖
        = ‖fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i‖ * ‖(1 : ℝ) -
          rcut (ε⁻¹ • z)‖ :=
          norm_mul _ _
      _ ≤ ‖fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i‖ * 1 := by gcongr
      _ = ‖fderiv ℝ g (x - z) (EuclideanSpace.single j (1 : ℝ)) * (bogKer η x z) i‖ := mul_one _
  · refine Filter.Eventually.of_forall fun z ↦ ?_
    by_cases hz : z = 0
    · subst hz
      have h0 : (bogKer η x (0 : En n)) i = 0 := by
        simp only [bogKer, smul_zero, PiLp.zero_apply]
      simp only [h0, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
      have hmem : Set.Ioo (0 : ℝ) ‖z‖ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hzpos
      filter_upwards [hmem] with ε hε
      have hε0 : 0 < ε := hε.1
      have hge : 1 ≤ ‖ε⁻¹ • z‖ := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε0.le, le_inv_mul_iff₀ hε0, mul_one]
        exact hε.2.le
      rw [rcut_eq_zero_of_le hge, sub_zero, mul_one]

/-- The weakly singular part is bounded on `L^p` on a fixed ball, uniformly in `0 < ε < 1`. -/
theorem eLpNorm_bogWeakOp_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (R₀ R₁ : ℝ) (p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ g : En n → ℝ, SmoothCpt g →
      tsupport g ⊆ closedBall 0 R₀ →
        eLpNorm ((closedBall (0 : En n) R₁).indicator (bogWeakOp η i j ε g))
          (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  have hn1 : 1 ≤ n := Fin.pos i
  have hp1 : 1 ≤ ENNReal.ofReal p := by cas
  set R₂ : ℝ := |R₀| + |R₁| with hR₂
  obtain ⟨Cw, hCw0, hW⟩ := abs_bogWeak_le hη hηc i j R₁ R₂
  set k : En n → ℝ := (closedBall (0 : En n) R₂).indicator
    (fun z ↦ Cw * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) with hk_def
  have hk_int : Integrable k volume := by
    rw [hk_def]
    exact IntegrableOn.integrable_indicator ((integrableOn_bogMajorant (n := n) R₂).const_mul Cw)
      measurableSet_closedBall
  have hk_nn : ∀ z, 0 ≤ k z := by
    intro z
    rw [hk_def]
    apply Set.indicator_nonneg
    intro w _
    positivity
  refine ⟨(eLpNorm k 1 volume).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro ε hε hε1 g hg hgR
  set B : Set (En n) := closedBall (0 : En n) R₁ with hB
  obtain ⟨Mg, hMg⟩ := hg.2.exists_bound_of_continuous hg.1.continuous
  have habs : BoundedCompactSupport (fun x ↦ ((|g x| : ℝ) : ℂ)) := by
    refine ⟨(Complex.continuous_ofReal.comp (hg.1.continuous.abs)).aestronglyMeasurable,
      ⟨Mg, fun x ↦ ?_⟩, ?_⟩
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]; exact hMg x
    · exact (hg.2.abs).comp_left Complex.ofReal_zero
  have hpt : ∀ x, ‖B.indicator (bogWeakOp η i j ε g) x‖ ≤ ‖∫ z, |g (x - z)| * k z‖ := by
    intro x
    have hint_nn : 0 ≤ ∫ z, |g (x - z)| * k z :=
      integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (hk_nn z)
    rw [Real.norm_of_nonneg hint_nn]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx]
      have hxR : ‖x‖ ≤ R₁ := by rw [hB, mem_closedBall_zero_iff] at hx; exact hx
      unfold bogWeakOp
      apply norm_integral_le_of_norm_le
      · exact hk_int.bdd_mul (c := Mg)
            ((hg.1.continuous.comp (continuous_const.sub continuous_id)).abs
          |>.aestronglyMeasurable) (Filter.Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]; exact hMg _)
      · refine Filter.Eventually.of_forall fun z ↦ ?_
        have hcut : |1 - rcut (ε⁻¹ • z)| ≤ 1 := by
          rw [abs_le]; constructor
          · linarith [rcut_le_one (ε⁻¹ • z)]
          · linarith [rcut_nonneg (ε⁻¹ • z)]
        by_cases hgz : g (x - z) = 0
        · rw [hgz]; simp only [zero_mul, norm_zero, abs_zero]; exact le_refl _
        · have hz_supp : x - z ∈ closedBall (0 : En n) R₀ :=
            hgR (subset_tsupport _ (Function.mem_support.mpr hgz))
          rw [mem_closedBall_zero_iff] at hz_supp
          have hzR : ‖z‖ ≤ R₂ := by
            have : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
              calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
                _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
            rw [hR₂]
            linarith [le_abs_self R₀, le_abs_self R₁]
          by_cases hz0 : z = 0
          · subst hz0
            have : rcut ((ε⁻¹ : ℝ) • (0 : En n)) = 1 := by
              rw [smul_zero]; exact rcut_eq_one_of_le (by simp)
            rw [this, sub_self, mul_zero, norm_zero]
            exact mul_nonneg (abs_nonneg _) (hk_nn 0)
          · have hkz : k z = Cw * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by cas
            have hWz : |bogWeak η i j x z| ≤ Cw * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by
              refine (hW x z hxR hz0 hzR).trans ?_
              have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
              have hpow : (‖z‖ ^ (n - 1))⁻¹ = ‖z‖ ^ (1 - (n : ℝ)) := by
                have hcast : (1 - (n : ℝ)) = -(((n - 1 : ℕ) : ℝ)) := by cas
                rw [hcast, Real.rpow_neg (norm_nonneg z), Real.rpow_natCast]
              rw [hpow]
              gcongr
              linarith
            rw [hkz, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
            calc |g (x - z)| * |bogWeak η i j x z| * |1 - rcut (ε⁻¹ • z)|
                ≤ |g (x - z)| * (Cw * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) * 1 := by
                  gcongr
              _ = |g (x - z)| * (Cw * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := mul_one _
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact hint_nn
  have young := eLpNorm_integral_mul_le_real (k := k) (h := fun y ↦ |g y|) hk_int habs
    (ENNReal.ofReal p) hp1
  have habs_eq : eLpNorm (fun y ↦ |g y|) (ENNReal.ofReal p) volume
      = eLpNorm g (ENNReal.ofReal p) volume :=
    eLpNorm_congr_norm_ae hg.1.continuous.abs.aestronglyMeasurable
      hg.1.continuous.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ by norm_num)
  have hWm : AEStronglyMeasurable (B.indicator (bogWeakOp η i j ε g)) volume :=
    (continuous_bogTrunc_pieces hη hηc hg.1 hg.2 i j hε).2.1.aestronglyMeasurable.indicator
      measurableSet_closedBall
  calc eLpNorm (B.indicator (bogWeakOp η i j ε g)) (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x ↦ ∫ z, |g (x - z)| * k z) (ENNReal.ofReal p) volume :=
        eLpNorm_mono hWm hpt
    _ ≤ eLpNorm k 1 volume * eLpNorm (fun y ↦ |g y|) (ENNReal.ofReal p) volume := young
    _ = ENNReal.ofReal (eLpNorm k 1 volume).toReal * eLpNorm g (ENNReal.ofReal p) volume := by
      rw [habs_eq, ENNReal.ofReal_toReal (memLp_one_iff_integrable.mpr hk_int).eLpNorm_lt_top.ne]

/-- The boundary term is bounded on `L^p` on a fixed ball, uniformly in `0 < ε < 1`. -/
theorem eLpNorm_bogBdry_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (i j : Fin n) (R₀ R₁ : ℝ) (p : ℝ) (hp : 1 < p) :
    ∃ C, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ g : En n → ℝ, SmoothCpt g →
      tsupport g ⊆ closedBall 0 R₀ →
        eLpNorm ((closedBall (0 : En n) R₁).indicator (bogBdry η i j ε g)) (ENNReal.ofReal p) volume
          ≤ ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by
  classical
  have hn : 0 < n := i.pos
  have : Nontrivial (En n) := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hn)
  set ej : En n := EuclideanSpace.single j (1 : ℝ) with hej
  obtain ⟨CK, hCK⟩ := norm_bogKer_le hη hηc R₁
  set CK' : ℝ := max CK 0
  have hK : ∀ x : En n, ‖x‖ ≤ R₁ → ∀ z : En n, z ≠ 0 →
      ‖bogKer η x z‖ ≤ CK' * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) :=
    fun x hx z hz ↦ (hCK x hx z hz).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hcχ : Continuous (fderiv ℝ (rcut : En n → ℝ)) := rcut_contDiff.continuous_fderiv (by simp)
  obtain ⟨Mχ, hMχ⟩ : ∃ M, ∀ w, ‖fderiv ℝ (rcut : En n → ℝ) w‖ ≤ M :=
    hcχ.bounded_above_of_compact_support (rcut_support.2.2.fderiv ℝ)
  have hMχ0 : 0 ≤ Mχ := le_trans (norm_nonneg _) (hMχ 0)
  set A : ℝ := CK' * (1 + (1/2 : ℝ) ^ (1 - (n : ℝ))) * Mχ with hA
  have hV : volume (closedBall (0 : En n) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  set C : ℝ := A * (volume (closedBall (0 : En n) 1)).toReal with hC
  refine ⟨C, by positivity, fun ε hε hε1 g hg _ ↦ ?_⟩
  obtain ⟨hgs, hgc⟩ := hg
  obtain ⟨Mg, hMg⟩ : ∃ M, ∀ y, ‖g y‖ ≤ M := hgs.continuous.bounded_above_of_compact_support hgc
  have hχ'_ann : ∀ w : En n, fderiv ℝ rcut w ej ≠ 0 → 1/2 ≤ ‖w‖ ∧ ‖w‖ ≤ 1 := by
    intro w hw
    by_contra hcon
    rw [not_and_or, not_le, not_le] at hcon
    apply hw
    rcases hcon with h | h
    · have hev : (rcut : En n → ℝ) =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
        have ho : IsOpen {w' : En n | ‖w'‖ < 1 / 2} := isOpen_lt continuous_norm continuous_const
        filter_upwards [ho.mem_nhds h] with w' hw'
        exact rcut_eq_one_of_le (le_of_lt hw')
      rw [hev.fderiv_eq, fderiv_const_apply]; rfl
    · have hnot : w ∉ tsupport (rcut : En n → ℝ) := fun hm ↦ by
        have := rcut_support.2.1 hm
        rw [mem_closedBall, dist_zero_right] at this; linarith
      rw [fderiv_of_notMem_tsupport ℝ hnot]; rfl
  set k : En n → ℝ := (closedBall (0 : En n) ε).indicator (fun _ ↦ A * (ε ^ n)⁻¹) with hk
  have hk_nonneg : ∀ z, 0 ≤ k z := fun z ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
  have hk_int : Integrable k volume := by
    rw [hk, integrable_indicator_iff measurableSet_closedBall]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hpt : ∀ x : En n, ‖x‖ ≤ R₁ → ∀ w : En n,
      ‖g (x - ε • w) * (ε ^ (n - 1) * (bogKer η x (ε • w)) i) * fderiv ℝ rcut w ej‖
        ≤ ε ^ n * (|g (x - ε • w)| * k (ε • w)) := by
    intro x hx w
    by_cases hw : fderiv ℝ rcut w ej = 0
    · rw [hw, mul_zero, norm_zero]
      exact mul_nonneg (by positivity) (mul_nonneg (abs_nonneg _) (hk_nonneg _))
    obtain ⟨hw1, hw2⟩ := hχ'_ann w hw
    have hwpos : 0 < ‖w‖ := by linarith
    have hw0 : w ≠ 0 := norm_pos_iff.mp hwpos
    have hεw : ε • w ≠ 0 := smul_ne_zero hε.ne' hw0
    have hmem : ε • w ∈ closedBall (0 : En n) ε := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
      nlinarith
    rw [hk, indicator_of_mem hmem]
    have hKi : |(bogKer η x (ε • w)) i| ≤ CK' * (ε * ‖w‖ + (ε * ‖w‖) ^ (1 - (n : ℝ))) := by
      have h1 : |(bogKer η x (ε • w)) i| ≤ ‖bogKer η x (ε • w)‖ := by
        have := PiLp.norm_apply_le (bogKer η x (ε • w)) i
        simpa [Real.norm_eq_abs] using this
      refine h1.trans ?_
      have := hK x hx (ε • w) hεw
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hε] at this
    have hεpow : ε ^ (n - 1) * (ε * ‖w‖ + (ε * ‖w‖) ^ (1 - (n : ℝ)))
        = ε ^ n * ‖w‖ + ‖w‖ ^ (1 - (n : ℝ)) := by
      rw [Real.mul_rpow hε.le hwpos.le, mul_add]
      congr 1
      · rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hn]
      · rw [← mul_assoc]
        have : ε ^ (n - 1) * ε ^ (1 - (n : ℝ)) = 1 := by
          rw [← Real.rpow_natCast ε (n - 1), ← Real.rpow_add hε, Nat.cast_sub hn]
          simp
        rw [this, one_mul]
    have hb1 : ε ^ n * ‖w‖ ≤ 1 := by
      have : ε ^ n ≤ 1 := pow_le_one₀ hε.le hε1.le
      nlinarith
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hb2 : ‖w‖ ^ (1 - (n : ℝ)) ≤ (1/2 : ℝ) ^ (1 - (n : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hw1 (by linarith)
    have hker : ε ^ (n - 1) * |(bogKer η x (ε • w)) i| ≤ CK' * (1 + (1/2 : ℝ) ^ (1 - (n : ℝ))) := by
      calc ε ^ (n - 1) * |(bogKer η x (ε • w)) i|
          ≤ ε ^ (n - 1) * (CK' * (ε * ‖w‖ + (ε * ‖w‖) ^ (1 - (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left hKi (by positivity)
        _ = CK' * (ε ^ n * ‖w‖ + ‖w‖ ^ (1 - (n : ℝ))) := by rw [← hεpow]; ring
        _ ≤ CK' * (1 + (1/2 : ℝ) ^ (1 - (n : ℝ))) := by gcongr
    have hχ' : |fderiv ℝ rcut w ej| ≤ Mχ := by
      calc |fderiv ℝ rcut w ej| = ‖fderiv ℝ rcut w ej‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ rcut w‖ * ‖ej‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖fderiv ℝ rcut w‖ := by rw [hej, PiLp.norm_single, norm_one, mul_one]
        _ ≤ Mχ := hMχ w
    rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos (pow_pos hε _)]
    have hrhs : ε ^ n * (|g (x - ε • w)| * (A * (ε ^ n)⁻¹)) = |g (x - ε • w)| * A := by
      field_simp
    rw [hrhs, hA]
    calc |g (x - ε • w)| * (ε ^ (n - 1) * |(bogKer η x (ε • w)) i|) * |fderiv ℝ rcut w ej|
        ≤ |g (x - ε • w)| * (CK' * (1 + (1/2 : ℝ) ^ (1 - (n : ℝ)))) * Mχ := by
          gcongr
      _ = |g (x - ε • w)| * (CK' * (1 + (1/2 : ℝ) ^ (1 - (n : ℝ))) * Mχ) := by ring
  have hH : ∀ x : En n, ‖x‖ ≤ R₁ → |bogBdry η i j ε g x| ≤ ∫ z, |g (x - z)| * k z := by
    intro x hx
    have hGint : Integrable (fun w : En n ↦ ε ^ n * (|g (x - ε • w)| * k (ε • w))) volume := by
      refine Integrable.const_mul ?_ _
      refine Integrable.bdd_mul (c := Mg) (hk_int.comp_smul hε.ne') ?_
        (Filter.Eventually.of_forall fun w ↦ ?_)
      · exact (continuous_abs.comp (hgs.continuous.comp
          (continuous_const.sub (continuous_const_smul ε)))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_abs]; exact (Real.norm_eq_abs _ ▸ hMg (x - ε • w))
    have h1 : ‖bogBdry η i j ε g x‖ ≤ ∫ w, ε ^ n * (|g (x - ε • w)| * k (ε • w)) := by
      simp only [bogBdry]
      exact norm_integral_le_of_norm_le hGint (Filter.Eventually.of_forall (hpt x hx))
    have h2 : ∫ w, ε ^ n * (|g (x - ε • w)| * k (ε • w)) = ∫ z, |g (x - z)| * k z := by
      rw [integral_const_mul]
      have hsub := Measure.integral_comp_smul (volume : Measure (En n))
        (fun z ↦ |g (x - z)| * k z) ε
      simp only [finrank_euclideanSpace_fin] at hsub
      rw [abs_of_nonneg (by positivity), smul_eq_mul] at hsub
      rw [hsub, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hε.ne'), one_mul]
    rw [Real.norm_eq_abs] at h1
    linarith
  have hBCS : BoundedCompactSupport (fun y ↦ ((|g y| : ℝ) : ℂ)) := by
    refine ⟨?_, ⟨Mg, fun y ↦ ?_⟩, ?_⟩
    · exact (Complex.continuous_ofReal.comp
          (continuous_abs.comp hgs.continuous)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_abs]
      exact (Real.norm_eq_abs _ ▸ hMg y)
    · exact hgc.comp_left (g := fun r : ℝ ↦ ((|r| : ℝ) : ℂ)) (by simp)
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp.le
  have hYoung := eLpNorm_integral_mul_le_real (k := k) (h := fun y ↦ |g y|) hk_int hBCS
    (ENNReal.ofReal p) hp1
  have hmono : eLpNorm ((closedBall (0 : En n) R₁).indicator (bogBdry η i j ε g))
        (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x ↦ ∫ z, |g (x - z)| * k z) (ENNReal.ofReal p) volume := by
    refine eLpNorm_mono_real ((continuous_bogTrunc_pieces hη hηc hgs hgc i j
      hε).2.2.2.aestronglyMeasurable.indicator measurableSet_closedBall) fun x ↦ ?_
    by_cases hx : x ∈ closedBall (0 : En n) R₁
    · rw [indicator_of_mem hx, Real.norm_eq_abs]
      refine hH x ?_
      simpa [mem_closedBall, dist_zero_right] using hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact integral_nonneg fun z ↦ mul_nonneg (abs_nonneg _) (hk_nonneg z)
  have hk1 : eLpNorm k 1 volume = ENNReal.ofReal C := by
    rw [hk, eLpNorm_indicator_const measurableSet_closedBall.nullMeasurableSet one_ne_zero
      ENNReal.one_ne_top,
      Measure.addHaar_closedBall' volume (0 : En n) hε.le, finrank_euclideanSpace_fin,
      Real.eNorm_of_nonneg (by positivity), ENNReal.toReal_one, one_div, inv_one, ENNReal.rpow_one,
      hC, ← ENNReal.ofReal_toReal hV, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have habs : eLpNorm (fun y ↦ |g y|) (ENNReal.ofReal p) volume =
      eLpNorm g (ENNReal.ofReal p) volume := by
    have := eLpNorm_norm (p := ENNReal.ofReal p) (μ := volume) g hgs.continuous.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using this
  calc eLpNorm ((closedBall (0 : En n) R₁).indicator (bogBdry η i j ε g)) (ENNReal.ofReal p) volume
      ≤ eLpNorm (fun x ↦ ∫ z, |g (x - z)| * k z) (ENNReal.ofReal p) volume := hmono
    _ ≤ eLpNorm k 1 volume * eLpNorm (fun y ↦ |g y|) (ENNReal.ofReal p) volume := hYoung
    _ = ENNReal.ofReal C * eLpNorm g (ENNReal.ofReal p) volume := by rw [hk1, habs]

end BoussinesqBlowup.Lit.CalderonZygmund
