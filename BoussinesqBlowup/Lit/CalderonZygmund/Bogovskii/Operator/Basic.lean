/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

public import BoussinesqBlowup.Lit.CalderonZygmund.CZCore.Basic
public import CAS.CEGA
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Bogovskii's operator and its kernel

Defines Bogovskii's operator `bogOp η g x = ∫ g (x - z) Φ(x, z) z dz` on `ℝ^n`, with the weight
`Φ(x, z) = ∫_0^∞ η (x + t z) (1 + t)^(n-1) dt` (`bogPhi`, `bogKer`), for a smooth compactly
supported bump `η`, and the divergence `divE`. The kernel is at most `C (|z| + |z|^(1-n))` locally
uniformly in `x` (`norm_bogKer_le`), so the operator is defined on continuous compactly supported
data, and it is smooth with `D (bogOp η g) x v = bogOp (Dη v) g x + bogOp η (Dg v) x`
(`fderiv_bogOp_apply`, `contDiff_bogOp`). Integration by parts along rays (`bog_line_ibp`) and the
change of variables `z = s (y - x)` (`bog_changeVar`, `bog_cv_one`, `bog_cv_two`) prepare the
divergence formula.

## References

* M. E. Bogovskii, *Solution of the first boundary value problem for the equation of continuity of
  an incompressible medium*, Dokl. Akad. Nauk SSSR 248 (1979), no. 5, 1037–1040 (Russian),
  [Math-Net.Ru](https://www.mathnet.ru/eng/dan43056); English translation in Sov. Math. Dokl. 20
  (1979), 1094–1098. The origin of the operator.
-/

public section

set_option maxSynthPendingDepth 3

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal Convolution

noncomputable section

namespace BoussinesqBlowup.Lit.CalderonZygmund

variable {n : ℕ}

/-- A smooth compactly supported function. -/
@[expose]
def SmoothCpt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : En n → F) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

/-- Bogovskii's weight `Φ(x, z) = ∫_0^∞ η (x + t z) (1 + t)^(n-1) dt`. -/
@[expose] def bogPhi (η : En n → ℝ) (x z : En n) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 1)

/-- Bogovskii's kernel `Φ(x, z) z`. -/
@[expose] def bogKer (η : En n → ℝ) (x z : En n) : En n :=
  bogPhi η x z • z

/-- Bogovskii's operator `x ↦ ∫ g (x - z) Φ(x, z) z dz`. -/
@[expose] def bogOp (η : En n → ℝ) (g : En n → ℝ) (x : En n) : En n :=
  ∫ z, g (x - z) • bogKer η x z

/-- The divergence of a vector field on `ℝ^n`, `Σⱼ ∂ⱼ vⱼ`. -/
@[expose] def divE (v : En n → En n) (x : En n) : ℝ :=
  ∑ j, (fderiv ℝ v x (EuclideanSpace.single j (1 : ℝ))) j

/-- `η (x + t z) = 0` once `t > (Rη + |x|) / |z|`, for `η` supported in the closed ball of radius
`Rη`. -/
private theorem bog_omega_line_eq_zero {F : Type*} [Zero F] {η : En n → F} {Rη : ℝ}
    (hηR : tsupport η ⊆ closedBall 0 Rη) (x z : En n) (hz : z ≠ 0) {t : ℝ}
    (ht : (Rη + ‖x‖) / ‖z‖ < t) : η (x + t • z) = 0 := by
  have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  rw [div_lt_iff₀ hzpos] at ht
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have h1 := hηR hmem
  rw [mem_closedBall, dist_zero_right] at h1
  have h2 : ‖t • z‖ ≤ ‖x + t • z‖ + ‖x‖ := by
    calc ‖t • z‖ = ‖(x + t • z) - x‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖x + t • z‖ + ‖x‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_eq_abs] at h2
  have h3 : t * ‖z‖ ≤ |t| * ‖z‖ := mul_le_mul_of_nonneg_right (le_abs_self t) hzpos.le
  linarith

/-- `t ↦ η (x + t z) (1 + t)^k` is integrable on `(0, ∞)` for `z ≠ 0`. -/
theorem bogPhi_integrableOn {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (x z : En n) (hz : z ≠ 0) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ η (x + t • z) * (1 + t) ^ k) (Ioi 0) volume := by
  obtain ⟨Rη, hR⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : En n)
  set T : ℝ := max 0 ((Rη + ‖x‖) / ‖z‖)
  have hηcont := hη.continuous
  have hcont : Continuous fun t : ℝ ↦ η (x + t • z) * (1 + t) ^ k := by fun_prop
  have h1 : IntegrableOn (fun t : ℝ ↦ η (x + t • z) * (1 + t) ^ k) (Ioc 0 T) volume :=
    hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h2 : IntegrableOn (fun t : ℝ ↦ η (x + t • z) * (1 + t) ^ k) (Ioi T) volume := by
    refine integrableOn_zero.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have hTt : (Rη + ‖x‖) / ‖z‖ < t := lt_of_le_of_lt (le_max_right _ _) ht
    change (0 : ℝ) = η (x + t • z) * (1 + t) ^ k
    rw [bog_omega_line_eq_zero hR x z hz hTt, zero_mul]
  rw [← Ioc_union_Ioi_eq_Ioi (le_max_left _ _ : (0 : ℝ) ≤ T)]
  exact h1.union h2

/-- `∫_0^(A/|z|) (1 + t)^k dt ≤ C (1 + |z|^(-(k+1)))`. -/
private theorem bog_tIntegral_le (k : ℕ) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : En n, z ≠ 0 →
      ∫ t in (0 : ℝ)..(A / ‖z‖), (1 + t) ^ k ≤ C * (1 + ‖z‖ ^ (-((k : ℝ) + 1))) := by
  refine ⟨2 ^ (k + 1) * max 1 (A ^ (k + 1)), by positivity, fun z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set T : ℝ := A / ‖z‖ with hT
  have hT0 : 0 ≤ T := div_nonneg hA hz0.le
  have h1 : ∫ t in (0 : ℝ)..T, (1 + t) ^ k ≤ ∫ t in (0 : ℝ)..T, (1 + T) ^ k := by
    refine intervalIntegral.integral_mono_on hT0 ?_ ?_ fun t ht ↦ ?_
    · exact ((continuous_const.add continuous_id).pow k).intervalIntegrable _ _
    · exact intervalIntegrable_const
    · exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) k
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
  have h2 : T * (1 + T) ^ k ≤ (1 + T) ^ (k + 1) := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h3 : (1 + T) ^ (k + 1) ≤ 2 ^ (k + 1) * (1 + T ^ (k + 1)) := by
    have hm : 1 + T ≤ 2 * max 1 T := by grind
    have hm' : (max 1 T) ^ (k + 1) ≤ 1 + T ^ (k + 1) := by
      rcases le_total 1 T with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hT0 (k + 1)]
    calc (1 + T) ^ (k + 1) ≤ (2 * max 1 T) ^ (k + 1) := pow_le_pow_left₀ (by linarith) hm _
      _ = 2 ^ (k + 1) * (max 1 T) ^ (k + 1) := mul_pow _ _ _
      _ ≤ 2 ^ (k + 1) * (1 + T ^ (k + 1)) := mul_le_mul_of_nonneg_left hm' (by positivity)
  have h4 : T ^ (k + 1) = A ^ (k + 1) * ‖z‖ ^ (-((k : ℝ) + 1)) := by
    rw [hT, div_pow, Real.rpow_neg hz0.le, div_eq_mul_inv]
    congr 2
    norm_cast
  calc ∫ t in (0 : ℝ)..T, (1 + t) ^ k ≤ T * (1 + T) ^ k := h1
    _ ≤ 2 ^ (k + 1) * (1 + T ^ (k + 1)) := h2.trans h3
    _ = 2 ^ (k + 1) * (1 + A ^ (k + 1) * ‖z‖ ^ (-((k : ℝ) + 1))) := by rw [h4]
    _ ≤ 2 ^ (k + 1) * max 1 (A ^ (k + 1)) * (1 + ‖z‖ ^ (-((k : ℝ) + 1))) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hM1 : 1 ≤ max 1 (A ^ (k + 1)) := le_max_left _ _
        have hM2 : A ^ (k + 1) ≤ max 1 (A ^ (k + 1)) := le_max_right _ _
        have hr0 : 0 ≤ ‖z‖ ^ (-((k : ℝ) + 1)) := Real.rpow_nonneg hz0.le _
        nlinarith

/-- A line integral `∫_0^∞ (1 + t)^k φ (x + t z) dt` of a bounded compactly supported `φ` exists and
is at most `C (1 + |z|^(-(k+1)))`, uniformly for `|x| ≤ R`. -/
private theorem norm_lineIntegral_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : En n → F} (hφ : Continuous φ) {Rφ M : ℝ} (hφR : tsupport φ ⊆ closedBall 0 Rφ)
    (hM : ∀ y, ‖φ y‖ ≤ M) (k : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : En n, ‖x‖ ≤ R → ∀ z : En n, z ≠ 0 →
      IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ k : ℝ) • φ (x + t • z)) (Ioi 0) volume ∧
      ‖∫ t in Ioi (0 : ℝ), ((1 + t) ^ k : ℝ) • φ (x + t • z)‖ ≤
        C * (1 + ‖z‖ ^ (-((k : ℝ) + 1))) := by
  have hA : 0 ≤ |Rφ| + |R| := by positivity
  obtain ⟨C₀, hC₀, hC⟩ := bog_tIntegral_le (n := n) k hA
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M * C₀, mul_nonneg hM0 hC₀, fun x hx z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set T : ℝ := (|Rφ| + |R|) / ‖z‖
  have hT0 : 0 ≤ T := div_nonneg hA hz0.le
  have hle : (Rφ + ‖x‖) / ‖z‖ ≤ T :=
    div_le_div_of_nonneg_right (by linarith [le_abs_self Rφ, le_abs_self R]) hz0.le
  have hzero : ∀ t : ℝ, T < t → ((1 + t) ^ k : ℝ) • φ (x + t • z) = 0 := fun t ht ↦ by
    rw [bog_omega_line_eq_zero hφR x z hz (lt_of_le_of_lt hle ht), smul_zero]
  have hcont : Continuous fun t : ℝ ↦ ((1 + t) ^ k : ℝ) • φ (x + t • z) := by fun_prop
  have hint : IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ k : ℝ) • φ (x + t • z)) (Ioi 0) volume := by
    have h1 : IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ k : ℝ) • φ (x + t • z)) (Ioc 0 T) volume :=
      hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have h2 : IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ k : ℝ) • φ (x + t • z)) (Ioi T) volume :=
      integrableOn_zero.congr_fun (fun t ht ↦ (hzero t ht).symm) measurableSet_Ioi
    rw [← Ioc_union_Ioi_eq_Ioi hT0]
    exact h1.union h2
  refine ⟨hint, ?_⟩
  have hgint : IntegrableOn (fun t : ℝ ↦ M * (1 + t) ^ k) (Ioc 0 T) volume :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have hg : IntegrableOn ((Iic T).indicator fun t : ℝ ↦ M * (1 + t) ^ k) (Ioi 0) volume := by
    rw [integrableOn_indicator_iff measurableSet_Iic.nullMeasurableSet,
        Set.inter_comm, Ioi_inter_Iic]
    exact hgint
  calc ‖∫ t in Ioi (0 : ℝ), ((1 + t) ^ k : ℝ) • φ (x + t • z)‖
      ≤ ∫ t in Ioi (0 : ℝ), (Iic T).indicator (fun t : ℝ ↦ M * (1 + t) ^ k) t := by
        refine norm_integral_le_of_norm_le hg
          ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_))
        have ht' : (0 : ℝ) < t := ht
        by_cases htT : t ≤ T
        · rw [indicator_of_mem (mem_Iic.2 htT), norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (pow_nonneg (by linarith) k), mul_comm]
          exact mul_le_mul_of_nonneg_right (hM _) (pow_nonneg (by linarith) k)
        · push Not at htT
          rw [hzero t htT, norm_zero, indicator_of_notMem (fun h ↦ (not_le.2 htT) (mem_Iic.1 h))]
    _ = ∫ t in Ioc (0 : ℝ) T, M * (1 + t) ^ k := by
        rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
    _ = M * ∫ t in (0 : ℝ)..T, (1 + t) ^ k := by
        rw [intervalIntegral.integral_of_le hT0, integral_const_mul]
    _ ≤ M * (C₀ * (1 + ‖z‖ ^ (-((k : ℝ) + 1)))) := mul_le_mul_of_nonneg_left (hC z hz) hM0
    _ = M * C₀ * (1 + ‖z‖ ^ (-((k : ℝ) + 1))) := by ring

/-- `|Φ(x, z)| ≤ C (1 + |z|^(-n))` uniformly for `|x| ≤ R`. -/
private theorem abs_bogPhi_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : En n, ‖x‖ ≤ R → ∀ z : En n, z ≠ 0 →
      |bogPhi η x z| ≤ C * (1 + ‖z‖ ^ (-(n : ℝ))) := by
  obtain ⟨Rη, hR⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : En n)
  obtain ⟨M, hM⟩ := hη.continuous.bounded_above_of_compact_support hηc
  obtain ⟨C, hC0, hC⟩ := norm_lineIntegral_le hη.continuous hR hM (n - 1) R
  refine ⟨C, hC0, fun x hx z hz ↦ ?_⟩
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; subst h0
      have h0 : Module.finrank ℝ (En 0) = 0 := by simp
      have : Subsingleton (En 0) := (Module.finrank_zero_iff (R := ℝ)).mp h0
      exact hz (Subsingleton.elim _ _)
    · exact h0
  have h2 := (hC x hx z hz).2
  have hfun : (fun t : ℝ ↦ ((1 + t) ^ (n - 1) : ℝ) • η (x + t • z))
      = fun t ↦ η (x + t • z) * (1 + t) ^ (n - 1) := by
    funext t; rw [smul_eq_mul, mul_comm]
  have hexp : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by cas
  rw [hfun, hexp, Real.norm_eq_abs] at h2
  exact h2

/-- `|bogKer η x z| ≤ C (|z| + |z|^(1-n))` uniformly for `|x| ≤ R`. -/
theorem norm_bogKer_le {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ∀ R : ℝ, ∃ C : ℝ, ∀ x : En n, ‖x‖ ≤ R → ∀ z : En n, z ≠ 0 →
      ‖bogKer η x z‖ ≤ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by
  intro R
  obtain ⟨C, _, hC⟩ := abs_bogPhi_le hη hηc R
  refine ⟨C, fun x hx z hz ↦ ?_⟩
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold bogKer
  rw [norm_smul, Real.norm_eq_abs]
  have h1 := hC x hx z hz
  have hid : ‖z‖ ^ (1 - (n : ℝ)) = ‖z‖ ^ (-(n : ℝ)) * ‖z‖ := by cas
  calc |bogPhi η x z| * ‖z‖ ≤ C * (1 + ‖z‖ ^ (-(n : ℝ))) * ‖z‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by rw [hid]; ring

/-- The line integrals are jointly strongly measurable in `(x, z)`. -/
private theorem stronglyMeasurable_lineIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : En n → F} (hφ : Continuous φ) (k : ℕ) :
    StronglyMeasurable (fun p : En n × En n ↦
      ∫ t in Ioi (0 : ℝ), ((1 + t) ^ k : ℝ) • φ (p.1 + t • p.2)) := by
  have hc : Continuous fun q : (En n × En n) × ℝ ↦
      ((1 + q.2) ^ k : ℝ) • φ (q.1.1 + q.2 • q.1.2) := by fun_prop
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

/-- Bogovskii's weight is jointly strongly measurable. -/
theorem stronglyMeasurable_bogPhi {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) :
    StronglyMeasurable (fun p : En n × En n ↦ bogPhi η p.1 p.2) := by
  have hc : Continuous
      (fun q : (En n × En n) × ℝ ↦ η (q.1.1 + q.2 • q.1.2) * (1 + q.2) ^ (n - 1)) := by
    have := hη.continuous
    fun_prop
  unfold bogPhi
  exact hc.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))

/-- The majorant `|z| + |z|^(1-n)` is integrable on every closed ball. -/
theorem integrableOn_bogMajorant (R : ℝ) :
    IntegrableOn (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) (closedBall (0 : En n) R) volume := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hzero : (fun z : En 0 ↦ ‖z‖ + ‖z‖ ^ (1 - ((0 : ℕ) : ℝ))) = fun _ ↦ 0 := by
      funext z
      rw [Subsingleton.elim z 0, norm_zero, Nat.cast_zero, sub_zero, Real.zero_rpow one_ne_zero,
        add_zero]
    rw [hzero]
    exact integrableOn_zero
  · have hd : 1 ≤ Module.finrank ℝ (En n) := by cas
    refine IntegrableOn.add ?_ ?_
    · exact continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
    · have h : IntegrableOn (fun z : En n ↦ ‖z‖ ^ (1 - (n : ℝ)))
          (ball (0 : En n) (R + 1)) volume := by
        refine integrableOn_ball_of_norm_le_rpow hd (C := 1) (α := (n : ℝ) - 1) ?_ ?_ ?_
        · rw [finrank_euclideanSpace_fin]; linarith
        · refine Filter.Eventually.of_forall fun z ↦ ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), one_mul, neg_sub]
        · exact (measurable_norm.pow_const _).aestronglyMeasurable
      exact h.mono_set (closedBall_subset_ball (by linarith))

/-- The integrand of Bogovskii's operator is dominated, uniformly for `|x| ≤ R`, by
`C (|z| + |z|^(1-n))` on a fixed ball and zero outside it. -/
theorem norm_bogOp_integrand_le {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : Continuous g) (hgc : HasCompactSupport g) (R : ℝ) :
    ∃ C R' : ℝ, 0 ≤ C ∧ ∀ x : En n, ‖x‖ ≤ R → ∀ z : En n,
      ‖g (x - z) • bogKer η x z‖ ≤
        (closedBall (0 : En n) R').indicator (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) z := by
  obtain ⟨CK, hCK⟩ := norm_bogKer_le hη hηc R
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hgc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨max CK 0 * M, R + Rg, by positivity, fun x hx z ↦ ?_⟩
  by_cases hgz : g (x - z) = 0
  · rw [hgz, zero_smul, norm_zero]
    refine Set.indicator_nonneg (fun w _ ↦ ?_) z
    positivity
  · have hzR : z ∈ closedBall (0 : En n) (R + Rg) := by
      have h1 := hRg (subset_tsupport _ (Function.mem_support.mpr hgz))
      rw [mem_closedBall, dist_zero_right] at h1 ⊢
      calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
        _ ≤ R + Rg := add_le_add hx h1
    rw [Set.indicator_of_mem hzR]
    by_cases hz : z = 0
    · subst hz
      simp only [bogKer, smul_zero, norm_zero]
      positivity
    · rw [norm_smul]
      calc ‖g (x - z)‖ * ‖bogKer η x z‖ ≤ M * (CK * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) :=
            mul_le_mul (hM _) (hCK x hx z hz) (norm_nonneg _) hM0
        _ ≤ M * (max CK 0 * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hM0
        _ = max CK 0 * M * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by ring

/-- The integrand of Bogovskii's operator is integrable. -/
theorem bogOp_integrable {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : Continuous g) (hgc : HasCompactSupport g) (x : En n) :
    Integrable (fun z ↦ g (x - z) • bogKer η x z) volume := by
  obtain ⟨C, R', _, hb⟩ := norm_bogOp_integrand_le hη hηc hg hgc ‖x‖
  have hmaj : Integrable ((closedBall (0 : En n) R').indicator
      (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))))) volume :=
    IntegrableOn.integrable_indicator ((integrableOn_bogMajorant R').const_mul C)
      measurableSet_closedBall
  have hphi : StronglyMeasurable (fun z : En n ↦ bogPhi η x z) :=
    (stronglyMeasurable_bogPhi hη).comp_measurable (measurable_const.prodMk measurable_id)
  have hmeas : AEStronglyMeasurable (fun z ↦ g (x - z) • bogKer η x z) volume := by
    unfold bogKer
    exact ((hg.comp (continuous_sub_left x)).aestronglyMeasurable).smul
      (hphi.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
  exact hmaj.mono' hmeas (Filter.Eventually.of_forall (hb x le_rfl))

/-- A directional derivative of a smooth compactly supported function is smooth, compactly
supported and supported in the support of the function. -/
theorem smoothCpt_fderiv_apply {f : En n → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (v : En n) :
    ContDiff ℝ ∞ (fun y ↦ fderiv ℝ f y v) ∧ HasCompactSupport (fun y ↦ fderiv ℝ f y v) ∧
      tsupport (fun y ↦ fderiv ℝ f y v) ⊆ tsupport f := by
  refine ⟨?_, hfc.fderiv_apply ℝ v, tsupport_fderiv_apply_subset ℝ v⟩
  exact (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

/-- A directional derivative of a compactly supported `C¹` function is continuous and compactly
supported inside the support of the function. -/
theorem continuous_fderiv_apply_of_contDiff_one {f : En n → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) (v : En n) :
    Continuous (fun y ↦ fderiv ℝ f y v) ∧ HasCompactSupport (fun y ↦ fderiv ℝ f y v) ∧
      tsupport (fun y ↦ fderiv ℝ f y v) ⊆ tsupport f := by
  refine ⟨?_, hfc.fderiv_apply ℝ v, tsupport_fderiv_apply_subset ℝ v⟩
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The weight is differentiable in `x`, with derivative the line integral of `Dη`. -/
theorem hasFDerivAt_bogPhi {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (x z : En n) (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)) (Ioi 0) volume ∧
    HasFDerivAt (fun x' ↦ bogPhi η x' z)
      (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)) x := by
  obtain ⟨Rη, hRη⟩ : ∃ R, tsupport η ⊆ closedBall (0 : En n) R :=
    hηc.isCompact.isBounded.subset_closedBall 0
  have hdη : Differentiable ℝ η := hη.differentiable (by simp)
  have hcdη : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  obtain ⟨M, hM⟩ : ∃ M, ∀ y, ‖fderiv ℝ η y‖ ≤ M :=
    hcdη.bounded_above_of_compact_support (hηc.fderiv ℝ)
  have hRη' : tsupport (fderiv ℝ η) ⊆ closedBall (0 : En n) Rη :=
    (tsupport_fderiv_subset ℝ).trans hRη
  set T : ℝ := (Rη + (‖x‖ + 1)) / ‖z‖ with hT
  have hdiff : ∀ (t : ℝ) (x' : En n),
      HasFDerivAt (fun x'' : En n ↦ η (x'' + t • z) * (1 + t) ^ (n - 1))
      (((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z)) x' := by
    intro t x'
    have h1 : HasFDerivAt (fun x'' : En n ↦ η (x'' + t • z)) (fderiv ℝ η (x' + t • z)) x' :=
      (hasFDerivAt_comp_add_right (t • z)).mpr (hdη (x' + t • z)).hasFDerivAt
    exact h1.mul_const _
  have hvan : ∀ t : ℝ, T < t → ∀ x' ∈ ball x 1, fderiv ℝ η (x' + t • z) = 0 := by
    intro t ht x' hx'
    apply bog_omega_line_eq_zero hRη' x' z hz
    refine lt_of_le_of_lt ?_ ht
    rw [hT]
    apply div_le_div_of_nonneg_right _ (norm_nonneg z)
    have : ‖x'‖ ≤ ‖x‖ + 1 := by
      have h := mem_ball_iff_norm.mp hx'
      have := norm_le_norm_add_norm_sub' x' x
      linarith [norm_sub_rev x' x]
    linarith
  set bound : ℝ → ℝ := (Iic T).indicator (fun _ ↦ |1 + T| ^ (n - 1) * M) with hbound
  have hbound_int : Integrable bound (volume.restrict (Ioi (0 : ℝ))) := by
    rw [hbound, integrable_indicator_iff measurableSet_Iic]
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi]
    exact measure_Ioc_lt_top.ne
  have h_bound : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ x' ∈ ball x 1,
      ‖((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z)‖ ≤ bound t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine Filter.Eventually.of_forall fun t (ht : 0 < t) x' hx' ↦ ?_
    by_cases htT : t ≤ T
    · rw [hbound, indicator_of_mem (mem_Iic.mpr htT), norm_smul, norm_pow, Real.norm_eq_abs]
      have habs : |1 + t| ≤ |1 + T| := by grind
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) habs _) (hM _) (norm_nonneg _)
        (pow_nonneg (abs_nonneg _) _)
    · rw [hvan t (lt_of_not_ge htT) x' hx', smul_zero, norm_zero, hbound]
      have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0)
      exact Set.indicator_nonneg (fun _ _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) hM0) _
  have hF'meas : ∀ x' : En n, AEStronglyMeasurable
      (fun t : ℝ ↦ ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z))
        (volume.restrict (Ioi (0 : ℝ))) := by
    intro x'
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  have hFmeas : ∀ x' : En n, AEStronglyMeasurable
      (fun t : ℝ ↦ η (x' + t • z) * (1 + t) ^ (n - 1)) (volume.restrict (Ioi (0 : ℝ))) := by
    intro x'
    refine Continuous.aestronglyMeasurable ?_
    have : Continuous η := hη.continuous
    fun_prop
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (x'' : En n) (t : ℝ) ↦ η (x'' + t • z) * (1 + t) ^ (n - 1))
    (F' := fun (x' : En n) (t : ℝ) ↦ ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z))
    (x₀ := x) (μ := volume.restrict (Ioi (0 : ℝ)))
    (ball_mem_nhds x one_pos) (Filter.Eventually.of_forall hFmeas)
    (bogPhi_integrableOn hη hηc x z hz (n - 1)) (hF'meas x) h_bound hbound_int
    (h_bound.mono fun t _ x' _ ↦ hdiff t x')
  refine ⟨?_, key⟩
  refine Integrable.mono' hbound_int (hF'meas x) ?_
  exact h_bound.mono fun t ht ↦ ht x (mem_ball_self one_pos)

/-- The derivative of the weight in the direction `v` is the weight of `Dη v`. -/
theorem bogPhiDeriv_apply {η : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (x z v : En n) (hz : z ≠ 0) :
    (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)) v
      = bogPhi (fun y ↦ fderiv ℝ η y v) x z := by
  rw [ContinuousLinearMap.integral_apply (hasFDerivAt_bogPhi hη hηc x z hz).1 v]
  simp only [bogPhi, smul_apply, smul_eq_mul]
  exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ mul_comm _ _)

/-- The derivative of Bogovskii's operator: differentiating under the integral, the derivative falls
on `g` and on the weight, and the integrand is integrable. -/
theorem hasFDerivAt_bogOp {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x : En n) :
    Integrable (fun z : En n ↦ (fderiv ℝ g (x - z)).smulRight (bogKer η x z)
        + g (x - z) • (∫ t in Ioi (0 : ℝ),
          ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)).smulRight z)
      volume ∧
    HasFDerivAt (bogOp η g)
      (∫ z, ((fderiv ℝ g (x - z)).smulRight (bogKer η x z)
        + g (x - z) • (∫ t in Ioi (0 : ℝ),
          ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)).smulRight z))
      x := by
  classical
  obtain ⟨Rη, hRη⟩ : ∃ R, tsupport η ⊆ closedBall (0 : En n) R :=
    hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ : ∃ R, tsupport g ⊆ closedBall (0 : En n) R :=
    hgc.isCompact.isBounded.subset_closedBall 0
  have hdη : Differentiable ℝ η := hη.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcdη : Continuous (fderiv ℝ η) := hη.continuous_fderiv (by simp)
  have hcdg : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨Mη', hMη'⟩ : ∃ M, ∀ y, ‖fderiv ℝ η y‖ ≤ M :=
    hcdη.bounded_above_of_compact_support (hηc.fderiv ℝ)
  obtain ⟨Mg, hMg⟩ : ∃ M, ∀ y, ‖g y‖ ≤ M :=
    hg.continuous.bounded_above_of_compact_support hgc
  obtain ⟨Mg', hMg'⟩ : ∃ M, ∀ y, ‖fderiv ℝ g y‖ ≤ M :=
    hcdg.bounded_above_of_compact_support (hgc.fderiv ℝ)
  have hMg0 : 0 ≤ Mg := le_trans (norm_nonneg _) (hMg 0)
  have hMg'0 : 0 ≤ Mg' := le_trans (norm_nonneg _) (hMg' 0)
  obtain ⟨C₁, hC₁⟩ := norm_bogKer_le hη hηc (‖x‖ + 1)
  obtain ⟨C₂, hC₂0, hC₂⟩ := norm_lineIntegral_le hcdη ((tsupport_fderiv_subset ℝ).trans hRη)
    hMη' (n - 1) (‖x‖ + 1)
  set R' : ℝ := ‖x‖ + 1 + Rg with hR'
  set C : ℝ := Mg' * |C₁| + Mg * C₂ with hC
  set bound : En n → ℝ :=
    (closedBall (0 : En n) R').indicator (fun z ↦ C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) with hbound
  have hbound_int : Integrable bound volume := by
    rw [hbound, integrable_indicator_iff measurableSet_closedBall]
    exact (integrableOn_bogMajorant R').const_mul C
  have hbound_nonneg : ∀ z, 0 ≤ bound z := fun z ↦
    Set.indicator_nonneg (fun z _ ↦ by positivity) z
  have hxball : ∀ x' ∈ ball x 1, ‖x'‖ ≤ ‖x‖ + 1 := by
    intro x' hx'
    have h := mem_ball_iff_norm.mp hx'
    have := norm_le_norm_add_norm_sub' x' x
    linarith [norm_sub_rev x' x]
  have hn_of : ∀ z : En n, z ≠ 0 → 1 ≤ n := by
    intro z hz
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; subst h0
      have h00 : Module.finrank ℝ (En 0) = 0 := by simp
      have : Subsingleton (En 0) := (Module.finrank_zero_iff (R := ℝ)).mp h00
      exact hz (Subsingleton.elim _ _)
    · exact h0
  have h_bound : ∀ z : En n, ∀ x' ∈ ball x 1,
      ‖(fderiv ℝ g (x' - z)).smulRight (bogKer η x' z)
        + g (x' - z) • (∫ t in Ioi (0 : ℝ),
          ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z)).smulRight z‖
        ≤ bound z := by
    intro z x' hx'
    have hx'n := hxball x' hx'
    by_cases hz : z = 0
    · subst hz
      refine le_trans (le_of_eq ?_) (hbound_nonneg 0)
      simp [bogKer]
    have hn1 := hn_of z hz
    by_cases hfar : R' < ‖z‖
    · have hnot : x' - z ∉ tsupport g := by
        intro hmem
        have h1 := hRg hmem
        rw [mem_closedBall, dist_zero_right] at h1
        have h2 : ‖z‖ ≤ ‖x'‖ + ‖x' - z‖ := by
          calc ‖z‖ = ‖x' - (x' - z)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖x'‖ + ‖x' - z‖ := norm_sub_le _ _
        rw [hR'] at hfar
        linarith
      have hg0 : g (x' - z) = 0 := image_eq_zero_of_notMem_tsupport hnot
      have hg'0 : fderiv ℝ g (x' - z) = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp only [hg0, hg'0, zero_smul, ContinuousLinearMap.zero_smulRight, add_zero, norm_zero]
      exact hbound_nonneg z
    · have hzR : z ∈ closedBall (0 : En n) R' := by
        rw [mem_closedBall, dist_zero_right]; exact le_of_not_gt hfar
      rw [hbound, indicator_of_mem hzR]
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hm0 : 0 ≤ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ)) := by positivity
      obtain ⟨-, hD⟩ := hC₂ x' hx'n z hz
      have hcast : (((n - 1 : ℕ) : ℝ) + 1) = (n : ℝ) := by cas
      rw [hcast] at hD
      have hpow : ‖z‖ ^ (-(n : ℝ)) * ‖z‖ = ‖z‖ ^ (1 - (n : ℝ)) := by
        rw [show (1 - (n : ℝ)) = -(n : ℝ) + 1 by ring, Real.rpow_add hzpos, Real.rpow_one]
      have hA : ‖(fderiv ℝ g (x' - z)).smulRight (bogKer η x' z)‖
          ≤ Mg' * (|C₁| * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        refine mul_le_mul (hMg' _) ?_ (norm_nonneg _) hMg'0
        exact (hC₁ x' hx'n z hz).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hm0)
      have hB : ‖g (x' - z) • (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ)
            • fderiv ℝ η (x' + t • z)).smulRight z‖
          ≤ Mg * (C₂ * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := by
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
        refine mul_le_mul (hMg _) ?_ (by positivity) hMg0
        calc ‖∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x' + t • z)‖ * ‖z‖
            ≤ C₂ * (1 + ‖z‖ ^ (-(n : ℝ))) * ‖z‖ := mul_le_mul_of_nonneg_right hD (norm_nonneg _)
          _ = C₂ * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by rw [← hpow]; ring
      calc _ ≤ ‖(fderiv ℝ g (x' - z)).smulRight (bogKer η x' z)‖
            + ‖g (x' - z) • (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ)
              • fderiv ℝ η (x' + t • z)).smulRight z‖ := norm_add_le _ _
        _ ≤ Mg' * (|C₁| * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))))
            + Mg * (C₂ * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := add_le_add hA hB
        _ = C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by rw [hC]; ring
  have h_diff : ∀ z : En n, ∀ x' ∈ ball x 1,
      HasFDerivAt (fun x'' : En n ↦ g (x'' - z) • bogKer η x'' z)
        ((fderiv ℝ g (x' - z)).smulRight (bogKer η x' z)
          + g (x' - z) • (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ)
            • fderiv ℝ η (x' + t • z)).smulRight z) x' := by
    intro z x' _
    by_cases hz : z = 0
    · subst hz
      have hF0 : (fun x'' : En n ↦ g (x'' - 0) • bogKer η x'' 0) = fun _ ↦ 0 := by
        funext x''; simp [bogKer]
      rw [hF0]
      simp only [bogKer, smul_zero, ContinuousLinearMap.smulRight_zero, add_zero]
      exact hasFDerivAt_const (0 : En n) x'
    · have h1 : HasFDerivAt (fun x'' : En n ↦ g (x'' - z)) (fderiv ℝ g (x' - z)) x' :=
        (hasFDerivAt_comp_sub z).mpr (hdg (x' - z)).hasFDerivAt
      have h3 := ((hasFDerivAt_bogPhi hη hηc x' z hz).2).smul_const z
      refine (h1.smul h3).congr_fderiv ?_
      simp only [bogKer]
      exact add_comm _ _
  have hsmR : Continuous (Function.uncurry fun (c : En n →L[ℝ] ℝ) (f : En n) ↦ c.smulRight f) :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (En n) (En n)).continuous₂
  have hKer_meas : ∀ x' : En n, AEStronglyMeasurable (fun z ↦ bogKer η x' z) volume := by
    intro x'
    have h := (stronglyMeasurable_bogPhi hη).comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun z : En n ↦ (x', z))
    exact h.aestronglyMeasurable.smul aestronglyMeasurable_id
  have hD_meas : AEStronglyMeasurable (fun z : En n ↦
      ∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ) • fderiv ℝ η (x + t • z)) volume := by
    have h := (stronglyMeasurable_lineIntegral hcdη (n - 1)).comp_measurable
      (measurable_const.prodMk measurable_id : Measurable fun z : En n ↦ (x, z))
    exact h.aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (fun z : En n ↦
      (fderiv ℝ g (x - z)).smulRight (bogKer η x z)
        + g (x - z) • (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ)
          • fderiv ℝ η (x + t • z)).smulRight z) volume := by
    refine AEStronglyMeasurable.add ?_ ?_
    · exact hsmR.comp_aestronglyMeasurable₂
        ((hcdg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable) (hKer_meas x)
    · exact ((hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
        (hsmR.comp_aestronglyMeasurable₂ hD_meas aestronglyMeasurable_id)
  have key := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun (x'' : En n) (z : En n) ↦ g (x'' - z) • bogKer η x'' z)
    (F' := fun (x' : En n) (z : En n) ↦ (fderiv ℝ g (x' - z)).smulRight (bogKer η x' z)
        + g (x' - z) • (∫ t in Ioi (0 : ℝ), ((1 + t) ^ (n - 1) : ℝ)
          • fderiv ℝ η (x' + t • z)).smulRight z)
    (x₀ := x) (μ := (volume : Measure (En n))) (bound := bound)
    (ball_mem_nhds x one_pos)
    (Filter.Eventually.of_forall fun x' ↦
      (bogOp_integrable hη hηc hg.continuous hgc x').aestronglyMeasurable)
    (bogOp_integrable hη hηc hg.continuous hgc x) hF'_meas
    (Filter.Eventually.of_forall h_bound) hbound_int
    (Filter.Eventually.of_forall h_diff)
  refine ⟨?_, key⟩
  exact Integrable.mono' hbound_int hF'_meas
    (Filter.Eventually.of_forall fun z ↦ h_bound z x (mem_ball_self one_pos))

/-- `D (bogOp η g) x v = bogOp (Dη v) g x + bogOp η (Dg v) x`. -/
theorem fderiv_bogOp_apply {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (x v : En n) :
    fderiv ℝ (bogOp η g) x v
      = bogOp (fun y ↦ fderiv ℝ η y v) g x + bogOp η (fun y ↦ fderiv ℝ g y v) x := by
  obtain ⟨hint, hder⟩ := hasFDerivAt_bogOp hη hηc hg hgc x
  obtain ⟨hη', hη'c, -⟩ := smoothCpt_fderiv_apply hη hηc v
  obtain ⟨hg', hg'c, -⟩ := continuous_fderiv_apply_of_contDiff_one hg hgc v
  have hI1 := bogOp_integrable hη' hη'c hg.continuous hgc x
  have hI2 := bogOp_integrable hη hηc hg' hg'c x
  rw [hder.fderiv, ContinuousLinearMap.integral_apply hint v]
  simp only [bogOp]
  rw [← integral_add hI1 hI2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  by_cases hz : z = 0
  · subst hz
    simp [bogKer]
  · simp only [add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, bogKer, bogPhiDeriv_apply hη hηc x z v hz]
    rw [add_comm]

/-- Bogovskii's operator maps smooth compactly supported data to smooth fields. -/
theorem contDiff_bogOp {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) : ContDiff ℝ ∞ (bogOp η g) := by
  rw [contDiff_infty]
  intro m
  induction m generalizing η g with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x ↦
      (hasFDerivAt_bogOp hη hηc (hg.of_le (by simp)) hgc x).2.continuousAt)
  | succ m ih =>
    have e : ((m + 1 : ℕ) : WithTop ℕ∞) = (m : WithTop ℕ∞) + 1 := by norm_cast
    have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
    rw [e, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun x ↦ (hasFDerivAt_bogOp hη hηc hg1 hgc x).2.differentiableAt, ?_, fun v ↦ ?_⟩
    · intro h; exact absurd h (WithTop.natCast_ne_top m)
    · have hfun : (fun x ↦ fderiv ℝ (bogOp η g) x v)
          = fun x ↦ bogOp (fun y ↦ fderiv ℝ η y v) g x
            + bogOp η (fun y ↦ fderiv ℝ g y v) x := by
        funext x; exact fderiv_bogOp_apply hη hηc hg1 hgc x v
      rw [hfun]
      obtain ⟨hη', hη'c, -⟩ := smoothCpt_fderiv_apply hη hηc v
      obtain ⟨hg', hg'c, -⟩ := smoothCpt_fderiv_apply hg hgc v
      exact (ih hη' hη'c hg hgc).add (ih hη hηc hg' hg'c)

/-- Where Bogovskii's field is nonzero there are `z` and `t > 0` with `g (x - z) ≠ 0` and
`η (x + t z) ≠ 0`. -/
theorem exists_of_bogOp_ne_zero {η g : En n → ℝ} {x : En n} (h : bogOp η g x ≠ 0) :
    ∃ z : En n, ∃ t : ℝ, 0 < t ∧ g (x - z) ≠ 0 ∧ η (x + t • z) ≠ 0 := by
  by_contra H
  push Not at H
  apply h
  have hz : ∀ z : En n, g (x - z) • bogKer η x z = 0 := by
    intro z
    by_cases hgz : g (x - z) = 0
    · rw [hgz, zero_smul]
    · have hphi : bogPhi η x z = 0 := by
        unfold bogPhi
        rw [setIntegral_congr_fun measurableSet_Ioi
          (fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ by rw [H z t ht hgz, zero_mul])]
        exact integral_zero _ _
      unfold bogKer
      rw [hphi, zero_smul, smul_zero]
  unfold bogOp
  simp_rw [hz]
  exact integral_zero _ _

/-- Bogovskii's field vanishes for `|x|` larger than the radii of the supports of `g` and `η`. -/
theorem bogOp_eq_zero_of_norm_gt {η g : En n → ℝ} {Rη Rg : ℝ}
    (hηR : tsupport η ⊆ closedBall 0 Rη) (hgR : tsupport g ⊆ closedBall 0 Rg) {x : En n}
    (hx : max Rg Rη < ‖x‖) : bogOp η g x = 0 := by
  by_contra h
  obtain ⟨z, t, ht, hgz, hηz⟩ := exists_of_bogOp_ne_zero h
  have h1 : ‖x - z‖ ≤ Rg := by
    have := hgR (subset_tsupport _ (Function.mem_support.mpr hgz))
    rwa [mem_closedBall, dist_zero_right] at this
  have h2 : ‖x + t • z‖ ≤ Rη := by
    have := hηR (subset_tsupport _ (Function.mem_support.mpr hηz))
    rwa [mem_closedBall, dist_zero_right] at this
  have hRg : Rg < ‖x‖ := lt_of_le_of_lt (le_max_left _ _) hx
  have hRη : Rη < ‖x‖ := lt_of_le_of_lt (le_max_right _ _) hx
  have heq : x + t • z = (1 + t) • x - t • (x - z) := by
    rw [smul_sub, add_smul, one_smul]
    abel
  have h3 : (1 + t) * ‖x‖ - t * ‖x - z‖ ≤ ‖x + t • z‖ := by
    rw [heq]
    have := norm_sub_norm_le ((1 + t) • x) (t • (x - z))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht,
      abs_of_pos (by linarith)] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]

/-- Integration by parts along a ray: `∫_0^∞ Dφ(x + t w) w (1 + t)^(n-1) dt` equals
`-φ x - (n - 1) ∫_0^∞ φ (x + t w) (1 + t)^(n-2) dt`. -/
theorem bog_line_ibp {φ : En n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (x w : En n) (hw : w ≠ 0) :
    ∫ t in Ioi (0 : ℝ), fderiv ℝ φ (x + t • w) w * (1 + t) ^ (n - 1)
      = -φ x - ((n : ℝ) - 1) * ∫ t in Ioi (0 : ℝ), φ (x + t • w) * (1 + t) ^ (n - 2) := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso; subst h0
      have h0 : Module.finrank ℝ (En 0) = 0 := by simp
      have : Subsingleton (En 0) := (Module.finrank_zero_iff (R := ℝ)).mp h0
      exact hw (Subsingleton.elim _ _)
    · exact h0
  obtain ⟨Rφ, hRφ⟩ : ∃ R, tsupport φ ⊆ closedBall (0 : En n) R :=
    hφc.isCompact.isBounded.subset_closedBall 0
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • w) w t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • w) ((1 : ℝ) • w) t := (hasDerivAt_id t).smul_const w
    rw [one_smul] at h1
    exact h1.const_add x
  set F : ℝ → ℝ := fun t ↦ φ (x + t • w) * (1 + t) ^ (n - 1) with hF
  set F' : ℝ → ℝ := fun t ↦ fderiv ℝ φ (x + t • w) w * (1 + t) ^ (n - 1)
      + φ (x + t • w) * (((n - 1 : ℕ) : ℝ) * (1 + t) ^ (n - 2)) with hF'
  have hderiv : ∀ t, HasDerivAt F (F' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ φ (x + s • w)) (fderiv ℝ φ (x + t • w) w) t :=
      (hdφ _).hasFDerivAt.comp_hasDerivAt t (hline t)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (n - 1))
        (((n - 1 : ℕ) : ℝ) * (1 + t) ^ (n - 1 - 1) * 1) t :=
      ((hasDerivAt_id t).const_add 1).pow (n - 1)
    have h3 := h1.mul h2
    have e : n - 1 - 1 = n - 2 := by omega
    rw [e, mul_one] at h3
    exact h3
  obtain ⟨hφ', hφ'c, -⟩ := smoothCpt_fderiv_apply hφ hφc w
  have hA : IntegrableOn (fun t : ℝ ↦ fderiv ℝ φ (x + t • w) w * (1 + t) ^ (n - 1))
      (Ioi 0) volume :=
    bogPhi_integrableOn hφ' hφ'c x w hw (n - 1)
  have hB : IntegrableOn (fun t : ℝ ↦ φ (x + t • w) * (1 + t) ^ (n - 2)) (Ioi 0) volume :=
    bogPhi_integrableOn hφ hφc x w hw (n - 2)
  have hB' : IntegrableOn
      (fun t : ℝ ↦ φ (x + t • w) * (((n - 1 : ℕ) : ℝ) * (1 + t) ^ (n - 2))) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun (hB.const_mul (((n - 1 : ℕ) : ℝ))) (fun t _ ↦ ?_)
      measurableSet_Ioi
    ring
  have hF'int : IntegrableOn F' (Ioi 0) volume := hA.add hB'
  have hlim : Tendsto F atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop ((Rφ + ‖x‖) / ‖w‖)] with t ht
    simp only [hF, bog_omega_line_eq_zero hRφ x w hw ht, zero_mul]
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hderiv t) hF'int hlim
  have hF0 : F 0 = φ x := by simp [hF]
  rw [hF0] at hFTC
  have hsplit : ∫ t in Ioi (0 : ℝ), F' t
      = (∫ t in Ioi (0 : ℝ), fderiv ℝ φ (x + t • w) w * (1 + t) ^ (n - 1))
        + ((n - 1 : ℕ) : ℝ) * ∫ t in Ioi (0 : ℝ), φ (x + t • w) * (1 + t) ^ (n - 2) := by
    simp only [hF']
    rw [integral_add hA hB', ← integral_const_mul]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi (fun t _ ↦ by ring)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by cas
  rw [hcast] at hsplit
  linarith

/-- The same integration by parts along the ray from `x` away from `y`. -/
theorem bog_line_ibp' {g : En n → ℝ} (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (x y : En n) (hy : y ≠ x) :
    ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x)
      = g x + ((n : ℝ) - 1) * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y)) := by
  have hw : x - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have H := bog_line_ibp hg hgc x (x - y) hw
  have e1 : ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x)
      = -∫ t in Ioi (0 : ℝ), fderiv ℝ g (x + t • (x - y)) (x - y) * (1 + t) ^ (n - 1) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ ?_)
    have : y - x = -(x - y) := (neg_sub x y).symm
    rw [this, map_neg]; ring
  have e2 : ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y))
      = ∫ t in Ioi (0 : ℝ), g (x + t • (x - y)) * (1 + t) ^ (n - 2) :=
    setIntegral_congr_fun measurableSet_Ioi (fun s _ ↦ by ring)
  rw [e1, e2, H]; ring

/-- The scaling `∫ Ψ z η (x + t z) dz = t^(-n) ∫ η y Ψ ((y - x) / t) dy`. -/
private theorem bog_changeVar_aux1 (η Ψ : En n → ℝ) (x : En n) (t : ℝ) (ht : 0 < t) :
    ∫ z, Ψ z * η (x + t • z) = (t ^ n)⁻¹ * ∫ y, η y * Ψ (t⁻¹ • (y - x)) := by
  have hG : (fun z : En n ↦ Ψ z * η (x + t • z))
      = fun z ↦ (fun w : En n ↦ Ψ (t⁻¹ • w) * η (x + w)) (t • z) := by
    funext z
    simp [inv_smul_smul₀ ht.ne']
  rw [hG, MeasureTheory.Measure.integral_comp_smul volume (fun w : En n ↦
      Ψ (t⁻¹ • w) * η (x + w)) t,
    finrank_euclideanSpace_fin, abs_of_nonneg (inv_nonneg.2 (pow_nonneg ht.le _)), smul_eq_mul]
  congr 1
  rw [← integral_sub_right_eq_self (fun w : En n ↦ Ψ (t⁻¹ • w) * η (x + w)) x]
  congr 1
  funext y
  rw [add_sub_cancel, mul_comm]

/-- The inversion `t = 1 / s` on `(0, ∞)`: `∫ G t dt = ∫ s^(-2) G (1 / s) ds`. -/
private theorem bog_changeVar_aux2 (G : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), G t = ∫ s in Ioi (0 : ℝ), (s ^ 2)⁻¹ * G s⁻¹ := by
  rw [← integral_comp_rpow_Ioi G (p := -1) (by norm_num)]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : (0 : ℝ) < s := hs
  simp only [smul_eq_mul]
  rw [show ((-1 : ℝ) - 1) = -2 by norm_num, Real.rpow_neg hs'.le, Real.rpow_two, Real.rpow_neg_one]
  norm_num

/-- The algebra of the inversion `t = 1 / s` in the weight. -/
private theorem bog_changeVar_aux3 (s : ℝ) (hs : 0 < s) (k : ℕ) :
    (s ^ 2)⁻¹ * ((1 + s⁻¹) ^ k * ((s⁻¹) ^ n)⁻¹) = (1 + s) ^ k * (s ^ n / s ^ (k + 2)) := by
  have hs' : s ≠ 0 := hs.ne'
  rw [show (1 : ℝ) + s⁻¹ = (1 + s) / s by rw [add_div, div_self hs', one_div, add_comm],
    div_pow, inv_pow, inv_inv]
  field_simp
  ring

/-- The change of variables of Bogovskii's formula: `∫ Ψ z ∫_0^∞ η (x + t z) (1 + t)^k dt dz` equals
`∫ η y ∫_0^∞ (1 + s)^k s^n / s^(k+2) Ψ (s (y - x)) ds dy`, under integrability on both sides. -/
private theorem bog_changeVar (η Ψ : En n → ℝ) (x : En n) (k : ℕ)
    (h1 : Integrable (fun p : En n × ℝ ↦ Ψ p.1 * (η (x + p.2 • p.1) * (1 + p.2) ^ k))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (h2 : Integrable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ k * (p.2 ^ n / p.2 ^ (k + 2)) * Ψ (p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    ∫ z, Ψ z * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ k
      = ∫ y, η y * ∫ s in Ioi (0 : ℝ), (1 + s) ^ k * (s ^ n / s ^ (k + 2)) * Ψ (s • (y - x)) := by
  have hL : (∫ z, Ψ z * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ k)
      = ∫ z, ∫ t in Ioi (0 : ℝ), Ψ z * (η (x + t • z) * (1 + t) ^ k) := by
    congr 1
    funext z
    rw [← integral_const_mul]
  rw [hL, integral_integral_swap h1]
  have hR : (∫ y, η y * ∫ s in Ioi (0 : ℝ), (1 + s) ^ k * (s ^ n / s ^ (k + 2)) * Ψ (s • (y - x)))
      = ∫ y, ∫ s in Ioi (0 : ℝ), η y * ((1 + s) ^ k * (s ^ n / s ^ (k + 2)) * Ψ (s • (y - x))) := by
    congr 1
    funext y
    rw [← integral_const_mul]
  rw [hR, eq_comm, integral_integral_swap h2, eq_comm]
  have hinner : ∀ t ∈ Ioi (0 : ℝ), (∫ z, Ψ z * (η (x + t • z) * (1 + t) ^ k))
      = (1 + t) ^ k * (t ^ n)⁻¹ * ∫ y, η y * Ψ (t⁻¹ • (y - x)) := by
    intro t ht
    have hm : (fun z ↦ Ψ z * (η (x + t • z) * (1 + t) ^ k))
        = fun z ↦ (Ψ z * η (x + t • z)) * (1 + t) ^ k := by grind
    rw [hm, integral_mul_const, bog_changeVar_aux1 η Ψ x t ht]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner,
    bog_changeVar_aux2 (fun t ↦ (1 + t) ^ k * (t ^ n)⁻¹ * ∫ y, η y * Ψ (t⁻¹ • (y - x)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : (0 : ℝ) < s := hs
  simp only [inv_inv]
  calc (s ^ 2)⁻¹ * ((1 + s⁻¹) ^ k * ((s⁻¹) ^ n)⁻¹ * ∫ y, η y * Ψ (s • (y - x)))
      = ((s ^ 2)⁻¹ * ((1 + s⁻¹) ^ k * ((s⁻¹) ^ n)⁻¹)) * ∫ y, η y * Ψ (s • (y - x)) := by ring
    _ = ((1 + s) ^ k * (s ^ n / s ^ (k + 2))) * ∫ y, η y * Ψ (s • (y - x)) := by
        rw [bog_changeVar_aux3 s hs' k]
    _ = ∫ y, ((1 + s) ^ k * (s ^ n / s ^ (k + 2))) * (η y * Ψ (s • (y - x))) :=
        (integral_const_mul _ _).symm
    _ = ∫ y, η y * ((1 + s) ^ k * (s ^ n / s ^ (k + 2)) * Ψ (s • (y - x))) := by cas

/-- A bounded compactly supported `φ` along a ray: integrability on `(0, ∞)` and
`∫_0^∞ |φ (x + s w)| (1 + s)^k ds ≤ M ∫_0^T (1 + s)^k ds` past the support. -/
private theorem bog_cv_one_integrable_aux1 {φ : En n → ℝ} (hφc : Continuous φ) {Rφ M : ℝ}
    (hφR : tsupport φ ⊆ closedBall 0 Rφ) (hM : ∀ v, |φ v| ≤ M)
    (x w : En n) (hw : w ≠ 0) (k : ℕ) {T : ℝ} (hT0 : 0 ≤ T) (hT : (Rφ + ‖x‖) / ‖w‖ ≤ T) :
    IntegrableOn (fun s : ℝ ↦ φ (x + s • w) * (1 + s) ^ k) (Ioi 0) volume ∧
    ∫ s in Ioi (0 : ℝ), |φ (x + s • w)| * (1 + s) ^ k ≤ M * ∫ s in (0 : ℝ)..T, (1 + s) ^ k := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hbi : IntegrableOn ((Icc 0 T).indicator (fun s : ℝ ↦ M * (1 + s) ^ k)) (Ioi 0) volume := by
    refine Integrable.integrableOn ?_
    exact ((continuous_const.mul ((continuous_const.add continuous_id).pow k)).integrableOn_Icc
      (a := 0) (b := T)).integrable_indicator measurableSet_Icc
  have hcont : Continuous (fun s : ℝ ↦ φ (x + s • w) * (1 + s) ^ k) :=
    (hφc.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
      ((continuous_const.add continuous_id).pow k)
  have hbound : ∀ s ∈ Ioi (0 : ℝ),
      ‖φ (x + s • w) * (1 + s) ^ k‖ ≤ (Icc 0 T).indicator (fun s : ℝ ↦ M * (1 + s) ^ k) s := by
    intro s hs
    have hs0 : (0 : ℝ) < s := hs
    have h1s : (0 : ℝ) ≤ (1 + s) ^ k := pow_nonneg (by linarith) k
    by_cases hsT : s ≤ T
    · rw [indicator_of_mem (show s ∈ Icc 0 T from ⟨hs0.le, hsT⟩), Real.norm_eq_abs, abs_mul,
        abs_of_nonneg h1s]
      exact mul_le_mul_of_nonneg_right (hM _) h1s
    · have hz : φ (x + s • w) = 0 :=
        bog_omega_line_eq_zero hφR x w hw (lt_of_le_of_lt hT (not_le.1 hsT))
      rw [hz, zero_mul, norm_zero]
      exact indicator_nonneg (fun t ht ↦ mul_nonneg hM0 (pow_nonneg (by linarith [ht.1]) k)) _
  have hint : IntegrableOn (fun s : ℝ ↦ φ (x + s • w) * (1 + s) ^ k) (Ioi 0) volume :=
    Integrable.mono' hbi hcont.aestronglyMeasurable.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hbound))
  refine ⟨hint, ?_⟩
  have h1 : ∫ s in Ioi (0 : ℝ), |φ (x + s • w)| * (1 + s) ^ k
      ≤ ∫ s in Ioi (0 : ℝ), (Icc 0 T).indicator (fun s : ℝ ↦ M * (1 + s) ^ k) s := by
    refine setIntegral_mono_on ?_ hbi measurableSet_Ioi fun s hs ↦ ?_
    · refine IntegrableOn.congr_fun hint.norm (fun s hs ↦ ?_) measurableSet_Ioi
      have hs0 : (0 : ℝ) < s := hs
      have h1s : (0 : ℝ) ≤ (1 + s) ^ k := pow_nonneg (by linarith) k
      change ‖φ (x + s • w) * (1 + s) ^ k‖ = |φ (x + s • w)| * (1 + s) ^ k
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1s]
    · have hb := hbound s hs
      have hs0 : (0 : ℝ) < s := hs
      have h1s : (0 : ℝ) ≤ (1 + s) ^ k := pow_nonneg (by linarith) k
      rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1s] at hb
  refine h1.trans (le_of_eq ?_)
  have hset : Ioi (0 : ℝ) ∩ Icc 0 T = Ioc 0 T := by grind
  rw [setIntegral_indicator measurableSet_Icc, hset, integral_const_mul,
    ← intervalIntegral.integral_of_le hT0]

/-- `1 + |z| + |z|^(1-n)` is integrable on every closed ball. -/
private theorem bog_cv_one_integrable_aux2 (R : ℝ) :
    IntegrableOn (fun z : En n ↦ 1 + (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))))
      (closedBall (0 : En n) R) volume := by
  refine IntegrableOn.add ?_ (integrableOn_bogMajorant R)
  exact integrableOn_const (hs := (measure_closedBall_lt_top (x := (0 : En n)) (r := R)).ne)

/-- Integrability of the left side of the first change of variables. -/
private theorem bog_cv_one_integrable_aux3 {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    Integrable (fun p : En n × ℝ ↦
        fderiv ℝ g (x - p.1) p.1 * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 1)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hRη' : tsupport η ⊆ closedBall 0 |Rη| :=
    hRη.trans (closedBall_subset_closedBall (le_abs_self _))
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hMη' : ∀ v, |η v| ≤ Mη := fun v ↦ (Real.norm_eq_abs _).symm.trans_le (hMη v)
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨Dg, hDg⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hDg0 : 0 ≤ Dg := (norm_nonneg _).trans (hDg 0)
  obtain ⟨C, hC0, hC⟩ := bog_tIntegral_le (n := n) (n - 1) (A := |Rη| + ‖x‖) (by positivity)
  have hF : Continuous (fun p : En n × ℝ ↦
      fderiv ℝ g (x - p.1) p.1 * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 1))) := by
    refine Continuous.mul ?_ ?_
    · exact ((hg.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_fst)).clm_apply
        continuous_fst
    · exact (hη.continuous.comp (continuous_const.add (continuous_snd.smul continuous_fst))).mul
        ((continuous_const.add continuous_snd).pow _)
  have hFm : AEStronglyMeasurable (fun p : En n × ℝ ↦
      fderiv ℝ g (x - p.1) p.1 * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 1)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := hF.aestronglyMeasurable
  rw [integrable_prod_iff hFm]
  refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
  · by_cases hz : z = 0
    · subst hz
      simp only [map_zero, zero_mul]
      exact integrable_zero _ _ _
    · have h1 := (bog_cv_one_integrable_aux1 hη.continuous hRη' hMη' x z hz (n - 1)
        (T := (|Rη| + ‖x‖) / ‖z‖) (by positivity) le_rfl).1
      change Integrable (fun t : ℝ ↦ fderiv ℝ g (x - z) z * (η (x + t • z) * (1 + t) ^ (n - 1))) _
      exact h1.const_mul _
  · refine Integrable.mono'
      (g := (closedBall (0 : En n) (|Rg| + ‖x‖)).indicator
        (fun z ↦ Dg * Mη * C * (1 + (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))))) ?_ ?_ ?_
    · exact IntegrableOn.integrable_indicator
        ((bog_cv_one_integrable_aux2 (|Rg| + ‖x‖)).const_mul (Dg * Mη * C)) measurableSet_closedBall
    · exact hFm.norm.integral_prod_right'
    · refine Eventually.of_forall fun z ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg _)]
      by_cases hzR : z ∈ closedBall (0 : En n) (|Rg| + ‖x‖)
      · rw [indicator_of_mem hzR]
        by_cases hz : z = 0
        · subst hz
          simp only [map_zero, zero_mul, norm_zero, integral_zero]
          positivity
        rcases Nat.eq_zero_or_pos n with hn | hn
        · subst hn
          have h0 : Module.finrank ℝ (En 0) = 0 := by simp
          have := (Module.finrank_zero_iff (R := ℝ) (M := En 0)).mp h0
          exact absurd (Subsingleton.elim z 0) hz
        have h2 := (bog_cv_one_integrable_aux1 hη.continuous hRη' hMη' x z hz (n - 1)
          (T := (|Rη| + ‖x‖) / ‖z‖) (by positivity) le_rfl).2
        have heq : ∀ t ∈ Ioi (0 : ℝ),
            ‖fderiv ℝ g (x - z) z * (η (x + t • z) * (1 + t) ^ (n - 1))‖
              = |fderiv ℝ g (x - z) z| * (|η (x + t • z)| * (1 + t) ^ (n - 1)) := by
          intro t ht
          have ht0 : (0 : ℝ) < t := ht
          have h1t : (0 : ℝ) ≤ (1 + t) ^ (n - 1) := pow_nonneg (by linarith) _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
        have hDz : |fderiv ℝ g (x - z) z| ≤ Dg * ‖z‖ := by
          rw [← Real.norm_eq_abs]
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hDg _) (norm_nonneg _))
        have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz
        have hpow : ‖z‖ * ‖z‖ ^ (-(((n - 1 : ℕ) : ℝ) + 1)) = ‖z‖ ^ (1 - (n : ℝ)) := by
          rw [Nat.cast_sub hn, Nat.cast_one, show -(((n : ℝ) - 1) + 1) = -(n : ℝ) by ring,
            show (1 - (n : ℝ)) = 1 + -(n : ℝ) by ring, Real.rpow_add hzpos, Real.rpow_one]
        calc ∫ t in Ioi (0 : ℝ), ‖fderiv ℝ g (x - z) z * (η (x + t • z) * (1 + t) ^ (n - 1))‖
            = |fderiv ℝ g (x - z) z| * ∫ t in Ioi (0 : ℝ), |η (x + t • z)| * (1 + t) ^ (n - 1) := by
              rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
          _ ≤ (Dg * ‖z‖) * (Mη * (C * (1 + ‖z‖ ^ (-(((n - 1 : ℕ) : ℝ) + 1))))) := by
              apply mul_le_mul hDz (h2.trans (mul_le_mul_of_nonneg_left (hC z hz) hMη0))
                (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (abs_nonneg _)
                  (pow_nonneg (by linarith [show (0 : ℝ) < t from ht]) _)) (by positivity)
          _ = Dg * Mη * C * (‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) := by grind
          _ ≤ Dg * Mη * C * (1 + (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := by
              have hK : 0 ≤ Dg * Mη * C := by positivity
              nlinarith [hK]
      · rw [indicator_of_notMem hzR]
        have hzn : |Rg| + ‖x‖ < ‖z‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at hzR
          exact hzR
        have hxz : x - z ∉ tsupport g := by
          intro hmem
          have h1 := hRg hmem
          rw [mem_closedBall, dist_zero_right] at h1
          have h2 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
            calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
              _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          linarith [le_abs_self Rg]
        have hD0 : fderiv ℝ g (x - z) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hh ↦ hxz (tsupport_fderiv_subset ℝ hh))
        simp [hD0]

/-- Integrability of the right side of the first change of variables. -/
private theorem bog_cv_one_integrable_aux4 {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) (hn : 0 < n) :
    Integrable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 1) * (p.2 ^ n / p.2 ^ (n - 1 + 2))
          * fderiv ℝ g (x - p.2 • (p.1 - x)) (p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hRg' : tsupport g ⊆ closedBall 0 |Rg| :=
    hRg.trans (closedBall_subset_closedBall (le_abs_self _))
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨Dg, hDg⟩ := (hgc.fderiv ℝ).exists_bound_of_continuous (hg.continuous_fderiv (by simp))
  have hDg0 : 0 ≤ Dg := (norm_nonneg _).trans (hDg 0)
  obtain ⟨C, hC0, hC⟩ := bog_tIntegral_le (n := n) (n - 1) (A := |Rg| + ‖x‖) (by positivity)
  have hφ : ∀ y : En n, Continuous (fun v ↦ fderiv ℝ g v (y - x)) ∧
      tsupport (fun v ↦ fderiv ℝ g v (y - x)) ⊆ closedBall 0 |Rg| ∧
      ∀ v, |fderiv ℝ g v (y - x)| ≤ Dg * ‖y - x‖ := by
    intro y
    obtain ⟨h1, -, h3⟩ := smoothCpt_fderiv_apply hg hgc (y - x)
    refine ⟨h1.continuous, h3.trans hRg', fun v ↦ ?_⟩
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hDg _) (norm_nonneg _))
  have hpt : ∀ (y : En n) (s : ℝ), 0 < s →
      η y * ((1 + s) ^ (n - 1) * (s ^ n / s ^ (n - 1 + 2)) *
        fderiv ℝ g (x - s • (y - x)) (s • (y - x)))
        = η y * ((1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x)) := by
    intro y s hs
    rw [show n - 1 + 2 = n + 1 by omega, map_smul, smul_eq_mul,
      show x + s • (x - y) = x - s • (y - x) by rw [← neg_sub y x, smul_neg, ← sub_eq_add_neg]]
    field_simp
    ring
  have hFm : AEStronglyMeasurable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 1) * (p.2 ^ n / p.2 ^ (n - 1 + 2))
          * fderiv ℝ g (x - p.2 • (p.1 - x)) (p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (hη.continuous.measurable.comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact (((continuous_const.add continuous_snd).pow _).measurable).mul
        ((measurable_snd.pow_const _).div (measurable_snd.pow_const _))
    · exact (((hg.continuous_fderiv (by simp)).comp
        (continuous_const.sub (continuous_snd.smul
          (continuous_fst.sub continuous_const)))).clm_apply
        (continuous_snd.smul (continuous_fst.sub continuous_const))).measurable
  rw [integrable_prod_iff hFm]
  refine ⟨Eventually.of_forall fun y ↦ ?_, ?_⟩
  · by_cases hy : y = x
    · subst hy
      simp only [sub_self, smul_zero, map_zero, mul_zero]
      exact integrable_zero _ _ _
    · have hw : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
      obtain ⟨hφc, hφR, hφM⟩ := hφ y
      have h1 := (bog_cv_one_integrable_aux1 hφc hφR hφM x (x - y) hw (n - 1)
        (T := (|Rg| + ‖x‖) / ‖x - y‖) (by positivity) le_rfl).1
      refine IntegrableOn.congr_fun (h1.const_mul (η y)) (fun s hs ↦ ?_) measurableSet_Ioi
      change η y * (fderiv ℝ g (x + s • (x - y)) (y - x) * (1 + s) ^ (n - 1)) = _
      rw [hpt y s hs]
      ring
  · have hM0 : Integrable ((closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖))).indicator
        (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) volume :=
      (integrableOn_bogMajorant _).integrable_indicator measurableSet_closedBall
    refine Integrable.mono'
      (g := (closedBall (0 : En n) |Rη|).indicator (fun y ↦ Mη * Dg * C *
        (1 + (closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖))).indicator
          (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) (x - y)))) ?_ ?_ ?_
    · refine IntegrableOn.integrable_indicator
        (Integrable.const_mul (Integrable.add ?_ ?_) (Mη * Dg * C)) measurableSet_closedBall
      · exact integrableOn_const
            (hs := (measure_closedBall_lt_top (x := (0 : En n)) (r := |Rη|)).ne)
      · exact (hM0.comp_sub_left x).integrableOn
    · exact hFm.norm.integral_prod_right'
    · refine Eventually.of_forall fun y ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg _)]
      by_cases hyR : y ∈ closedBall (0 : En n) |Rη|
      · rw [indicator_of_mem hyR]
        by_cases hy : y = x
        · subst hy
          simp only [sub_self, smul_zero, map_zero, mul_zero, norm_zero, integral_zero]
          have : 0 ≤ (closedBall (0 : En n) (|Rg| + (|Rη| + ‖y‖))).indicator
              (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) 0 :=
            indicator_nonneg (fun z _ ↦ by positivity) _
          positivity
        have hw : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy)
        have hwpos : 0 < ‖x - y‖ := norm_pos_iff.2 hw
        obtain ⟨hφc, hφR, hφM⟩ := hφ y
        have h2 := (bog_cv_one_integrable_aux1 hφc hφR hφM x (x - y) hw (n - 1)
          (T := (|Rg| + ‖x‖) / ‖x - y‖) (by positivity) le_rfl).2
        have heq : ∀ s ∈ Ioi (0 : ℝ),
            ‖η y * ((1 + s) ^ (n - 1) * (s ^ n / s ^ (n - 1 + 2))
              * fderiv ℝ g (x - s • (y - x)) (s • (y - x)))‖
              = |η y| * (|fderiv ℝ g (x + s • (x - y)) (y - x)| * (1 + s) ^ (n - 1)) := by
          intro s hs
          have hs0 : (0 : ℝ) < s := hs
          have h1s : (0 : ℝ) ≤ (1 + s) ^ (n - 1) := pow_nonneg (by linarith) _
          rw [hpt y s hs0, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1s]
          ring
        have hxy : x - y ∈ closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖)) := by
          rw [mem_closedBall, dist_zero_right]
          rw [mem_closedBall, dist_zero_right] at hyR
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ |Rg| + (|Rη| + ‖x‖) := by linarith [abs_nonneg Rg]
        rw [indicator_of_mem hxy]
        have hpow : ‖x - y‖ * ‖x - y‖ ^ (-(((n - 1 : ℕ) : ℝ) + 1)) = ‖x - y‖ ^ (1 - (n : ℝ)) := by
          rw [Nat.cast_sub hn, Nat.cast_one, show -(((n : ℝ) - 1) + 1) = -(n : ℝ) by ring,
            show (1 - (n : ℝ)) = 1 + -(n : ℝ) by ring, Real.rpow_add hwpos, Real.rpow_one]
        have hηy : |η y| ≤ Mη := (Real.norm_eq_abs _).symm.trans_le (hMη y)
        calc ∫ s in Ioi (0 : ℝ), ‖η y * ((1 + s) ^ (n - 1) * (s ^ n / s ^ (n - 1 + 2))
              * fderiv ℝ g (x - s • (y - x)) (s • (y - x)))‖
            = |η y| * ∫ s in Ioi (0 : ℝ), |fderiv ℝ g (x + s • (x - y)) (y - x)| *
              (1 + s) ^ (n - 1) := by
              rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
          _ ≤ Mη * ((Dg * ‖y - x‖) * (C * (1 + ‖x - y‖ ^ (-(((n - 1 : ℕ) : ℝ) + 1))))) := by
              apply mul_le_mul hηy (h2.trans
                  (mul_le_mul_of_nonneg_left (hC (x - y) hw) (by positivity)))
                (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (abs_nonneg _)
                  (pow_nonneg (by linarith [show (0 : ℝ) < t from ht]) _)) hMη0
          _ = Mη * Dg * C * (‖x - y‖ + ‖x - y‖ ^ (1 - (n : ℝ))) := by
              rw [← hpow, norm_sub_rev y x]
              ring
          _ ≤ Mη * Dg * C * (1 + (‖x - y‖ + ‖x - y‖ ^ (1 - (n : ℝ)))) := by
              have hK : 0 ≤ Mη * Dg * C := by positivity
              nlinarith [hK]
      · rw [indicator_of_notMem hyR]
        have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport (fun hh ↦ hyR
          ((hRη.trans (closedBall_subset_closedBall (le_abs_self _))) hh))
        simp only [hηy, zero_mul, norm_zero, integral_zero, le_refl]

/-- Both integrability conditions of the first change of variables. -/
private theorem bog_cv_one_integrable {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    Integrable (fun p : En n × ℝ ↦
        fderiv ℝ g (x - p.1) p.1 * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 1)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    Integrable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 1) * (p.2 ^ n / p.2 ^ (n - 1 + 2))
          * fderiv ℝ g (x - p.2 • (p.1 - x)) (p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  refine ⟨bog_cv_one_integrable_aux3 hη hηc hg hgc x, ?_⟩
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : Module.finrank ℝ (En 0) = 0 := by simp
    have := (Module.finrank_zero_iff (R := ℝ) (M := En 0)).mp h0
    have hzero : (fun p : En 0 × ℝ ↦
        η p.1 * ((1 + p.2) ^ (0 - 1) * (p.2 ^ 0 / p.2 ^ (0 - 1 + 2))
          * fderiv ℝ g (x - p.2 • (p.1 - x)) (p.2 • (p.1 - x)))) = fun _ ↦ 0 := by
      funext p
      rw [Subsingleton.elim (p.1 - x) 0, smul_zero, map_zero, mul_zero, mul_zero]
    rw [hzero]
    exact integrable_zero _ _ _
  · exact bog_cv_one_integrable_aux4 hη hηc hg hgc x hn

/-- The first change of variables: `∫ Φ(x, z) Dg(x - z) z dz` as an integral over `y` of `η y` times
a ray integral of `Dg`. -/
theorem bog_cv_one {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (x : En n) :
    ∫ z, bogPhi η x z * fderiv ℝ g (x - z) z
      = ∫ y, η y * ∫ s in Ioi (0 : ℝ),
        (1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x) := by
  obtain ⟨h1, h2⟩ := bog_cv_one_integrable hη hηc hg hgc x
  have H := bog_changeVar η (fun z ↦ fderiv ℝ g (x - z) z) x (n - 1) h1 h2
  have lhs : ∫ z, bogPhi η x z * fderiv ℝ g (x - z) z
      = ∫ z, fderiv ℝ g (x - z) z * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 1) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by unfold bogPhi; exact mul_comm _ _)
  rw [lhs, H]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  beta_reduce
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : (s : ℝ) ≠ 0 := ne_of_gt hs
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have h0 : Module.finrank ℝ (En 0) = 0 := by simp
    have : Subsingleton (En 0) := (Module.finrank_zero_iff (R := ℝ)).mp h0
    rw [Subsingleton.elim (y - x) 0, smul_zero, map_zero, map_zero]; ring
  · have e2 : x - s • (y - x) = x + s • (x - y) := by
      rw [smul_sub, smul_sub]; abel
    have e1 : s ^ n / s ^ (n - 1 + 2) * s = 1 := by cas
    rw [map_smul, smul_eq_mul, e2]
    calc (1 + s) ^ (n - 1) * (s ^ n / s ^ (n - 1 + 2)) * (s * fderiv ℝ g (x + s • (x - y)) (y - x))
        = (1 + s) ^ (n - 1) * (s ^ n / s ^ (n - 1 + 2) * s)
            * fderiv ℝ g (x + s • (x - y)) (y - x) := by ring
      _ = (1 + s) ^ (n - 1) * fderiv ℝ g (x + s • (x - y)) (y - x) := by rw [e1, mul_one]

/-- Integrability of the left side of the second change of variables, for `n ≥ 2`. -/
private theorem bog_cv_two_integrable_aux3 {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hn : 2 ≤ n) (x : En n) :
    Integrable (fun p : En n × ℝ ↦ g (x - p.1) * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 2)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have : Nontrivial (En n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hRη' : tsupport η ⊆ closedBall 0 |Rη| :=
    hRη.trans (closedBall_subset_closedBall (le_abs_self _))
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hMη' : ∀ v, |η v| ≤ Mη := fun v ↦ (Real.norm_eq_abs _).symm.trans_le (hMη v)
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  obtain ⟨C, hC0, hC⟩ := bog_tIntegral_le (n := n) (n - 2) (A := |Rη| + ‖x‖) (by positivity)
  have hF : Continuous (fun p : En n × ℝ ↦
      g (x - p.1) * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 2))) := by
    refine Continuous.mul (hg.continuous.comp (continuous_const.sub continuous_fst)) ?_
    exact (hη.continuous.comp (continuous_const.add (continuous_snd.smul continuous_fst))).mul
      ((continuous_const.add continuous_snd).pow _)
  have hFm : AEStronglyMeasurable (fun p : En n × ℝ ↦
      g (x - p.1) * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 2)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := hF.aestronglyMeasurable
  have hae : ∀ᵐ z ∂(volume : Measure (En n)), z ∈ ({0}ᶜ : Set (En n)) :=
    compl_mem_ae_iff.2 (measure_singleton (0 : En n))
  rw [integrable_prod_iff hFm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with z hz
    have hz' : z ≠ 0 := fun h ↦ hz (by simp [h])
    have h1 := (bog_cv_one_integrable_aux1 hη.continuous hRη' hMη' x z hz' (n - 2)
      (T := (|Rη| + ‖x‖) / ‖z‖) (by positivity) le_rfl).1
    change Integrable (fun t : ℝ ↦ g (x - z) * (η (x + t • z) * (1 + t) ^ (n - 2))) _
    exact h1.const_mul _
  · refine Integrable.mono'
      (g := (closedBall (0 : En n) (|Rg| + ‖x‖)).indicator
        (fun z ↦ Mg * Mη * C * (1 + (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))))) ?_ ?_ ?_
    · exact IntegrableOn.integrable_indicator
        ((bog_cv_one_integrable_aux2 (|Rg| + ‖x‖)).const_mul (Mg * Mη * C)) measurableSet_closedBall
    · exact hFm.norm.integral_prod_right'
    · filter_upwards [hae] with z hz
      have hz' : z ≠ 0 := fun h ↦ hz (by simp [h])
      rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg _)]
      by_cases hzR : z ∈ closedBall (0 : En n) (|Rg| + ‖x‖)
      · rw [indicator_of_mem hzR]
        have h2 := (bog_cv_one_integrable_aux1 hη.continuous hRη' hMη' x z hz' (n - 2)
          (T := (|Rη| + ‖x‖) / ‖z‖) (by positivity) le_rfl).2
        have heq : ∀ t ∈ Ioi (0 : ℝ),
            ‖g (x - z) * (η (x + t • z) * (1 + t) ^ (n - 2))‖
              = |g (x - z)| * (|η (x + t • z)| * (1 + t) ^ (n - 2)) := by
          intro t ht
          have ht0 : (0 : ℝ) < t := ht
          have h1t : (0 : ℝ) ≤ (1 + t) ^ (n - 2) := pow_nonneg (by linarith) _
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
        have hgz : |g (x - z)| ≤ Mg := (Real.norm_eq_abs _).symm.trans_le (hMg _)
        have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz'
        have hpow : ‖z‖ ^ (-(((n - 2 : ℕ) : ℝ) + 1)) = ‖z‖ ^ (1 - (n : ℝ)) := by cas
        calc ∫ t in Ioi (0 : ℝ), ‖g (x - z) * (η (x + t • z) * (1 + t) ^ (n - 2))‖
            = |g (x - z)| * ∫ t in Ioi (0 : ℝ), |η (x + t • z)| * (1 + t) ^ (n - 2) := by
              rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
          _ ≤ Mg * (Mη * (C * (1 + ‖z‖ ^ (-(((n - 2 : ℕ) : ℝ) + 1))))) := by
              apply mul_le_mul hgz (h2.trans (mul_le_mul_of_nonneg_left (hC z hz') hMη0))
                (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (abs_nonneg _)
                  (pow_nonneg (by linarith [show (0 : ℝ) < t from ht]) _)) hMg0
          _ = Mg * Mη * C * (1 + ‖z‖ ^ (1 - (n : ℝ))) := by grind
          _ ≤ Mg * Mη * C * (1 + (‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) := by
              have hK : 0 ≤ Mg * Mη * C := by positivity
              nlinarith [hK, norm_nonneg z]
      · rw [indicator_of_notMem hzR]
        have hzn : |Rg| + ‖x‖ < ‖z‖ := by
          rw [mem_closedBall, dist_zero_right, not_le] at hzR
          exact hzR
        have hxz : x - z ∉ tsupport g := by
          intro hmem
          have h1 := hRg hmem
          rw [mem_closedBall, dist_zero_right] at h1
          have h2 : ‖z‖ ≤ ‖x‖ + ‖x - z‖ := by
            calc ‖z‖ = ‖x - (x - z)‖ := by rw [sub_sub_cancel]
              _ ≤ ‖x‖ + ‖x - z‖ := norm_sub_le _ _
          linarith [le_abs_self Rg]
        have hg0 : g (x - z) = 0 := image_eq_zero_of_notMem_tsupport hxz
        simp [hg0]

/-- Integrability of the right side of the second change of variables, for `n ≥ 2`. -/
private theorem bog_cv_two_integrable_aux4 {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hn : 2 ≤ n) (x : En n) :
    Integrable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 2) * (p.2 ^ n / p.2 ^ (n - 2 + 2)) * g (x - p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  have : Nontrivial (En n) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨Rη, hRη⟩ := hηc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨Rg, hRg⟩ := hgc.isCompact.isBounded.subset_closedBall 0
  have hRg' : tsupport g ⊆ closedBall 0 |Rg| :=
    hRg.trans (closedBall_subset_closedBall (le_abs_self _))
  obtain ⟨Mη, hMη⟩ := hη.continuous.bounded_above_of_compact_support hηc
  have hMη0 : 0 ≤ Mη := (norm_nonneg _).trans (hMη 0)
  obtain ⟨Mg, hMg⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hMg' : ∀ v, |g v| ≤ Mg := fun v ↦ (Real.norm_eq_abs _).symm.trans_le (hMg v)
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg 0)
  obtain ⟨C, hC0, hC⟩ := bog_tIntegral_le (n := n) (n - 2) (A := |Rg| + ‖x‖) (by positivity)
  have hpt : ∀ (y : En n) (s : ℝ), 0 < s →
      η y * ((1 + s) ^ (n - 2) * (s ^ n / s ^ (n - 2 + 2)) * g (x - s • (y - x)))
        = η y * (g (x + s • (x - y)) * (1 + s) ^ (n - 2)) := by
    intro y s hs
    have hs' : s ≠ 0 := hs.ne'
    rw [show n - 2 + 2 = n by omega, div_self (pow_ne_zero _ hs'), mul_one,
      show x + s • (x - y) = x - s • (y - x) by rw [← neg_sub y x, smul_neg, ← sub_eq_add_neg]]
    ring
  have hFm : AEStronglyMeasurable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 2) * (p.2 ^ n / p.2 ^ (n - 2 + 2)) * g (x - p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (hη.continuous.measurable.comp measurable_fst).mul (Measurable.mul ?_ ?_)
    · exact (((continuous_const.add continuous_snd).pow _).measurable).mul
        ((measurable_snd.pow_const _).div (measurable_snd.pow_const _))
    · exact (hg.continuous.comp
        (continuous_const.sub (continuous_snd.smul
          (continuous_fst.sub continuous_const)))).measurable
  have hae : ∀ᵐ y ∂(volume : Measure (En n)), y ∈ ({x}ᶜ : Set (En n)) :=
    compl_mem_ae_iff.2 (measure_singleton x)
  rw [integrable_prod_iff hFm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hae] with y hy
    have hy' : y ≠ x := fun h ↦ hy (by simp [h])
    have hw : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy')
    have h1 := (bog_cv_one_integrable_aux1 hg.continuous hRg' hMg' x (x - y) hw (n - 2)
      (T := (|Rg| + ‖x‖) / ‖x - y‖) (by positivity) le_rfl).1
    refine IntegrableOn.congr_fun (h1.const_mul (η y)) (fun s hs ↦ ?_) measurableSet_Ioi
    change η y * (g (x + s • (x - y)) * (1 + s) ^ (n - 2)) = _
    rw [hpt y s hs]
  · have hM0 : Integrable ((closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖))).indicator
        (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ)))) volume :=
      (integrableOn_bogMajorant _).integrable_indicator measurableSet_closedBall
    refine Integrable.mono'
      (g := (closedBall (0 : En n) |Rη|).indicator (fun y ↦ Mη * Mg * C *
        (1 + (closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖))).indicator
          (fun z : En n ↦ ‖z‖ + ‖z‖ ^ (1 - (n : ℝ))) (x - y)))) ?_ ?_ ?_
    · refine IntegrableOn.integrable_indicator
        (Integrable.const_mul (Integrable.add ?_ ?_) (Mη * Mg * C)) measurableSet_closedBall
      · exact integrableOn_const
            (hs := (measure_closedBall_lt_top (x := (0 : En n)) (r := |Rη|)).ne)
      · exact (hM0.comp_sub_left x).integrableOn
    · exact hFm.norm.integral_prod_right'
    · filter_upwards [hae] with y hy
      have hy' : y ≠ x := fun h ↦ hy (by simp [h])
      rw [Real.norm_of_nonneg (integral_nonneg fun t ↦ norm_nonneg _)]
      by_cases hyR : y ∈ closedBall (0 : En n) |Rη|
      · rw [indicator_of_mem hyR]
        have hw : x - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy')
        have hwpos : 0 < ‖x - y‖ := norm_pos_iff.2 hw
        have h2 := (bog_cv_one_integrable_aux1 hg.continuous hRg' hMg' x (x - y) hw (n - 2)
          (T := (|Rg| + ‖x‖) / ‖x - y‖) (by positivity) le_rfl).2
        have heq : ∀ s ∈ Ioi (0 : ℝ),
            ‖η y * ((1 + s) ^ (n - 2) * (s ^ n / s ^ (n - 2 + 2)) * g (x - s • (y - x)))‖
              = |η y| * (|g (x + s • (x - y))| * (1 + s) ^ (n - 2)) := by
          intro s hs
          have hs0 : (0 : ℝ) < s := hs
          have h1s : (0 : ℝ) ≤ (1 + s) ^ (n - 2) := pow_nonneg (by linarith) _
          rw [hpt y s hs0, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1s]
        have hxy : x - y ∈ closedBall (0 : En n) (|Rg| + (|Rη| + ‖x‖)) := by
          rw [mem_closedBall, dist_zero_right]
          rw [mem_closedBall, dist_zero_right] at hyR
          calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
            _ ≤ |Rg| + (|Rη| + ‖x‖) := by linarith [abs_nonneg Rg]
        rw [indicator_of_mem hxy]
        have hpow : ‖x - y‖ ^ (-(((n - 2 : ℕ) : ℝ) + 1)) = ‖x - y‖ ^ (1 - (n : ℝ)) := by cas
        have hηy : |η y| ≤ Mη := (Real.norm_eq_abs _).symm.trans_le (hMη y)
        calc ∫ s in Ioi (0 : ℝ), ‖η y * ((1 + s) ^ (n - 2) * (s ^ n / s ^ (n - 2 + 2))
              * g (x - s • (y - x)))‖
            = |η y| * ∫ s in Ioi (0 : ℝ), |g (x + s • (x - y))| * (1 + s) ^ (n - 2) := by
              rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
          _ ≤ Mη * (Mg * (C * (1 + ‖x - y‖ ^ (-(((n - 2 : ℕ) : ℝ) + 1))))) := by
              apply mul_le_mul hηy (h2.trans (mul_le_mul_of_nonneg_left (hC (x - y) hw) hMg0))
                (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ mul_nonneg (abs_nonneg _)
                  (pow_nonneg (by linarith [show (0 : ℝ) < t from ht]) _)) hMη0
          _ = Mη * Mg * C * (1 + ‖x - y‖ ^ (1 - (n : ℝ))) := by grind
          _ ≤ Mη * Mg * C * (1 + (‖x - y‖ + ‖x - y‖ ^ (1 - (n : ℝ)))) := by
              have hK : 0 ≤ Mη * Mg * C := by positivity
              nlinarith [hK, norm_nonneg (x - y)]
      · rw [indicator_of_notMem hyR]
        have hηy : η y = 0 := image_eq_zero_of_notMem_tsupport (fun hh ↦ hyR
          ((hRη.trans (closedBall_subset_closedBall (le_abs_self _))) hh))
        simp only [hηy, zero_mul, norm_zero, integral_zero, le_refl]

/-- Both integrability conditions of the second change of variables. -/
theorem bog_cv_two_integrable {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hn : 2 ≤ n) (x : En n) :
    Integrable (fun p : En n × ℝ ↦ g (x - p.1) * (η (x + p.2 • p.1) * (1 + p.2) ^ (n - 2)))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) ∧
    Integrable (fun p : En n × ℝ ↦
        η p.1 * ((1 + p.2) ^ (n - 2) * (p.2 ^ n / p.2 ^ (n - 2 + 2)) * g (x - p.2 • (p.1 - x))))
      ((volume : Measure (En n)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  exact ⟨bog_cv_two_integrable_aux3 hη hηc hg hgc hn x,
      bog_cv_two_integrable_aux4 hη hηc hg hgc hn x⟩

/-- The second change of variables, for the term with `(1 + t)^(n-2)` and `n ≥ 2`. -/
theorem bog_cv_two {η g : En n → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g) (hn : 2 ≤ n) (x : En n) :
    ∫ z, g (x - z) * ∫ t in Ioi (0 : ℝ), η (x + t • z) * (1 + t) ^ (n - 2)
      = ∫ y, η y * ∫ s in Ioi (0 : ℝ), (1 + s) ^ (n - 2) * g (x + s • (x - y)) := by
  obtain ⟨h1, h2⟩ := bog_cv_two_integrable hη hηc hg hgc hn x
  have H := bog_changeVar η (fun z ↦ g (x - z)) x (n - 2) h1 h2
  rw [H]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  beta_reduce
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hs' : (s : ℝ) ≠ 0 := ne_of_gt hs
  have e1 : s ^ n / s ^ (n - 2 + 2) = 1 := by cas
  have e2 : x - s • (y - x) = x + s • (x - y) := by
    rw [smul_sub, smul_sub]; abel
  rw [e1, mul_one, e2]

end BoussinesqBlowup.Lit.CalderonZygmund
