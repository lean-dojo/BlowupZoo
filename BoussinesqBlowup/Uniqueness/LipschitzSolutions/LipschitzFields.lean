/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

import BoussinesqBlowup.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import PDE.Analysis.Evolution.Core.Gronwall
import PDE.FDeriv.PartialDeriv.Support

import BoussinesqBlowup.Uniqueness.ClassicalWeak
public import BoussinesqBlowup.Lit.PotentialTheory
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# Lipschitz square integrable fields

A Lipschitz, square integrable function on the plane is bounded (`uniq_lip_L2_bounded`), and
transport by a Lipschitz, square integrable, divergence free field does no work
(`uniq_transport_zero`). Such a divergence free field lies in `divFreeL2` and in the kernel of
`lerayQ`, so the pressure drops out of the pairing with the difference of two solutions
(`uniq_mem_divFreeL2`, `uniqueness_lipschitz_auxHodge`). Also proved are Gronwall's inequality with
zero start (`uniq_gronwall`), Minkowski and Fubini for time integrals of `L^2` fields, and the
`L^2` bounds on the differences of the forces of two solutions (`uniqueness_lipschitz_auxFuL2`,
`uniqueness_lipschitz_auxFθL2`).

The tools that hold in every dimension are stated for fields on `EuclideanSpace ℝ (Fin n)`: the
`L^2` bounds of sums, differences, multiples, pointwise norms and dominated functions
(`memLp_two_add_le`, `memLp_two_sub_le`, `memLp_two_const_mul_le`, `memLp_two_norm_le`,
`memLp_two_of_norm_le`), Cauchy–Schwarz (`integrable_inner_and_abs_integral_inner_le`), the
coordinates and products of Lipschitz functions (`lipschitzWith_coord`,
`lipschitzWith_mul_of_abs_le`), the coordinates of test fields
(`contDiff_and_hasCompactSupport_coord`), test functions in time
(`eq_zero_and_deriv_eq_zero_of_tsupport_subset`) and the Lipschitz bound in time on compact sets
(`exists_time_lipschitz_of_isCompact`).
-/

public section

noncomputable section
open Real Set MeasureTheory Filter Topology
open scoped ContDiff

namespace BoussinesqBlowup
namespace SolutionConstruction

open PDE

/-- A Lipschitz, square integrable function is bounded on a space whose `r`-balls have measure
`r ^ d * c`. -/
theorem bounded_of_lipschitzWith_memLp_two {E F : Type*} [MetricSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [NormedAddCommGroup F] (μ : Measure E)
    (d : ℕ) {c : ℝ}
    (hc : 0 < c) (hball : ∀ x r, 0 ≤ r → μ (Metric.ball x r) = ENNReal.ofReal (r ^ d * c))
    (v : E → F) (L : NNReal) (hv : LipschitzWith L v) (h2 : MemLp v 2 μ) :
    ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C := by
  set L' : NNReal := L + 1
  have hv' : LipschitzWith L' v := hv.weaken (le_add_of_nonneg_right zero_le_one)
  have hL' : (0 : ℝ) < L' := by positivity
  set I : ENNReal := ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ
  have hIfin : I < ⊤ := by
    have := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := (2 : ENNReal))
        (by norm_num) (by norm_num)
      h2.eLpNorm_lt_top (f := v) (μ := μ)
    simpa using this
  set K : ℝ := 2 ^ (d + 2) * (L' : ℝ) ^ d * I.toReal / c with hK
  refine ⟨K ^ (((d + 2 : ℕ) : ℝ)⁻¹), fun x₀ ↦ ?_⟩
  set m : ℝ := ‖v x₀‖
  have hm0 : 0 ≤ m := norm_nonneg _
  set r : ℝ := m / (2 * L') with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hnear : ∀ x ∈ Metric.ball x₀ r, m / 2 ≤ ‖v x‖ := by
    intro x hx
    rw [Metric.mem_ball] at hx
    have h1 := hv'.dist_le_mul x x₀
    rw [dist_eq_norm] at h1
    have h2 : ‖v x₀‖ ≤ ‖v x‖ + ‖v x - v x₀‖ :=
      calc ‖v x₀‖ = ‖v x - (v x - v x₀)‖ := by simp
        _ ≤ ‖v x‖ + ‖v x - v x₀‖ := norm_sub_le _ _
    have h3 : (L' : ℝ) * dist x x₀ ≤ (L' : ℝ) * r := by gcongr
    have h4 : (L' : ℝ) * r = m / 2 := by rw [hr]; field_simp
    linarith
  have hlow : ENNReal.ofReal ((m / 2) ^ 2) * μ (Metric.ball x₀ r) ≤ I := by
    calc ENNReal.ofReal ((m / 2) ^ 2) * μ (Metric.ball x₀ r)
        = ∫⁻ x in Metric.ball x₀ r, ENNReal.ofReal ((m / 2) ^ 2) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in Metric.ball x₀ r, ‖v x‖ₑ ^ 2 ∂μ := by
          apply setLIntegral_mono' measurableSet_ball
          intro x hx
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have := hnear x hx
          gcongr
      _ ≤ I := setLIntegral_le_lintegral _ _
  rw [hball x₀ r hr0, ← ENNReal.ofReal_mul (by positivity)] at hlow
  have hreal : (m / 2) ^ 2 * (r ^ d * c) ≤ I.toReal := by
    have := ENNReal.toReal_mono hIfin.ne hlow
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hm : m ^ (d + 2) ≤ K := by
    rw [hK, le_div_iff₀ hc]
    have : (m / 2) ^ 2 * (r ^ d * c) = m ^ (d + 2) * c / (2 ^ (d + 2) * (L' : ℝ) ^ d) := by
      rw [hr, div_pow, div_pow, mul_pow, pow_add]; field_simp; ring
    rw [this, div_le_iff₀ (by positivity)] at hreal
    linarith
  calc ‖v x₀‖ = m := rfl
    _ = (m ^ (d + 2)) ^ (((d + 2 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hm0 (by omega)).symm
    _ ≤ K ^ (((d + 2 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hm (by positivity)

/-- A Lipschitz, square integrable function on the plane is bounded. -/
theorem uniq_lip_L2_bounded {F : Type*} [NormedAddCommGroup F]
    (v : R2 → F) (L : NNReal) (hv : LipschitzWith L v) (h2 : MemLp v 2 volume) :
    ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C :=
  bounded_of_lipschitzWith_memLp_two volume 2 Real.pi_pos (fun x r hr ↦ by
    rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul (sq_nonneg r),
      ENNReal.ofReal_pow hr]) v L hv h2

/-- The partials of a `C`-Lipschitz function are at most `C`. -/
theorem uniq_transport_zero_aux2 (f : R2 → ℝ) (C : NNReal)
    (hf : LipschitzWith C f) (j : Fin 2)
    (x : R2) : |pd j f x| ≤ C := by
  have h := (ContinuousLinearMap.le_opNorm (fderiv ℝ f x) (e j)).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))
  rw [iteratedFDeriv_iterPartial_aux2, mul_one, Real.norm_eq_abs] at h
  exact h

/-- Integration by parts for a Lipschitz function against a compactly supported Lipschitz function.
-/
theorem uniq_transport_zero_aux3 (f g : R2 → ℝ) (C D : NNReal) (hf : LipschitzWith C f)
    (hg : LipschitzWith D g) (hcg : HasCompactSupport g) (j : Fin 2) :
    ∫ x, pd j f x * g x = - ∫ x, f x * pd j g x := by
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure R2)) hf hg hcg (e j)
  have h1 : ∫ x, lineDeriv ℝ f x (e j) * g x = ∫ x, pd j f x * g x := by
    refine integral_congr_ae ?_
    filter_upwards [hf.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have h2 : ∫ x, lineDeriv ℝ g x (-e j) * f x = - ∫ x, f x * pd j g x := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hg.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv, map_neg]
    change -(fderiv ℝ g x (e j)) * f x = -(f x * pd j g x)
    rw [pd]
    ring
  rw [← h1, hibp, h2]

/-- The product of two bounded Lipschitz functions is Lipschitz with constant `A D + B C`. -/
theorem lipschitzWith_mul_of_abs_le {n : ℕ} (f g : EuclideanSpace ℝ (Fin n) → ℝ) (C D : NNReal)
    (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hf : LipschitzWith C f) (hg : LipschitzWith D g) (hfb : ∀ x, |f x| ≤ A)
    (hgb : ∀ x, |g x| ≤ B) :
    LipschitzWith (A.toNNReal * D + B.toNNReal * C) (fun x ↦ f x * g x) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 := hf.dist_le_mul x y
  have h2 := hg.dist_le_mul x y
  rw [Real.dist_eq] at h1 h2 ⊢
  have key : f x * g x - f y * g y = f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [key]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  simp only [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal', max_eq_left hA, max_eq_left hB]
  nlinarith [mul_le_mul (hfb x) h2 (abs_nonneg _) hA, mul_le_mul (hgb y) h1 (abs_nonneg _) hB]

/-- Smooth compactly supported cutoffs on the plane: `χR n` equals one on the ball of radius
`n + 1`, is bounded by one, and its partial derivatives are at most `Mχ / (n + 1)`. -/
private theorem uniq_transport_zero_cutoff : ∃ (χR : ℕ → R2 → ℝ) (Mχ : ℝ),
    (∀ n, ContDiff ℝ ∞ (χR n)) ∧ (∀ n, HasCompactSupport (χR n)) ∧
    (∀ (n : ℕ) (x : R2), ‖x‖ ≤ (n : ℝ) + 1 → χR n x = 1) ∧ (∀ (n : ℕ) (x : R2), |χR n x| ≤ 1) ∧
    ∀ (n : ℕ) (x : R2) (j : Fin 2), |pd j (χR n) x| ≤ ((n : ℝ) + 1)⁻¹ * Mχ := by
  let χ : ContDiffBump (0 : R2) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨Mχ, hMχ⟩ : ∃ M, ∀ x, ‖fderiv ℝ (χ : R2 → ℝ) x‖ ≤ M :=
    (χ.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
      ((χ.contDiff (n := 1)).continuous_fderiv (by simp))
  have hn1 : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  set χR : ℕ → R2 → ℝ := fun n x ↦ χ (((n : ℝ) + 1)⁻¹ • x) with hχR_def
  have hχR_smooth : ∀ n, ContDiff ℝ ∞ (χR n) := fun n ↦
    (χ.contDiff (n := ⊤)).comp (contDiff_const_smul _)
  have hχR_supp : ∀ n, HasCompactSupport (χR n) := by
    intro n
    refine HasCompactSupport.intro (isCompact_closedBall (0 : R2) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [hχR_def]
    simp only
    apply χ.zero_of_le_dist
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hn1 n)]
    change (2 : ℝ) ≤ _
    rw [le_inv_mul_iff₀ (hn1 n)]
    linarith
  have hχR_one : ∀ (n : ℕ) (x : R2), ‖x‖ ≤ (n : ℝ) + 1 → χR n x = 1 := by
    intro n x hx
    rw [hχR_def]
    simp only
    apply χ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_inv, abs_of_pos (hn1 n)]
    change _ ≤ (1 : ℝ)
    rw [inv_mul_le_iff₀ (hn1 n)]
    linarith
  have hχR_bound : ∀ (n : ℕ) (x : R2), |χR n x| ≤ 1 := fun n x ↦ by
    rw [abs_of_nonneg χ.nonneg]
    exact χ.le_one
  have hχR_deriv : ∀ (n : ℕ) (x : R2) (j : Fin 2), pd j (χR n) x =
      ((n : ℝ) + 1)⁻¹ * pd j χ (((n : ℝ) + 1)⁻¹ • x) := by
    intro n x j
    have h1 : HasFDerivAt (((n : ℝ) + 1)⁻¹ • (id : R2 → R2))
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R2) x := (hasFDerivAt_id x).const_smul _
    have h2 : HasFDerivAt (χ : R2 → ℝ) (fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x)) (((n : ℝ) + 1)⁻¹ • x) :=
      ((χ.contDiff (n := 1)).differentiable (by simp) _).hasFDerivAt
    have h1' : HasFDerivAt (((n : ℝ) + 1)⁻¹ • (id : R2 → R2))
        (((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ R2) x := h1
    have hx1 : (((n : ℝ) + 1)⁻¹ • (id : R2 → R2)) x = ((n : ℝ) + 1)⁻¹ • x := rfl
    rw [← hx1] at h2
    have h := h2.comp x h1'
    have hfun : (χ : R2 → ℝ) ∘ (((n : ℝ) + 1)⁻¹ • (id : R2 → R2)) = χR n := by rfl
    rw [hfun] at h
    change fderiv ℝ (χR n) x (e j) = ((n : ℝ) + 1)⁻¹ * fderiv ℝ χ (((n : ℝ) + 1)⁻¹ • x) (e j)
    rw [h.fderiv]
    simp
  have hχR_dbound : ∀ (n : ℕ) (x : R2) (j : Fin 2), |pd j (χR n) x| ≤ ((n : ℝ) + 1)⁻¹ * Mχ := by
    intro n x j
    rw [hχR_deriv, abs_mul, abs_of_pos (inv_pos.2 (hn1 n))]
    gcongr
    have := (ContinuousLinearMap.le_opNorm (fderiv ℝ (χ : R2 → ℝ) (((n : ℝ) + 1)⁻¹ • x)) (e j))
    rw [iteratedFDeriv_iterPartial_aux2, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hMχ _)
  exact ⟨χR, Mχ, hχR_smooth, hχR_supp, hχR_one, hχR_bound, hχR_dbound⟩

/-- Transport does no work: `∫ (b · ∇v) v = 0` for a Lipschitz, square integrable, divergence free
`b` and a Lipschitz, square integrable `v`. -/
theorem uniq_transport_zero (b : R2 → R2) (v : R2 → ℝ) (Lb Lv : NNReal)
    (hb : LipschitzWith Lb b) (hv : LipschitzWith Lv v) (hb2 : MemLp b 2 volume)
    (hv2 : MemLp v 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R2), div2 b x = 0) :
    ∫ x, ((b x) 0 * pd 0 v x + (b x) 1 * pd 1 v x) * v x = 0 := by
  obtain ⟨Cv, hCv⟩ := uniq_lip_L2_bounded v Lv hv hv2
  obtain ⟨Cb, hCb⟩ := uniq_lip_L2_bounded b Lb hb hb2
  have hCv0 : 0 ≤ Cv := (norm_nonneg _).trans (hCv 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCv' : ∀ x, |v x| ≤ Cv := fun x ↦ by rw [← Real.norm_eq_abs]; exact hCv x
  have hbj : ∀ j : Fin 2, LipschitzWith (‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖₊ * Lb)
      (fun y ↦ (b y) j) :=
    fun j ↦ (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).lipschitzWith.comp hb
  have hbjb : ∀ (j : Fin 2) (x : R2), |(b x) j| ≤ Cb := fun j x ↦
    (abs_apply_le_norm (b x) j).trans (hCb x)
  have hbjn : ∀ (j : Fin 2) (x : R2), |(b x) j| ≤ ‖b x‖ := fun j x ↦
    abs_apply_le_norm (b x) j
  have hbjc : ∀ j : Fin 2, Continuous (fun y ↦ (b y) j) := fun j ↦ (hbj j).continuous
  set w : R2 → ℝ := fun x ↦ v x * v x / 2 with hw_def
  have hwb : ∀ x, |w x| ≤ Cv * Cv / 2 := fun x ↦ by
    rw [hw_def]
    simp only
    rw [abs_div, abs_mul, abs_two]
    gcongr
    · exact hCv' x
    · exact hCv' x
  have hwv : ∀ x, |w x| ≤ Cv / 2 * ‖v x‖ := fun x ↦ by
    rw [hw_def]
    simp only
    rw [abs_div, abs_mul, abs_two, Real.norm_eq_abs]
    nlinarith [hCv' x, abs_nonneg (v x)]
  have hw : LipschitzWith (NNReal.mk Cv hCv0 * Lv) w := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have h1 := hv.dist_le_mul x y
    rw [Real.dist_eq] at h1 ⊢
    have key : w x - w y = (v x + v y) / 2 * (v x - v y) := by rw [hw_def]; ring
    rw [key, abs_mul, abs_div, abs_two]
    simp only [NNReal.coe_mul, NNReal.coe_mk]
    have h3 : |v x + v y| / 2 ≤ Cv := by grind
    calc |v x + v y| / 2 * |v x - v y| ≤ Cv * (Lv * dist x y) :=
          mul_le_mul h3 h1 (abs_nonneg _) hCv0
      _ = Cv * Lv * dist x y := by ring
  have hwd : ∀ᵐ x ∂(volume : Measure R2), ∀ j : Fin 2, pd j w x = v x * pd j v x := by
    filter_upwards [hv.ae_differentiableAt_of_real] with x hx
    intro j
    have h := (hx.hasFDerivAt.mul hx.hasFDerivAt).const_smul (2⁻¹ : ℝ)
    have hfun : ((2⁻¹ : ℝ) • (v * v)) = w := by
      funext y
      rw [hw_def]
      simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [hfun] at h
    change fderiv ℝ w x (e j) = v x * fderiv ℝ v x (e j)
    rw [h.fderiv]
    simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hbv : Integrable (fun x ↦ ‖b x‖ * ‖v x‖) volume := hb2.norm.integrable_mul hv2.norm
  set I : R2 → ℝ := fun x ↦ ((b x) 0 * pd 0 v x + (b x) 1 * pd 1 v x) * v x with hI_def
  have hpm : ∀ (g : R2 → ℝ) (j : Fin 2), Measurable (pd j g) := fun g j ↦
    measurable_fderiv_apply_const ℝ g (e j)
  have hImeas : AEStronglyMeasurable I volume :=
    ((((hbjc 0).measurable.mul (hpm v 0)).add ((hbjc 1).measurable.mul (hpm v 1))).mul
      hv.continuous.measurable).aestronglyMeasurable
  have hIbound : ∀ x, ‖I x‖ ≤ (2 * Lv) * (‖b x‖ * ‖v x‖) := by
    intro x
    have h0 := uniq_transport_zero_aux2 v Lv hv 0 x
    have h1 := uniq_transport_zero_aux2 v Lv hv 1 x
    have hb0 := hbjn 0 x
    have hb1 := hbjn 1 x
    rw [Real.norm_eq_abs, hI_def]
    simp only
    rw [abs_mul, ← Real.norm_eq_abs (v x)]
    have hs : |(b x) 0 * pd 0 v x + (b x) 1 * pd 1 v x| ≤ 2 * Lv * ‖b x‖ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg ((b x) 0), abs_nonneg ((b x) 1), abs_nonneg (pd 0 v x),
          abs_nonneg (pd 1 v x),
        norm_nonneg (b x)]
    calc |(b x) 0 * pd 0 v x + (b x) 1 * pd 1 v x| * ‖v x‖ ≤ (2 * Lv * ‖b x‖) * ‖v x‖ := by
          gcongr
      _ = 2 * Lv * (‖b x‖ * ‖v x‖) := by ring
  have hIint : Integrable I volume :=
    Integrable.mono' (hbv.const_mul (2 * Lv)) hImeas (Eventually.of_forall hIbound)
  obtain ⟨χR, Mχ, hχR_smooth, hχR_supp, hχR_one, hχR_bound, hχR_dbound⟩ :=
    uniq_transport_zero_cutoff
  have hχR_lip : ∀ n, ∃ K, LipschitzWith K (χR n) := fun n ↦
    (hχR_smooth n).lipschitzWith_of_hasCompactSupport (hχR_supp n) (by simp)
  have hA : Tendsto (fun n ↦ ∫ x, χR n x * I x) atTop (𝓝 (∫ x, I x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖I x‖) (fun n ↦ ?_) hIint.norm
      (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
    · exact (hχR_smooth n).continuous.aestronglyMeasurable.mul hImeas
    · rw [norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs]
      exact hχR_bound n x
    · apply tendsto_atTop_of_eventually_const (i₀ := ⌈‖x‖⌉₊)
      intro n hn
      rw [hχR_one n x ?_, one_mul]
      have h1 : ‖x‖ ≤ (⌈‖x‖⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈‖x‖⌉₊ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have hB : ∀ n, ∫ x, χR n x * I x =
      - ∫ x, w x * (pd 0 (χR n) x * (b x) 0 + pd 1 (χR n) x * (b x) 1) := by
    intro n
    obtain ⟨Kχ, hKχ⟩ := hχR_lip n
    have hg : ∀ j : Fin 2, LipschitzWith
        ((1 : ℝ).toNNReal * (‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖₊ * Lb) +
        Cb.toNNReal * Kχ) (fun x ↦ χR n x * (b x) j) :=
      fun j ↦ lipschitzWith_mul_of_abs_le _ _ Kχ _ 1 Cb zero_le_one hCb0 hKχ (hbj j)
        (hχR_bound n) (hbjb j)
    have hgc : ∀ j : Fin 2, HasCompactSupport (fun x ↦ χR n x * (b x) j) := fun j ↦
      (hχR_supp n).mul_right
    have hi : ∫ x, χR n x * I x =
        ∫ x, (pd 0 w x * (χR n x * (b x) 0) + pd 1 w x * (χR n x * (b x) 1)) := by
      refine integral_congr_ae ?_
      filter_upwards [hwd] with x hx
      rw [hx 0, hx 1, hI_def]
      simp only
      ring
    have hii : ∀ j : Fin 2, Integrable (fun x ↦ pd j w x * (χR n x * (b x) j)) volume := by
      intro j
      refine Integrable.bdd_mul (c := ((NNReal.mk Cv hCv0 * Lv : NNReal) : ℝ)) ?_
        (hpm w j).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
      · exact ((hχR_smooth n).continuous.mul (hbjc j)).integrable_of_hasCompactSupport (hgc j)
      · rw [Real.norm_eq_abs]
        exact uniq_transport_zero_aux2 w _ hw j x
    rw [hi, integral_add (hii 0) (hii 1), uniq_transport_zero_aux3 w _ _ _ hw (hg 0) (hgc 0) 0,
      uniq_transport_zero_aux3 w _ _ _ hw (hg 1) (hgc 1) 1]
    have hiii : ∀ j : Fin 2, Integrable (fun x ↦
        w x * pd j (fun y ↦ χR n y * (b y) j) x) volume := by
      intro j
      have hcs : HasCompactSupport (pd j (fun y ↦ χR n y * (b y) j)) :=
        (hgc j).fderiv_apply (𝕜 := ℝ) (e j)
      have hint : Integrable (pd j (fun y ↦ χR n y * (b y) j)) volume := by
        rw [← integrableOn_iff_integrable_of_support_subset (subset_tsupport _)]
        refine Measure.integrableOn_of_bounded (hcs.measure_lt_top).ne
            (hpm _ j).aestronglyMeasurable
          (M := (((1 : ℝ).toNNReal * (‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖₊ * Lb) +
            Cb.toNNReal * Kχ : NNReal) : ℝ))
          (Eventually.of_forall fun x ↦ ?_)
        rw [Real.norm_eq_abs]
        exact uniq_transport_zero_aux2 _ _ (hg j) j x
      have hwm : AEStronglyMeasurable w volume :=
        ((hv.continuous.mul hv.continuous).div_const 2).aestronglyMeasurable
      exact hint.bdd_mul (c := Cv * Cv / 2) hwm (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact hwb x)
    rw [← neg_add, ← integral_add (hiii 0) (hiii 1)]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hb.ae_differentiableAt (μ := (volume : Measure R2)), hdiv] with x hx hdx
    have hdj : ∀ j : Fin 2, DifferentiableAt ℝ (fun y ↦ (b y) j) x := fun j ↦
      (EuclideanSpace.proj j : R2 →L[ℝ] ℝ).differentiableAt.comp x hx
    have hprod : ∀ j : Fin 2, pd j (fun y ↦ χR n y * (b y) j) x =
        pd j (χR n) x * (b x) j + χR n x * pd j (fun y ↦ (b y) j) x := by
      intro j
      change fderiv ℝ (fun y ↦ χR n y * (b y) j) x (e j) = _
      rw [fderiv_fun_mul ((hχR_smooth n).differentiable (by simp) x) (hdj j)]
      simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, pd]
      ring
    rw [hprod 0, hprod 1]
    have hd0 : pd 0 (fun y ↦ (b y) 0) x + pd 1 (fun y ↦ (b y) 1) x = 0 := hdx
    linear_combination (w x * χR n x) * hd0
  have hC : ∀ n, |∫ x, w x * (pd 0 (χR n) x * (b x) 0 + pd 1 (χR n) x * (b x) 1)| ≤
      ((n : ℝ) + 1)⁻¹ * (Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖) := by
    intro n
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hbv.const_mul (((n : ℝ) + 1)⁻¹ * (Mχ * Cv)))
      (Eventually.of_forall fun x ↦ ?_)).trans (le_of_eq ?_)
    · have hwx := hwv x
      have h0 := hχR_dbound n x 0
      have h1 := hχR_dbound n x 1
      have hb0 := hbjn 0 x
      have hb1 := hbjn 1 x
      rw [Real.norm_eq_abs, abs_mul]
      have hs : |pd 0 (χR n) x * (b x) 0 + pd 1 (χR n) x * (b x) 1| ≤
          2 * (((n : ℝ) + 1)⁻¹ * Mχ) * ‖b x‖ := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        nlinarith [abs_nonneg (pd 0 (χR n) x), abs_nonneg (pd 1 (χR n) x), abs_nonneg ((b x) 0),
          abs_nonneg ((b x) 1), norm_nonneg (b x)]
      calc |w x| * |pd 0 (χR n) x * (b x) 0 + pd 1 (χR n) x * (b x) 1|
          ≤ (Cv / 2 * ‖v x‖) * (2 * (((n : ℝ) + 1)⁻¹ * Mχ) * ‖b x‖) :=
            mul_le_mul hwx hs (abs_nonneg _) (by positivity)
        _ = ((n : ℝ) + 1)⁻¹ * (Mχ * Cv) * (‖b x‖ * ‖v x‖) := by ring
    · rw [integral_const_mul]
      ring
  have hlim0 : Tendsto (fun n : ℕ ↦ ∫ x, χR n x * I x) atTop (𝓝 0) := by
    have hB' : (fun n : ℕ ↦ ∫ x, χR n x * I x) =
        fun n ↦ -∫ x, w x * (pd 0 (χR n) x * (b x) 0 + pd 1 (χR n) x * (b x) 1) := funext hB
    rw [hB']
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa only [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * (Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖))
        atTop (𝓝 0) := by
      simpa using h1.mul_const (Mχ * Cv * ∫ x, ‖b x‖ * ‖v x‖)
    exact squeeze_zero_norm (fun n ↦ by rw [norm_neg, Real.norm_eq_abs]; exact hC n) h2
  exact tendsto_nhds_unique hA hlim0

/-- A test function supported in `(0, T)` and its derivative vanish outside it. -/
theorem eq_zero_and_deriv_eq_zero_of_tsupport_subset (η : ℝ → ℝ) (T : ℝ)
    (hη : tsupport η ⊆ Ioo 0 T) (t : ℝ) (ht : t ∉ Ioo 0 T) : η t = 0 ∧ deriv η t = 0 := by
  have h1 : t ∉ tsupport η := fun h ↦ ht (hη h)
  refine ⟨image_eq_zero_of_notMem_tsupport h1, ?_⟩
  have h2 : t ∉ Function.support (deriv η) := fun h ↦ h1 (support_deriv_subset h)
  exact Function.notMem_support.1 h2

/-- A Lipschitz `a` whose weak derivative is `-b` with `b` integrable satisfies
`a s₂ - a s₁ = -∫_{s₁}^{s₂} b`. -/
theorem uniq_weak_deriv_1d (a b : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (K : NNReal)
    (ha : LipschitzOnWith K a (Icc 0 T)) (hb : IntegrableOn b (Icc 0 T) volume)
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∫ t, deriv η t * a t = ∫ t, η t * b t) :
    ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, a s₂ - a s₁ = -∫ t in s₁..s₂, b t := by
  have hac : AbsolutelyContinuousOnInterval a 0 T := by
    refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K) ?_
    rwa [Set.uIcc_of_le hT.le]
  have hda : IntervalIntegrable (deriv a) volume 0 T := hac.intervalIntegrable_deriv
  have hdaI : IntegrableOn (deriv a) (Icc 0 T) volume := by
    have := hda.1
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact this
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ∈ Ioo 0 T → (deriv a t + b t) = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ ?_
    · exact ((hdaI.add hb).mono_set Ioo_subset_Icc_self).locallyIntegrableOn
    · intro g hg hgc hgs
      simp only [smul_eq_mul, mul_add]
      have hgz := eq_zero_and_deriv_eq_zero_of_tsupport_subset g T hgs
      obtain ⟨D, hD⟩ := hg.lipschitzWith_of_hasCompactSupport hgc (by simp)
      have hgac : AbsolutelyContinuousOnInterval g 0 T :=
        (hD.lipschitzOnWith (s := uIcc 0 T)).absolutelyContinuousOnInterval
      have hg0 : g 0 = 0 := (hgz 0 (fun h ↦ lt_irrefl _ h.1)).1
      have hgT : g T = 0 := (hgz T (fun h ↦ lt_irrefl _ h.2)).1
      have hrestr : ∀ f : ℝ → ℝ, (∀ t, t ∉ Ioo 0 T → f t = 0) →
          ∫ t, f t = ∫ t in (0 : ℝ)..T, f t := by
        intro f hf
        rw [intervalIntegral.integral_of_le hT.le, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        by_cases ht : t ∈ Ioc 0 T
        · rw [indicator_of_mem ht]
        · rw [indicator_of_notMem ht]
          exact hf t fun h ↦ ht ⟨h.1, h.2.le⟩
      have hw := hweak g hg hgc hgs
      rw [hrestr _ (fun t ht ↦ by rw [(hgz t ht).2, zero_mul]),
        hrestr _ (fun t ht ↦ by rw [(hgz t ht).1, zero_mul])] at hw
      have hibp := hac.integral_mul_deriv_eq_deriv_mul hgac
      rw [hg0, hgT, mul_zero, mul_zero, sub_zero, zero_sub] at hibp
      have hI1 : IntervalIntegrable (fun t ↦ g t * deriv a t) volume 0 T :=
        hda.continuousOn_mul hg.continuous.continuousOn
      have hI2 : IntervalIntegrable (fun t ↦ g t * b t) volume 0 T := by
        have hbI : IntervalIntegrable b volume 0 T := by
          refine (hb.mono_set ?_).intervalIntegrable
          rw [Set.uIcc_of_le hT.le]
        exact hbI.continuousOn_mul hg.continuous.continuousOn
      rw [hrestr _ (fun t ht ↦ by rw [(hgz t ht).1, zero_mul, zero_mul, add_zero]),
        intervalIntegral.integral_add hI1 hI2, ← hw]
      have : ∫ t in (0 : ℝ)..T, deriv g t * a t = ∫ t in (0 : ℝ)..T, a t * deriv g t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [this, hibp]
      have : ∫ t in (0 : ℝ)..T, g t * deriv a t = ∫ t in (0 : ℝ)..T, deriv a t * g t :=
        intervalIntegral.integral_congr fun t _ ↦ mul_comm _ _
      rw [this]
      ring
  have key : ∀ s₁ s₂ : ℝ, s₁ ∈ Icc 0 T → s₂ ∈ Icc 0 T → s₁ ≤ s₂ →
      a s₂ - a s₁ = -∫ t in s₁..s₂, b t := by
    intro s₁ s₂ h1 h2 hle
    have hsub : uIcc s₁ s₂ ⊆ uIcc 0 T := by
      rw [Set.uIcc_of_le hle, Set.uIcc_of_le hT.le]
      exact Icc_subset_Icc h1.1 h2.2
    have hac' := hac.mono hsub
    rw [← hac'.integral_deriv_eq_sub, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hT' : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ T := by
      have : ({T} : Set ℝ)ᶜ ∈ ae (volume : Measure ℝ) := compl_mem_ae_iff.2 (measure_singleton T)
      filter_upwards [this] with t ht
      exact ht
    filter_upwards [hae, hT'] with t ht htT hmem
    rw [Set.uIoc_of_le hle] at hmem
    have htI : t ∈ Ioo 0 T := ⟨h1.1.trans_lt hmem.1, lt_of_le_of_ne (hmem.2.trans h2.2) htT⟩
    linarith [ht htI]
  intro s₁ h1 s₂ h2
  rcases le_total s₁ s₂ with hle | hle
  · exact key s₁ s₂ h1 h2 hle
  · have := key s₂ s₁ h2 h1 hle
    rw [intervalIntegral.integral_symm, neg_neg]
    linarith

/-- Gronwall with zero start: a continuous `y` with `y s ≤ K ∫_0^s y` is at most `0`. -/
theorem uniq_gronwall (y : ℝ → ℝ) (K T : ℝ) (hK : 0 ≤ K) (hy : ContinuousOn y (Icc 0 T))
    (h : ∀ s ∈ Icc 0 T, y s ≤ K * ∫ τ in (0 : ℝ)..s, y τ) : ∀ s ∈ Icc 0 T, y s ≤ 0 := by
  intro s hs
  simpa using PDE.Analysis.Evolution.le_mul_exp_of_le_const_add_mul_intervalIntegral (δ := 0)
    hy hK (fun t ht ↦ by simpa using h t ht) s hs

/-- A square integrable field orthogonal to every rotated gradient is fixed by `lerayQ`. -/
theorem uniq_lerayQ_eq_self (W : R2 → R2) (hW : MemLp W 2 volume)
    (h : ∀ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, ((W x) 0 * (perpGrad ψ x) 0 + (W x) 1 * (perpGrad ψ x) 1) = 0) :
    lerayQ (toL2Vec W) = toL2Vec W := by
  have hmem : toL2Vec W ∈ curlFreeL2 := by
    have horth : (Submodule.span ℝ {toL2Vec W}) ⟂ perpGradTests := by
      refine Submodule.isOrtho_span.2 ?_
      rintro u hu v ⟨ψ, hψ, hcψ, rfl⟩
      rw [Set.mem_singleton_iff] at hu
      subst hu
      rw [lerayQ_ker_auxInner2 _ _ hW (lerayQ_ker_auxPerpMem ψ hψ hcψ).2.2]
      exact h ψ hψ hcψ
    exact horth.le (Submodule.mem_span_singleton_self _)
  have hP : curlFreeL2.orthogonalProjectionOnto (toL2Vec W) = ⟨toL2Vec W, hmem⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨toL2Vec W, hmem⟩ : curlFreeL2)
  simp only [lerayQ, ContinuousLinearMap.coe_comp, Function.comp_apply,
      Submodule.subtypeL_apply, hP]

/-- A coordinate of a Lipschitz vector field is Lipschitz. -/
theorem lipschitzWith_coord {n : ℕ} (V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (K : NNReal) (hV : LipschitzWith K V) (j : Fin n) :
    LipschitzWith (‖(EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)‖₊ * K)
    (fun y ↦ (V y) j) :=
  (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).lipschitzWith.comp hV

/-- Integration by parts for a coordinate of a Lipschitz field against a test function. -/
private theorem uniq_mem_divFreeL2_aux2 (V : R2 → R2) (K : NNReal) (hV : LipschitzWith K V)
    (φ : R2 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 2) :
    ∫ x, pd j φ x * (V x) j = - ∫ x, pd j (fun y ↦ (V y) j) x * φ x := by
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hVj := lipschitzWith_coord V K hV j
  have hibp := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure R2)) hVj hD hc (e j)
  have hlφ : ∀ x, lineDeriv ℝ φ x (-e j) = - pd j φ x := fun x ↦ by
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, map_neg]
    rfl
  have hlV : ∀ᵐ x ∂(volume : Measure R2),
      lineDeriv ℝ (fun y ↦ (V y) j) x (e j) = pd j (fun y ↦ (V y) j) x := by
    filter_upwards [hVj.ae_differentiableAt_of_real] with x hx
    rw [hx.lineDeriv_eq_fderiv]
    rfl
  have h1 : ∫ x, lineDeriv ℝ (fun y ↦ (V y) j) x (e j) * φ x = ∫ x,
      pd j (fun y ↦ (V y) j) x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hlV] with x hx
    rw [hx]
  have h2 : ∫ x, lineDeriv ℝ φ x (-e j) * (V x) j = - ∫ x, pd j φ x * (V x) j := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [hlφ, neg_mul]
  rw [h1, h2] at hibp
  linarith

/-- A Lipschitz, square integrable field that is divergence free almost everywhere lies in
`divFreeL2`. -/
theorem uniq_mem_divFreeL2 (V : R2 → R2) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R2), div2 V x = 0) :
    toL2Vec V ∈ divFreeL2 := by
  have hint : ∀ (φ : R2 → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → ∀ j : Fin 2,
      Integrable (fun x ↦ pd j (fun y ↦ (V y) j) x * φ x) volume := by
    intro φ hφ hc j
    have hVj := lipschitzWith_coord V K hV j
    refine Integrable.bdd_mul
      (c := ((‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖₊ * K : NNReal) : ℝ) * ‖e j‖)
      (hφ.continuous.integrable_of_hasCompactSupport hc)
      (measurable_fderiv_apply_const ℝ (fun y ↦ (V y) j) (e j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    exact (ContinuousLinearMap.le_opNorm (fderiv ℝ (fun y ↦ (V y) j) x) (e j)).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hVj) (norm_nonneg _))
  have horth : gradTests ⟂ Submodule.span ℝ {toL2Vec V} := by
    refine Submodule.isOrtho_span.2 ?_
    rintro u ⟨φ, hφ, hcφ, rfl⟩ v hv
    rw [Set.mem_singleton_iff] at hv
    subst hv
    rw [lerayQ_ker_auxInner2 _ _ (lerayQ_ker_auxGradMem φ hφ hcφ).2.2 hV2]
    have hs : ∀ x, ((pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) 0 * (V x) 0 +
        ((pd 0 φ x) • e 0 + (pd 1 φ x) • e 1) 1 * (V x) 1 =
        pd 0 φ x * (V x) 0 + pd 1 φ x * (V x) 1 := fun x ↦ by simp [e]
    simp_rw [hs]
    have hi0 : Integrable (fun x ↦ pd 0 φ x * (V x) 0) volume :=
      ((contDiff_top_partialDeriv (i := 0) hφ).continuous.mul
        ((EuclideanSpace.proj (0 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp hV.continuous))
        |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ 0).mul_right)
    have hi1 : Integrable (fun x ↦ pd 1 φ x * (V x) 1) volume :=
      ((contDiff_top_partialDeriv (i := 1) hφ).continuous.mul
        ((EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).continuous.comp hV.continuous))
        |>.integrable_of_hasCompactSupport ((HasCompactSupport.partialDeriv hcφ 1).mul_right)
    rw [integral_add hi0 hi1, uniq_mem_divFreeL2_aux2 V K hV φ hφ hcφ 0,
      uniq_mem_divFreeL2_aux2 V K hV φ hφ hcφ 1, ← neg_add,
        ← integral_add (hint φ hφ hcφ 0) (hint φ hφ hcφ 1),
      neg_eq_zero]
    have hae : (fun x ↦ pd 0 (fun y ↦ (V y) 0) x * φ x + pd 1 (fun y ↦ (V y) 1) x * φ x) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hdiv] with x hx
      have : div2 V x * φ x = 0 := by rw [hx, zero_mul]
      simpa [div2, add_mul] using this
    rw [integral_congr_ae hae, integral_zero]
  exact horth.symm.le (Submodule.mem_span_singleton_self _)

/-- The `L^2` norm as a lower integral. -/
private theorem uniq_minkowski_L2_sq_aux {α : Type*} [MeasurableSpace α] {E : Type*}
    [NormedAddCommGroup E]
    (f : α → E) (μ : Measure α) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ = (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf, ENNReal.toReal_ofNat]

/-- The square of the `L^2` norm as a lower integral. -/
private theorem uniq_minkowski_L2_sq_aux' {α : Type*} [MeasurableSpace α] {E : Type*}
    [NormedAddCommGroup E]
    (f : α → E) (μ : Measure α) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  rw [uniq_minkowski_L2_sq_aux f μ hf, ← ENNReal.rpow_mul]; norm_num

/-- Cauchy–Schwarz in time: `‖∫_a^b f‖^2 ≤ (b - a) ∫_a^b ‖f‖^2`. -/
private theorem uniq_minkowski_L2_cs_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
   
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (f : ℝ → E) (hf : Measurable f) (a b : ℝ) :
    ‖∫ τ in Ioc a b, f τ‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b,
      ‖f τ‖ₑ ^ (2 : ℝ) := by
  set μ := (volume : Measure ℝ).restrict (Ioc a b) with hμdef
  have h1 : ‖∫ τ, f τ ∂μ‖ₑ ≤ eLpNorm f 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact eNorm_integral_le_lintegral_eNorm f
  have hμ : μ Set.univ = ENNReal.ofReal (b - a) := by cas
  have h2 : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ) := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (μ := μ) (f := f)
      (by norm_num) hf.aestronglyMeasurable
    rw [hμ, ENNReal.toReal_one, ENNReal.toReal_ofNat] at h
    convert h using 2; norm_num
  calc ‖∫ τ, f τ ∂μ‖ₑ ^ (2 : ℝ) ≤
        (eLpNorm f 2 μ * ENNReal.ofReal (b - a) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)
    _ = ENNReal.ofReal (b - a) * ∫⁻ τ, ‖f τ‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
          uniq_minkowski_L2_sq_aux' f μ hf.aestronglyMeasurable, mul_comm]
        norm_num

/-- Minkowski for time integrals: if each `F τ` is in `L^2` with norm at most `G`, the time integral
is in `L^2` with norm at most `G (b - a)`. -/
theorem uniq_minkowski_L2 {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : ℝ → EuclideanSpace ℝ (Fin n) → E) (a b G : ℝ) (hab : a ≤ b) (hG : 0 ≤ G)
    (hF : Measurable (Function.uncurry F))
    (h2 : ∀ τ ∈ Icc a b, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G) :
    MemLp (fun x ↦ ∫ τ in a..b, F τ x) 2 volume ∧
      (eLpNorm (fun x ↦ ∫ τ in a..b, F τ x) 2 volume).toReal ≤ G * (b - a) := by
  have hint : ∀ x, ∫ τ in a..b, F τ x = ∫ τ in Ioc a b, F τ x :=
    fun x ↦ intervalIntegral.integral_of_le hab
  simp_rw [hint]
  set g : EuclideanSpace ℝ (Fin n) → E := fun x ↦ ∫ τ in Ioc a b, F τ x
  have hFx : ∀ x, Measurable fun τ ↦ F τ x := fun x ↦ hF.comp measurable_prodMk_right
  have hgm : AEStronglyMeasurable g volume :=
    (MeasureTheory.StronglyMeasurable.integral_prod_left (μ := volume.restrict (Ioc a b))
      hF.stronglyMeasurable).aestronglyMeasurable
  have hpt : ∀ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) :=
    fun x ↦ uniq_minkowski_L2_cs_aux (fun τ ↦ F τ x) (hFx x) a b
  have hin : ∀ τ ∈ Ioc a b, ∫⁻ x, ‖F τ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal G ^ (2 : ℝ) := by
    intro τ hτ
    obtain ⟨hm, hle⟩ := h2 τ (Ioc_subset_Icc_self hτ)
    rw [← uniq_minkowski_L2_sq_aux' _ _ hm.aestronglyMeasurable]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
    exact ENNReal.ofReal_le_ofReal hle
  have hswap : ∫⁻ x, ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) = ∫⁻ τ in Ioc a b, ∫⁻ x,
      ‖F τ x‖ₑ ^ (2 : ℝ) :=
    lintegral_lintegral_swap ((hF.comp measurable_swap).eNorm.pow_const _).aemeasurable
  have htot : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal ((b - a) * G) ^ (2 : ℝ) := by
    calc ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ x, ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) := lintegral_mono hpt
      _ = ENNReal.ofReal (b - a) * ∫⁻ τ in Ioc a b, ∫⁻ x, ‖F τ x‖ₑ ^ (2 : ℝ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
      _ ≤ ENNReal.ofReal (b - a) * ∫⁻ _ in Ioc a b, ENNReal.ofReal G ^ (2 : ℝ) :=
          mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc hin) _
      _ = ENNReal.ofReal ((b - a) * G) ^ (2 : ℝ) := by cas
  have hnorm : eLpNorm g 2 volume ≤ ENNReal.ofReal ((b - a) * G) := by
    rw [uniq_minkowski_L2_sq_aux _ _ hgm]
    calc (∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          (ENNReal.ofReal ((b - a) * G) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow htot (by norm_num)
      _ = ENNReal.ofReal ((b - a) * G) := by rw [← ENNReal.rpow_mul]; norm_num
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
    (hnorm.trans_lt ENNReal.ofReal_lt_top), ?_⟩
  calc (eLpNorm g 2 volume).toReal ≤ (ENNReal.ofReal ((b - a) * G)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    _ = G * (b - a) := by rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith) hG)]; ring

/-- `|⟨x, y⟩| ≤ ‖x‖ ‖y‖` in extended norms. -/
private theorem uniq_fubini_pairing_enorm_aux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (x y : E) : ‖inner ℝ x y‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  simp only [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm x y)

/-- Fubini for the pairing of a time integral with an `L^2` field. -/
theorem uniq_fubini_pairing {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : ℝ → EuclideanSpace ℝ (Fin n) → E) (V : EuclideanSpace ℝ (Fin n) → E) (a b G : ℝ)
    (hab : a ≤ b)
    (hF : Measurable (Function.uncurry F))
    (h2 : ∀ τ ∈ Icc a b, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G)
    (hV : MemLp V 2 volume) :
    ∫ x, inner ℝ (∫ τ in a..b, F τ x) (V x) = ∫ τ in a..b, ∫ x, inner ℝ (F τ x) (V x) := by
  simp_rw [intervalIntegral.integral_of_le hab]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  have hFx : ∀ x, Measurable fun τ ↦ F τ x := fun x ↦ hF.comp measurable_prodMk_right
  have hFτ : ∀ τ, Measurable (F τ) := fun τ ↦ hF.comp measurable_prodMk_left
  have hin : ∀ τ ∈ Ioc a b, ∫⁻ x, ‖F τ x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal G ^ (2 : ℝ) := by
    intro τ hτ
    obtain ⟨hm, hle⟩ := h2 τ (Ioc_subset_Icc_self hτ)
    have h := ENNReal.rpow_le_rpow (z := (2 : ℝ))
      ((ENNReal.ofReal_toReal hm.eLpNorm_ne_top).symm.trans_le (ENNReal.ofReal_le_ofReal hle))
      (by norm_num)
    rwa [uniq_minkowski_L2_sq_aux _ _ hm.aestronglyMeasurable, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at h
  have hswap : ∫⁻ x, ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) = ∫⁻ τ in Ioc a b, ∫⁻ x,
      ‖F τ x‖ₑ ^ (2 : ℝ) :=
    lintegral_lintegral_swap ((hF.comp measurable_swap).eNorm.pow_const _).aemeasurable
  have hfin : ∫⁻ x, ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) ≠ ⊤ := by
    rw [hswap]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioc hin)
    rw [setLIntegral_const, Real.volume_Ioc]
    exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top
  have hae : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      Integrable (fun τ ↦ F τ x) (volume.restrict (Ioc a b)) := by
    have hmeas : Measurable fun x ↦ ∫⁻ τ in Ioc a b, ‖F τ x‖ₑ ^ (2 : ℝ) :=
      (hF.eNorm.pow_const _).lintegral_prod_left'
    filter_upwards [ae_lt_top hmeas hfin] with x hx
    refine MemLp.integrable (q := 2) (by norm_num)
      ((memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 ?_)
    rw [uniq_minkowski_L2_sq_aux _ _ (hFx x).aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne
  have hpt : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      inner ℝ (∫ τ in Ioc a b, F τ x) (V x) = ∫ τ in Ioc a b, inner ℝ (F τ x) (V x) := by
    filter_upwards [hae] with x hx
    rw [real_inner_comm, ← integral_inner hx (V x)]
    exact integral_congr_ae (Eventually.of_forall fun τ ↦ real_inner_comm _ _)
  rw [integral_congr_ae hpt]
  have hH : ∀ τ ∈ Ioc a b, ∫⁻ x, ‖F τ x‖ₑ * ‖V x‖ₑ ≤ ENNReal.ofReal G * eLpNorm V 2 volume := by
    intro τ hτ
    obtain ⟨hm, hle⟩ := h2 τ (Ioc_subset_Icc_self hτ)
    calc ∫⁻ x, ‖F τ x‖ₑ * ‖V x‖ₑ
        ≤ (∫⁻ x, ‖F τ x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ x, ‖V x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
            (hFτ τ).eNorm.aemeasurable hV.aestronglyMeasurable.eNorm
      _ = eLpNorm (F τ) 2 volume * eLpNorm V 2 volume := by
          rw [← uniq_minkowski_L2_sq_aux _ _ (hFτ τ).aestronglyMeasurable,
            ← uniq_minkowski_L2_sq_aux _ _ hV.aestronglyMeasurable]
      _ ≤ ENNReal.ofReal G * eLpNorm V 2 volume := by
          gcongr
          rw [← ENNReal.ofReal_toReal hm.eLpNorm_ne_top]
          exact ENNReal.ofReal_le_ofReal hle
  have hprod : Integrable (Function.uncurry fun x τ ↦ inner ℝ (F τ x) (V x))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Ioc a b))) := by
    refine ⟨(hF.comp measurable_swap).aestronglyMeasurable.inner
      (hV.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst), ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    calc ∫⁻ p, ‖Function.uncurry (fun x τ ↦ inner ℝ (F τ x) (V x)) p‖ₑ
          ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Ioc a b)))
        ≤ ∫⁻ p, ‖F p.2 p.1‖ₑ * ‖V p.1‖ₑ
            ∂((volume : Measure (EuclideanSpace ℝ (Fin n))).prod (volume.restrict (Ioc a b))) :=
          lintegral_mono fun p ↦ uniq_fubini_pairing_enorm_aux _ _
      _ = ∫⁻ τ in Ioc a b, ∫⁻ x, ‖F τ x‖ₑ * ‖V x‖ₑ :=
          lintegral_prod_symm _ ((hF.comp measurable_swap).eNorm.aemeasurable.mul
            (hV.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst).eNorm)
      _ ≤ ∫⁻ _ in Ioc a b, ENNReal.ofReal G * eLpNorm V 2 volume :=
        setLIntegral_mono' measurableSet_Ioc hH
      _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV.eLpNorm_lt_top)
            ENNReal.ofReal_lt_top
  exact integral_integral_swap hprod

/-- A map locally Lipschitz on `[0, T'] × ℝⁿ` is locally Lipschitz in space at each time. -/
theorem locallyLipschitz_slice {n : ℕ} {F : Type*} [PseudoEMetricSpace F]
    (f : ℝ × EuclideanSpace ℝ (Fin n) → F) (T' : ℝ)
    (hf : LocallyLipschitzOn (Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) f) (t : ℝ)
    (ht : t ∈ Icc 0 T') :
    LocallyLipschitz (fun x : EuclideanSpace ℝ (Fin n) ↦ f (t, x)) := by
  intro x
  obtain ⟨K, V, hV, hK⟩ :=
    hf (⟨ht, mem_univ x⟩ : (t, x) ∈ Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n))))
  obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.1 hV
  refine ⟨K, (fun y : EuclideanSpace ℝ (Fin n) ↦ (t, y)) ⁻¹' O, ?_, ?_⟩
  · exact (hO.preimage (Continuous.prodMk_right t)).mem_nhds hxO
  · intro y hy y' hy'
    have h1 : (t, y) ∈ V := hOV ⟨hy, ht, mem_univ y⟩
    have h2 : (t, y') ∈ V := hOV ⟨hy', ht, mem_univ y'⟩
    have := hK h1 h2
    simpa [Prod.edist_eq] using this

/-- A locally Lipschitz function on `[0, T'] × ℝ^2` is locally Lipschitz in space at each time. -/
theorem uniqueness_lipschitz_auxSlice {F : Type*} [PseudoEMetricSpace F] (f : ℝ × R2 → F) (T' : ℝ)
    (hf : LocallyLipschitzOn (Icc 0 T' ×ˢ (univ : Set R2)) f) (t : ℝ) (ht : t ∈ Icc 0 T') :
    LocallyLipschitz (fun x : R2 ↦ f (t, x)) :=
  locallyLipschitz_slice f T' hf t ht

/-- A locally Lipschitz function on `[0, T'] × ℝ^n` is uniformly Lipschitz in time on compact sets.
-/
theorem exists_time_lipschitz_of_isCompact {n : ℕ} {F : Type*} [PseudoMetricSpace F]
    (f : ℝ × EuclideanSpace ℝ (Fin n) → F) (T' : ℝ)
    (hf : LocallyLipschitzOn (Icc 0 T' ×ˢ (univ : Set (EuclideanSpace ℝ (Fin n)))) f)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompact K) :
    ∃ L : NNReal, ∀ x ∈ K, ∀ t ∈ Icc 0 T', ∀ t' ∈ Icc 0 T',
      dist (f (t, x)) (f (t', x)) ≤ L * dist t t' := by
  obtain ⟨L, hL⟩ :=
    (hf.mono (Set.prod_mono le_rfl (subset_univ K))).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod hK)
  refine ⟨L, fun x hx t ht t' ht' ↦ ?_⟩
  have := hL.dist_le_mul (t, x) ⟨ht, hx⟩ (t', x) ⟨ht', hx⟩
  simpa [Prod.dist_eq] using this

/-- The regularity of a pair in the Lipschitz class: continuity, local Lipschitz slices, and a
uniform spatial Lipschitz constant `M` with derivatives at most `M`. -/
theorem uniqueness_lipschitz_auxReg (κ T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (fθ : ℝ → R2 → ℝ) (fu : ℝ → R2 → R2) (h : InLipschitzClass κ T' θ u fθ fu) :
    ContinuousOn (fun z : ℝ × R2 ↦ u z.1 z.2) (Icc 0 T' ×ˢ univ) ∧
    ContinuousOn (fun z : ℝ × R2 ↦ θ z.1 z.2) (Icc 0 T' ×ˢ univ) ∧
    (∀ t ∈ Icc 0 T', LocallyLipschitz (u t) ∧ LocallyLipschitz (θ t)) ∧
    ∃ M : NNReal, ∀ t ∈ Icc 0 T', (∀ x, ‖fderiv ℝ (θ t) x‖ ≤ M ∧ ‖fderiv ℝ (u t) x‖ ≤ M) ∧
      LipschitzWith M (u t) ∧ LipschitzWith M (θ t) := by
  have hc := h.lip.continuousOn
  have hcu : ContinuousOn (fun z : ℝ × R2 ↦ u z.1 z.2) (Icc 0 T' ×ˢ univ) :=
    continuous_snd.comp_continuousOn hc
  have hcθ : ContinuousOn (fun z : ℝ × R2 ↦ θ z.1 z.2) (Icc 0 T' ×ˢ univ) :=
    continuous_fst.comp_continuousOn hc
  have hll : ∀ t ∈ Icc 0 T', LocallyLipschitz (u t) ∧ LocallyLipschitz (θ t) := by
    intro t ht
    have hs := uniqueness_lipschitz_auxSlice _ T' h.lip t ht
    constructor
    · have : u t = Prod.snd ∘ (fun x : R2 ↦ (θ (t, x).1 (t, x).2, u (t, x).1 (t, x).2)) := by rfl
      rw [this]
      exact LipschitzWith.prod_snd.locallyLipschitz.comp hs
    · have : θ t = Prod.fst ∘ (fun x : R2 ↦ (θ (t, x).1 (t, x).2, u (t, x).1 (t, x).2)) := by rfl
      rw [this]
      exact LipschitzWith.prod_fst.locallyLipschitz.comp hs
  obtain ⟨M, hM⟩ := h.gradBounded
  refine ⟨hcu, hcθ, hll, M.toNNReal, fun t ht ↦ ?_⟩
  have hM' : ∀ x, ‖fderiv ℝ (θ t) x‖ ≤ (M.toNNReal : ℝ) ∧ ‖fderiv ℝ (u t) x‖ ≤ (M.toNNReal : ℝ) :=
    fun x ↦ ⟨(hM t ht x).1.trans (Real.le_coe_toNNReal M),
      (hM t ht x).2.trans (Real.le_coe_toNNReal M)⟩
  refine ⟨hM', ?_, ?_⟩
  · exact uniq_lipschitzWith_of_fderiv_le (u t) _ (hll t ht).1
        (Eventually.of_forall fun x ↦ (hM' x).2)
  · exact uniq_lipschitzWith_of_fderiv_le (θ t) _ (hll t ht).2
        (Eventually.of_forall fun x ↦ (hM' x).1)

/-- Clamping `t` to `[0, T']` lands in `[0, T']` and fixes points already there. -/
theorem uniqueness_lipschitz_auxClamp (T' : ℝ) (hT' : 0 ≤ T') (t : ℝ) :
    max 0 (min t T') ∈ Icc 0 T' ∧ (t ∈ Icc 0 T' → max 0 (min t T') = t) := by grind

/-- A field continuous on `[0, T'] × ℝ^2` is continuous after clamping time. -/
theorem uniqueness_lipschitz_auxClampCont (T' : ℝ) (hT' : 0 ≤ T') {F : Type*} [TopologicalSpace F]
    (g : ℝ → R2 → F) (hg : ContinuousOn (fun z : ℝ × R2 ↦ g z.1 z.2) (Icc 0 T' ×ˢ univ)) :
    Continuous (fun z : ℝ × R2 ↦ g (max 0 (min z.1 T')) z.2) := by
  have hmap : Continuous (fun z : ℝ × R2 ↦ (max 0 (min z.1 T'), z.2)) := by fun_prop
  have hrange : ∀ z : ℝ × R2, (max 0 (min z.1 T'), z.2) ∈ Icc 0 T' ×ˢ (univ : Set R2) := fun z ↦
    ⟨(uniqueness_lipschitz_auxClamp T' hT' z.1).1, mem_univ _⟩
  exact hg.comp_continuous hmap hrange

/-- `L^2` norms of sums are at most the sum of the bounds. -/
theorem memLp_two_add_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f g : EuclideanSpace ℝ (Fin n) → E) (a b : ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ha : (eLpNorm f 2 volume).toReal ≤ a) (hb : (eLpNorm g 2 volume).toReal ≤ b) :
    MemLp (fun x ↦ f x + g x) 2 volume ∧ (eLpNorm (fun x ↦ f x + g x) 2 volume).toReal ≤ a + b := by
  refine ⟨hf.add hg, ?_⟩
  have h1 : eLpNorm (f + g) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
    eLpNorm_add_le (by norm_num)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h1
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h2
  exact h2.trans (add_le_add ha hb)

/-- `L^2` norms of differences are at most the sum of the bounds. -/
theorem memLp_two_sub_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f g : EuclideanSpace ℝ (Fin n) → E) (a b : ℝ)
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume)
    (ha : (eLpNorm f 2 volume).toReal ≤ a) (hb : (eLpNorm g 2 volume).toReal ≤ b) :
    MemLp (fun x ↦ f x - g x) 2 volume ∧ (eLpNorm (fun x ↦ f x - g x) 2 volume).toReal ≤ a + b := by
  refine ⟨hf.sub hg, ?_⟩
  have h1 : eLpNorm (f - g) 2 volume ≤ eLpNorm f 2 volume + eLpNorm g 2 volume :=
    eLpNorm_sub_le (by norm_num)
  have h2 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩) h1
  rw [ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top] at h2
  exact h2.trans (add_le_add ha hb)

/-- `L^2` norms scale with a nonnegative factor. -/
theorem memLp_two_const_mul_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (a c : ℝ)
    (hc : 0 ≤ c)
    (hf : MemLp f 2 volume) (ha : (eLpNorm f 2 volume).toReal ≤ a) :
    MemLp (fun x ↦ c * f x) 2 volume ∧ (eLpNorm (fun x ↦ c * f x) 2 volume).toReal ≤ c * a := by
  refine ⟨hf.const_mul c, ?_⟩
  have h1 : eLpNorm (fun x ↦ c * f x) 2 volume = ‖c‖ₑ * eLpNorm f 2 volume := by
    have := eLpNorm_const_smul c f 2 volume
    simpa [Pi.smul_def, smul_eq_mul] using this
  rw [h1, ENNReal.toReal_mul, Real.eNorm_eq_ofReal hc, ENNReal.toReal_ofReal hc]
  exact mul_le_mul_of_nonneg_left ha hc

/-- Taking pointwise norms preserves an `L^2` bound. -/
theorem memLp_two_norm_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin n) → E) (a : ℝ)
    (hf : MemLp f 2 volume) (ha : (eLpNorm f 2 volume).toReal ≤ a) :
    MemLp (fun x ↦ ‖f x‖) 2 volume ∧ (eLpNorm (fun x ↦ ‖f x‖) 2 volume).toReal ≤ a := by
  refine ⟨hf.norm, ?_⟩
  rw [eLpNorm_norm _ hf.aestronglyMeasurable]
  exact ha

/-- A measurable function dominated by an `L^2` function is in `L^2` with the same bound. -/
theorem memLp_two_of_norm_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (f : EuclideanSpace ℝ (Fin n) → E) (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (a : ℝ) (hg : MemLp g 2 volume) (ha : (eLpNorm g 2 volume).toReal ≤ a)
    (hf : AEStronglyMeasurable f volume) (h : ∀ x, ‖f x‖ ≤ g x) :
    MemLp f 2 volume ∧ (eLpNorm f 2 volume).toReal ≤ a := by
  have h' : ∀ x, ‖f x‖ ≤ ‖g x‖ := fun x ↦ (h x).trans (le_abs_self _)
  refine ⟨hg.of_le hf (Eventually.of_forall h'), ?_⟩
  exact (ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono hf h')).trans ha

/-- Cauchy–Schwarz in `L^2`: the pairing is integrable and at most the product of the norms. -/
theorem integrable_inner_and_abs_integral_inner_le {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (f g : EuclideanSpace ℝ (Fin n) → E) (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x ↦ inner ℝ (f x) (g x)) volume ∧
    |∫ x, inner ℝ (f x) (g x)| ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have hfg : (fun x ↦ inner ℝ (f x) (g x)) =ᵐ[volume]
      fun x ↦ inner ℝ ((hf.toLp f : EuclideanSpace ℝ (Fin n) → E) x)
        ((hg.toLp g : EuclideanSpace ℝ (Fin n) → E) x) := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2]
  have hint : Integrable (fun x ↦ inner ℝ ((hf.toLp f : EuclideanSpace ℝ (Fin n) → E) x)
      ((hg.toLp g : EuclideanSpace ℝ (Fin n) → E) x)) volume :=
    L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)
  refine ⟨hint.congr hfg.symm, ?_⟩
  rw [integral_congr_ae hfg, ← L2.inner_def, ← Lp.norm_toLp f hf, ← Lp.norm_toLp g hg]
  exact abs_real_inner_le_norm _ _

/-- The pairing of a uniformly `L^2` family with a fixed `L^2` field is integrable in time and
bounded by `G ‖W‖`. -/
theorem uniqueness_lipschitz_auxPairInt {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (F : ℝ → EuclideanSpace ℝ (Fin n) → E) (W : EuclideanSpace ℝ (Fin n) → E) (a b G : ℝ)
    (hF : Measurable (Function.uncurry F))
    (h2 : ∀ τ ∈ Icc a b, MemLp (F τ) 2 volume ∧ (eLpNorm (F τ) 2 volume).toReal ≤ G)
    (hW : MemLp W 2 volume) :
    IntegrableOn (fun τ ↦ ∫ x, inner ℝ (F τ x) (W x)) (Icc a b) volume ∧
    ∀ τ ∈ Icc a b, |∫ x, inner ℝ (F τ x) (W x)| ≤ G * (eLpNorm W 2 volume).toReal := by
  have hbd : ∀ τ ∈ Icc a b, |∫ x, inner ℝ (F τ x) (W x)| ≤ G * (eLpNorm W 2 volume).toReal := by
    intro τ hτ
    refine ((integrable_inner_and_abs_integral_inner_le _ _ (h2 τ hτ).1 hW).2).trans ?_
    exact mul_le_mul_of_nonneg_right (h2 τ hτ).2 ENNReal.toReal_nonneg
  refine ⟨?_, hbd⟩
  have h1 : AEStronglyMeasurable (Function.uncurry fun τ x ↦ inner ℝ (F τ x) (W x))
      ((volume.restrict (Icc a b)).prod volume) := by
    have hFa : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Icc a b)).prod volume) :=
      hF.aestronglyMeasurable
    have hWa : AEStronglyMeasurable (fun z : ℝ × EuclideanSpace ℝ (Fin n) ↦ W z.2)
        ((volume.restrict (Icc a b)).prod volume) :=
      hW.aestronglyMeasurable.comp_snd
    exact hFa.inner hWa
  have hsm : AEStronglyMeasurable (fun τ ↦ ∫ x, inner ℝ (F τ x) (W x))
      (volume.restrict (Icc a b)) :=
    h1.integral_prod_right'
  refine Integrable.mono' (g := fun _ ↦ G * (eLpNorm W 2 volume).toReal) (integrable_const _) hsm ?_
  exact (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun τ hτ ↦ by cas)

/-- The spatial partials of a jointly continuous field are jointly measurable. -/
private theorem uniqueness_lipschitz_auxMeasPd (f : ℝ → R2 → ℝ)
    (hf : Continuous (fun z : ℝ × R2 ↦ f z.1 z.2)) (j : Fin 2) :
    Measurable (fun z : ℝ × R2 ↦ pd j (f z.1) z.2) := by
  have : Continuous (Function.uncurry f) := hf
  exact measurable_fderiv_apply_const_with_param ℝ this (e j)

/-- The spatial partials of the coordinates of a jointly continuous vector field are jointly
measurable. -/
theorem uniqueness_lipschitz_auxMeasPdV (u : ℝ → R2 → R2)
    (hu : Continuous (fun z : ℝ × R2 ↦ u z.1 z.2)) (i j : Fin 2) :
    Measurable (fun z : ℝ × R2 ↦ pd j (fun y ↦ (u z.1 y) i) z.2) := by
  have hc : Continuous (fun z : ℝ × R2 ↦ (u z.1 z.2) i) :=
    (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).continuous.comp hu
  exact uniqueness_lipschitz_auxMeasPd (fun t y ↦ (u t y) i) hc j

/-- A coordinate of an `M`-Lipschitz vector field is `M`-Lipschitz. -/
theorem uniqueness_lipschitz_auxCompLip {M : NNReal} (v : R2 → R2)
    (hv : LipschitzWith M v) (i : Fin 2) :
    LipschitzWith M (fun y ↦ (v y) i) :=
  ((LipschitzWith.eval i).comp ((PiLp.lipschitzWith_ofLp 2 _).comp hv)).weaken (by simp)

/-- The partials of the coordinates of an `M`-Lipschitz field are at most `M`. -/
theorem uniqueness_lipschitz_auxPdBoundV {M : NNReal} (v : R2 → R2)
    (hv : LipschitzWith M v) (x : R2)
    (i j : Fin 2) : |pd j (fun y ↦ (v y) i) x| ≤ M :=
  uniq_transport_zero_aux2 _ _ (uniqueness_lipschitz_auxCompLip v hv i) j x

/-- `|v · ∇g| ≤ 2 M ‖v‖` for an `M`-Lipschitz `g`. -/
private theorem uniqueness_lipschitz_auxAdvBound {M : NNReal} (v : R2) (g : R2 → ℝ)
    (hg : LipschitzWith M g)
    (x : R2) : |v 0 * pd 0 g x + v 1 * pd 1 g x| ≤ 2 * M * ‖v‖ := by
  have h0 := uniq_transport_zero_aux2 g M hg 0 x
  have h1 := uniq_transport_zero_aux2 g M hg 1 x
  have hv0 := abs_apply_le_norm v 0
  have hv1 := abs_apply_le_norm v 1
  calc |v 0 * pd 0 g x + v 1 * pd 1 g x| ≤ |v 0 * pd 0 g x| + |v 1 * pd 1 g x| := abs_add_le _ _
    _ = |v 0| * |pd 0 g x| + |v 1| * |pd 1 g x| := by rw [abs_mul, abs_mul]
    _ ≤ ‖v‖ * M + ‖v‖ * M := by gcongr
    _ = 2 * M * ‖v‖ := by ring

/-- `toL2Vec` is additive on differences. -/
private theorem uniqueness_lipschitz_auxToL2sub (f g : R2 → R2) (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : toL2Vec (fun x ↦ f x - g x) = toL2Vec f - toL2Vec g := by
  have h : MemLp (fun x ↦ f x - g x) 2 volume := hf.sub hg
  rw [toL2Vec, dite_eq_left h, toL2Vec, dite_eq_left hf, toL2Vec, dite_eq_left hg]
  exact MemLp.toLp_sub hf hg

/-- A Lipschitz, square integrable, divergence free field lies in the kernel of `lerayQ`. -/
theorem uniqueness_lipschitz_auxKerQ (A : R2 → R2) (K : NNReal)
    (hA : LipschitzWith K A) (hA2 : MemLp A 2 volume)
    (hdA : ∀ᵐ x ∂(volume : Measure R2), div2 A x = 0) : lerayQ (toL2Vec A) = 0 := by
  have hP := Lit.potential_theory_R2
  have h := uniq_mem_divFreeL2 A K hA hA2 hdA
  rw [← (lerayQ_ker hP).1, LinearMap.mem_ker] at h
  exact h

/-- The pressure drops out: if `B - A - Φ` is orthogonal to every rotated gradient and `W` is a
divergence free Lipschitz field, then `∫ (B - A) · W = ∫ Φ · W`. -/
theorem uniqueness_lipschitz_auxHodge (A B Φ W : R2 → R2)
    (KA KB KW : NNReal) (hA : LipschitzWith KA A) (hB : LipschitzWith KB B)
    (hW : LipschitzWith KW W)
    (hA2 : MemLp A 2 volume) (hB2 : MemLp B 2 volume) (hΦ2 : MemLp Φ 2 volume)
    (hW2 : MemLp W 2 volume)
    (hdA : ∀ᵐ x ∂(volume : Measure R2), div2 A x = 0)
    (hdB : ∀ᵐ x ∂(volume : Measure R2), div2 B x = 0)
    (hdW : ∀ᵐ x ∂(volume : Measure R2), div2 W x = 0)
    (horth : ∀ ψ : R2 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      ∫ x, inner ℝ (B x - A x - Φ x) (perpGrad ψ x) = 0) :
    ∫ x, inner ℝ (B x - A x) (W x) = ∫ x, inner ℝ (Φ x) (W x) := by
  have hP := Lit.potential_theory_R2
  have hBA2 : MemLp (fun x ↦ B x - A x) 2 volume := hB2.sub hA2
  have hD2 : MemLp (fun x ↦ B x - A x - Φ x) 2 volume := hBA2.sub hΦ2
  have hQ : lerayQ (toL2Vec fun x ↦ B x - A x - Φ x) = toL2Vec fun x ↦ B x - A x - Φ x := by
    refine uniq_lerayQ_eq_self _ hD2 fun ψ hψ hcψ ↦ ?_
    rw [← horth ψ hψ hcψ]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [inner_coord]
  have hQA := uniqueness_lipschitz_auxKerQ A KA hA hA2 hdA
  have hQB := uniqueness_lipschitz_auxKerQ B KB hB hB2 hdB
  have hWmem : toL2Vec W ∈ divFreeL2 := uniq_mem_divFreeL2 W KW hW hW2 hdW
  have hsub1 : toL2Vec (fun x ↦ B x - A x - Φ x) = toL2Vec B - toL2Vec A - toL2Vec Φ := by
    rw [uniqueness_lipschitz_auxToL2sub _ _ hBA2 hΦ2, uniqueness_lipschitz_auxToL2sub _ _ hB2 hA2]
  rw [hsub1, map_sub, map_sub, hQA, hQB] at hQ
  have hQ' : -lerayQ (toL2Vec Φ) = toL2Vec B - toL2Vec A - toL2Vec Φ := by simpa using hQ
  have hid : toL2Vec B - toL2Vec A = toL2Vec Φ - lerayQ (toL2Vec Φ) := by
    rw [sub_eq_add_neg (toL2Vec Φ), hQ']; abel
  have hi : inner ℝ (toL2Vec B - toL2Vec A) (toL2Vec W) = inner ℝ (toL2Vec Φ) (toL2Vec W) := by
    rw [hid, inner_sub_left, (lerayQ_ker hP).2 _ _ hWmem, sub_zero]
  rw [← uniqueness_lipschitz_auxToL2sub _ _ hB2 hA2, lerayQ_ker_auxInner2 _ _ hBA2 hW2,
    lerayQ_ker_auxInner2 _ _ hΦ2 hW2] at hi
  simpa only [inner_coord] using hi

/-- The difference of two divergence free Lipschitz fields is divergence free. -/
theorem uniqueness_lipschitz_auxDivSub (u v : R2 → R2) (Ku Kv : NNReal)
    (hu : LipschitzWith Ku u)
    (hv : LipschitzWith Kv v) (hdu : ∀ᵐ x ∂(volume : Measure R2), div2 u x = 0)
    (hdv : ∀ᵐ x ∂(volume : Measure R2), div2 v x = 0) :
    ∀ᵐ x ∂(volume : Measure R2), div2 (fun y ↦ v y - u y) x = 0 := by
  have hu0 := (uniqueness_lipschitz_auxCompLip u hu 0).ae_differentiableAt_of_real (μ := volume)
  have hu1 := (uniqueness_lipschitz_auxCompLip u hu 1).ae_differentiableAt_of_real (μ := volume)
  have hv0 := (uniqueness_lipschitz_auxCompLip v hv 0).ae_differentiableAt_of_real (μ := volume)
  have hv1 := (uniqueness_lipschitz_auxCompLip v hv 1).ae_differentiableAt_of_real (μ := volume)
  filter_upwards [hu0, hu1, hv0, hv1, hdu, hdv] with x h0 h1 h0' h1' hdx hdx'
  have e0 : (fun y ↦ (v y - u y) 0) = fun y ↦ (v y) 0 - (u y) 0 := by funext y; simp
  have e1 : (fun y ↦ (v y - u y) 1) = fun y ↦ (v y) 1 - (u y) 1 := by funext y; simp
  simp only [div2] at hdx hdx' ⊢
  rw [e0, e1, pd_sub h0' h0, pd_sub h1' h1]
  linarith

/-- The pairing of the velocity with a compactly supported continuous field is Lipschitz in time. -/
theorem uniqueness_lipschitz_auxALip (T' : ℝ) (θ : ℝ → R2 → ℝ) (u : ℝ → R2 → R2)
    (hlip : LocallyLipschitzOn (Icc 0 T' ×ˢ univ) (fun z : ℝ × R2 ↦ (θ z.1 z.2, u z.1 z.2)))
    (w : R2 → R2) (hw : Continuous w) (hcw : HasCompactSupport w) :
    ∃ K : NNReal, LipschitzOnWith K (fun t ↦ ∫ x, ∑ i : Fin 2, (u t x) i * (w x) i) (Icc 0 T') := by
  obtain ⟨L, hL⟩ := exists_time_lipschitz_of_isCompact _ T' hlip (tsupport w) hcw
  refine ⟨⟨(L : ℝ) * ∫ x, ‖w x‖, by positivity⟩,
      LipschitzOnWith.of_dist_le_mul fun t ht t' ht' ↦ ?_⟩
  have hcu : ∀ s ∈ Icc 0 T', Continuous (u s) := fun s hs ↦
    (uniqueness_lipschitz_auxSlice _ T' hlip s hs).continuous.snd
  have hint : ∀ s ∈ Icc 0 T', Integrable (fun x ↦ ∑ i : Fin 2, (u s x) i * (w x) i) volume := by
    intro s hs
    have hc : Continuous (fun x ↦ ∑ i : Fin 2, (u s x) i * (w x) i) := by fun_prop
    refine hc.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hcw fun x hx ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hx]
  rw [dist_eq_norm, ← integral_sub (hint t ht) (hint t' ht')]
  have hpt : ∀ x, ‖(∑ i : Fin 2, (u t x) i * (w x) i) - ∑ i : Fin 2, (u t' x) i * (w x) i‖ ≤
      (L : ℝ) * dist t t' * ‖w x‖ := by
    intro x
    have heq : (∑ i : Fin 2, (u t x) i * (w x) i) - ∑ i : Fin 2, (u t' x) i * (w x) i =
        inner ℝ (u t x - u t' x) (w x) := by
      rw [inner_coord, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply]
      ring
    rw [heq]
    by_cases hx : x ∈ tsupport w
    · have hd := hL x hx t ht t' ht'
      have hd' : ‖u t x - u t' x‖ ≤ L * dist t t' := by
        rw [← dist_eq_norm]
        exact le_trans (by rw [Prod.dist_eq]; exact le_max_right _ _) hd
      calc ‖inner ℝ (u t x - u t' x) (w x)‖ ≤ ‖u t x - u t' x‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ ≤ (L : ℝ) * dist t t' * ‖w x‖ := by gcongr
    · rw [image_eq_zero_of_notMem_tsupport hx, inner_zero_right, norm_zero]
      positivity
  calc ‖∫ x, ((∑ i : Fin 2, (u t x) i * (w x) i) - ∑ i : Fin 2, (u t' x) i * (w x) i)‖
      ≤ ∫ x, (L : ℝ) * dist t t' * ‖w x‖ :=
        norm_integral_le_of_norm_le ((hw.norm.integrable_of_hasCompactSupport hcw.norm).const_mul _)
          (Eventually.of_forall hpt)
    _ = ((L : ℝ) * ∫ x, ‖w x‖) * dist t t' := by rw [integral_const_mul]; ring
    _ = (↑(⟨(L : ℝ) * ∫ x, ‖w x‖, by positivity⟩ : NNReal) : ℝ) * dist t t' := by rfl

/-- `‖a_0 e_0 + a_1 e_1‖ ≤ |a_0| + |a_1|`. -/
private theorem uniqueness_lipschitz_auxNormVec (a : Fin 2 → ℝ) : ‖(∑ i : Fin 2, a i • e i : R2)‖ ≤
    |a 0| + |a 1| := by
  calc ‖(∑ i : Fin 2, a i • e i : R2)‖ ≤ ∑ i : Fin 2, ‖a i • (e i : R2)‖ := norm_sum_le _ _
    _ = |a 0| + |a 1| := by
      rw [Fin.sum_univ_two, norm_smul, norm_smul, iteratedFDeriv_iterPartial_aux2,
        iteratedFDeriv_iterPartial_aux2, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]

/-- `|(v · ∇) v_i| ≤ 2 M ‖v‖` for an `M`-Lipschitz field. -/
theorem uniqueness_lipschitz_auxQuadBound {M : NNReal} (v : R2 → R2)
    (hv : LipschitzWith M v) (x : R2)
    (i : Fin 2) : |∑ j : Fin 2, (v x) j * pd j (fun y ↦ (v y) i) x| ≤ 2 * M * ‖v x‖ := by
  rw [Fin.sum_univ_two]
  exact uniqueness_lipschitz_auxAdvBound (v x) _ (uniqueness_lipschitz_auxCompLip v hv i) x

/-- A pointwise bound on the difference of the velocity forces of two solutions. -/
private theorem uniqueness_lipschitz_auxFuPt (κ : ℝ) {M : NNReal} (u₁ u₂ : R2 → R2) (θ₁ θ₂ : R2 → ℝ)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂) (x : R2) (i : Fin 2) :
    |(-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
        (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
        (if i = 1 then 1 else 0)))| ≤
      2 * M * ‖u₂ x‖ + 2 * M * ‖u₁ x‖ + |κ| * ‖θ₂ x‖ + |κ| * ‖θ₁ x‖ := by
  have h2 := uniqueness_lipschitz_auxQuadBound u₂ hu₂ x i
  have h1 := uniqueness_lipschitz_auxQuadBound u₁ hu₁ x i
  have hif : |(if i = 1 then (1 : ℝ) else 0)| ≤ 1 := by split_ifs <;> simp
  have hκ : |κ * (θ₂ x - θ₁ x) * (if i = 1 then (1 : ℝ) else 0)| ≤ |κ| * ‖θ₂ x‖ + |κ| * ‖θ₁ x‖ := by
    rw [abs_mul, abs_mul]
    calc |κ| * |θ₂ x - θ₁ x| * |(if i = 1 then (1 : ℝ) else 0)| ≤
          |κ| * |θ₂ x - θ₁ x| * 1 := by gcongr
      _ ≤ |κ| * (|θ₂ x| + |θ₁ x|) * 1 := by gcongr; exact abs_sub _ _
      _ = |κ| * ‖θ₂ x‖ + |κ| * ‖θ₁ x‖ := by rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring
  rw [abs_neg]
  calc _ ≤ |(∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x)| +
          |κ * (θ₂ x - θ₁ x) * (if i = 1 then (1 : ℝ) else 0)| := abs_sub _ _
    _ ≤ (|∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x| +
          |∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x|) +
          (|κ| * ‖θ₂ x‖ + |κ| * ‖θ₁ x‖) := add_le_add (abs_sub _ _) hκ
    _ ≤ (2 * M * ‖u₂ x‖ + 2 * M * ‖u₁ x‖) + (|κ| * ‖θ₂ x‖ + |κ| * ‖θ₁ x‖) := by gcongr
    _ = _ := by ring

/-- The difference of the velocity forces is square integrable with norm bounded by the energy
bound. -/
theorem uniqueness_lipschitz_auxFuL2 (κ Eb : ℝ) {M : NNReal} (u₁ u₂ : R2 → R2)
    (θ₁ θ₂ : R2 → ℝ)
    (hu₁ : LipschitzWith M u₁) (hu₂ : LipschitzWith M u₂)
    (hu₁2 : MemLp u₁ 2 volume) (hu₂2 : MemLp u₂ 2 volume)
    (hθ₁2 : MemLp θ₁ 2 volume) (hθ₂2 : MemLp θ₂ 2 volume)
    (bu₁ : (eLpNorm u₁ 2 volume).toReal ≤ Eb) (bu₂ : (eLpNorm u₂ 2 volume).toReal ≤ Eb)
    (bθ₁ : (eLpNorm θ₁ 2 volume).toReal ≤ Eb) (bθ₂ : (eLpNorm θ₂ 2 volume).toReal ≤ Eb)
    (hm : AEStronglyMeasurable (fun x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
          (if i = 1 then 1 else 0))) • e i)) volume) :
    MemLp (fun x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
          (if i = 1 then 1 else 0))) • e i)) 2 volume ∧
    (eLpNorm (fun x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
          (if i = 1 then 1 else 0))) • e i)) 2 volume).toReal ≤ (8 * M + 4 * |κ|) * Eb := by
  obtain ⟨g1, b1⟩ := memLp_two_const_mul_le _ Eb (2 * M) (by positivity)
    (memLp_two_norm_le u₂ Eb hu₂2 bu₂).1
      (memLp_two_norm_le u₂ Eb hu₂2 bu₂).2
  obtain ⟨g2, b2⟩ := memLp_two_const_mul_le _ Eb (2 * M) (by positivity)
    (memLp_two_norm_le u₁ Eb hu₁2 bu₁).1
      (memLp_two_norm_le u₁ Eb hu₁2 bu₁).2
  obtain ⟨g3, b3⟩ := memLp_two_const_mul_le _ Eb |κ| (abs_nonneg κ)
    (memLp_two_norm_le θ₂ Eb hθ₂2 bθ₂).1
      (memLp_two_norm_le θ₂ Eb hθ₂2 bθ₂).2
  obtain ⟨g4, b4⟩ := memLp_two_const_mul_le _ Eb |κ| (abs_nonneg κ)
    (memLp_two_norm_le θ₁ Eb hθ₁2 bθ₁).1
      (memLp_two_norm_le θ₁ Eb hθ₁2 bθ₁).2
  obtain ⟨g12, b12⟩ := memLp_two_add_le _ _ _ _ g1 g2 b1 b2
  obtain ⟨g123, b123⟩ := memLp_two_add_le _ _ _ _ g12 g3 b12 b3
  obtain ⟨g1234, b1234⟩ := memLp_two_add_le _ _ _ _ g123 g4 b123 b4
  obtain ⟨gH, bH⟩ := memLp_two_const_mul_le _ _ 2 (by norm_num) g1234 b1234
  have hbd := memLp_two_of_norm_le (fun x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (u₂ x) j * pd j (fun y ↦ (u₂ y) i) x) -
          (∑ j : Fin 2, (u₁ x) j * pd j (fun y ↦ (u₁ y) i) x) - κ * (θ₂ x - θ₁ x) *
          (if i = 1 then 1 else 0))) • e i)) _ _ gH bH hm ?_
  · refine ⟨hbd.1, hbd.2.trans (le_of_eq (by ring))⟩
  · intro x
    refine (uniqueness_lipschitz_auxNormVec _).trans ?_
    have h0 := uniqueness_lipschitz_auxFuPt κ u₁ u₂ θ₁ θ₂ hu₁ hu₂ x 0
    have h1 := uniqueness_lipschitz_auxFuPt κ u₁ u₂ θ₁ θ₂ hu₁ hu₂ x 1
    linarith

/-- The difference of the transport terms of the temperature is square integrable with norm at most
`4 M Eb`. -/
theorem uniqueness_lipschitz_auxFθL2 (Eb : ℝ) {M : NNReal} (u₁ u₂ : R2 → R2)
    (θ₁ θ₂ : R2 → ℝ)
    (hθ₁ : LipschitzWith M θ₁) (hθ₂ : LipschitzWith M θ₂)
    (hu₁2 : MemLp u₁ 2 volume) (hu₂2 : MemLp u₂ 2 volume)
    (bu₁ : (eLpNorm u₁ 2 volume).toReal ≤ Eb) (bu₂ : (eLpNorm u₂ 2 volume).toReal ≤ Eb)
    (hm : AEStronglyMeasurable (fun x ↦ (advect u₁ θ₁ x - advect u₂ θ₂ x)) volume) :
    MemLp (fun x ↦ (advect u₁ θ₁ x - advect u₂ θ₂ x)) 2 volume ∧
    (eLpNorm (fun x ↦ (advect u₁ θ₁ x - advect u₂ θ₂ x)) 2 volume).toReal ≤ (4 * M) * Eb := by
  obtain ⟨g1, b1⟩ := memLp_two_const_mul_le _ Eb (2 * M) (by positivity)
    (memLp_two_norm_le u₁ Eb hu₁2 bu₁).1
      (memLp_two_norm_le u₁ Eb hu₁2 bu₁).2
  obtain ⟨g2, b2⟩ := memLp_two_const_mul_le _ Eb (2 * M) (by positivity)
    (memLp_two_norm_le u₂ Eb hu₂2 bu₂).1
      (memLp_two_norm_le u₂ Eb hu₂2 bu₂).2
  obtain ⟨g12, b12⟩ := memLp_two_add_le _ _ _ _ g1 g2 b1 b2
  have hbd := memLp_two_of_norm_le (fun x ↦ (advect u₁ θ₁ x - advect u₂ θ₂ x)) _
      _ g12 b12 hm ?_
  · refine ⟨hbd.1, hbd.2.trans (le_of_eq (by ring))⟩
  · intro x
    rw [Real.norm_eq_abs]
    have h1 := uniqueness_lipschitz_auxAdvBound (u₁ x) θ₁ hθ₁ x
    have h2 := uniqueness_lipschitz_auxAdvBound (u₂ x) θ₂ hθ₂ x
    simp only [advect] at *
    calc _ ≤ |(u₁ x) 0 * pd 0 θ₁ x + (u₁ x) 1 * pd 1 θ₁ x| + |(u₂ x) 0 * pd 0 θ₂ x +
          (u₂ x) 1 * pd 1 θ₂ x| :=
          abs_sub _ _
      _ ≤ _ := add_le_add h1 h2

/-- The difference of the velocity forces is jointly measurable. -/
theorem uniqueness_lipschitz_auxFuMeas (κ : ℝ) (U₁ U₂ : ℝ → R2 → R2) (Θ₁ Θ₂ : ℝ → R2 → ℝ)
    (hU₁ : Continuous (fun z : ℝ × R2 ↦ U₁ z.1 z.2))
    (hU₂ : Continuous (fun z : ℝ × R2 ↦ U₂ z.1 z.2))
    (hΘ₁ : Continuous (fun z : ℝ × R2 ↦ Θ₁ z.1 z.2))
    (hΘ₂ : Continuous (fun z : ℝ × R2 ↦ Θ₂ z.1 z.2)) :
    Measurable (Function.uncurry fun τ x ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (U₂ τ x) j * pd j (fun y ↦ (U₂ τ y) i) x) -
          (∑ j : Fin 2, (U₁ τ x) j * pd j (fun y ↦ (U₁ τ y) i) x) - κ * (Θ₂ τ x - Θ₁ τ x) *
          (if i = 1 then 1 else 0))) • e i)) := by
  have hp1 : ∀ i j : Fin 2, Measurable (fun z : ℝ × R2 ↦ pd j (fun y ↦ (U₁ z.1 y) i) z.2) :=
    fun i j ↦ uniqueness_lipschitz_auxMeasPdV U₁ hU₁ i j
  have hp2 : ∀ i j : Fin 2, Measurable (fun z : ℝ × R2 ↦ pd j (fun y ↦ (U₂ z.1 y) i) z.2) :=
    fun i j ↦ uniqueness_lipschitz_auxMeasPdV U₂ hU₂ i j
  have hc1 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (U₁ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hU₁).measurable
  have hc2 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (U₂ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hU₂).measurable
  have ht1 : Measurable (fun z : ℝ × R2 ↦ Θ₁ z.1 z.2) := hΘ₁.measurable
  have ht2 : Measurable (fun z : ℝ × R2 ↦ Θ₂ z.1 z.2) := hΘ₂.measurable
  change Measurable (fun z : ℝ × R2 ↦
      (∑ i : Fin 2,
        (-((∑ j : Fin 2, (U₂ z.1 z.2) j * pd j (fun y ↦ (U₂ z.1 y) i) z.2) -
          (∑ j : Fin 2, (U₁ z.1 z.2) j * pd j (fun y ↦ (U₁ z.1 y) i) z.2) -
          κ * (Θ₂ z.1 z.2 - Θ₁ z.1 z.2) * (if i = 1 then 1 else 0))) • e i))
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  refine Measurable.smul_const ?_ (e i)
  refine Measurable.neg (Measurable.sub (Measurable.sub ?_ ?_) ?_)
  · exact Finset.measurable_sum _ fun j _ ↦ (hc2 j).mul (hp2 i j)
  · exact Finset.measurable_sum _ fun j _ ↦ (hc1 j).mul (hp1 i j)
  · exact ((ht2.sub ht1).const_mul κ).mul measurable_const

/-- The difference of the temperature transports is jointly measurable. -/
theorem uniqueness_lipschitz_auxFθMeas (U₁ U₂ : ℝ → R2 → R2) (Θ₁ Θ₂ : ℝ → R2 → ℝ)
    (hU₁ : Continuous (fun z : ℝ × R2 ↦ U₁ z.1 z.2))
    (hU₂ : Continuous (fun z : ℝ × R2 ↦ U₂ z.1 z.2))
    (hΘ₁ : Continuous (fun z : ℝ × R2 ↦ Θ₁ z.1 z.2))
    (hΘ₂ : Continuous (fun z : ℝ × R2 ↦ Θ₂ z.1 z.2)) :
    Measurable (Function.uncurry fun τ x ↦ (advect (U₁ τ) (Θ₁ τ) x - advect (U₂ τ) (Θ₂ τ) x)) := by
  have hp1 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ pd j (Θ₁ z.1) z.2) :=
    fun j ↦ uniqueness_lipschitz_auxMeasPd Θ₁ hΘ₁ j
  have hp2 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ pd j (Θ₂ z.1) z.2) :=
    fun j ↦ uniqueness_lipschitz_auxMeasPd Θ₂ hΘ₂ j
  have hc1 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (U₁ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hU₁).measurable
  have hc2 : ∀ j : Fin 2, Measurable (fun z : ℝ × R2 ↦ (U₂ z.1 z.2) j) := fun j ↦
    ((EuclideanSpace.proj j : R2 →L[ℝ] ℝ).continuous.comp hU₂).measurable
  change Measurable (fun z : ℝ × R2 ↦ advect (U₁ z.1) (Θ₁ z.1) z.2 - advect (U₂ z.1) (Θ₂ z.1) z.2)
  simp only [advect]
  exact (((hc1 0).mul (hp1 0)).add ((hc1 1).mul (hp1 1))).sub
      (((hc2 0).mul (hp2 0)).add ((hc2 1).mul (hp2 1)))

/-- The coordinates of a smooth compactly supported field are smooth and compactly supported. -/
theorem contDiff_and_hasCompactSupport_coord {n : ℕ}
    (w : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (hw : ContDiff ℝ ∞ w)
    (hcw : HasCompactSupport w) (i : Fin n) :
    ContDiff ℝ ∞ (fun y ↦ (w y) i) ∧ HasCompactSupport (fun y ↦ (w y) i) :=
  ⟨(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.comp hw,
    hcw.comp_left (g := fun v : EuclideanSpace ℝ (Fin n) ↦ v i) rfl⟩

/-- A Lipschitz, square integrable field has bounded coordinates. -/
private theorem uniqueness_lipschitz_auxIBP_aux3 (V : R2 → R2) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∀ i : Fin 2, |(V x) i| ≤ C := by
  obtain ⟨C, hC⟩ := uniq_lip_L2_bounded V K hV hV2
  refine ⟨max C 0, le_max_right _ _, fun x i ↦ ?_⟩
  have h := PiLp.norm_apply_le (V x) i
  rw [Real.norm_eq_abs] at h
  exact h.trans ((hC x).trans (le_max_left _ _))

/-- Integration by parts for the nonlinear term against a test field, for a divergence free
Lipschitz `V`. -/
theorem uniqueness_lipschitz_auxIBP (V : R2 → R2) (K : NNReal) (hV : LipschitzWith K V)
    (hV2 : MemLp V 2 volume) (hdiv : ∀ᵐ x ∂(volume : Measure R2), div2 V x = 0)
    (w : R2 → R2) (hw : ContDiff ℝ ∞ w) (hcw : HasCompactSupport w) :
    ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, (V x) i * (V x) j * pd j (fun y ↦ (w y) i) x =
      -∫ x, ∑ i : Fin 2, (∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) * (w x) i := by
  obtain ⟨C, hC0, hC⟩ := uniqueness_lipschitz_auxIBP_aux3 V K hV hV2
  have hVi : ∀ i : Fin 2, LipschitzWith (‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖₊ * K)
      (fun y ↦ (V y) i) :=
    fun i ↦ lipschitzWith_coord V K hV i
  have hVV : ∀ i j : Fin 2, LipschitzWith _ (fun x ↦ (V x) i * (V x) j) := fun i j ↦
    lipschitzWith_mul_of_abs_le _ _ _ _ C C hC0 hC0 (hVi i) (hVi j) (fun x ↦ hC x i)
      (fun x ↦ hC x j)
  have hwi := contDiff_and_hasCompactSupport_coord w hw hcw
  have hibp : ∀ i j : Fin 2, ∫ x, (V x) i * (V x) j * pd j (fun y ↦ (w y) i) x =
      -∫ x, pd j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by
    intro i j
    obtain ⟨D, hD⟩ := (hwi i).1.lipschitzWith_of_hasCompactSupport (hwi i).2 (by simp)
    have h := uniq_transport_zero_aux3 (fun x ↦ (V x) i * (V x) j) (fun y ↦ (w y) i)
        _ D (hVV i j) hD
      (hwi i).2 j
    rw [h, neg_neg]
  have hint1 : ∀ i j : Fin 2,
      Integrable (fun x ↦ (V x) i * (V x) j * pd j (fun y ↦ (w y) i) x) volume :=
    fun i j ↦ ((hVV i j).continuous.mul (contDiff_top_partialDeriv (i := j) (hwi i).1).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.partialDeriv (hwi i).2 j).mul_left
  have hint2 : ∀ i j : Fin 2,
      Integrable (fun x ↦ pd j (fun y ↦ (V y) i * (V y) j) x * (w x) i) volume := by
    intro i j
    refine Integrable.bdd_mul (c := C.toNNReal * (‖(EuclideanSpace.proj j : R2 →L[ℝ] ℝ)‖₊ * K) +
        C.toNNReal * (‖(EuclideanSpace.proj i : R2 →L[ℝ] ℝ)‖₊ * K))
      ((hwi i).1.continuous.integrable_of_hasCompactSupport (hwi i).2)
      (measurable_fderiv_apply_const ℝ (fun y ↦ (V y) i * (V y) j) (e j)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    exact uniq_transport_zero_aux2 _ _ (hVV i j) j x
  have hae : (fun x ↦ ∑ i : Fin 2, ∑ j : Fin 2,
      pd j (fun y ↦ (V y) i * (V y) j) x * (w x) i) =ᵐ[volume]
      fun x ↦ ∑ i : Fin 2, (∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) * (w x) i := by
    filter_upwards [hV.ae_differentiableAt (μ := volume), hdiv] with x hx hdx
    have hd : ∀ i : Fin 2, DifferentiableAt ℝ (fun y ↦ (V y) i) x :=
      fun i ↦ (EuclideanSpace.proj i : R2 →L[ℝ] ℝ).differentiableAt.comp x hx
    simp only [Fin.sum_univ_two, pd_mul (hd _) (hd _)]
    simp only [div2] at hdx
    linear_combination ((V x) 0 * (w x) 0 + (V x) 1 * (w x) 1) * hdx
  calc ∫ x, ∑ i : Fin 2, ∑ j : Fin 2, (V x) i * (V x) j * pd j (fun y ↦ (w y) i) x
      = ∑ i : Fin 2, ∑ j : Fin 2, ∫ x, (V x) i * (V x) j * pd j (fun y ↦ (w y) i) x := by
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint1 i j))]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hint1 i j)
    _ = ∑ i : Fin 2, ∑ j : Fin 2, -∫ x, pd j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by cas
    _ = -∫ x, ∑ i : Fin 2, ∑ j : Fin 2, pd j (fun y ↦ (V y) i * (V y) j) x * (w x) i := by
        rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hint2 i j))]
        simp only [Finset.sum_neg_distrib]
        congr 1
        exact (Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ (fun j _ ↦ hint2 i j)).symm
    _ = -∫ x, ∑ i : Fin 2, (∑ j : Fin 2, (V x) j * pd j (fun y ↦ (V y) i) x) * (w x) i := by
        rw [integral_congr_ae hae]

end SolutionConstruction
end BoussinesqBlowup
