/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Quadrature.SupportLog
public import CAS.Analysis.Fourier.HilbertTransform.LogPotential.TranslatedPolynomial
import CAS.ExactTactic

/-!
# Logarithmic translation with a vanishing target factor

The third spline jet is large near the support endpoint, where the profile is
small. A bound on their product preserves this correlation. Moving the profile
factor from the target to the source costs its Lipschitz constant times the
source's L¹ mass, with a separate local logarithmic term.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set CAS.Analysis
open scoped Polynomial

namespace DeGregorio.Certificates.Residual

/-- Outside the source neighborhood the distance factor removes the logarithmic denominator. -/
private theorem abs_mul_abs_log_sub_le {r s δ : ℝ} (hδ : 0 < δ) (hs : δ ≤ |s|)
    (hrs : |r - s| ≤ δ) :
    |r| * |Real.log r - Real.log s| ≤ 2 * δ := by
  by_cases hr : r = 0
  · simp only [hr, abs_zero, zero_mul]
    positivity
  have h := mul_abs_log_sub_le (abs_pos.mpr hr) (hδ.trans_le hs) hs
    ((abs_abs_sub_abs_le_abs_sub r s).trans hrs)
  simpa only [Real.log_abs] using h

/-- A local/far decomposition controls the distance-weighted logarithmic kernel. -/
private theorem abs_source_mul_log_sub_le {r s q R δ : ℝ}
    (hδ : 0 < δ) (hR : 0 ≤ R) (hq : |q| ≤ R) (hrs : |r - s| ≤ δ) :
    |r| * |q| * |Real.log r - Real.log s| ≤
      2 * δ * |q| + 2 * δ * R * |Real.log r - Real.log s| := by
  have he : 0 ≤ |Real.log r - Real.log s| := abs_nonneg _
  rcases le_or_gt δ |s| with hs | hs
  · have h := mul_le_mul_of_nonneg_right (abs_mul_abs_log_sub_le hδ hs hrs)
      (abs_nonneg q)
    calc
      _ = |r| * |Real.log r - Real.log s| * |q| := by cas
      _ ≤ 2 * δ * |q| := h
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hr : |r| ≤ 2 * δ := by
      have h := abs_sub_le r s 0
      simp only [sub_zero] at h
      linarith
    have hprod := mul_le_mul hr hq (abs_nonneg q) (by positivity : 0 ≤ 2 * δ)
    have h := mul_le_mul_of_nonneg_right hprod he
    exact h.trans (le_add_of_nonneg_left (by positivity))

/-- The source-target factorization gives a pointwise majorant before integration. -/
private theorem abs_weighted_log_sub_le {a b q r s K M R δ : ℝ}
    (hδ : 0 < δ) (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hprod : |b * q| ≤ M) (hq : |q| ≤ R)
    (hab : |a - b| ≤ K * |r|) (hrs : |r - s| ≤ δ) :
    |a * q * (Real.log r - Real.log s)| ≤
      (M + 2 * K * δ * R) * |Real.log r - Real.log s| + 2 * K * δ * |q| := by
  have hkernel := abs_source_mul_log_sub_le hδ hR hq hrs
  have htriangle : |a * q| ≤ |b * q| + |a - b| * |q| := by
    calc
      _ = |b * q + (a - b) * q| := by congr 1; cas
      _ ≤ _ := by simpa only [abs_mul] using abs_add_le (b * q) ((a - b) * q)
  have habq := mul_le_mul_of_nonneg_right hab (abs_nonneg q)
  have he := abs_nonneg (Real.log r - Real.log s)
  have h := mul_le_mul_of_nonneg_right
    (htriangle.trans (add_le_add hprod habq)) he
  have hk := mul_le_mul_of_nonneg_left hkernel hK
  rw [abs_mul]
  nlinarith

/-- The weighted logarithmic convolution uses both source correlation and source L¹ mass. -/
theorem abs_weighted_polynomialLogPanel_sub_le (p : ℝ[X]) (f : ℝ → ℝ)
    {a b x m K M R δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hxm : |x - m| ≤ δ)
    (hprod : ∀ y ∈ Icc a b, |f y * p.eval y| ≤ M)
    (hp : ∀ y ∈ Icc a b, |p.eval y| ≤ R)
    (hf : ∀ y ∈ Icc a b, |f x - f y| ≤ K * |x - y|) :
    |f x * (polynomialLogPanel p a b x - polynomialLogPanel p a b m)| ≤
      (M + 2 * K * δ * R) *
        (∫ y in a..b, |Real.log (x - y) - Real.log (m - y)|) +
      2 * K * δ * ∫ y in a..b, |p.eval y| := by
  have hlog (z : ℝ) :
      IntervalIntegrable (fun y ↦ p.eval y * Real.log (z - y)) volume a b := by
    have h := intervalIntegrable_polynomial_mul_log p a b z
    simpa only [← neg_sub z, Real.log_neg_eq_log] using h
  have hpabs : IntervalIntegrable (fun y ↦ |p.eval y|) volume a b :=
    p.continuous.abs.intervalIntegrable _ _
  have he := intervalIntegrable_abs_log_sub a b x m
  have hmajor := (he.const_mul (M + 2 * K * δ * R)).add
    (hpabs.const_mul (2 * K * δ))
  rw [← integral_polynomial_mul_log_sub, ← integral_polynomial_mul_log_sub,
    ← intervalIntegral.integral_sub (hlog x) (hlog m)]
  simp_rw [← mul_sub]
  rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le hab
    (show ∀ᵐ y ∂volume, y ∈ Ioc a b →
      ‖f x * (p.eval y * (Real.log (x - y) - Real.log (m - y)))‖ ≤
        (M + 2 * K * δ * R) * |Real.log (x - y) - Real.log (m - y)| +
          2 * K * δ * |p.eval y| from
      Filter.Eventually.of_forall fun y hy ↦ by
        have hy' : y ∈ Icc a b := ⟨hy.1.le, hy.2⟩
        simpa only [Real.norm_eq_abs, mul_assoc, sub_sub_sub_cancel_right] using
          abs_weighted_log_sub_le hδ hK hR (hprod y hy') (hp y hy') (hf y hy')
            (show |(x - y) - (m - y)| ≤ δ by simpa using hxm)) hmajor
  simpa only [Real.norm_eq_abs,
    intervalIntegral.integral_add (he.const_mul _) (hpabs.const_mul _),
    intervalIntegral.integral_const_mul] using h

end DeGregorio.Certificates.Residual
