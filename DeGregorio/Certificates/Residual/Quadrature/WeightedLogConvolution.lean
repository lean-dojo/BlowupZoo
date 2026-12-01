/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Certificates.Residual.Quadrature.LogConvolution
public import DeGregorio.Certificates.Residual.Quadrature.WeightedLogTranslation

/-!
# Reflected convolution with a correlated target factor

Summing the weighted translation estimate before bounding the logarithmic
kernel preserves both the source correlation and its L¹ mass. The source
panels share one full-support logarithmic modulus.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set CAS.Analysis
open DeGregorio.Profiles
open scoped Polynomial

namespace DeGregorio.Certificates.Residual

/-- Reflection preserves the weighted modulus for an odd target factor. -/
private theorem abs_weighted_reflectedPolynomialLogSum_sub_le
    (p : Fin 8000 → ℝ[X]) (f : ℝ → ℝ) (hodd : Function.Odd f)
    {s K M R δ x m : ℝ} (hs : |s| ≤ 1) (hδ : 0 < δ)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hx : x ∈ Icc (-10 : ℝ) 10)
    (hxm : |x - m| ≤ δ)
    (hprod : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |f y * (p i).eval y| ≤ M)
    (hp : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |(p i).eval y| ≤ R)
    (hf : ∀ a ∈ Icc (-10 : ℝ) 10, ∀ b ∈ Icc (-10 : ℝ) 10,
      |f a - f b| ≤ K * |a - b|) :
    |f x * (reflectedPolynomialLogSum p s x - reflectedPolynomialLogSum p s m)| ≤
      (M + 2 * K * δ * R) *
        (∫ y in (-10 : ℝ)..10, |Real.log (x - y) - Real.log (m - y)|) +
      4 * K * δ * ∑ i : Fin 8000,
        ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(p i).eval y| := by
  let e (y : ℝ) := |Real.log (x - y) - Real.log (m - y)|
  have he (a b : ℝ) : IntervalIntegrable e volume a b :=
    intervalIntegrable_abs_log_sub a b x m
  have heneg (a b : ℝ) : IntervalIntegrable (fun y ↦ e (-y)) volume a b := by
    simpa only [zero_sub, neg_neg] using (he (-a) (-b)).comp_sub_left 0
  have hsupport (i : Fin 8000) {y : ℝ}
      (hy : y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i)) :
      y ∈ Icc (-10 : ℝ) 10 := by
    have hl := referenceMesh.strictMono_knot.monotone (Fin.zero_le i.castSucc)
    have hr := referenceMesh.strictMono_knot.monotone (Fin.le_last i.succ)
    rw [referenceMesh_endpoints.1] at hl
    rw [referenceMesh_endpoints.2] at hr
    exact ⟨by linarith [hl.trans hy.1], hy.2.trans hr⟩
  have hnegx : -x ∈ Icc (-10 : ℝ) 10 := by constructor <;> linarith [hx.1, hx.2]
  have hpanel (i : Fin 8000) :
      |f x * ((polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          s * polynomialLogPanel (p i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-x)) -
        (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m +
          s * polynomialLogPanel (p i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-m)))| ≤
        (M + 2 * K * δ * R) *
          ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) +
        4 * K * δ * ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(p
          i).eval y| := by
    have hd := abs_weighted_polynomialLogPanel_sub_le (p i) f
      (referenceMesh.panelLeft_lt_panelRight i).le hδ hK hR hxm (hprod i) (hp i)
      (fun y hy ↦ hf x hx y (hsupport i hy))
    have hr := abs_weighted_polynomialLogPanel_sub_le (p i) f
      (x := -x) (m := -m) (referenceMesh.panelLeft_lt_panelRight i).le hδ hK hR
      (by simpa only [neg_sub_neg, abs_sub_comm] using hxm) (hprod i) (hp i)
      (fun y hy ↦ hf (-x) hnegx y (hsupport i hy))
    have hlogs (z y : ℝ) : Real.log (-z - y) = Real.log (z - -y) := by
      rw [show -z - y = -(z - -y) by cas, Real.log_neg_eq_log]
    rw [hodd x, neg_mul, abs_neg] at hr
    simp only [hlogs] at hr
    have ht := abs_add_le
      (f x * (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m))
      (s * (f x * (polynomialLogPanel (p i) (referenceMesh.panelLeft i)
        (referenceMesh.panelRight i) (-x) -
        polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m))))
    have hmul := mul_le_mul_of_nonneg_right hs
      (abs_nonneg
        (f x * (polynomialLogPanel (p i) (referenceMesh.panelLeft i)
          (referenceMesh.panelRight i) (-x) -
          polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-m))))
    simp only [one_mul] at hmul
    rw [show ∀ a b c d v : ℝ, v * ((a + s * b) - (c + s * d)) =
      v * (a - c) + s * (v * (b - d)) by intros; cas]
    change |_ * (_ - _)| ≤ (M + 2 * K * δ * R) *
      (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) + _ at hd
    change |_ * (_ - _)| ≤ (M + 2 * K * δ * R) *
      (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) + _ at hr
    simp only [abs_mul] at hd hr ht hmul
    linarith
  calc
    _ ≤ ∑ i : Fin 8000,
        ((M + 2 * K * δ * R) *
          ((∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e y) +
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, e (-y)) +
          4 * K * δ * ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(p
            i).eval y|) := by
      rw [reflectedPolynomialLogSum, reflectedPolynomialLogSum, ← Finset.sum_sub_distrib,
        Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hpanel i)
    _ = (M + 2 * K * δ * R) *
        ((∫ y in (0 : ℝ)..10, e y) + ∫ y in (0 : ℝ)..10, e (-y)) +
          4 * K * δ * ∑ i : Fin 8000,
            ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(p i).eval y| := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib, sum_integral_reference_panels he,
          sum_integral_reference_panels heneg]
    _ = _ := by
      rw [intervalIntegral.integral_comp_neg, neg_zero,
        add_comm (∫ y in (0 : ℝ)..10, e y),
        intervalIntegral.integral_add_adjacent_intervals (he _ _) (he _ _)]

/-- One mesh half-width uses the full-support kernel bound `1/64` and the source mass. -/
theorem abs_weighted_reflectedPolynomialLogSum_sub_le_half_cell
    (p : Fin 8000 → ℝ[X]) (f : ℝ → ℝ) (hodd : Function.Odd f)
    {s K M R L x m : ℝ} (hs : |s| ≤ 1)
    (hK : 0 ≤ K) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hx : x ∈ Icc (0 : ℝ) 10) (hm : m ∈ Icc (0 : ℝ) 10)
    (hxm : |x - m| ≤ 1 / 1600)
    (hprod : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |f y * (p i).eval y| ≤ M)
    (hp : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |(p i).eval y| ≤ R)
    (hf : ∀ a ∈ Icc (-10 : ℝ) 10, ∀ b ∈ Icc (-10 : ℝ) 10,
      |f a - f b| ≤ K * |a - b|)
    (hL : (∑ i : Fin 8000,
      ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(p i).eval y|) ≤ L) :
    |f x * (reflectedPolynomialLogSum p s x - reflectedPolynomialLogSum p s m)| ≤
      (M + K * R / 800) / 64 + K * L / 400 := by
  have h := abs_weighted_reflectedPolynomialLogSum_sub_le p f hodd hs
    (by norm_num : (0 : ℝ) < 1 / 1600) hK hR
    (show x ∈ Icc (-10 : ℝ) 10 from ⟨by linarith [hx.1], hx.2⟩)
    hxm hprod hp hf
  have hk := mul_le_mul_of_nonneg_left (integral_abs_log_sub_le_half_cell hx hm hxm)
    (show 0 ≤ M + 2 * K * (1 / 1600) * R by positivity)
  have hl := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4 * K * (1 / 1600) by positivity)
  linarith

end DeGregorio.Certificates.Residual
