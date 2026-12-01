/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ThirdJetBounds
public import DeGregorio.Certificates.Residual.Quadrature.LogConvolution

/-!
# Third-source variation on the fine comparison interval

Targets in `[1/2,19/2]` stay at least `1/4` from the last 200 source panels.
The local source uses the integrated logarithmic translation modulus.
The remaining source uses its checked L¹ mass and the separated logarithm
bound. This avoids using the large endpoint third jet near every target.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open MeasureTheory Set PDE.Analysis CAS.Splines Profiles Certificates.Residual
open CAS.Analysis
open Certificates.Residual.Convolution
open scoped Polynomial

/-- The third-jet source integral, before the two canonical support terms are added. -/
def thirdSource (x : ℝ) : ℝ :=
  reflectedPolynomialLogSum
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative) 1 x

private theorem far_panel_variation (p : ℝ[X]) {a b z m : ℝ} (hab : a ≤ b)
    (ha : 39 / 4 ≤ a) (hz : z ≤ 19 / 2) (hm : m ≤ 19 / 2)
    (hzm : |z - m| ≤ 1 / 1600) :
    |polynomialLogPanel p a b z - polynomialLogPanel p a b m| ≤
      (1 / 400 : ℝ) * ∫ y in a..b, |p.eval y| := by
  have hlog (w : ℝ) :
      IntervalIntegrable (fun y ↦ p.eval y * Real.log (w - y)) volume a b := by
    simpa only [← neg_sub w, Real.log_neg_eq_log] using
      intervalIntegrable_polynomial_mul_log p a b w
  have hkernel (y : ℝ) (hy : y ∈ Icc a b) :
      |Real.log (z - y) - Real.log (m - y)| ≤ 1 / 400 := by
    have h := abs_log_sub_log_le (a := y - z) (b := y - m) (ε := 1 / 4)
      (by norm_num) (by linarith [hy.1]) (by linarith [hy.1])
    rw [show z - y = -(y - z) by cas, show m - y = -(y - m) by cas,
      Real.log_neg_eq_log, Real.log_neg_eq_log]
    have heq : |(y - z) - (y - m)| = |z - m| := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
    rw [heq] at h
    linarith
  rw [← integral_polynomial_mul_log_sub, ← integral_polynomial_mul_log_sub,
    ← intervalIntegral.integral_sub (hlog z) (hlog m)]
  simp_rw [← mul_sub]
  have hb := intervalIntegral.norm_integral_le_of_norm_le hab
    (show ∀ᵐ y ∂volume, y ∈ Ioc a b →
      ‖p.eval y * (Real.log (z - y) - Real.log (m - y))‖ ≤
        (1 / 400 : ℝ) * |p.eval y| from Filter.Eventually.of_forall fun y hy ↦ by
      rw [Real.norm_eq_abs, abs_mul, mul_comm (1 / 400)]
      exact mul_le_mul_of_nonneg_left (hkernel y ⟨hy.1.le, hy.2⟩) (abs_nonneg _))
    ((p.continuous.abs.intervalIntegrable a b).const_mul (1 / 400))
  simpa only [Real.norm_eq_abs, intervalIntegral.integral_const_mul] using hb

/-- A half-cell displacement changes the entire third-source convolution by at most `1/50`. -/
theorem abs_thirdSource_sub_le
    (hcheck : ∀ i : Fin 8000, i.val < 7800 → thirdJetBoundCheck i.val = true)
    {x m : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (19 / 2))
    (hm : m ∈ Icc (1 / 2 : ℝ) (19 / 2)) (hxm : |x - m| ≤ 1 / 1600) :
    |thirdSource x - thirdSource m| ≤ 1 / 50 := by
  let near (i : Fin 8000) : ℝ[X] := if i.val < 7800 then
    (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative else 0
  let far (i : Fin 8000) : ℝ[X] := if i.val < 7800 then 0 else
    (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative
  have hnear : |reflectedPolynomialLogSum near 1 x -
      reflectedPolynomialLogSum near 1 m| ≤ 1 / 128 := by
    have h := abs_reflectedPolynomialLogSum_sub_le_half_cell near
      (s := 1) (M := 1 / 2) (by norm_num) (by norm_num)
      (fun i y _ ↦ by
        by_cases hi : i.val < 7800
        · simpa only [near, ite_eq_left hi] using
            abs_candidate_third_jet_le_half i (hcheck i hi) y
        · simp only [near, ite_eq_right hi, Polynomial.eval_zero, abs_zero]
          norm_num)
      (show x ∈ Icc (0 : ℝ) 10 by constructor <;> linarith [hx.1, hx.2])
      (show m ∈ Icc (0 : ℝ) 10 by constructor <;> linarith [hm.1, hm.2]) hxm
    norm_num at h ⊢
    exact h
  let mass (i : Fin 8000) :=
    ∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |(far i).eval y|
  have hmass : (∑ i : Fin 8000, mass i) ≤ (163 / 100 : ℝ) := by
    apply le_trans _ ThirdSource.sum_integral_abs_third_jet_le
    apply Finset.sum_le_sum
    intro i _
    dsimp only [mass]
    by_cases hi : i.val < 7800
    · simp only [far, ite_eq_left hi, Polynomial.eval_zero, abs_zero,
        intervalIntegral.integral_zero]
      exact intervalIntegral.integral_nonneg (referenceMesh.panelLeft_lt_panelRight i).le
        (fun y _ ↦ abs_nonneg _)
    · simp only [far, ite_eq_right hi, le_refl]
  have hfar_panel (i : Fin 8000) :
      |(polynomialLogPanel (far i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          polynomialLogPanel (far i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-x)) -
        (polynomialLogPanel (far i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) m +
          polynomialLogPanel (far i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-m))| ≤
        (1 / 200 : ℝ) * mass i := by
    by_cases hi : i.val < 7800
    · simp [far, hi, polynomialLogPanel, mass]
    have ha : (39 / 4 : ℝ) ≤ referenceMesh.panelLeft i := by
      have hi' : (7800 : ℝ) ≤ i.val := by exact_mod_cast (show 7800 ≤ i.val by omega)
      change 39 / 4 ≤ (i.val : ℝ) / 800
      linarith
    have hd := far_panel_variation (far i) (referenceMesh.panelLeft_lt_panelRight i).le
      ha hx.2 hm.2 hxm
    have hr := far_panel_variation (far i) (referenceMesh.panelLeft_lt_panelRight i).le
      ha (by linarith [hx.1] : -x ≤ 19 / 2) (by linarith [hm.1] : -m ≤ 19 / 2)
      (by simpa only [neg_sub_neg, abs_sub_comm m x] using hxm)
    rw [show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; cas]
    exact (abs_add_le _ _).trans (by dsimp only [mass]; linarith)
  have hfar : |reflectedPolynomialLogSum far 1 x -
      reflectedPolynomialLogSum far 1 m| ≤ 163 / 20000 := by
    simp only [reflectedPolynomialLogSum, one_mul, ← Finset.sum_sub_distrib]
    have h := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun i _ ↦ hfar_panel i)
    rw [← Finset.mul_sum] at h
    linarith
  have heq (z : ℝ) :
      thirdSource z = reflectedPolynomialLogSum near 1 z +
        reflectedPolynomialLogSum far 1 z := by
    simp only [thirdSource, reflectedPolynomialLogSum, ← Finset.sum_add_distrib, one_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < 7800 <;> simp [near, far, hi, polynomialLogPanel]
  rw [heq x, heq m,
    show ∀ a b c d : ℝ, (a + b) - (c + d) = (a - c) + (b - d) by intros; cas]
  exact (abs_add_le _ _).trans (by linarith)

end DeGregorio.Stability.Refined.Canonical
