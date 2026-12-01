/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import DeGregorio.Stability.Refined.Canonical.ThirdSourceVariation
public import DeGregorio.Certificates.Residual.Canonical.DerivativeTransfer

/-!
# Canonical transfer for the second and third logarithmic source sums

The exact spline and the rational candidate have the same knot values.
Their checked slope difference controls both polynomial jets. Integrating
against the absolute logarithm gives uniform source-sum error bounds,
including at all coarse and fine knots. Support terms are kept separate.
-/

@[expose] public section

noncomputable section

namespace DeGregorio.Stability.Refined.Canonical

open MeasureTheory Set PDE.Analysis CAS.Splines Profiles Certificates.Residual
open CAS.Analysis
open scoped Polynomial

private theorem integral_abs_log_le :
    (∫ y in (-20 : ℝ)..20, |Real.log y|) ≤ 100 := by
  have hlo :
      (∫ y in (0 : ℝ)..1, |Real.log y|) = ∫ y in (0 : ℝ)..1, -Real.log y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact abs_of_nonpos (Real.log_nonpos hy.1 hy.2)
  have hhi :
      (∫ y in (1 : ℝ)..20, |Real.log y|) = ∫ y in (1 : ℝ)..20, Real.log y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (by norm_num : (1 : ℝ) ≤ 20)] at hy
    exact abs_of_nonneg (Real.log_nonneg hy.1)
  have hpos : (∫ y in (0 : ℝ)..20, |Real.log y|) = 20 * Real.log 20 - 18 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      intervalIntegral.intervalIntegrable_log'.abs intervalIntegral.intervalIntegrable_log'.abs,
      hlo, hhi, intervalIntegral.integral_neg, integral_log, integral_log]
    norm_num
    cas
  have hneg : (∫ y in (-20 : ℝ)..0, |Real.log y|) =
      ∫ y in (0 : ℝ)..20, |Real.log y| := by
    have h := intervalIntegral.integral_comp_neg (f := fun y : ℝ ↦ |Real.log y|)
      (a := 0) (b := 20)
    simpa only [Real.log_neg_eq_log, neg_zero] using h.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals
    intervalIntegral.intervalIntegrable_log'.abs intervalIntegral.intervalIntegrable_log'.abs,
    hneg, hpos]
  have log_upper (t : ℝ) (ht : t ∈ Icc (20 : ℝ) 20) : Real.log t ≤ 3 := by cega
  have hlog := log_upper 20 ⟨le_rfl, le_rfl⟩
  linarith

private theorem panel_log_mass_le (i : Fin 8000) {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    (∫ y in referenceMesh.panelLeft i..referenceMesh.panelRight i, |Real.log (x - y)|) ≤ 100 := by
  have ha : 0 ≤ referenceMesh.panelLeft i := by
    change 0 ≤ (i.val : ℝ) / 800
    positivity
  have hb : referenceMesh.panelRight i ≤ 10 := by
    have hi : (i.val : ℝ) + 1 ≤ 8000 := by exact_mod_cast (show i.val + 1 ≤ 8000 by omega)
    change ((i.val + 1 : ℕ) : ℝ) / 800 ≤ 10
    push_cast
    linarith
  rw [intervalIntegral.integral_comp_sub_left (fun y : ℝ ↦ |Real.log y|) x]
  exact (intervalIntegral.integral_mono_interval
    (by linarith [hx.1] : (-20 : ℝ) ≤ x - referenceMesh.panelRight i)
    (by linarith [referenceMesh.panelLeft_lt_panelRight i] :
      x - referenceMesh.panelRight i ≤ x - referenceMesh.panelLeft i)
    (by linarith [hx.2] : x - referenceMesh.panelLeft i ≤ (20 : ℝ))
    (Filter.Eventually.of_forall fun y ↦ abs_nonneg (Real.log y))
    intervalIntegral.intervalIntegrable_log'.abs).trans integral_abs_log_le

private theorem panel_source_error_le (p q : ℝ[X]) (i : Fin 8000) {M x : ℝ}
    (hM : 0 ≤ M) (hx : x ∈ Icc (-10 : ℝ) 10)
    (hp : ∀ y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i),
      |p.eval y - q.eval y| ≤ M) :
    |polynomialLogPanel p (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
      polynomialLogPanel q (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x|
        ≤ 100 * M := by
  have hlog (r : ℝ[X]) :
      IntervalIntegrable (fun y ↦ r.eval y * Real.log (x - y)) volume
        (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [← neg_sub x, Real.log_neg_eq_log] using
      intervalIntegrable_polynomial_mul_log r (referenceMesh.panelLeft i)
        (referenceMesh.panelRight i) x
  have hk : IntervalIntegrable (fun y ↦ |Real.log (x - y)|) volume
      (referenceMesh.panelLeft i) (referenceMesh.panelRight i) := by
    simpa only [sub_sub_cancel] using
      ((intervalIntegral.intervalIntegrable_log' :
        IntervalIntegrable Real.log volume (x - referenceMesh.panelLeft i)
          (x - referenceMesh.panelRight i)).comp_sub_left x).abs
  rw [← integral_polynomial_mul_log_sub, ← integral_polynomial_mul_log_sub,
    ← intervalIntegral.integral_sub (hlog p) (hlog q)]
  simp_rw [← sub_mul]
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (referenceMesh.panelLeft_lt_panelRight i).le
    (show ∀ᵐ y ∂volume, y ∈ Ioc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      ‖(p.eval y - q.eval y) * Real.log (x - y)‖ ≤ M * |Real.log (x - y)| from
      Filter.Eventually.of_forall fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hp y ⟨hy.1.le, hy.2⟩) (abs_nonneg _))
    (hk.const_mul M)
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul] at h
  exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left (panel_log_mass_le i hx) hM])

private theorem source_error_le (p q : Fin 8000 → ℝ[X]) {M s x : ℝ}
    (hM : 0 ≤ M) (hs : |s| ≤ 1) (hx : x ∈ Icc (-10 : ℝ) 10)
    (hp : ∀ i y, y ∈ Icc (referenceMesh.panelLeft i) (referenceMesh.panelRight i) →
      |(p i).eval y - (q i).eval y| ≤ M) :
    |reflectedPolynomialLogSum p s x - reflectedPolynomialLogSum q s x| ≤ 1600000 * M := by
  have hn : -x ∈ Icc (-10 : ℝ) 10 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi (i : Fin 8000) :
      |(polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          s * polynomialLogPanel (p i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-x)) -
        (polynomialLogPanel (q i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x +
          s * polynomialLogPanel (q i) (referenceMesh.panelLeft i)
            (referenceMesh.panelRight i) (-x))| ≤
      200 * M := by
    have hd := panel_source_error_le (p i) (q i) i hM hx (hp i)
    have hr := panel_source_error_le (p i) (q i) i hM hn (hp i)
    rw [show ∀ a b c d : ℝ, (a + s * b) - (c + s * d) =
      (a - c) + s * (b - d) by intros; cas]
    have ht := abs_add_le
      (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x -
        polynomialLogPanel (q i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) x)
      (s * (polynomialLogPanel (p i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x) -
        polynomialLogPanel (q i) (referenceMesh.panelLeft i) (referenceMesh.panelRight i) (-x)))
    rw [abs_mul] at ht
    have hm := mul_le_mul hs hr (abs_nonneg _) (by positivity : 0 ≤ (1 : ℝ))
    linarith
  simp only [reflectedPolynomialLogSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Fin 8000, 200 * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hi i)
    _ = 1600000 * M := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat]
      cas

/-- Canonical transfer of the second-jet source includes every target knot. -/
theorem abs_second_source_error_le {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    |reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative) (-1) x -
      reflectedPolynomialLogSum
        (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative) (-1) x| ≤
      1 / 10 ^ 5 := by
  have h := source_error_le
    (fun i ↦ (profilePanel exactSlopes i).derivative.derivative)
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative)
    (M := 4800 * GlobalReplay.slopeError) (by norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator])
    (by norm_num : |(-1 : ℝ)| ≤ 1) hx (fun i _ hy ↦ abs_panel_second_error_le i hy)
  apply h.trans
  norm_num [GlobalReplay.slopeError,
    GlobalReplay.residualBudget, GlobalReplay.denominator]

/-- The third-source transfer uses the certified canonical slope uncertainty. -/
theorem abs_third_source_error_le {x : ℝ} (hx : x ∈ Icc (-10 : ℝ) 10) :
    |reflectedPolynomialLogSum
        (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative) 1 x -
      thirdSource x| ≤ 1 / 50 := by
  have h := source_error_le
    (fun i ↦ (profilePanel exactSlopes i).derivative.derivative.derivative)
    (fun i ↦ (profilePanel GlobalReplay.candidateSlopes i).derivative.derivative.derivative)
    (M := 1 / 10 ^ 8) (by norm_num) (by norm_num : |(1 : ℝ)| ≤ 1) hx
    (fun i y _ ↦ abs_third_jet_error_le i y)
  exact h.trans (by norm_num)

end DeGregorio.Stability.Refined.Canonical
