/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.Uniqueness.ProductBound
public import PDE.Analysis.Scalar.Inequalities.Basic

/-!
# The kernel `|z|⁻³` times a difference of cutoffs, split at the radius `r`

The kernel `|x - y|⁻³ |χ(y)³ - χ(x)³|` of the far part of the pressure term is bounded by a near
kernel `N_r = |z|⁻²` on `|z| < r` and a far kernel `F_r = |z|⁻³` on `|z| ≥ r`.
`Breakdown.Internal.FarStress.kernel_weight_le` says: for `r > 0`, `c ≥ 0` and `a, b` in `[0, 1]`
with `|b - a| ≤ c |z| / r`, `|z|⁻³ |b³ - a³| ≤ (3c / 2r) N_r(z) (a² + b²) + F_r(z)`.
`NavierStokes.Unforced.Uniqueness.StressFarAux3` uses it with the norms of the two kernels.

## Motivation

The far part of the pressure term has the kernel `|x - y|⁻³ |χ(y)³ - χ(x)³|`. This module splits
it into a part near the diagonal with the weaker singularity `|z|⁻²` and a part away from the
diagonal, and gives the integrability of both. It serves the uniqueness of smooth solutions of
bounded energy, step 3 of the chain from a profile to the breakdown on `ℝ³` (question `unforced`).

## The idea

For `a, b` in `[0, 1]`, `|b³ - a³| ≤ (3/2) |b - a| (a² + b²)` and `|b³ - a³| ≤ 1`. If
`|b - a| ≤ c |z| / r`, the first bound is used for `|z| < r` and gains a factor `|z| / r`, and
the second for `|z| ≥ r`. So
`|z|⁻³ |b³ - a³| ≤ (3c / 2r) N_r(z) (a² + b²) + F_r(z)` with the near kernel `N_r = |z|⁻²` on
the ball of radius `r` and the far kernel `F_r = |z|⁻³` outside it. The near kernel is in
`L^{6/5}` and the far kernel in `L²`, with explicit norms. Hölder's inequality then bounds
`∫ k(x - y) f(y) dy` for `f` in `L⁶` or in `L²`.

## Main results

All names are in the namespace `Breakdown.Internal.FarStress`.

* **definition** `Breakdown.Internal.FarStress.nearKernel`,
  `Breakdown.Internal.FarStress.farKernel`: `|z|⁻²` for `|z| < r` and zero otherwise; `|z|⁻³` for
  `|z| ≥ r` and zero otherwise.
* **general lemma** `Breakdown.Internal.FarStress.lintegral_nearKernel_rpow_le`,
  `Breakdown.Internal.FarStress.lintegral_farKernel_sq_le`: for `r > 0`,
  `∫ N_r^{6/5} ≤ (20π/3) r^{3/5}` and `∫ F_r² ≤ (4π/3) r⁻³`.
* **general lemma** `Breakdown.Internal.FarStress.lintegral_translate_lpProd_six`,
  `Breakdown.Internal.FarStress.lintegral_translate_lpProd_two`: for every `x`,
  `∫ k(x - y) f(y) dy ≤ ‖k‖_{L^{6/5}} ‖f‖_{L⁶}` and `∫ k(x - y) f(y) dy ≤ ‖k‖_{L²} ‖f‖_{L²}`.
* **general lemma** `Breakdown.Internal.FarStress.kernel_weight_le`: the splitting of the kernel
  stated above, for `r > 0`, `c ≥ 0` and `a, b` in `[0, 1]` with `|b - a| ≤ c |z| / r`.
* And 6 further lemmas on measurability and on powers of nonnegative numbers.

## Relations

Uses `Breakdown.lintegral_inner_kernel_le` and `Breakdown.lintegral_outer_kernel_le` of
`NavierStokes.Unforced.Uniqueness.ProductBound`. Used by
`NavierStokes.Unforced.Uniqueness.StressFarAux2` and
`NavierStokes.Unforced.Uniqueness.StressFarAux3`.

The module uses the shared lemmas `PDE.Analysis.abs_pow_three_sub_le_abs_sub` of
`PDE.Analysis.Scalar.Inequalities.Basic`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open scoped ContDiff ENNReal
open MeasureTheory Set Real

noncomputable section

namespace Breakdown.Internal.FarStress

def nearKernel (r : ℝ) (z : Space) : ℝ≥0∞ :=
  (Metric.ball (0 : Space) r).indicator (fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2)) z

def farKernel (r : ℝ) (z : Space) : ℝ≥0∞ :=
  (Metric.ball (0 : Space) r)ᶜ.indicator (fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 3)) z

theorem measurable_nearKernel (r : ℝ) : Measurable (nearKernel r) := by
  unfold nearKernel
  exact Measurable.indicator (by fun_prop) measurableSet_ball

theorem measurable_farKernel (r : ℝ) : Measurable (farKernel r) := by
  unfold farKernel
  exact Measurable.indicator (by fun_prop) measurableSet_ball.compl

theorem lintegral_nearKernel_rpow_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, nearKernel r z ^ (6 / 5 : ℝ) ≤ ENNReal.ofReal (20 * π / 3 * r ^ (3 / 5 : ℝ)) := by
  have h : (fun z => nearKernel r z ^ (6 / 5 : ℝ)) =
      (Metric.ball (0 : Space) r).indicator
        (fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 2) ^ (6 / 5 : ℝ)) := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space) r
    · simp only [nearKernel, Set.indicator_of_mem hz]
    · simp only [nearKernel, Set.indicator_of_notMem hz]
      exact ENNReal.zero_rpow_of_pos (by norm_num)
  rw [h, lintegral_indicator measurableSet_ball]
  exact lintegral_inner_kernel_le hr

theorem lintegral_farKernel_sq_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ z, farKernel r z ^ (2 : ℝ) ≤ ENNReal.ofReal (4 * π / 3 * r⁻¹ ^ 3) := by
  have h : (fun z => farKernel r z ^ (2 : ℝ)) =
      (Metric.ball (0 : Space) r)ᶜ.indicator
        (fun z => ENNReal.ofReal (‖z‖⁻¹ ^ 3) ^ (2 : ℝ)) := by
    funext z
    by_cases hz : z ∈ (Metric.ball (0 : Space) r)ᶜ
    · simp only [farKernel, Set.indicator_of_mem hz]
    · simp only [farKernel, Set.indicator_of_notMem hz]
      exact ENNReal.zero_rpow_of_pos (by norm_num)
  rw [h, lintegral_indicator measurableSet_ball.compl]
  exact lintegral_outer_kernel_le hr

theorem lintegral_translate_lpProd_six {k f : Space → ℝ≥0∞} (hk : Measurable k)
    (hf : AEMeasurable f volume) (x : Space) :
    ∫⁻ y, k (x - y) * f y ≤
      (∫⁻ z, k z ^ (6 / 5 : ℝ)) ^ (5 / 6 : ℝ) * (∫⁻ y, f y ^ (6 : ℝ)) ^ (1 / 6 : ℝ) := by
  have hpq : (6 / 5 : ℝ).HolderConjugate 6 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hkx : AEMeasurable (fun y => k (x - y)) volume :=
    (hk.comp (measurable_id.const_sub x)).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hkx hf
  have e : ∫⁻ y, k (x - y) ^ (6 / 5 : ℝ) = ∫⁻ z, k z ^ (6 / 5 : ℝ) :=
    lintegral_sub_left_eq_self (fun z => k z ^ (6 / 5 : ℝ)) x
  simp only [Pi.mul_apply] at h
  rw [e, show (1 / (6 / 5 : ℝ)) = 5 / 6 by norm_num] at h
  exact h

theorem lintegral_translate_lpProd_two {k f : Space → ℝ≥0∞} (hk : Measurable k)
    (hf : AEMeasurable f volume) (x : Space) :
    ∫⁻ y, k (x - y) * f y ≤
      (∫⁻ z, k z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * (∫⁻ y, f y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hpq : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hkx : AEMeasurable (fun y => k (x - y)) volume :=
    (hk.comp (measurable_id.const_sub x)).aemeasurable
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hkx hf
  have e : ∫⁻ y, k (x - y) ^ (2 : ℝ) = ∫⁻ z, k z ^ (2 : ℝ) :=
    lintegral_sub_left_eq_self (fun z => k z ^ (2 : ℝ)) x
  simp only [Pi.mul_apply] at h
  rw [e] at h
  exact h

/-- For `r > 0`, `c ≥ 0` and `a`, `b` in `[0, 1]` with `|b - a| ≤ c |z| / r`, `|z|⁻³ |b³ - a³| ≤ (3c
/ 2r) nearKernel r z (a² + b²) + farKernel r z`. Here `nearKernel r z` is `|z|⁻²` for `|z| < r` and
zero otherwise, and `farKernel r z` is `|z|⁻³` for `|z| ≥ r` and zero otherwise. -/
theorem kernel_weight_le {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) {a b : ℝ} (z : Space)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hslope : |b - a| ≤ c * ‖z‖ / r) :
    ENNReal.ofReal (‖z‖⁻¹ ^ 3 * |b ^ 3 - a ^ 3|) ≤
      ENNReal.ofReal (3 / 2 * c / r) * nearKernel r z * ENNReal.ofReal (a ^ 2) +
        ENNReal.ofReal (3 / 2 * c / r) * nearKernel r z * ENNReal.ofReal (b ^ 2) +
          farKernel r z := by
  by_cases hz : ‖z‖ < r
  · have hm : z ∈ Metric.ball (0 : Space) r := mem_ball_zero_iff.mpr hz
    have hm' : z ∉ (Metric.ball (0 : Space) r)ᶜ := fun h => h hm
    simp only [nearKernel, farKernel, Set.indicator_of_mem hm, Set.indicator_of_notMem hm',
      add_zero]
    have hK : 0 ≤ 3 / 2 * c / r := by positivity
    have hn2 : (0 : ℝ) ≤ ‖z‖⁻¹ ^ 2 := by positivity
    have hKn : (0 : ℝ) ≤ 3 / 2 * c / r * ‖z‖⁻¹ ^ 2 := by positivity
    have e : ENNReal.ofReal (3 / 2 * c / r) * ENNReal.ofReal (‖z‖⁻¹ ^ 2) * ENNReal.ofReal (a ^ 2) +
        ENNReal.ofReal (3 / 2 * c / r) * ENNReal.ofReal (‖z‖⁻¹ ^ 2) * ENNReal.ofReal (b ^ 2) =
        ENNReal.ofReal (3 / 2 * c / r * ‖z‖⁻¹ ^ 2 * a ^ 2 + 3 / 2 * c / r * ‖z‖⁻¹ ^ 2 * b ^ 2) := by
      rw [ENNReal.ofReal_add (mul_nonneg hKn (sq_nonneg a)) (mul_nonneg hKn (sq_nonneg b)),
        ENNReal.ofReal_mul hKn, ENNReal.ofReal_mul hKn, ENNReal.ofReal_mul hK]
    rw [e]
    apply ENNReal.ofReal_le_ofReal
    by_cases h0 : z = 0
    · simp [h0]
    have hn : 0 < ‖z‖ := norm_pos_iff.mpr h0
    have hc3 := abs_pow_three_sub_le_abs_sub ha0 hb0 (a := a) (b := b)
    have hinv : 0 ≤ ‖z‖⁻¹ ^ 3 := by positivity
    calc ‖z‖⁻¹ ^ 3 * |b ^ 3 - a ^ 3| ≤ ‖z‖⁻¹ ^ 3 * (3 / 2 * (c * ‖z‖ / r) * (a ^ 2 + b ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ hinv
          apply hc3.trans
          gcongr
      _ = 3 / 2 * c / r * ‖z‖⁻¹ ^ 2 * a ^ 2 + 3 / 2 * c / r * ‖z‖⁻¹ ^ 2 * b ^ 2 := by
          field_simp
  · have hm : z ∉ Metric.ball (0 : Space) r := fun h => hz (mem_ball_zero_iff.mp h)
    have hm' : z ∈ (Metric.ball (0 : Space) r)ᶜ := hm
    simp only [nearKernel, farKernel, Set.indicator_of_mem hm', Set.indicator_of_notMem hm,
      mul_zero, zero_mul, zero_add]
    apply ENNReal.ofReal_le_ofReal
    have hinv : 0 ≤ ‖z‖⁻¹ ^ 3 := by positivity
    calc ‖z‖⁻¹ ^ 3 * |b ^ 3 - a ^ 3| ≤ ‖z‖⁻¹ ^ 3 * 1 :=
          mul_le_mul_of_nonneg_left (abs_pow_three_sub_le_one ha0 ha1 hb0 hb1) hinv
      _ = ‖z‖⁻¹ ^ 3 := mul_one _

end Breakdown.Internal.FarStress
