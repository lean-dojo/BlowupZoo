/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import PDE.Analysis.Calculus.Laplacian.Dilation

public import Euler.Mean.Localization.MollifierLimit

/-!
# Dilations in L²

Dilation `f ↦ f(a ·)` preserves L² on ℝ³ and scales the squared norm by `a⁻³`. It also preserves
weak harmonicity, with the domain dilated. These identities rescale the unit-ball interior bound
to balls of radius `R`. The dilation formula for the Laplacian is LeanPDE's
`ContDiffAt.laplacian_comp_const_smul`.

## Main results

* `lpNorm_dilation_sq`: `‖f(a ·)‖₂² = a⁻³ ‖f‖₂²`.
* `scalarWeakHarmonicOn_dilation`: dilation preserves weak harmonicity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace EulerMeanHarmonic

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

/-- Dilation by a nonzero factor preserves L². -/
theorem memLp_dilation {V : Type*} [NormedAddCommGroup V]
    (f : ℝ^3 → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : a ≠ 0) :
    MemLp (fun x ↦ f (a • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x ↦ f (a • x)) volume :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume ha)
  apply (memLp_two_iff_integrable_sq_norm hm).2
  exact ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).comp_smul ha

/-- `‖f(a ·)‖₂² = a⁻³ ‖f‖₂²` on ℝ³. -/
theorem lpNorm_dilation_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    (f : ℝ^3 → V) (hf : MemLp f 2 volume) (a : ℝ) (ha : 0 < a) :
    lpNorm (fun x ↦ f (a • x)) 2 volume ^ 2 = (a^3)⁻¹ * lpNorm f 2 volume ^ 2 := by
  rw [lpNorm_sq_eq_integral_norm_sq _ (memLp_dilation f hf a ha.ne'),
    lpNorm_sq_eq_integral_norm_sq f hf]
  rw [Measure.integral_comp_smul_of_nonneg volume (fun x ↦ ‖f x‖^2) a (hR := ha.le)]
  simp [smul_eq_mul]

/-- If `f` is weakly harmonic on `B_R`, then `x ↦ f(R x)` is weakly harmonic on `B_1`. -/
theorem scalarWeakHarmonicOn_dilation (f : ℝ^3 → ℝ) (R : ℝ) (hR : 0 < R)
    (hf : ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) R) f) :
    ScalarWeakHarmonicOn (Metric.ball (0 : ℝ^3) 1) (fun x ↦ f (R • x)) := by
  intro φ hc hs ht
  let ψ : ℝ^3 → ℝ := fun y ↦ φ (R⁻¹ • y)
  have hcψ : HasCompactSupport ψ := hc.comp_smul (inv_ne_zero hR.ne')
  have hsψ : ContDiff ℝ ∞ ψ := hs.comp (contDiff_id.const_smul R⁻¹)
  have htψ : tsupport ψ ⊆ Metric.ball (0 : ℝ^3) R := by
    intro x hx
    have hx' : R⁻¹ • x ∈ tsupport φ :=
      tsupport_comp_subset_preimage φ (continuous_const_smul R⁻¹) hx
    have hn : ‖R⁻¹ • x‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using ht hx'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)] at hn
    simp only [Metric.mem_ball, dist_zero_right]
    calc
      ‖x‖ = R * (R⁻¹ * ‖x‖) := by field_simp
      _ < R * 1 := mul_lt_mul_of_pos_left hn hR
      _ = R := mul_one _
  have H := hf ψ hcψ hsψ htψ
  have hΔ (x : ℝ^3) : Δ ψ x = R⁻¹ ^ 2 * Δ φ (R⁻¹ • x) :=
    (hs.contDiffAt.of_le (by simp)).laplacian_comp_const_smul R⁻¹
  simp_rw [hΔ] at H
  have H' : (R⁻¹)^2 * (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 := by
    rw [← integral_const_mul]
    convert H using 1
    congr 1
    funext x
    ring
  have hz : (∫ x, f x * Δ φ (R⁻¹ • x)) = 0 :=
    (mul_eq_zero.mp H').resolve_left (pow_ne_zero 2 (inv_ne_zero hR.ne'))
  have hi := Measure.integral_comp_smul volume
    (fun x ↦ f x * Δ φ (R⁻¹ • x)) R
  have heval (x : ℝ^3) : R⁻¹ • (R • x) = x := by
    rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
  simp_rw [heval] at hi
  rw [hz, smul_zero] at hi
  exact hi

end EulerMeanHarmonic
