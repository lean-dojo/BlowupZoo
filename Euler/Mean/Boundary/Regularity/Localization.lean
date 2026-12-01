/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Harmonic.Weak.Scaling
public import CAS.CEGA
public import Mathlib.Tactic.Inclusion.Extension.Core.Core
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The localization estimate for the initial trace

Estimate (3.23) holds: for divergence-free `z`, the mass of `z` on the small ball `{|ℓy| < r}` is
at most `C₁ Z² + C₂ r³ ‖z‖²`, where `Z = ‖N^{1/2} χ curl z‖` is the boundary energy. The proof
follows the paper: split `z = w + (z - w)` with `w = N curl(χ curl z)`, bound `w` by `Z`, and use
the interior estimate for the harmonic part `z - w` (from `Euler.Mean.Harmonic.Weak.Scaling`).

## Main definitions

* `boundaryLocalizationC1`: the constant `C₁` of (3.23).
* `boundaryLocalizationC2`: the constant `C₂` of (3.23).

## Main results

* `localL2Energy_ball_le`: the localization estimate (3.23) with `Z = ‖weakPotential χ z‖`.
* `localL2Energy_ball_le_form`: the same estimate with `Z² = ⟨A z, z⟩`.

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

open MeasureTheory InnerProductSpace EulerMeanSolenoidal EulerMeanBoundary Euler.MeanCurlTensor

/-- The dimensional constant `C₁ = 36 (2 + 4 C_B)` in the localization estimate (3.23), with
`C_B` the weak harmonic small-ball constant. -/
def boundaryLocalizationC1 : ℝ := 36 * (2 + 4 * weakHarmonicSmallBallConstant)
/-- The dimensional constant `C₂ = 4 C_B` in the localization estimate (3.23). -/
def boundaryLocalizationC2 : ℝ := 4 * weakHarmonicSmallBallConstant

/-- `C₁ ≥ 0`. -/
theorem boundaryLocalizationC1_nonneg : 0 ≤ boundaryLocalizationC1 := by
  unfold boundaryLocalizationC1
  have hc := weakHarmonicSmallBallConstant_nonneg
  positivity

/-- `C₂ ≥ 0`. -/
theorem boundaryLocalizationC2_nonneg : 0 ≤ boundaryLocalizationC2 := by
  unfold boundaryLocalizationC2
  exact mul_nonneg (by norm_num) weakHarmonicSmallBallConstant_nonneg

/-- The elementary bound `‖z - w‖² ≤ 2‖z‖² + 2‖w‖²` in L². -/
private theorem norm_sub_sq_le_twice_L2 (z w : L2) :
    ‖z-w‖^2 ≤ 2*‖z‖^2 + 2*‖w‖^2 := by
  have h := norm_sub_le z w
  have hz := norm_nonneg z
  have hw := norm_nonneg w
  have hzw := norm_nonneg (z-w)
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

/-- The local mass estimate (3.23), with fixed dimensional constants. -/
theorem localL2Energy_ball_le (χ : Cutoff) (R : ℝ) (hR : 0 < R) (z : L2)
    (hz : z ∈ solenoidalSpace)
    (hχ : ∀ x ∈ Metric.ball (0 : ℝ^3) R, χ.field x = 1)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4) :
    localL2Energy (Metric.ball (0 : ℝ^3) (R*r)) z ≤
      boundaryLocalizationC1 * ‖weakPotential χ z‖^2 +
      boundaryLocalizationC2 * r^3 * ‖z‖^2 := by
  let w := potentialCurl χ z
  have hh : WeakHarmonicOn (Metric.ball (0 : ℝ^3) R) (z-w) :=
    weakHarmonicOn_sub_potentialCurl χ _ z hz hχ
  have hloc := weakHarmonic_scaled_smallBall_energy (z-w) R hR hh r hr hrquarter
  have hw : ‖w‖^2 ≤ 36 * ‖weakPotential χ z‖^2 := by
    have H := pow_le_pow_left₀ (norm_nonneg w) (norm_potentialCurl_le χ z) 2
    simpa only [mul_pow, show (6:ℝ)^2 = 36 by norm_num] using H
  have hc := weakHarmonicSmallBallConstant_nonneg
  have hr3 : 0 ≤ r^3 := pow_nonneg hr _
  have hr31 : r^3 ≤ 1 := by cega
  have hsplit := norm_sub_sq_le_twice_L2 z w
  calc
    _ ≤ 2 * localL2Energy (Metric.ball (0 : ℝ^3) (R*r)) (z-w) + 2 * ‖w‖^2 :=
      localL2Energy_le_of_decomposition _ z w
    _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * ‖z-w‖^2) + 2 * ‖w‖^2 := by
      linarith
    _ ≤ 2 * (weakHarmonicSmallBallConstant * r^3 * (2*‖z‖^2+2*‖w‖^2)) +
        2 * ‖w‖^2 := by
      have H := mul_le_mul_of_nonneg_left hsplit (mul_nonneg hc hr3)
      linarith only [H]
    _ = 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant * r^3) * ‖w‖^2 := by ring
    _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant) * ‖w‖^2 := by
      have hfactor : 2 + 4 * weakHarmonicSmallBallConstant * r^3 ≤
          2 + 4 * weakHarmonicSmallBallConstant := by
        have H := mul_le_mul_of_nonneg_left hr31
          (show 0 ≤ 4 * weakHarmonicSmallBallConstant by positivity)
        linarith only [H]
      have H := mul_le_mul_of_nonneg_right hfactor (sq_nonneg ‖w‖)
      linarith only [H]
    _ ≤ 4 * weakHarmonicSmallBallConstant * r^3 * ‖z‖^2 +
        (2 + 4 * weakHarmonicSmallBallConstant) * (36 * ‖weakPotential χ z‖^2) := by
      have H := mul_le_mul_of_nonneg_left hw
        (show 0 ≤ 2 + 4 * weakHarmonicSmallBallConstant by positivity)
      linarith only [H]
    _ = _ := by unfold boundaryLocalizationC1 boundaryLocalizationC2; ring

/-- The same estimate directly in terms of the boundary quadratic form. -/
theorem localL2Energy_ball_le_form (χ : Cutoff) (R : ℝ) (hR : 0 < R) (z : L2)
    (hz : z ∈ solenoidalSpace)
    (hχ : ∀ x ∈ Metric.ball (0 : ℝ^3) R, χ.field x = 1)
    (r : ℝ) (hr : 0 ≤ r) (hrquarter : r ≤ 1 / 4) :
    localL2Energy (Metric.ball (0 : ℝ^3) (R*r)) z ≤
      boundaryLocalizationC1 * ⟪boundaryOperator χ z, z⟫_ℝ +
      boundaryLocalizationC2 * r^3 * ‖z‖^2 := by
  rw [boundaryOperator_energy]
  exact localL2Energy_ball_le χ R hR z hz hχ r hr hrquarter

end EulerMeanHarmonic
