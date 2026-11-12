/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
import NavierStokes.R3.Comparison.Setup

/-!
# Cancellation in the heat-kernel commutator

The multiplier is the square of a cutoff valued in `[0, 1]`.  Its difference
is bounded by its Lipschitz variation near the diagonal and by `1` everywhere.
The resulting minimum is the cancellation factor used before interchanging
the heat-time and spatial integrals.

## Main definitions

* `cutoffSquareDifference`: the cancellation factor `φ(y)² - φ(x)²`.
* `cancelledTimeKernel`: the time-integrated kernel with cancellation inserted.

## Main results

* `cutoffSquareDifference_abs_le_scaled_min`: the Lipschitz and trivial bounds combined.
* `absoluteCancelledTimeKernel_le`: the bound on the absolute cancelled kernel.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  The proof of Lemma 10.5: the factor `min{|x - y|/R, 1}` of the commutator kernel.
-/

noncomputable section

open Set MeasureTheory
open scoped ENNReal NNReal

namespace NavierStokesR3.Comparison

open ProblemStatement

/-- The cancellation factor for the multiplier `φ²`. -/
def cutoffSquareDifference (φ : ℝ^3 → ℝ) (x y : ℝ^3) : ℝ :=
  φ y ^ 2 - φ x ^ 2

/-- If `φ` is `[0, 1]`-valued and `L/R`-Lipschitz, then
`|φ(y)² - φ(x)²| ≤ max(2L, 1) min(|x - y|/R, 1)`. -/
private theorem cutoffSquareDifference_abs_le_scaled_min {φ : ℝ^3 → ℝ}
    {L R : ℝ} (hR : 0 < R)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (x y : ℝ^3) :
    |cutoffSquareDifference φ x y| ≤
      max (2 * L) 1 * min (‖x - y‖ / R) 1 := by
  obtain ⟨ha0, ha1⟩ := hφ y
  obtain ⟨hb0, hb1⟩ := hφ x
  have hsmall : |cutoffSquareDifference φ x y| ≤ 2 * L * (‖x - y‖ / R) := by
    have hxy := hLip y x
    rw [norm_sub_rev] at hxy
    calc
      |cutoffSquareDifference φ x y| = |φ y - φ x| * |φ y + φ x| := by
        rw [cutoffSquareDifference, ← abs_mul]
        congr 1
        ring
      _ ≤ (L / R * ‖x - y‖) * 2 := by
        rw [abs_of_nonneg (add_nonneg ha0 hb0)]
        exact mul_le_mul hxy (by linarith) (by linarith) ((abs_nonneg _).trans hxy)
      _ = 2 * L * (‖x - y‖ / R) := by ring
  have hlarge : |cutoffSquareDifference φ x y| ≤ 1 := by
    rw [abs_le, cutoffSquareDifference]
    constructor <;> nlinarith
  have hnonneg : 0 ≤ ‖x - y‖ / R := div_nonneg (norm_nonneg _) hR.le
  by_cases hx : ‖x - y‖ / R ≤ 1
  · rw [min_eq_left hx]
    exact hsmall.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hnonneg)
  · rw [min_eq_right (le_of_lt (lt_of_not_ge hx)), mul_one]
    exact hlarge.trans (le_max_right _ _)

/-- The squared cutoff difference vanishes on the diagonal. -/
@[simp] private theorem cutoffSquareDifference_self (φ : ℝ^3 → ℝ) (x : ℝ^3) :
    cutoffSquareDifference φ x x = 0 := sub_self _

/-- The time-integrated kernel with cancellation already inserted. -/
def cancelledTimeKernel (K : ℝ → ℝ^3 → ℝ) (φ : ℝ^3 → ℝ)
    (x y : ℝ^3) : ℝ :=
  ∫ s in Ioi (0 : ℝ), K s (x - y) * cutoffSquareDifference φ x y

/-- The absolute time integral is used to justify the subsequent Fubini step. -/
def absoluteCancelledTimeKernel (K : ℝ → ℝ^3 → ℝ) (φ : ℝ^3 → ℝ)
    (x y : ℝ^3) : ℝ :=
  ∫ s in Ioi (0 : ℝ), |K s (x - y) * cutoffSquareDifference φ x y|

/-- The absolute cancelled time kernel is nonnegative. -/
theorem absoluteCancelledTimeKernel_nonneg (K : ℝ → ℝ^3 → ℝ) (φ : ℝ^3 → ℝ)
    (x y : ℝ^3) : 0 ≤ absoluteCancelledTimeKernel K φ x y :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Off the diagonal the cancelled integrand is integrable in heat time. -/
theorem cancelledTimeKernel_integrable_time {K : ℝ → ℝ^3 → ℝ}
    (hK : ∀ z ≠ 0, IntegrableOn (fun s ↦ K s z) (Ioi (0 : ℝ)) volume)
    (φ : ℝ^3 → ℝ) (x y : ℝ^3) :
    IntegrableOn (fun s ↦ K s (x - y) * cutoffSquareDifference φ x y)
      (Ioi (0 : ℝ)) volume := by
  by_cases hxy : x = y
  · simp only [hxy, cutoffSquareDifference_self, mul_zero]
    exact integrable_zero _ _ _
  · exact (hK (x - y) (sub_ne_zero.mpr hxy)).mul_const _

/-- If `∫₀^∞ |K_s(z)| ds ≤ C|z|⁻³` and the cutoff is `L/R`-Lipschitz, the absolute cancelled
kernel is at most `C max(2L, 1) |x - y|⁻³ min(|x - y|/R, 1)`. -/
theorem absoluteCancelledTimeKernel_le {K : ℝ → ℝ^3 → ℝ}
    {φ : ℝ^3 → ℝ} {C L R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hK : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (x y : ℝ^3) :
    absoluteCancelledTimeKernel K φ x y ≤
      (C * max (2 * L) 1) * (‖x - y‖ ^ (-3 : ℝ) * min (‖x - y‖ / R) 1) := by
  by_cases hxy : x = y
  · simp [absoluteCancelledTimeKernel, hxy, cutoffSquareDifference_self]
  have hc : 0 ≤ C * ‖x - y‖ ^ (-3 : ℝ) := by positivity
  calc
    absoluteCancelledTimeKernel K φ x y =
        (∫ s in Ioi (0 : ℝ), |K s (x - y)|) * |cutoffSquareDifference φ x y| := by
      simp only [absoluteCancelledTimeKernel, abs_mul, integral_mul_const]
    _ ≤ (C * ‖x - y‖ ^ (-3 : ℝ)) * |cutoffSquareDifference φ x y| :=
      mul_le_mul_of_nonneg_right (hK _ (sub_ne_zero.mpr hxy)) (abs_nonneg _)
    _ ≤ (C * ‖x - y‖ ^ (-3 : ℝ)) *
        (max (2 * L) 1 * min (‖x - y‖ / R) 1) :=
      mul_le_mul_of_nonneg_left
        (cutoffSquareDifference_abs_le_scaled_min hR hφ hLip x y) hc
    _ = _ := by ring

/-- The cancelled time kernel obeys the same bound as its absolute version. -/
theorem cancelledTimeKernel_le {K : ℝ → ℝ^3 → ℝ}
    {φ : ℝ^3 → ℝ} {C L R : ℝ} (hC : 0 ≤ C) (hR : 0 < R)
    (hK : ∀ z ≠ 0, (∫ s in Ioi (0 : ℝ), |K s z|) ≤ C * ‖z‖ ^ (-3 : ℝ))
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1)
    (hLip : ∀ x y, |φ x - φ y| ≤ (L / R) * ‖x - y‖)
    (x y : ℝ^3) :
    |cancelledTimeKernel K φ x y| ≤
      (C * max (2 * L) 1) * (‖x - y‖ ^ (-3 : ℝ) * min (‖x - y‖ / R) 1) :=
  abs_integral_le_integral_abs.trans
    (absoluteCancelledTimeKernel_le hC hR hK hφ hLip x y)

/-- The cancelled integrand is jointly measurable in `(x, y, s)`. -/
theorem cancelledTimeIntegrand_measurable {K : ℝ → ℝ^3 → ℝ}
    {φ : ℝ^3 → ℝ} (hK : Measurable (Function.uncurry K))
    (hφ : Measurable φ) :
    Measurable (fun p : (ℝ^3 × ℝ^3) × ℝ ↦
      K p.2 (p.1.1 - p.1.2) * cutoffSquareDifference φ p.1.1 p.1.2) := by
  have hmap : Measurable (fun p : (ℝ^3 × ℝ^3) × ℝ ↦
      (p.2, p.1.1 - p.1.2)) := by fun_prop
  have hdiff : Measurable (fun p : (ℝ^3 × ℝ^3) × ℝ ↦
      cutoffSquareDifference φ p.1.1 p.1.2) := by
    unfold cutoffSquareDifference
    fun_prop
  exact (hK.comp hmap).mul hdiff

/-- The cancelled time kernel is measurable in `(x, y)`. -/
theorem cancelledTimeKernel_measurable {K : ℝ → ℝ^3 → ℝ}
    {φ : ℝ^3 → ℝ} (hK : Measurable (Function.uncurry K))
    (hφ : Measurable φ) :
    Measurable (Function.uncurry (cancelledTimeKernel K φ)) := by
  exact (cancelledTimeIntegrand_measurable hK hφ).stronglyMeasurable.integral_prod_right'
    |>.measurable

/-- The absolute cancelled time kernel is measurable in `(x, y)`. -/
theorem absoluteCancelledTimeKernel_measurable {K : ℝ → ℝ^3 → ℝ}
    {φ : ℝ^3 → ℝ} (hK : Measurable (Function.uncurry K))
    (hφ : Measurable φ) :
    Measurable (Function.uncurry (absoluteCancelledTimeKernel K φ)) := by
  change Measurable (fun z : ℝ^3 × ℝ^3 ↦
    ∫ s in Ioi (0 : ℝ), |K s (z.1 - z.2) * cutoffSquareDifference φ z.1 z.2|)
  simpa only [Real.norm_eq_abs] using
    ((cancelledTimeIntegrand_measurable hK hφ).norm.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))).measurable

/-- The algebraic cancellation is inserted before either variable is integrated. -/
theorem cutoffSquareDifference_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (k : ℝ) (φ : ℝ^3 → ℝ) (r : E) (x y : ℝ^3) :
    k • (φ y ^ 2 • r) - φ x ^ 2 • (k • r) =
      (k * cutoffSquareDifference φ x y) • r := by
  simp only [cutoffSquareDifference, mul_sub, sub_smul, smul_smul]
  rw [mul_comm (φ x ^ 2) k]

end NavierStokesR3.Comparison
