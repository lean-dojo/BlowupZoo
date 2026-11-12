/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Mean.Continuous.AccelerationGevrey

/-!
# All-order estimates for the strong mean fields

The coordinate velocity estimate of the weak inverse gives the acceleration estimate at the next
shift and the estimates for `B` and `B_t` in (3.26). The constants are fixed polynomials in the
coefficient amplitudes and the inverse bound. None of them depends on the derivative order,
which is what Lemma 3.2 needs.

## Main results

* `majorant_shift_mono`: monotonicity of factorial bounds in the shift.
* `acceleration_orbit_contDiff`: smoothness of the acceleration orbit.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3 and Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 7.4 and 8.
-/

public section

noncomputable section

namespace Euler.MeanStrongGevrey

open Euler.Gevrey

/-- Enlarging the integer shift preserves a factorial bound when the radius is at least one. -/
theorem majorant_shift_mono (R : ℝ) (hR : 1 ≤ R) (d n : ℕ) :
    majorant R d n ≤ majorant R (d+1) n := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h : majorant R d n ≤ R*majorant R d n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (majorant_nonneg R hR0 d n)
  exact h.trans (majorant_shift_le R hR0 d n)

end Euler.MeanStrongGevrey

namespace Euler.MeanVariationalInverse.StrongMeanEvolution

open Set MeasureTheory ContinuousLinearMap EulerMeanSolenoidal Euler.MeanTimeTranslation
  Euler.MeanOperatorTranslation Euler.MeanAccelerationGevrey Euler.TimeLp Euler.TimeLpGramGevrey
  Euler.Gevrey
open scoped ContDiff

variable {T : ℝ} {hT : 0 ≤ T}
  {FInv F F₁ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)}
  {A : L2 →L[ℝ] L2} {L : ℝ} {u f : TimeLp T L2}
  (s : StrongMeanEvolution T hT FInv F F₁ A L u f)

/-- The acceleration has a smooth translation orbit when the coordinate velocity, the coefficients
and the forcing do. -/
theorem acceleration_orbit_contDiff
    (c : ℝ) (hc : 0 < c)
    (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
    (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
    (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
    (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
    (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f)) :
    ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.acceleration) := by
  have heq := congrArg (fun v : TimeLp T solenoidalSpace ↦
    fun a : ℝ^3 ↦ timeSolenoidalTranslation T a v)
        (s.acceleration_eq_meanAcceleration c hc hLower)
  exact Eq.mpr (congrArg (fun g : ℝ^3 → TimeLp T solenoidalSpace ↦ ContDiff ℝ ∞ g) heq)
    (meanAcceleration_translation_contDiff T hT F F₁ c hc hLower s.velocityLp f hF hF₁ hv hf)

variable (c : ℝ) (hc : 0 < c)
  (hLower : ∀ t v, c * ‖v‖ ^ 2 ≤ ‖solenoidalFrame T F t v‖ ^ 2)
  (hF : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F))
  (hF₁ : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ translatePath T a F₁))
  (hv : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeSolenoidalTranslation T a s.velocityLp))
  (hf : ContDiff ℝ ∞ (fun a : ℝ^3 ↦ timeTranslation T a f))
  (Rc R CF CF₁ Cf : ℝ) (hRc : 0 ≤ Rc) (hR : 1 ≤ R) (hRcR : Rc ≤ R)
  (hCF : 0 ≤ CF) (hCF₁ : 0 ≤ CF₁) (hCf : 0 ≤ Cf)
  (hstrong : 2 * gramCost c CF (3 * CF * (Cf + 6 * CF₁)) * (Rc + 1) ≤ R)
  (hFb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F) a‖ ≤ CF *
      majorant Rc 0 n)
  (hF₁b : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ translatePath T b F₁) a‖ ≤ CF₁ *
      majorant Rc 0 n)
  (d : ℕ)
  (hfb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ timeTranslation T b f) a‖ ≤ Cf *
      majorant R d n)
  (hvb : ∀ n a, ‖iteratedFDeriv ℝ n (fun b : ℝ^3 ↦ timeSolenoidalTranslation T b s.velocityLp) a‖
      ≤ majorant R (d + 1) n)

end Euler.MeanVariationalInverse.StrongMeanEvolution
