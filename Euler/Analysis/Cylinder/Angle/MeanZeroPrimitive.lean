/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Primitive.Terminal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.MeanValue
import CAS.Continuum.Interval.Inclusion.Elementary
import CAS.ExactTactic
import Mathlib.Tactic.Inclusion.Extension.Core.Core
import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Hypotheses

/-!
# The mean-zero periodic angular primitive

For a continuous `P`-periodic curve `f` with zero integral over a period, `primitive P f` is the
antiderivative of `f` whose mean over one period is zero. It is an explicit Bochner integral, so it
applies to Hilbert-valued curves such as time-L² pressure coefficients. Periodicity is proved from
the zero integral of `f`; subtracting the mean fixes the constant. Without the zero-integral
hypothesis the primitive is not periodic.

## Main definitions

* `rawPrimitive`: the raw angular primitive, anchored at angle zero
* `primitive`: the raw primitive with its mean over one period removed

## Main results

* `rawPrimitive_continuous`: the raw angular primitive is continuous
* `primitive_hasDerivAt`: removing the mean does not change the angular derivative
* `primitive_continuous`: the normalized angular primitive is continuous
* `rawPrimitive_periodic`: zero angular mean of the forcing makes the raw integral periodic
* `primitive_periodic`: for periodic `f` with zero integral over a period, the primitive is periodic
* `primitive_unique`: the zero-mean primitive is the unique differentiable primitive with zero mean
* `rawPrimitive_map`: a bounded linear map commutes with the raw angular integral `∫₀^θ f`
* `primitive_map`: a bounded linear map commutes with the mean-zero angular primitive

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AngleMeanZeroPrimitive

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The raw angular primitive, anchored at angle zero. -/
@[expose] def rawPrimitive (f : ℝ → E) (θ : ℝ) : E := ∫ s in 0..θ, f s

/-- The raw primitive with its mean over one period removed. -/
@[expose] def primitive (P : ℝ) (f : ℝ → E) (θ : ℝ) : E :=
  rawPrimitive f θ - P⁻¹ • (∫ s in 0..P, rawPrimitive f s)

/-- The raw primitive is an antiderivative of a continuous curve. -/
private theorem rawPrimitive_hasDerivAt (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (rawPrimitive f) (f θ) θ :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

/-- The raw angular primitive is continuous. -/
private theorem rawPrimitive_continuous (f : ℝ → E) (hf : Continuous f) :
    Continuous (rawPrimitive f) :=
  (show Differentiable ℝ (rawPrimitive f) from
    fun θ ↦ (rawPrimitive_hasDerivAt f hf θ).differentiableAt).continuous

/-- Removing the mean does not change the angular derivative. -/
theorem primitive_hasDerivAt (P : ℝ) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    HasDerivAt (primitive P f) (f θ) θ :=
  (rawPrimitive_hasDerivAt f hf θ).sub_const _

/-- The normalized angular primitive is continuous. -/
theorem primitive_continuous (P : ℝ) (f : ℝ → E) (hf : Continuous f) :
    Continuous (primitive P f) :=
  (rawPrimitive_continuous f hf).sub continuous_const

omit [CompleteSpace E] in
/-- Zero angular mean of the forcing makes the raw integral periodic. -/
private theorem rawPrimitive_periodic (P : ℝ) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) :
    Function.Periodic (rawPrimitive f) P := by
  intro θ
  unfold rawPrimitive
  rw [hper.intervalIntegral_add_eq_add 0 θ (fun a b ↦ hf.intervalIntegrable a b),
    zero_add, hmean, add_zero]

omit [CompleteSpace E] in
/-- For periodic `f` with zero integral over a period, the primitive is periodic. -/
theorem primitive_periodic (P : ℝ) (f : ℝ → E) (hf : Continuous f)
    (hper : Function.Periodic f P) (hmean : ∫ θ in 0..P, f θ = 0) :
    Function.Periodic (primitive P f) P := by
  intro θ
  simp only [primitive, rawPrimitive_periodic P f hf hper hmean θ]

/-- The normalization gives exactly zero integral over one angular period. -/
theorem primitive_mean_zero (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f) :
    (∫ θ in 0..P, primitive P f θ) = 0 := by
  unfold primitive
  rw [intervalIntegral.integral_sub ((rawPrimitive_continuous f hf).intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_smul,
    mul_inv_cancel₀ hP, one_smul, sub_self]

/-- The zero-mean primitive is the unique differentiable primitive with zero mean. -/
theorem primitive_unique (P : ℝ) (hP : P ≠ 0) (f : ℝ → E) (hf : Continuous f)
    (g : ℝ → E) (hg : ∀ θ, HasDerivAt g (f θ) θ)
    (hmean : ∫ θ in 0..P, g θ = 0) : g = primitive P f := by
  let d := fun θ ↦ g θ - primitive P f θ
  have hd : ∀ θ, HasDerivAt d 0 θ := by
    intro θ
    change HasDerivAt (g - primitive P f) 0 θ
    simpa only [sub_self] using (hg θ).sub (primitive_hasDerivAt P f hf θ)
  have hconst : ∀ θ, d θ = d 0 :=
    fun θ ↦ is_const_of_deriv_eq_zero (fun x ↦ (hd x).differentiableAt)
      (fun x ↦ (hd x).deriv) θ 0
  have hdmean : (∫ θ in 0..P, d θ) = 0 := by
    change (∫ θ in 0..P, g θ - primitive P f θ) = 0
    rw [intervalIntegral.integral_sub
      ((show Continuous g
          from (show Differentiable ℝ g from fun x ↦
              (hg x).differentiableAt).continuous).intervalIntegrable _ _)
      ((primitive_continuous P f hf).intervalIntegrable _ _), hmean,
      primitive_mean_zero P hP f hf, sub_self]
  have hz : d 0 = 0 := by
    have hi : (∫ θ in 0..P, d θ) = P • d 0 := by cas
    rw [hi] at hdmean
    exact (smul_eq_zero.mp hdmean).resolve_left hP
  funext θ
  exact sub_eq_zero.mp ((hconst θ).trans hz)

section Map

open ContinuousLinearMap

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear map commutes with the raw angular integral `∫₀^θ f`. -/
private theorem rawPrimitive_map (L : E →L[ℝ] F) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    L (rawPrimitive f θ) = rawPrimitive (fun s ↦ L (f s)) θ :=
  (L.intervalIntegral_comp_comm (hf.intervalIntegrable 0 θ)).symm

/-- A bounded linear map commutes with the mean-zero angular primitive. -/
theorem primitive_map (L : E →L[ℝ] F) (P : ℝ) (f : ℝ → E) (hf : Continuous f) (θ : ℝ) :
    L (primitive P f θ) = primitive P (fun s ↦ L (f s)) θ := by
  unfold primitive
  rw [map_sub,map_smul,← L.intervalIntegral_comp_comm
    ((rawPrimitive_continuous f hf).intervalIntegrable 0 P),rawPrimitive_map L f hf θ]
  simp only [rawPrimitive_map L f hf]

end Map

end Euler.AngleMeanZeroPrimitive
