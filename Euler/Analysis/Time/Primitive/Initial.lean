/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import Euler.Analysis.Time.Primitive.Terminal

/-!
# The initial-zero primitive

The primitive `∫₀ᵗ u` of a Bochner L² time field vanishes at `t = 0`, is absolutely continuous with
derivative `u` almost everywhere, and satisfies `‖∫₀ᵗ u‖ ≤ √t ‖u‖`. Unlike the terminal-zero
primitive it applies to paths with nonzero terminal value. As an operator on L² it has norm squared
at most `T²/2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.InitialTimePrimitive

open MeasureTheory Set Euler.TimeLp Euler.TerminalTimePrimitive

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The real-time primitive, normalized at the initial endpoint. -/
@[expose] def initialRealPrimitive (T : ℝ) (u : TimeLp T E) (t : ℝ) : E :=
  realPrimitive T u t - realPrimitive T u 0

/-- The initial primitive is the interval integral of the zero extension. -/
theorem initialRealPrimitive_eq_integral (T : ℝ) (u : TimeLp T E) (t : ℝ) :
    initialRealPrimitive T u t = ∫ s in 0..t, zeroExtension T u s :=
  realPrimitive_increment T u 0 t

/-- On `[0, T]`, the initial primitive of `u` is the interval integral of any function `g` that
agrees with `u` almost everywhere on `[0, T]`. -/
theorem initialRealPrimitive_eq_integral_of_ae (T : ℝ) (u : TimeLp T E) (g : ℝ → E)
    (hu : (u : ℝ → E) =ᵐ[timeMeasure T] g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    initialRealPrimitive T u s = ∫ r in (0 : ℝ)..s, g r := by
  rw [initialRealPrimitive_eq_integral, intervalIntegral.integral_of_le hs.1,
    intervalIntegral.integral_of_le hs.1]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (show Ioc (0 : ℝ) s ⊆ Icc (0 : ℝ) T from fun r hr ↦ ⟨hr.1.le, hr.2.trans hs.2⟩)
    ((zeroExtension_ae T u).trans hu))

/-- The initial primitive vanishes at zero. -/
@[simp] theorem initialRealPrimitive_initial (T : ℝ) (u : TimeLp T E) :
    initialRealPrimitive T u 0 = 0 := sub_self _

/-- The initial primitive is continuous. -/
theorem initialRealPrimitive_continuous (T : ℝ) (u : TimeLp T E) :
    Continuous (initialRealPrimitive T u) :=
  (realPrimitive_continuous T u).sub continuous_const

/-- The initial primitive is absolutely continuous on `[0, T]`. -/
theorem initialRealPrimitive_absolutelyContinuous (T : ℝ) (u : TimeLp T E) :
    AbsolutelyContinuousOnInterval (initialRealPrimitive T u) 0 T :=
  (realPrimitive_absolutelyContinuous T u).sub
    ((LipschitzWith.const (realPrimitive T u 0)).lipschitzOnWith.absolutelyContinuousOnInterval)

/-- The initial primitive has derivative `u` almost everywhere. -/
theorem initialRealPrimitive_hasDerivAt_ae [CompleteSpace E] (T : ℝ)
    (u : TimeLp T E) :
    ∀ᵐ t ∂timeMeasure T, HasDerivAt (initialRealPrimitive T u) (u t) t := by
  filter_upwards [realPrimitive_hasDerivAt_ae T u] with t ht
  exact ht.sub_const _

/-- The sharp pointwise initial trace estimate. -/
private theorem initialRealPrimitive_norm_sq_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖initialRealPrimitive T u t‖ ^ 2 ≤ t * ‖u‖ ^ 2 := by
  rw [initialRealPrimitive_eq_integral]
  simpa only [sub_zero] using zeroExtension_integral_norm_sq_le T u ht.1

/-- `‖∫₀ᵗ u‖ ≤ √t ‖u‖`. -/
private theorem initialRealPrimitive_norm_le (T : ℝ) (u : TimeLp T E) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) T) :
    ‖initialRealPrimitive T u t‖ ≤ Real.sqrt t * ‖u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  rw [mul_pow, Real.sq_sqrt ht.1]
  exact initialRealPrimitive_norm_sq_le T u t ht

/-- The initial primitive as a continuous path on `[0, T]`. -/
@[expose] def initialPath (T : ℝ) (u : TimeLp T E) : C(Icc (0 : ℝ) T, E) :=
  ⟨fun t ↦ initialRealPrimitive T u t,
    (initialRealPrimitive_continuous T u).comp continuous_subtype_val⟩

/-- The initial primitive is additive. -/
theorem initialPath_add (T : ℝ) (hT : 0 ≤ T) (u v : TimeLp T E) :
    initialPath T (u + v) = initialPath T u + initialPath T v := by
  ext t
  change primitivePath T (u + v) t - primitivePath T (u + v) ⟨0, le_rfl, hT⟩ =
    (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩) +
      (primitivePath T v t - primitivePath T v ⟨0, le_rfl, hT⟩)
  rw [primitivePath_add]
  simp only [ContinuousMap.add_apply]
  abel

/-- The initial primitive is homogeneous. -/
private theorem initialPath_smul (T : ℝ) (hT : 0 ≤ T) (a : ℝ) (u : TimeLp T E) :
    initialPath T (a • u) = a • initialPath T u := by
  ext t
  change primitivePath T (a • u) t - primitivePath T (a • u) ⟨0, le_rfl, hT⟩ =
    a • (primitivePath T u t - primitivePath T u ⟨0, le_rfl, hT⟩)
  rw [primitivePath_smul]
  simp only [ContinuousMap.smul_apply, smul_sub]

/-- The initial primitive path has uniform norm at most `√T ‖u‖`. -/
theorem initialPath_norm_le (T : ℝ) (u : TimeLp T E) :
    ‖initialPath T u‖ ≤ Real.sqrt T * ‖u‖ := by
  apply (ContinuousMap.norm_le _
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).2
  intro t
  exact (initialRealPrimitive_norm_le T u t t.property).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt t.property.2) (norm_nonneg _))

/-- Bounded initial integration of L² data. -/
@[expose] def initialPrimitive (T : ℝ) (hT : 0 ≤ T) :
    TimeLp T E →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ({ toFun := initialPath T
     map_add' := initialPath_add T hT
     map_smul' := fun a u ↦ by
       simpa only [RingHom.id_apply] using initialPath_smul T hT a u } :
      TimeLp T E →ₗ[ℝ] C(Icc (0 : ℝ) T, E)).mkContinuous
    (Real.sqrt T) (initialPath_norm_le T)

/-- The bounded initial primitive evaluates to the real-time primitive. -/
@[simp] theorem initialPrimitive_apply (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT u t = initialRealPrimitive T u t := by rfl

/-- The bounded initial primitive vanishes at zero. -/
theorem initialPrimitive_initial (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    initialPrimitive T hT u ⟨0, le_rfl, hT⟩ = 0 :=
  initialRealPrimitive_initial T u

/-- The initial primitive is the terminal primitive minus the initial trace. -/
theorem initialPrimitive_eq_terminal_sub (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E)
    (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT u t = terminalPrimitive T hT u t - initialTrace T hT u := by rfl

/-- The initial primitive as a bounded operator on `TimeLp T E`. -/
@[expose] def initialPrimitiveTimeLp (T : ℝ) (hT : 0 ≤ T) : TimeLp T E →L[ℝ] TimeLp T E :=
  (pathLpOperator T hT).comp (initialPrimitive T hT)

/-- The operator form agrees almost everywhere with the real-time primitive. -/
theorem initialPrimitiveTimeLp_ae (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (initialPrimitiveTimeLp T hT u : ℝ → E) =ᵐ[timeMeasure T]
      initialRealPrimitive T u := by
  change (pathLp T hT (initialPrimitive T hT u) : ℝ → E) =ᵐ[timeMeasure T] _
  filter_upwards [pathLp_ae T hT (initialPrimitive T hT u),
    ae_restrict_mem measurableSet_Icc] with t ht hmem
  rw [ht]
  change initialRealPrimitive T u (projIcc 0 T hT t) = initialRealPrimitive T u t
  rw [projIcc_of_mem hT hmem]

/-- The sharp initial-zero Poincaré estimate is independent of the terminal value. -/
private theorem initialPrimitive_poincare (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    (∫ t in 0..T, ‖initialRealPrimitive T u t‖ ^ 2) ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT
    (((initialRealPrimitive_continuous T u).norm.pow 2).intervalIntegrable 0 T)
    ((continuous_id.mul continuous_const).intervalIntegrable (a := 0) (b := T))
    (fun t ht ↦ initialRealPrimitive_norm_sq_le T u t ht)
  have he : (∫ t in 0..T, t * ‖u‖ ^ 2) = T ^ 2 / 2 * ‖u‖ ^ 2 := by norm_num
  exact hi.trans_eq he

/-- The initial primitive on L² has norm squared at most `T²/2`. -/
theorem initialPrimitiveTimeLp_norm_sq_le (T : ℝ) (hT : 0 ≤ T) (u : TimeLp T E) :
    ‖initialPrimitiveTimeLp T hT u‖ ^ 2 ≤ T ^ 2 / 2 * ‖u‖ ^ 2 := by
  rw [norm_sq_eq_intervalIntegral_of_ae T hT _ (initialPrimitiveTimeLp_ae T hT u)]
  exact initialPrimitive_poincare T hT u

end Euler.InitialTimePrimitive
