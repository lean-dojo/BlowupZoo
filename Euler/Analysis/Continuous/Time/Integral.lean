/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Core.Calculus.IntervalPath
public import Core.Topology.ContinuousMap
public import Euler.Analysis.Time.H1.OperatorProduct

/-!
# Multipliers and primitives on continuous time paths

Multiplication by a continuous operator path and the primitive `t ↦ ∫₀ᵗ f` are continuous linear
maps on continuous paths over `[0, T]`. The primitive has one-sided derivatives at the endpoints,
and its uniform bound is exactly `T`. A path with continuous derivative equals its initial value
plus the primitive of the derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.ContinuousTimeIntegral

open Set ContinuousLinearMap Euler.VolterraConvolution
open scoped Topology Interval

variable {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The bounded multiplier on continuous time paths. -/
@[expose] def multiplier (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  applyContinuous ℝ K A

/-- The multiplier by `A` acts pointwise in time: its value at `t` is `A t (f t)`. -/
@[simp] theorem multiplier_apply (A : C(K, E →L[ℝ] F)) (f : C(K, E)) (t : K) :
    multiplier A f t = A t (f t) := by rfl

/-- No derivative-dependent loss enters continuous path multiplication. -/
theorem multiplier_norm (A : C(K, E →L[ℝ] F)) : ‖multiplier A‖ ≤ ‖A‖ :=
  norm_applyContinuous_apply_le K A

section Primitive

variable [CompleteSpace E] (T : ℝ) (hT : 0 ≤ T)

/-- The zero-initial-time integral. -/
@[expose] def realIntegral (f : C(Icc (0 : ℝ) T, E)) : ℝ → E :=
  fun t ↦ ∫ s in (0 : ℝ)..t, extendPath T hT f s

/-- The integral has the classical derivative. -/
theorem realIntegral_hasDerivAt (f : C(Icc (0 : ℝ) T, E)) (t : ℝ) :
    HasDerivAt (realIntegral T hT f) (extendPath T hT f t) t :=
  ContinuousMap.hasDerivAt_integralFrom hT f t

/-- The zero-initial-time integral as a bounded linear operator. -/
@[expose] def integral : C(Icc (0 : ℝ) T, E) →L[ℝ] C(Icc (0 : ℝ) T, E) :=
  ContinuousMap.integralCLM hT

/-- The integral operator applied to `f` is the zero-initial-time integral of `f`. -/
@[simp] theorem integral_apply (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    integral T hT f t = realIntegral T hT f t := by rfl

/-- The zero-initial-time integral vanishes at time zero. -/
theorem integral_initial (f : C(Icc (0 : ℝ) T, E)) :
    integral T hT f ⟨0, le_rfl, hT⟩ = 0 := by
  exact intervalIntegral.integral_same

/-- The primitive has the prescribed within-interval derivative at every time. -/
theorem integral_hasDerivWithinAt (f : C(Icc (0 : ℝ) T, E)) (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (integral T hT f)) (f t) (Icc (0 : ℝ) T) t := by
  have hd : HasDerivWithinAt (realIntegral T hT f) (f t) (Icc (0 : ℝ) T) t := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using
      (realIntegral_hasDerivAt T hT f t).hasDerivWithinAt (s := Icc (0 : ℝ) T)
  apply hd.congr_of_mem _ t.property
  intro s hs
  simp only [extendPath, projIcc_of_mem hT hs, integral_apply]

/-- A path with this derivative is its initial value plus the integral. -/
theorem eq_initial_add_integral (f : C(Icc (0 : ℝ) T, E)) (a : ℝ → E)
    (ha : ∀ t : Icc (0 : ℝ) T, HasDerivWithinAt a (f t) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) : a t = a 0 + integral T hT f t := by
  have hd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (fun r ↦ a r - realIntegral T hT f r) 0 (Icc (0 : ℝ) T) s := by
    intro s hs
    have hp := (ha ⟨s, hs⟩).sub (realIntegral_hasDerivAt T hT f s).hasDerivWithinAt
    change HasDerivWithinAt (a - realIntegral T hT f) 0 (Icc (0 : ℝ) T) s
    simpa only [extendPath, projIcc_of_mem hT hs, sub_self] using hp
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hd
    (fun s _ ↦ by simp) (convex_Icc (0 : ℝ) T)
    (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩) t.property
  have he : a t - realIntegral T hT f t = a 0 := by
    simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero, realIntegral,
      intervalIntegral.integral_same, sub_zero] using hb
  exact sub_eq_iff_eq_add.mp he

end Primitive

end Euler.ContinuousTimeIntegral
