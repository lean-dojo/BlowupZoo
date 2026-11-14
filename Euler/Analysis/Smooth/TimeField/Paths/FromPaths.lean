/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Basic
public import Euler.Analysis.Smooth.Paths.TimeJets

/-!
# Smooth time fields from continuous paths

Uniform bounds on a time derivative turn a continuous family of paths into a continuous path of
bounded fields.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

section

open scoped BoundedContinuousFunction

namespace Euler.BoundedPathFamily

open Set Euler.VolterraConvolution

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : X → C(Icc (0 : ℝ) T, V))
  (hf : Continuous f) (C D : ℝ)
  (hC : ∀ t x, ‖f x t‖ ≤ C)
  (hD : 0 ≤ D) (hq : ∀ t x, ‖q x t‖ ≤ D)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

/-- The bounded field `x ↦ f(x)(t)` at a fixed time. -/
@[expose] def boundedSlice (t : Icc (0 : ℝ) T) : X →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x ↦ f x t)
    ((ContinuousMap.evalCLM ℝ t).continuous.comp hf) C (hC t)

include hq hd in
/-- The slices are Lipschitz in time, with constant the bound on the time derivative. -/
private theorem boundedSlice_lipschitz :
    LipschitzWith ⟨D, hD⟩ (boundedSlice T f hf C hC) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hD dist_nonneg)).2
  intro x
  change ‖f x s - f x t‖ ≤ D * dist s t
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := extendPath T hT (f x)) (f' := extendPath T hT (q x)) (C := D)
    (fun r hr ↦ by simpa only [extendPath, projIcc_of_mem hT hr] using hd x ⟨r, hr⟩)
    (fun r hr ↦ by simpa only [extendPath, projIcc_of_mem hT hr] using hq ⟨r, hr⟩ x)
    (convex_Icc (0 : ℝ) T) t.property s.property
  simpa only [extendPath,
    projIcc_of_mem hT t.property, projIcc_of_mem hT s.property,
    dist_eq_norm, Subtype.dist_eq] using h

/-- The slices as a continuous path of bounded fields. -/
@[expose] def boundedPath : C(Icc (0 : ℝ) T, X →ᵇ V) where
  toFun := boundedSlice T f hf C hC
  continuous_toFun := by
    exact (boundedSlice_lipschitz T hT f q hf C D hC hD hq hd).continuous

/-- The bounded path evaluates to `f(x)(t)`. -/
@[simp] theorem boundedPath_apply (t : Icc (0 : ℝ) T) (x : X) :
    boundedPath T hT f q hf C D hC hD hq hd t x = f x t := by rfl

end Euler.BoundedPathFamily

end

section

/-! Constructing bounded smooth coefficient paths from an
smooth path family and uniform bounds on its differentiated evolution. -/

open scoped ContDiff BoundedContinuousFunction

namespace SmoothTimeField

open Set Euler.SmoothPathTimeJets Euler.BoundedPathFamily Euler.VolterraConvolution

variable {E V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : E → C(Icc (0 : ℝ) T, V))
  (hf : ContDiff ℝ ∞ f) (hq : ContDiff ℝ ∞ q)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)
  (C D : ℕ → ℝ)
  (hC : ∀ n t x, ‖iteratedFDeriv ℝ n (fun y ↦ f y t) x‖ ≤ C n)
  (hD : ∀ n t x, ‖iteratedFDeriv ℝ n (fun y ↦ q y t) x‖ ≤ D n)

private local instance (n : ℕ) : NormedAddCommGroup (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E [×n]→L[ℝ] V) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (E →ᵇ (E [×n]→L[ℝ] V)) := inferInstance

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include hC in
/-- The values are bounded by the order-zero bound. -/
private theorem value_bound (t : Icc (0 : ℝ) T) (x : E) : ‖f x t‖ ≤ C 0 := by
  simpa only [norm_iteratedFDeriv_zero] using hC 0 t x

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
include hT hD in
/-- The time-derivative bounds are nonnegative. -/
private theorem derivativeBound_nonneg (n : ℕ) : 0 ≤ D n :=
  (norm_nonneg _).trans (hD n ⟨0, le_rfl, hT⟩ 0)

/-- A smooth family of paths with uniform jet bounds, as a smooth time field. -/
@[expose] def ofPathFamily : SmoothTimeField (Icc (0 : ℝ) T) E V where
  field := boundedPath T hT f q hf.continuous (C 0) (D 0)
    (by exact value_bound T f C hC) (by exact derivativeBound_nonneg T hT q D hD 0)
    (by exact value_bound T q D hD) hd
  smooth t := by
    change ContDiff ℝ ∞ (fun x ↦ f x t)
    exact (ContinuousMap.evalCLM ℝ t).contDiff.comp hf
  jet n := boundedPath T hT (jetFamily T f n) (jetFamily T q n)
    (jetFamily_contDiff T f hf n).continuous (C n) (D n)
    (fun t x ↦ by rw [jetFamily_apply T f hf]; exact hC n t x)
    (by exact derivativeBound_nonneg T hT q D hD n)
    (fun t x ↦ by rw [jetFamily_apply T q hq]; exact hD n t x)
    (jetFamily_hasDerivWithinAt T hT f q hf hq hd n)
  jet_eq n t x := jetFamily_apply T f hf n x t

/-- The time field evaluates to `f(x)(t)`. -/
@[simp] theorem ofPathFamily_apply (t : Icc (0 : ℝ) T) (x : E) :
    (ofPathFamily T hT f q hf hq hd C D hC hD).field t x = f x t := by rfl

end SmoothTimeField

end
