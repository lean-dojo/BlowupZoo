/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Smooth.TimeField.Paths.TimeJets

/-!
# Parity of smooth time fields

Spatial derivatives and within-time derivatives preserve the expected parity, including the closed
interval's endpoints.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace SmoothTimeField

open Set ContinuousLinearMap
open scoped ContDiff

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative of a smooth odd function is even. -/
theorem fderiv_even_of_odd (f : E → V) (hf : ContDiff ℝ ∞ f) (ho : Function.Odd f) :
    Function.Even (fderiv ℝ f) := by
  intro x
  have he : (fun y ↦ f (-y)) = fun y ↦ -f y := funext ho
  have h1 := ((hf.differentiable (by simp) (-x)).hasFDerivAt).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).neg)
  have h2 := ((hf.differentiable (by simp) x).hasFDerivAt).neg
  have hfd : fderiv ℝ (fun y ↦ -f y) x = -fderiv ℝ f x := h2.fderiv
  have hd : -fderiv ℝ f x = -fderiv ℝ f (-x) := by
    simpa only [Function.comp_def, he, hfd, comp_neg, comp_id] using h1.fderiv
  exact neg_injective hd.symm

/-- The time derivative of an odd field is odd, including at the endpoints. -/
theorem TimeDerivative.odd {T : ℝ} {hT : 0 ≤ T}
    {A A1 : SmoothTimeField (Icc (0 : ℝ) T) E V}
    (hd : TimeDerivative T hT A A1) (hTpos : 0 < T)
    (ho : ∀ t, Function.Odd (A.field t : E → V)) (t : Icc (0 : ℝ) T) :
    Function.Odd (A1.field t : E → V) := by
  intro x
  have h1 := hd t (-x)
  have h2 := (hd t x).neg
  have he : (fun r ↦ A.realField T hT r (-x)) = fun r ↦ -A.realField T hT r x :=
    funext fun r ↦ ho (projIcc 0 T hT r) x
  rw [he] at h1
  have hs := uniqueDiffOn_Icc hTpos (t : ℝ) t.property
  exact (h1.derivWithin hs).symm.trans (h2.derivWithin hs)

end SmoothTimeField
