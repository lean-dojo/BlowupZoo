/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.Time.Integral

/-!
# Time derivatives of bounded fields

Let `f` be a continuous path of bounded continuous fields and `g` a continuous path that is the
pointwise time derivative of `f`. Then `g` is the derivative of `f` in the uniform field norm. The
proof writes `f(t) - f(s)` as the Bochner integral of `g` and evaluates at each point.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.BoundedFieldTimeDerivative

open Set MeasureTheory ContinuousLinearMap Euler.VolterraConvolution
open scoped BoundedContinuousFunction

variable {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W]
variable (T : ℝ) (hT : 0 ≤ T) (A A' : C(Icc (0 : ℝ) T, X →ᵇ W))

/-- Pointwise derivatives imply the exact integral identity in the bounded-field space. -/
private theorem integral_eq_sub
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : X,
      HasDerivWithinAt (fun s ↦ extendPath T hT A s x)
        (extendPath T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, extendPath T hT A' s) =
      extendPath T hT A t - extendPath T hT A 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  let ev : (X →ᵇ W) →L[ℝ] W := BoundedContinuousFunction.evalCLM ℝ x
  have hcA := ev.continuous.comp (extendPath_continuous T hT A)
  have hcA' := ev.continuous.comp (extendPath_continuous T hT A')
  calc
    (∫ s in (0 : ℝ)..t, extendPath T hT A' s) x =
        ∫ s in (0 : ℝ)..t, extendPath T hT A' s x := by
      exact (ev.intervalIntegral_comp_comm
          ((extendPath_continuous T hT A').intervalIntegrable 0 t)).symm
    _ = extendPath T hT A t x - extendPath T hT A 0 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcA.continuousOn
        ?_ (hcA'.intervalIntegrable 0 t)
      intro s hs
      have hsT : s < T := hs.2.trans_le ht.2
      exact (hpoint s ⟨hs.1.le, hsT.le⟩ x).hasDerivAt (Icc_mem_nhds hs.1 hsT)

/-- This is a derivative in the uniform bounded-field norm. -/
theorem hasDerivWithinAt
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : X,
      HasDerivWithinAt (fun s ↦ extendPath T hT A s x)
        (extendPath T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT A) (extendPath T hT A' t) (Icc (0 : ℝ) T) t := by
  have hc := extendPath_continuous T hT A'
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_add (extendPath T hT A 0)).hasDerivWithinAt.congr_of_mem ?_ ht
  intro s hs
  rw [integral_eq_sub T hT A A' hpoint s hs]
  abel

end Euler.BoundedFieldTimeDerivative
