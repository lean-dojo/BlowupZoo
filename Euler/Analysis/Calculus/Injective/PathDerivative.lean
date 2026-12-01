/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Calculus.IntegralPathLimit

/-!
# Evolution equations through injective maps

If `J` is an injective bounded linear map and `J ∘ u` solves an integrated evolution equation whose
terms lie in the range of `J`, then `u` solves the corresponding equation. This transfers the time
derivatives of Sobolev paths proved in a larger space back to the Sobolev space.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.InjectivePathDerivative

open MeasureTheory Set Euler.VolterraConvolution Euler.IntegralPathLimit Core.IntervalPath
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear map commutes with the integral of a continuous time path. -/
private theorem map_pathIntegral (L : E →L[ℝ] F) (T : ℝ) (hT : 0 ≤ T) (a b : ℝ)
    (f : C(Icc (0 : ℝ) T, E)) :
    L (integralOperator hT a b f) =
      integralOperator hT a b (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := by
  exact (L.intervalIntegral_comp_comm ((extendPath_continuous T hT f).intervalIntegrable a b)).symm

/-- An evolution equation in the weaker space gives its exact integral equation in the stronger
space when the embedding is injective and the proposed derivative is continuous there. -/
theorem integral_equation_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r ↦ L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : Icc (0 : ℝ) T) :
    u t = u ⟨0, le_rfl, hT⟩ + integralOperator hT 0 t.val f := by
  apply hL
  rw [L.map_add, map_pathIntegral L T hT 0 t.val f]
  exact integral_equation_of_hasDerivAt hT (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) u)
    (L.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) hd t

/-- If `L ∘ u` has derivative `L (f t)` on `(0, T)` for an injective bounded `L` and a continuous
path `f`, then `u` has derivative `f t` there. -/
theorem hasDerivAt_of_injective_map (L : E →L[ℝ] F) (hL : Function.Injective L)
    (T : ℝ) (hT : 0 ≤ T) (u f : C(Icc (0 : ℝ) T, E))
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt (fun r ↦ L (extendPath T hT u r))
      (L (extendPath T hT f t)) t) (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT u) (extendPath T hT f t) t := by
  exact hasDerivAt_of_integral_equation T hT u f
    (integral_equation_of_injective_map L hL T hT u f hd) t ht

end Euler.InjectivePathDerivative
