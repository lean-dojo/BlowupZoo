/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Continuous.Time.Integral

/-!
# Strong time derivatives from separating observations

Let `f` and `g` be continuous paths on `[0, T]` in a Banach space `E`, and let `(Lᵢ)` be a family of
bounded linear maps that separates points of `E`. If `Lᵢ ∘ f` has derivative `Lᵢ ∘ g` on `(0, T)`
for every `i`, then `f` has strong derivative `g`. The proof identifies `f` with its initial value
plus the Bochner primitive of `g`. Weak derivatives of the Sobolev solution paths in §5.1 become
strong this way.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.SeparatingTimeDerivative

open Set MeasureTheory Euler.VolterraConvolution Euler.ContinuousTimeIntegral
open scoped Topology

variable {E F I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T, E))
  (L : I → E →L[ℝ] F)
  (hsep : Function.Injective (fun u : E ↦ fun i : I ↦ L i u))
  (hd : ∀ i t (ht : t ∈ Ioo 0 T),
    HasDerivAt (fun r ↦ L i (extendPath T hT f r)) (L i (g ⟨t, ht.1.le, ht.2.le⟩)) t)

include hsep hd in
/-- The path equals its initial value plus the Bochner primitive of `g`. -/
theorem eq_initial_add_integral (t : Icc (0 : ℝ) T) :
    f t = f ⟨0, le_rfl, hT⟩ + integral T hT g t := by
  apply hsep
  funext i
  change L i (f t) = L i (f ⟨0, le_rfl, hT⟩ + integral T hT g t)
  rw [map_add, integral_apply, realIntegral,
    ← (L i).intervalIntegral_comp_comm ((extendPath_continuous T hT g).intervalIntegrable 0 t)]
  refine Core.IntervalPath.integral_equation_of_hasDerivAt hT
    ((L i).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)
    ((L i).compLeftContinuous ℝ (Icc (0 : ℝ) T) g) ?_ t
  intro r hr
  change HasDerivAt (fun s ↦ L i (extendPath T hT f s)) (L i (extendPath T hT g r)) r
  simpa only [extendPath, projIcc_of_mem hT ⟨hr.1.le, hr.2.le⟩] using hd i r hr

include hsep hd in
/-- The extended path has derivative `g` within `[0, T]`. -/
theorem hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT f) (g t) (Icc (0 : ℝ) T) t :=
  Core.IntervalPath.hasDerivWithinAt_of_integral_equation hT f g
    (eq_initial_add_integral T hT f g L hsep hd) t

end Euler.SeparatingTimeDerivative
