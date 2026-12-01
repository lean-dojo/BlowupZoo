/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Volterra.Convolution
public import Core.Calculus.IntervalPath

/-!
# Evolution equations under uniform path limits

A continuous Banach-valued path `u` on `[0, T]` has interior derivative `f` if and only if it
satisfies the integral equation `u t = u 0 + ∫₀ᵗ f`, with the integral
`Core.IntervalPath.integralOperator` (`Core.IntervalPath.integral_equation_of_hasDerivAt`). The
integral equation passes to uniform limits of the paths and their derivatives, and the limit then
has the limiting derivative again. This is the limit step in the Fourier truncation argument of
§5.1.

## Main results

* `Euler.IntegralPathLimit.integral_equation_limit`: the integral equation passes to uniform
  limits of `u` and `f`.
* `Euler.IntegralPathLimit.hasDerivAt_of_integral_equation`: a path that satisfies the integral
  equation has the interior derivative `f`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 16.1.
-/

public section

noncomputable section

namespace Euler.IntegralPathLimit

open MeasureTheory Set Euler.VolterraConvolution Core.IntervalPath
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integral evolution equations pass to uniform limits of the solution and derivative paths. -/
theorem integral_equation_limit (T : ℝ) (hT : 0 ≤ T)
    (u f : ℕ → C(Icc (0 : ℝ) T, E)) (v g : C(Icc (0 : ℝ) T, E))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) (hf : Filter.Tendsto f Filter.atTop (𝓝 g))
    (heq : ∀ n t, u n t = u n ⟨0, le_rfl, hT⟩ + integralOperator hT 0 t.val (f n))
    (t : Icc (0 : ℝ) T) :
    v t = v ⟨0, le_rfl, hT⟩ + integralOperator hT 0 t.val g := by
  have hv := ((ContinuousMap.evalCLM ℝ t).continuous.tendsto v).comp hu
  have hz := ((ContinuousMap.evalCLM ℝ ⟨0, le_rfl, hT⟩).continuous.tendsto v).comp hu
  have hi := ((integralOperator hT 0 t.val).continuous.tendsto g).comp hf
  exact tendsto_nhds_unique hv ((hz.add hi).congr (fun n ↦ (heq n t).symm))

variable [CompleteSpace E]

/-- A continuous path satisfying the integral equation has the prescribed interior derivative. -/
theorem hasDerivAt_of_integral_equation (T : ℝ) (hT : 0 ≤ T)
    (u f : C(Icc (0 : ℝ) T, E))
    (heq : ∀ t, u t = u ⟨0, le_rfl, hT⟩ + integralOperator hT 0 t.val f)
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (extendPath T hT u) (extendPath T hT f t) t := by
  change HasDerivAt (IccExtend hT u) (IccExtend hT f t) t
  rw [IccExtend_of_mem hT f ⟨ht.1.le, ht.2.le⟩]
  exact (hasDerivWithinAt_of_integral_equation hT u f heq
    ⟨t, ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

end Euler.IntegralPathLimit
