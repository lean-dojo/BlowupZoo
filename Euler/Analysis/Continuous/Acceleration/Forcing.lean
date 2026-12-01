/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Euler.Analysis.Continuous.Path.Composition

/-!
# The acceleration forcing on continuous paths

The expression `Q*(f - 2 Q₁ v)` is a continuous path depending smoothly on the parameters, with
factorial bounds in the uniform time norm. In the mean inverse of §3.3 the velocity `v = z_t` solves
`Q*Q v_t = Q*(f - 2 Q₁ v)` with `Q = F` and `Q₁ = F_t`, and the transverse inverse of §3.4 has the
same form.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.3 and 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7 and 8.
-/

public section

noncomputable section

namespace Euler.ContinuousAccelerationForcing

open ContinuousLinearMap Euler.ContinuousTimeIntegral Euler.ContinuousPathCalculus
  Euler.ContinuousPathComposition
open scoped ContDiff

variable {K P U E : Type*} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The continuous forcing in the projected acceleration equation. -/
@[expose]
def forcing (Q Q₁ : P → C(K, U →L[ℝ] E)) (f : P → C(K, E)) (v : P → C(K, U)) (x : P) : C(K, U) :=
  multiplier (adjointMap (Q x)) (f x - (2 : ℝ) • multiplier (Q₁ x) (v x))

/-- Uniform-time regularity of the acceleration forcing. -/
theorem forcing_contDiff (Q Q₁ : P → C(K, U →L[ℝ] E)) (f : P → C(K, E)) (v : P → C(K, U))
    {n : ℕ∞ω} (hQ : ContDiff ℝ n Q) (hQ₁ : ContDiff ℝ n Q₁)
    (hf : ContDiff ℝ n f) (hv : ContDiff ℝ n v) : ContDiff ℝ n (forcing Q Q₁ f v) :=
  contDiff_apply (fun x ↦ adjointMap (Q x)) _ (contDiff_adjoint Q hQ)
    (hf.sub ((contDiff_apply Q₁ v hQ₁ hv).const_smul (2 : ℝ)))

end Euler.ContinuousAccelerationForcing
