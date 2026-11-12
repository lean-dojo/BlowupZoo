/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.LocalTheory.Continuation.Vorticity
public import Euler.LocalTheory.Continuation.Maximal.Basic

/-!
# Vorticity on the maximal interval

For the solution on `[0, T*)`, the norm `‖ω(t)‖_∞` and its partial integrals `∫₀ᵗ ‖ω‖_∞` agree with
the corresponding quantities of every partial evolution. If the vorticity integrals of the partial
evolutions are unbounded, the maximal vorticity integral tends to infinity as `t ↑ T*`. This is the
form of the vorticity assertion of Theorem 1.1 proved in §6.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 6.3 and Theorem 1.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 20.
-/

public section

noncomputable section

namespace EulerOrdinarySobolev.FiniteLifespan

open Set Filter MeasureTheory EulerLpTranslation EulerLpTranslation.SmoothL2Field
open scoped ContDiff Topology

variable {A : SmoothL2Field ℝ^3} (L : FiniteLifespan A)

/-- The vorticity norm `‖ω(t)‖_∞` of the maximal solution. -/
def maximalVorticityNorm (t : L.Time) : ℝ := vorticityNorm (L.maximalField t)

/-- The maximal vorticity norm is nonnegative. -/
theorem maximalVorticityNorm_nonneg (t : L.Time) : 0 ≤ L.maximalVorticityNorm t :=
  vorticityNorm_nonneg _

/-- The maximal vorticity norm agrees with every partial evolution. -/
theorem maximalVorticityNorm_eq_evolution (S : ℝ) (hS : 0 < S) (hSL : S < L.duration)
    (t : Icc (0 : ℝ) S) :
    L.maximalVorticityNorm (L.shorterTime S hSL t) =
      (L.evolution S hS hSL).vorticityNormPath t := by
  change vorticityNorm (L.maximalField (L.shorterTime S hSL t)) = _
  rw [L.maximalField_eq_evolution S hS hSL t]
  rfl

end EulerOrdinarySobolev.FiniteLifespan
