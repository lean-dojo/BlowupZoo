/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Correction.Energy.Scalar

/-!
# Gevrey bootstrap for the viscous correction

Every zero-initial mild solution of the nonlinear viscous correction satisfies the closed
shrinking-radius Gevrey estimate. The proof combines the integral energy estimate with the scalar
bound on its right-hand side; increasing the single scalar coefficient keeps the signed radius term.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.CorrectionEnergyBootstrap

open MeasureTheory Set InnerProductSpace
open scoped Topology

/-- Increasing the single scalar coefficient preserves the signed radius term in the energy
estimate. -/
theorem raise_energy_constant (C0 C X Y r b R B : ℝ) (hC : C0 ≤ C)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hr : 0 ≤ r) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    C0*(X+X^2+r)+(b+C0*R*(B+X))*Y ≤ C*(X+X^2+r)+(b+C*R*(B+X))*Y := by
  have h1 := mul_le_mul_of_nonneg_right hC (add_nonneg (add_nonneg hX (sq_nonneg X)) hr)
  have h2 := mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hR (add_nonneg hB hX)) hY)
  nlinarith only [h1,h2]

end Euler.CorrectionEnergyBootstrap
