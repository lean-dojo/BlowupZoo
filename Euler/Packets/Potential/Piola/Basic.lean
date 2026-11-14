/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import CAS.Notation

public import Euler.Transverse.Frame.Gram.Inverse
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.Tactic.Positivity.Finset

/-!
# The curl Piola identity

For a coordinate map with unit Jacobian determinant the identity
`F⁻¹(d × Q) = curl(Fᵀ Q)` holds. The derivative of the Jacobian cancels by
the symmetry of the second Fréchet derivative, so no curl identity or
commutation relation is assumed. The transformed curl gives a divergence
free label velocity.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section


namespace Euler.PacketPiola

open InnerProductSpace ContinuousLinearMap


/-- The `i`-th coordinate of `Aᵀ q` is `⟨A eᵢ, q⟩`. -/
theorem adjoint_apply_coordinate (A : ℝ^3 →L[ℝ] ℝ^3) (q : ℝ^3) (i : Fin 3) :
    (A.adjoint q) i = ⟪A (EuclideanSpace.single i 1), q⟫_ℝ := by
  simpa only [EuclideanSpace.inner_single_left, conj_trivial, one_mul] using
    A.adjoint_inner_right (EuclideanSpace.single i 1) q

end Euler.PacketPiola
