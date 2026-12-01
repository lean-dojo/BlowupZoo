/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Variational.Operator

/-!
# Coercive operator transport between Hilbert models

This elementary operator lemma applies equally to mean and transverse
displacement spaces, including forms with nonlocal initial-trace terms.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.HilbertCoerciveTransport

open InnerProductSpace ContinuousLinearMap

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- Pull a bounded operator back along a bounded linear coordinate map. -/
@[expose] def transportedOperator (D : V →L[ℝ] W) (A : W →L[ℝ] W) : V →L[ℝ] V :=
  D.adjoint.comp (A.comp D)

/-- The transported bilinear form is exactly the original form on the image. -/
theorem transportedOperator_inner (D : V →L[ℝ] W) (A : W →L[ℝ] W) (u v : V) :
    ⟪transportedOperator D A u, v⟫_ℝ = ⟪A (D u), D v⟫_ℝ := by
  exact adjoint_inner_left D v (A (D u))

end Euler.HilbertCoerciveTransport
