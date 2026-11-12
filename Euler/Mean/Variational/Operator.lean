/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Transverse.Variational.Operator
public import Euler.Analysis.Hilbert.Coercive.Projection

/-!
# The mean displacement form with its initial boundary operator

The operator of (3.21) is built as `I - J* H J + R* C R`, where `J` is the displacement
primitive and `R` its initial trace. The boundary lower bound is needed only on the image of the
trace, which lies in the solenoidal space.

## Main definitions

* `meanOperator`: the operator `I - J* H J + R* C R`.
* `meanSolver`: the solver of the coercive form.

## Main results

* `meanOperator_coercive`: coercivity with constant `1/2`.
* `meanSolver_weak`: the weak equation.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.MeanVariationalOperator

open InnerProductSpace ContinuousLinearMap Euler.CoerciveProjection
  Euler.TransverseVariationalInverse

variable {V W X : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- The bounded operator representing kinetic, potential, and boundary terms. -/
@[expose] def meanOperator (J : V →L[ℝ] W) (R : V →L[ℝ] X)
    (H : W →L[ℝ] W) (C : X →L[ℝ] X) : V →L[ℝ] V :=
  dirichletOperator J H + R.adjoint.comp (C.comp R)

/-- The bilinear form of `meanOperator` is `⟪u, v⟫ - ⟪H J u, J v⟫ + ⟪C R u, R v⟫`. -/
theorem meanOperator_inner (J : V →L[ℝ] W) (R : V →L[ℝ] X)
    (H : W →L[ℝ] W) (C : X →L[ℝ] X) (u v : V) :
    ⟪meanOperator J R H C u, v⟫_ℝ =
      ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ := by
  simp only [meanOperator, add_apply, inner_add_left, comp_apply,
    adjoint_inner_left, dirichletOperator_inner]

variable (J : V →L[ℝ] W) (R : V →L[ℝ] X)
  (H : W →L[ℝ] W) (C : X →L[ℝ] X)
  (P Q K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hJ : ∀ u, ‖J u‖ ^ 2 ≤ P * ‖u‖ ^ 2)
  (hR : ∀ u, ‖R u‖ ^ 2 ≤ Q * ‖u‖ ^ 2)
  (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
  (hC : ∀ u, -B * ‖R u‖ ^ 2 ≤ ⟪C (R u), R u⟫_ℝ)
  (hsmall : K * P + B * Q ≤ 1 / 2)

include hK hB hJ hR hH hC hsmall in
/-- The primitive and trace estimates, the coefficient bounds and the smallness condition give
coercivity with constant `1/2`. -/
theorem meanOperator_coercive (u : V) :
    (1/2 : ℝ)*‖u‖^2 ≤ ⟪meanOperator J R H C u, u⟫_ℝ := by
  rw [meanOperator_inner, real_inner_self_eq_norm_sq]
  have hj := mul_le_mul_of_nonneg_left (hJ u) hK
  have hr := mul_le_mul_of_nonneg_left (hR u) hB
  have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  nlinarith only [hH (J u), hC u, hj, hr, hs]

/-- The forcing-to-derivative map constructed from the coercive mean form. -/
@[expose] def meanSolver : W →L[ℝ] V :=
  (coerciveInverse (meanOperator J R H C) (1/2) (by norm_num)
    (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall)).comp (-J.adjoint)

/-- The weak equation follows from the constructed inverse. -/
theorem meanSolver_weak (f : W) (v : V) :
    let u := meanSolver J R H C P Q K B hK hB hJ hR hH hC hsmall f
    ⟪u, v⟫_ℝ-⟪H (J u), J v⟫_ℝ+⟪C (R u), R v⟫_ℝ = -⟪f, J v⟫_ℝ := by
  dsimp only
  rw [← meanOperator_inner]
  change ⟪meanOperator J R H C
    (coerciveInverse (meanOperator J R H C) (1/2) (by norm_num)
      (meanOperator_coercive J R H C P Q K B hK hB hJ hR hH hC hsmall) (-J.adjoint f)), v⟫_ℝ = _
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

end Euler.MeanVariationalOperator
