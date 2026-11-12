/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.Lp.Multiplier
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Hilbert operator for the transverse form

For a bounded map `J` and a self-map `H`, the operator `I - J* H J` represents the form
`⟪u, v⟫ - ⟪H J u, J v⟫`. With `J` the time primitive this is the form of (3.27), and
coercivity follows from the upper bound on `H` and the primitive estimate, as in the display
after (3.27).

## Main definitions

* `dirichletOperator`: the operator `I - J* H J`.

## Main results

* `dirichletOperator_coercive`: `½ ‖u‖² ≤ ⟪(I - J* H J) u, u⟫` when `K L ≤ ½`.
* `timeMultiplier_quadratic_upper`: a pointwise upper bound on `H` holds in time L².

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransverseVariationalInverse

open InnerProductSpace ContinuousLinearMap

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

/-- The operator `I - J* H J` of the kinetic form minus the potential form. -/
@[expose] def dirichletOperator (J : V →L[ℝ] W) (H : W →L[ℝ] W) : V →L[ℝ] V :=
  ContinuousLinearMap.id ℝ V - J.adjoint.comp (H.comp J)

/-- `⟪(I - J* H J) u, v⟫ = ⟪u, v⟫ - ⟪H J u, J v⟫`. -/
theorem dirichletOperator_inner (J : V →L[ℝ] W) (H : W →L[ℝ] W) (u v : V) :
    ⟪dirichletOperator J H u, v⟫_ℝ = ⟪u, v⟫_ℝ - ⟪H (J u), J v⟫_ℝ := by
  simp only [dirichletOperator, sub_apply, id_apply, comp_apply,
    inner_sub_left, adjoint_inner_left]

/-- If `‖J u‖² ≤ L ‖u‖²`, `⟪H w, w⟫ ≤ K ‖w‖²` and `K L ≤ ½`, then
`½ ‖u‖² ≤ ⟪(I - J* H J) u, u⟫`. -/
theorem dirichletOperator_coercive (J : V →L[ℝ] W) (H : W →L[ℝ] W)
    (L K : ℝ) (hK : 0 ≤ K)
    (hJ : ∀ u, ‖J u‖ ^ 2 ≤ L * ‖u‖ ^ 2)
    (hH : ∀ w, ⟪H w, w⟫_ℝ ≤ K * ‖w‖ ^ 2)
    (hsmall : K * L ≤ 1 / 2) (u : V) :
    (1 / 2 : ℝ) * ‖u‖ ^ 2 ≤ ⟪dirichletOperator J H u, u⟫_ℝ := by
  rw [dirichletOperator_inner, real_inner_self_eq_norm_sq]
  have hj := mul_le_mul_of_nonneg_left (hJ u) hK
  have hs := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖u‖)
  nlinarith only [hH (J u), hj, hs]

open MeasureTheory Set Euler.TimeLp

omit [CompleteSpace W] in
/-- If `⟪H(t) w, w⟫ ≤ K ‖w‖²` pointwise, then `⟪H u, u⟫ ≤ K ‖u‖²` in time L². -/
theorem timeMultiplier_quadratic_upper (T : ℝ) (hT : 0 ≤ T)
    (H : C(Icc (0 : ℝ) T, W →L[ℝ] W)) (K : ℝ)
    (hH : ∀ t w, ⟪H t w, w⟫_ℝ ≤ K * ‖w‖ ^ 2) (u : TimeLp T W) :
    ⟪timeMultiplier T hT H u, u⟫_ℝ ≤ K * ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (timeMultiplier T hT H u) u)
    ((L2.integrable_inner u u).const_mul K)
  filter_upwards [timeMultiplier_ae T hT H u] with t ht
  rw [ht, real_inner_self_eq_norm_sq]
  exact hH (projIcc 0 T hT t) (u t)

end Euler.TransverseVariationalInverse
