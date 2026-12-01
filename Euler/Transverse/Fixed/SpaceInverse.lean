/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Time.H1.FrameTransport
public import Euler.Analysis.Time.H1.JacobiForm

/-!
# The transverse inverse on a fixed Hilbert space

The domain is the kernel of the initial-trace operator in time, which does not depend on the spatial
label, the angle or the frame. The transported form and its coercive inverse for the transverse
solve of (3.27) are defined on it. The parameter estimates of Lemma 3.2 are carried out on this
fixed space.

## Main definitions

* `fixedFrameDerivative`, `fixedFramePrimitive`: the physical velocity and displacement of a
  zero-trace coordinate derivative.
* `fixedFrameOperator`: the transported energy operator.
* `momentumOperator`: the same operator written with `Q` and `Q₁` only.
* `fixedCoercivity`: its coercivity constant `transportCost⁻² / 2`.
* `fixedFrameSolver`: the fixed-space inverse.

## Main results

* `fixedFrameOperator_coercive`: coercivity with a constant depending only on the coefficients.
* `fixedFrameOperator_eq_momentum`: under the Jacobi equation `Q₂ = -H Q` the energy operator
  is `momentumOperator`, so it does not depend on `H`.
* `fixedFrameSolver_weak`, `fixedFrameSolver_unique`: the variational equation and uniqueness.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4: Lemma 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2, 7, 8.3 and 8.4.
-/

public section

noncomputable section

namespace Euler.TransverseFixedSpaceInverse

open Set InnerProductSpace ContinuousLinearMap MeasureTheory Euler.TimeLp
  Euler.TerminalTimePrimitive Euler.VolterraConvolution Euler.TimeH1OperatorProduct
  Euler.TimeH1FrameTransport Euler.CoerciveProjection Euler.TransverseVariationalInverse
  Euler.TimeH1JacobiForm

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

variable (T : ℝ) (hT : 0 ≤ T)
  (Q Q₁ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
  (H : C(Icc (0 : ℝ) T, E →L[ℝ] E))

/-- The physical velocity `Q_t ξ + Q ξ_t` of the coordinate path with zero-trace velocity `ξ_t`. -/
@[expose] def fixedFrameDerivative : zeroTraceDerivatives (U := U) T hT →L[ℝ] TimeLp T E :=
  (productDerivative T hT Q Q₁).comp (zeroTraceDerivatives (U := U) T hT).subtypeL

/-- The physical displacement `Q ξ`, the primitive of `fixedFrameDerivative`. -/
@[expose] def fixedFramePrimitive : zeroTraceDerivatives (U := U) T hT →L[ℝ] TimeLp T E :=
  (primitiveTimeLp T hT).comp (fixedFrameDerivative T hT Q Q₁)

/-- The energy operator of (3.27) transported to the fixed coordinate Hilbert space. -/
@[expose] def fixedFrameOperator :
    zeroTraceDerivatives (U := U) T hT →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (fixedFrameDerivative T hT Q Q₁).adjoint.comp
    ((dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)).comp
      (fixedFrameDerivative T hT Q Q₁))

/-- The transported operator represents the kinetic-minus-potential form of the physical paths. -/
theorem fixedFrameOperator_inner (u v : zeroTraceDerivatives (U := U) T hT) :
    ⟪fixedFrameOperator T hT Q Q₁ H u, v⟫_ℝ =
      ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
        fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  change ⟪(fixedFrameDerivative T hT Q Q₁).adjoint
    (dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)
      (fixedFrameDerivative T hT Q Q₁ u)), v⟫_ℝ = _
  rw [adjoint_inner_left, dirichletOperator_inner]
  rfl

/-- The energy operator of (3.27) written with `Q` and `Q₁` only: for coordinate velocities `u`,
`v` with primitives `ξ`, `ζ`, `⟪momentumOperator u, v⟫ = ⟪Q u, (Q ζ)_t⟫ - ⟪Q₁ u, Q ζ⟫`. -/
@[expose] def momentumOperator :
    zeroTraceDerivatives (U := U) T hT →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (fixedFrameDerivative T hT Q Q₁).adjoint.comp
      ((timeMultiplier T hT Q).comp (zeroTraceDerivatives (U := U) T hT).subtypeL) -
    (fixedFramePrimitive T hT Q Q₁).adjoint.comp
      ((timeMultiplier T hT Q₁).comp (zeroTraceDerivatives (U := U) T hT).subtypeL)

/-- `⟪momentumOperator u, v⟫ = ⟪Q u, (Q ζ)_t⟫ - ⟪Q₁ u, Q ζ⟫`, with `ζ` the primitive of `v`. -/
theorem momentumOperator_inner (u v : zeroTraceDerivatives (U := U) T hT) :
    ⟪momentumOperator T hT Q Q₁ u, v⟫_ℝ =
      ⟪timeMultiplier T hT Q (u : TimeLp T U), fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT Q₁ (u : TimeLp T U), fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  simp only [momentumOperator, sub_apply, comp_apply, inner_sub_left, adjoint_inner_left,
    Submodule.subtypeL_apply]

variable (c : ℝ) (hc : 0 < c) (hQ : ∀ t x, c * ‖x‖ ^ 2 ≤ ‖Q t x‖ ^ 2)
  (hd : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT Q) (Q₁ t) (Icc (0 : ℝ) T) t)
  (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
  (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2)

include hd in
/-- **The form (3.27) without the Hessian.** If `Q' = Q₁` and `Q₁' = Q₂ = -H Q`, the energy
operator of (3.27) is `momentumOperator`: on displacements vanishing at both ends,
`∫ (η_t · ζ_t - H η · ζ) dt = ∫ (Q ξ_t · ζ_t - Q₁ ξ_t · ζ) dt` for `η = Q ξ` and `ζ = Q b`. The
boundary term of the integration by parts vanishes with `ξ(0)`. So `H` enters the history
problem only through the Jacobi equation and the upper bound used for coercivity. -/
theorem fixedFrameOperator_eq_momentum (Q₂ : C(Icc (0 : ℝ) T, U →L[ℝ] E))
    (hd₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT Q₁) (Q₂ t) (Icc (0 : ℝ) T) t)
    (hframe : ∀ t, Q₂ t = -((H t).comp (Q t))) :
    fixedFrameOperator T hT Q Q₁ H = momentumOperator T hT Q Q₁ := by
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  have h := productDerivative_inner_jacobi T hT Q Q₁ Q₂ hd hd₁ H hframe
    (u : TimeLp T U) (v : TimeLp T U)
  have hu : initialTrace T hT (u : TimeLp T U) = 0 := u.property
  rw [hu, map_zero, inner_zero_left, sub_zero] at h
  rw [fixedFrameOperator_inner, momentumOperator_inner]
  exact h

/-- The coercivity constant `transportCost⁻² / 2` on the fixed coordinate space. -/
@[expose] def fixedCoercivity : ℝ := (transportCost T Q Q₁ c)⁻¹ ^ 2 / 2

omit [CompleteSpace U] [CompleteSpace E] in
include hT hc in
/-- The transported coercivity constant is strictly positive. -/
theorem fixedCoercivity_pos : 0 < fixedCoercivity T Q Q₁ c := by
  unfold fixedCoercivity
  exact div_pos (pow_pos (inv_pos.mpr (transportCost_pos T hT Q Q₁ c hc)) 2) (by norm_num)

include hc hQ hd K hK hH hsmall in
/-- The transported form is coercive with constant `fixedCoercivity`, which depends only on the
coefficients. -/
theorem fixedFrameOperator_coercive (v : zeroTraceDerivatives (U := U) T hT) :
    fixedCoercivity T Q Q₁ c * ‖v‖^2 ≤ ⟪fixedFrameOperator T hT Q Q₁ H v, v⟫_ℝ := by
  have hlow := productDerivative_norm_sq_lower T hT Q Q₁ c hc hQ hd (v : TimeLp T U)
  have hphys := dirichletOperator_coercive (primitiveTimeLp T hT) (timeMultiplier T hT H)
    (T^2/2) K hK (primitiveTimeLp_norm_sq_le T hT)
    (timeMultiplier_quadratic_upper T hT H K hH) hsmall (fixedFrameDerivative T hT Q Q₁ v)
  calc
    fixedCoercivity T Q Q₁ c * ‖v‖^2 =
        (1/2 : ℝ) * ((transportCost T Q Q₁ c)⁻¹ ^ 2 * ‖v‖^2) := by
      unfold fixedCoercivity
      ring
    _ ≤ (1/2 : ℝ) * ‖fixedFrameDerivative T hT Q Q₁ v‖^2 :=
      mul_le_mul_of_nonneg_left hlow (by norm_num)
    _ ≤ ⟪fixedFrameOperator T hT Q Q₁ H v, v⟫_ℝ := by
      change _ ≤ ⟪(fixedFrameDerivative T hT Q Q₁).adjoint
        (dirichletOperator (primitiveTimeLp T hT) (timeMultiplier T hT H)
          (fixedFrameDerivative T hT Q Q₁ v)), v⟫_ℝ
      rw [adjoint_inner_left]
      exact hphys

/-- The fixed-space inverse: the coordinate velocity solving (3.27) with force `f`. -/
@[expose] def fixedFrameSolver : TimeLp T E →L[ℝ] zeroTraceDerivatives (U := U) T hT :=
  (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).comp
      (-(fixedFramePrimitive T hT Q Q₁).adjoint)

/-- The fixed-space solution satisfies the variational equation (3.27) for every zero-trace test. -/
theorem fixedFrameSolver_weak (f : TimeLp T E) (v : zeroTraceDerivatives (U := U) T hT) :
    let u := fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f
    ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
      ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
        fixedFramePrimitive T hT Q Q₁ v⟫_ℝ = -⟪f, fixedFramePrimitive T hT Q Q₁ v⟫_ℝ := by
  dsimp only
  rw [← fixedFrameOperator_inner]
  change ⟪fixedFrameOperator T hT Q Q₁ H
    (coerciveInverse (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
      (fixedCoercivity_pos T hT Q Q₁ c hc)
      (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)
      (-(fixedFramePrimitive T hT Q Q₁).adjoint f)), v⟫_ℝ = _
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

/-- The fixed-space variational inverse is unique. -/
theorem fixedFrameSolver_unique (f : TimeLp T E) (u : zeroTraceDerivatives (U := U) T hT)
    (hu : ∀ v : zeroTraceDerivatives (U := U) T hT,
      ⟪fixedFrameDerivative T hT Q Q₁ u, fixedFrameDerivative T hT Q Q₁ v⟫_ℝ -
        ⟪timeMultiplier T hT H (fixedFramePrimitive T hT Q Q₁ u),
          fixedFramePrimitive T hT Q Q₁ v⟫_ℝ = -⟪f, fixedFramePrimitive T hT Q Q₁ v⟫_ℝ) :
    u = fixedFrameSolver T hT Q Q₁ H c hc hQ hd K hK hH hsmall f := by
  apply (coerciveEquiv (fixedFrameOperator T hT Q Q₁ H) (fixedCoercivity T Q Q₁ c)
    (fixedCoercivity_pos T hT Q Q₁ c hc)
    (fixedFrameOperator_coercive T hT Q Q₁ H c hc hQ hd K hK hH hsmall)).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  rw [fixedFrameOperator_inner, hu, fixedFrameOperator_inner, fixedFrameSolver_weak]

end Euler.TransverseFixedSpaceInverse
