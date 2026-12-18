/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Fixed.FrameTransport
public import Euler.Analysis.Hilbert.Coercive.Transport
public import Euler.Analysis.Time.H1.JacobiForm

/-!
# The mean inverse on a fixed Hilbert space

On the fixed space of solenoidal coordinate derivatives the transported operator carries the
kinetic, potential and nonlocal initial-trace terms of the form (3.21). Coercivity follows from
the smallness of the source and the transport bound, with constant `(transport cost)⁻² / 2`. The
coercive inverse is constructed and identified with the original mean solve, so coefficient
comparisons use one common domain.

## Main definitions

* `fixedMeanOperator`: the mean form on the fixed space.
* `meanMomentumOperator`: the same form written with `F`, `F₁` and the boundary operator only.
* `fixedMeanCoercivity`: its coercivity constant.
* `fixedMeanSolver`: the forcing-to-solution map on the fixed space.

## Main results

* `fixedMeanOperator_coercive`: coercivity on the fixed space.
* `fixedMeanOperator_eq_momentum`: under the Jacobi equation `F₂ = -H F` and `F₁(0) = M(0) F(0)`
  the mean form is `meanMomentumOperator`, so it depends neither on `H` nor on `M(0)`.
* `fixedMeanSolver_unique`: uniqueness of the fixed-space solution.
* `fixedMeanSolver_eq_mean`: agreement with the original mean solve.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section


namespace Euler.MeanFixedSpaceInverse

open Set InnerProductSpace ContinuousLinearMap Euler.TimeLp Euler.TerminalTimePrimitive
  EulerMeanSolenoidal Euler.VolterraConvolution Euler.TimeH1OperatorProduct
  Euler.MeanVariationalInverse Euler.MeanVariationalOperator Euler.HilbertCoerciveTransport
  Euler.CoerciveProjection Euler.TransverseVariationalInverse Euler.TimeH1JacobiForm

-- Cache the nested Hilbert-space instances used throughout the operator identities.
private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T L2) := inferInstance
private local instance (T : ℝ) : NormedAddCommGroup (TimeLp T solenoidalSpace) := inferInstance
private local instance (T : ℝ) : InnerProductSpace ℝ (TimeLp T solenoidalSpace) := inferInstance

/-- The coercive solution with forcing `-Jᵀ f` satisfies the variational identity `⟪O u, v⟫ =
-⟪f, J v⟫`. -/
private theorem coercive_forcing_inner {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (O : V →L[ℝ] V) (J : V →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hO : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪O v, v⟫_ℝ) (f : W) (v : V) :
    ⟪O (coerciveInverse O c hc hO (-J.adjoint f)), v⟫_ℝ = -⟪f,J v⟫_ℝ := by
  rw [operator_inverse_apply, inner_neg_left, adjoint_inner_left]

/-- Any solution of the variational identity `⟪O u, v⟫ = -⟪f, J v⟫` is the coercive solution. -/
private theorem coercive_forcing_unique {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (O : V →L[ℝ] V) (J : V →L[ℝ] W) (c : ℝ) (hc : 0 < c)
    (hO : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪O v, v⟫_ℝ) (f : W) (u : V)
    (hu : ∀ v, ⟪O u, v⟫_ℝ = -⟪f, J v⟫_ℝ) :
    u = coerciveInverse O c hc hO (-J.adjoint f) := by
  apply (coerciveEquiv O c hc hO).injective
  simp only [coerciveEquiv_apply]
  apply ext_inner_right ℝ
  intro v
  exact (hu v).trans (coercive_forcing_inner O J c hc hO f v).symm

variable (T : ℝ) (hT : 0 ≤ T)
  (F F₁ H : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2)) (M0 A : L2 →L[ℝ] L2) (L : ℝ)

/-- Physical derivative on the fixed solenoidal coordinate space. -/
@[expose] def fixedMeanDerivative : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁)

/-- Physical displacement on the fixed coordinate space. -/
@[expose] def fixedMeanPrimitive : TimeLp T solenoidalSpace →L[ℝ] TimeLp T L2 :=
  (primitiveTimeLp T hT).comp (fixedMeanDerivative T hT F F₁)

/-- Physical initial trace on the fixed coordinate space. -/
@[expose] def fixedMeanTrace : TimeLp T solenoidalSpace →L[ℝ] L2 :=
  (initialTrace T hT).comp (fixedMeanDerivative T hT F F₁)

/-- The mean form (3.21) as a bounded operator on the fixed space `TimeLp T solenoidalSpace`. -/
@[expose] def fixedMeanOperator : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  transportedOperator (fixedMeanDerivative T hT F F₁)
    (meanOperator (primitiveTimeLp T hT) (initialTrace T hT) (timeMultiplier T hT H) (M0+L • A))

/-- The fixed mean operator represents the mean form: `⟨O u, v⟩ = ⟨Du, Dv⟩ - ⟨H Pu, Pv⟩ + ⟨(M0 + L
A) u(0), v(0)⟩`. -/
theorem fixedMeanOperator_inner (u v : TimeLp T solenoidalSpace) :
    ⟪fixedMeanOperator T hT F F₁ H M0 A L u, v⟫_ℝ =
      ⟪fixedMeanDerivative T hT F F₁ u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u),
        fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ := by
  exact (transportedOperator_inner (fixedMeanDerivative T hT F F₁)
    (meanOperator (primitiveTimeLp T hT) (initialTrace T hT) (timeMultiplier T hT H) (M0+L • A)) u
      v).trans
      (meanOperator_inner (primitiveTimeLp T hT) (initialTrace T hT)
        (timeMultiplier T hT H) (M0+L • A)
        (fixedMeanDerivative T hT F F₁ u) (fixedMeanDerivative T hT F F₁ v))

/-- The mean form (3.21) written with `F`, `F₁` and the boundary operator only: for coordinate
velocities `u`, `v` with primitives `z`, `b`,
`⟨O u, v⟩ = ⟨F u, (F b)_t⟩ - ⟨F₁ u, F b⟩ + L ⟨A (F z)(0), (F b)(0)⟩`. -/
@[expose] def meanMomentumOperator : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  (fixedMeanDerivative T hT F F₁).adjoint.comp (timeMultiplier T hT (solenoidalFrame T F)) -
    (fixedMeanPrimitive T hT F F₁).adjoint.comp (timeMultiplier T hT (solenoidalFrame T F₁)) +
    L • (fixedMeanTrace T hT F F₁).adjoint.comp (A.comp (fixedMeanTrace T hT F F₁))

/-- `⟨O u, v⟩ = ⟨F u, Dv⟩ - ⟨F₁ u, Pv⟩ + L ⟨A u(0), v(0)⟩` for `O = meanMomentumOperator`, with
`D`, `P` and the traces as in `fixedMeanOperator_inner`. -/
theorem meanMomentumOperator_inner (u v : TimeLp T solenoidalSpace) :
    ⟪meanMomentumOperator T hT F F₁ A L u, v⟫_ℝ =
      ⟪timeMultiplier T hT (solenoidalFrame T F) u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT (solenoidalFrame T F₁) u, fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      L*⟪A (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ := by
  unfold meanMomentumOperator
  simp only [add_apply, sub_apply, smul_apply, comp_apply,
    inner_add_left, inner_sub_left, real_inner_smul_left, adjoint_inner_left]

/-- **The mean form (3.21) without the Hessian and without `M(0)`.** If `F' = F₁`,
`F₁' = F₂ = -H F` and `F₁(0) = M(0) F(0)`, then
`∫ ((F z)_t · (F b)_t - H F z · F b) dt + ⟨M(0) F(0) z(0), F(0) b(0)⟩ +
L ⟨𝒜 F(0) z(0), F(0) b(0)⟩` equals
`∫ (F z_t · (F b)_t - F₁ z_t · F b) dt + L ⟨𝒜 F(0) z(0), F(0) b(0)⟩`: the boundary term of the
integration by parts cancels the term of `M(0)`. The traces are those of `F z` and `F b`; no
normalization `F(0) = 1` is assumed. So `H` enters the mean problem only through the Jacobi
equation and the upper bound used for coercivity, and `M(0)` only through coercivity. -/
theorem fixedMeanOperator_eq_momentum (F₂ : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
    (hF : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)
    (hF₁ : ∀ t : Icc (0 : ℝ) T,
      HasDerivWithinAt (extendPath T hT F₁) (F₂ t) (Icc (0 : ℝ) T) t)
    (hJ : ∀ t, F₂ t = -((H t).comp (F t)))
    (h0 : F₁ ⟨0, le_rfl, hT⟩ = M0.comp (F ⟨0, le_rfl, hT⟩)) :
    fixedMeanOperator T hT F F₁ H M0 A L = meanMomentumOperator T hT F F₁ A L := by
  have hs := solenoidalFrame_hasDerivWithinAt T hT F F₁ hF
  have hs₁ := solenoidalFrame_hasDerivWithinAt T hT F₁ F₂ hF₁
  have hJs : ∀ t, solenoidalFrame T F₂ t = -((H t).comp (solenoidalFrame T F t)) := by
    intro t
    apply ContinuousLinearMap.ext
    intro x
    change F₂ t (x : L2) = -(H t (F t (x : L2)))
    rw [hJ t]
    rfl
  have hb (x : solenoidalSpace) : solenoidalFrame T F₁ ⟨0, le_rfl, hT⟩ x =
      M0 (solenoidalFrame T F ⟨0, le_rfl, hT⟩ x) := by
    change F₁ ⟨0, le_rfl, hT⟩ (x : L2) = M0 (F ⟨0, le_rfl, hT⟩ (x : L2))
    rw [h0]
    rfl
  have key : ∀ X Y Z W m m' a : ℝ, X-Y = Z-W-m' → m' = m → X-Y+(m+L*a) = Z-W+L*a := by
    intro X Y Z W m m' a h hm
    linarith
  apply ContinuousLinearMap.ext
  intro u
  apply ext_inner_right ℝ
  intro v
  have h := productDerivative_inner_jacobi T hT (solenoidalFrame T F) (solenoidalFrame T F₁)
    (solenoidalFrame T F₂) hs hs₁ H hJs u v
  have hm : ⟪solenoidalFrame T F₁ ⟨0, le_rfl, hT⟩ (initialTrace T hT u),
      solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ =
      ⟪M0 (solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT u)),
        solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ :=
    congrArg
      (fun y : L2 ↦ ⟪y, solenoidalFrame T F ⟨0, le_rfl, hT⟩ (initialTrace T hT v)⟫_ℝ)
      (hb (initialTrace T hT u))
  refine (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).trans ?_
  refine Eq.trans ?_ (meanMomentumOperator_inner T hT F F₁ A L u v).symm
  simp only [fixedMeanPrimitive, fixedMeanTrace, fixedMeanDerivative, comp_apply, add_apply,
    smul_apply, inner_add_left, real_inner_smul_left,
    initialTrace_productDerivative T hT (solenoidalFrame T F) (solenoidalFrame T F₁) hs]
  exact key _ _ _ _ _ _ _ h hm

variable (FInv : C(Icc (0 : ℝ) T, L2 →L[ℝ] L2))
  (hInv : ∀ (t : Icc (0 : ℝ) T) (x : L2), FInv t (F t x) = x)
  (hF : ∀ t : Icc (0 : ℝ) T,
    HasDerivWithinAt (extendPath T hT F) (F₁ t) (Icc (0 : ℝ) T) t)

/-- The coercivity constant `(meanTransportCost)⁻² / 2` on the fixed space. -/
@[expose] def fixedMeanCoercivity : ℝ := (meanTransportCost T FInv F F₁)⁻¹^2 / 2

include hT in
/-- The fixed-space coercivity constant is positive. -/
theorem fixedMeanCoercivity_pos : 0 < fixedMeanCoercivity T F F₁ FInv := by
  unfold fixedMeanCoercivity
  exact div_pos (pow_pos (inv_pos.mpr (meanTransportCost_pos T hT FInv F F₁)) 2) (by norm_num)

variable (K B : ℝ) (hK : 0 ≤ K) (hB : 0 ≤ B)
  (hFInv₀ : FInv ⟨0, le_rfl, hT⟩ = ContinuousLinearMap.id ℝ L2)
  (hH : ∀ t z, ⟪H t z, z⟫_ℝ ≤ K * ‖z‖ ^ 2)
  (hboundary : ∀ z : L2, z ∈ solenoidalSpace →
    -B * ‖z‖ ^ 2 ≤ ⟪M0 z, z⟫_ℝ + L * ⟪A z, z⟫_ℝ)
  (hsmall : K * (T ^ 2 / 2) + B * T ≤ 1 / 2)

include hInv hF K B hK hB hFInv₀ hH hboundary hsmall in
/-- Coercivity on the fixed space: `fixedMeanCoercivity · ‖v‖² ≤ ⟨O v, v⟩`. -/
theorem fixedMeanOperator_coercive (v : TimeLp T solenoidalSpace) :
    fixedMeanCoercivity T F F₁ FInv*‖v‖^2 ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ := by
  let u := meanTestMap T hT FInv F F₁ hF hInv v
  have hbase := meanOperator_coercive (meanPrimitive T hT FInv) (meanTrace T hT FInv)
    (timeMultiplier T hT H) (M0+L • A) (T^2/2) T K B hK hB
    (meanPrimitive_norm_sq T hT FInv) (meanTrace_norm_sq T hT FInv)
    (timeMultiplier_quadratic_upper T hT H K hH)
    (meanTrace_boundary T hT FInv M0 A L B hFInv₀ hboundary) hsmall u
  have hp := hbase.trans_eq (meanOperator_inner (meanPrimitive T hT FInv)
    (meanTrace T hT FInv) (timeMultiplier T hT H) (M0+L • A) u u)
  change (1/2 : ℝ)*‖fixedMeanDerivative T hT F F₁ v‖^2 ≤
    ⟪fixedMeanDerivative T hT F F₁ v, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ v), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ v), fixedMeanTrace T hT F F₁ v⟫_ℝ at hp
  have hlow := meanForward_norm_sq_lower T hT FInv F F₁ hInv hF v
  calc
    fixedMeanCoercivity T F F₁ FInv*‖v‖^2 =
        (1/2 : ℝ)*((meanTransportCost T FInv F F₁)⁻¹^2*‖v‖^2) := by
      unfold fixedMeanCoercivity
      ring
    _ ≤ (1/2 : ℝ)*‖fixedMeanDerivative T hT F F₁ v‖^2 :=
      mul_le_mul_of_nonneg_left hlow (by norm_num)
    _ ≤ ⟪fixedMeanOperator T hT F F₁ H M0 A L v, v⟫_ℝ :=
      hp.trans_eq (fixedMeanOperator_inner T hT F F₁ H M0 A L v v).symm

/-- The fixed-space inverse operator. -/
@[expose] def fixedMeanInverse : TimeLp T solenoidalSpace →L[ℝ] TimeLp T solenoidalSpace :=
  coerciveInverse (fixedMeanOperator T hT F F₁ H M0 A L) (fixedMeanCoercivity T F F₁ FInv)
    (fixedMeanCoercivity_pos T hT F F₁ FInv)
    (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary
        hsmall)

/-- The forcing-to-coordinate-derivative map on the fixed space. -/
@[expose] def fixedMeanSolver : TimeLp T L2 →L[ℝ] TimeLp T solenoidalSpace :=
  (fixedMeanInverse T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall).comp
    (-(fixedMeanPrimitive T hT F F₁).adjoint)

/-- Any `u` satisfying the fixed-space variational equation for the forcing `f` is `fixedMeanSolver
f`. -/
private theorem fixedMeanSolver_unique (f : TimeLp T L2) (u : TimeLp T solenoidalSpace)
    (hu : ∀ v : TimeLp T solenoidalSpace,
      ⟪fixedMeanDerivative T hT F F₁ u, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
        ⟪timeMultiplier T hT H (fixedMeanPrimitive T hT F F₁ u), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
        ⟪(M0+L • A) (fixedMeanTrace T hT F F₁ u), fixedMeanTrace T hT F F₁ v⟫_ℝ =
        -⟪f, fixedMeanPrimitive T hT F F₁ v⟫_ℝ) :
    u = fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f := by
  exact coercive_forcing_unique (fixedMeanOperator T hT F F₁ H M0 A L)
    (fixedMeanPrimitive T hT F F₁) (fixedMeanCoercivity T F F₁ FInv)
    (fixedMeanCoercivity_pos T hT F F₁ FInv)
    (fixedMeanOperator_coercive T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary
        hsmall) f u
    (fun v ↦ (fixedMeanOperator_inner T hT F F₁ H M0 A L u v).trans (hu v))

/-- The fixed-space solver is the backward transport of the original mean solver. -/
theorem fixedMeanSolver_eq_mean
    (hRight : ∀ (t : Icc (0 : ℝ) T) (x : L2), F t (FInv t x) = x) (f : TimeLp T L2) :
    fixedMeanSolver T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall f =
      meanBackward T hT FInv F F₁ hInv
        (Euler.MeanVariationalInverse.meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH hboundary
          hsmall f) := by
  symm
  apply fixedMeanSolver_unique T hT F F₁ H M0 A L FInv hInv hF K B hK hB hFInv₀ hH hboundary hsmall
  intro v
  let u :=
      Euler.MeanVariationalInverse.meanSolver T hT FInv H M0 A L K B hK hB hFInv₀ hH
          hboundary hsmall
          f
  have h := Euler.MeanVariationalInverse.meanSolver_weak T hT FInv H M0 A L K B hK hB hFInv₀ hH
    hboundary hsmall f
    (meanTestMap T hT FInv F F₁ hF hInv v)
  have hu := congrArg (fun w : meanDerivatives T hT FInv ↦ (w : TimeLp T L2))
    (meanForward_backward T hT FInv F F₁ hInv hF hRight u)
  change fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u) =
      (u : TimeLp T L2) at hu
  change ⟪fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u),
      fixedMeanDerivative T hT F F₁ v⟫_ℝ-
    ⟪timeMultiplier T hT H (primitiveTimeLp T hT
      (fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u))), fixedMeanPrimitive T hT
          F F₁ v⟫_ℝ+
    ⟪(M0+L • A) (initialTrace T hT
      (fixedMeanDerivative T hT F F₁ (meanBackward T hT FInv F F₁ hInv u))), fixedMeanTrace T hT F
          F₁ v⟫_ℝ = _
  have heq := congrArg (fun w : TimeLp T L2 ↦
    ⟪w, fixedMeanDerivative T hT F F₁ v⟫_ℝ-
      ⟪timeMultiplier T hT H (primitiveTimeLp T hT w), fixedMeanPrimitive T hT F F₁ v⟫_ℝ+
      ⟪(M0+L • A) (initialTrace T hT w), fixedMeanTrace T hT F F₁ v⟫_ℝ) hu
  apply heq.trans
  simpa only [u, fixedMeanDerivative, fixedMeanPrimitive, fixedMeanTrace, meanPrimitive,
    meanTrace, comp_apply, Submodule.subtypeL_apply, meanTestMap_coe,
    add_apply, smul_apply, inner_add_left, real_inner_smul_left, add_assoc] using h

end Euler.MeanFixedSpaceInverse
