/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Transport.Frame.MovingNormalProjection
public import Euler.Analysis.Transport.Frame.TerminalProjectionTrial

/-!
# The activation trial and the bound on the endpoint map

This is the comparison path of §4.2. It multiplies the reference displacement `R Y`, projected
onto the moving plane `m(t)⊥`, by the exponential ramp `ramp T h`, which rises from `0` to `1` in
a terminal layer of width about `1/h`. It uses the moving normal directly rather than a condition
number of the deformation frame. When `‖M‖ ≤ CM h` and `‖H‖ ≤ CH h²`, minimality of the
stationary action bounds the endpoint map by `‖Λ‖ ≤ (4 + 64 CM² + 2 CH) h`.

## Main definitions

* `projectionPath`: the path `t ↦ P_{m(t)⊥} ∘ R`.
* `projectionDerivativePath`: its time derivative.
* `activationTrial`: the derivative of the trial displacement.

## Main results

* `activationTrial_tangent`, `activationTrial_terminal`: the trial is tangent to the moving plane
  and ends at `R Y`.
* `activation_endpoint_norm`: the bound on the endpoint map.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 6.3.
-/

public section

noncomputable section


namespace Euler.TransverseActivationTrial

open MeasureTheory Set InnerProductSpace ContinuousLinearMap
  Euler.TimeLp Euler.InitialTimePrimitive Euler.VolterraConvolution
  Euler.TerminalProjectionTrial Euler.TerminalLayerRamp
  Euler.MovingNormalProjection Euler.TransverseEndpointEnergy

variable {E U : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]

private local instance : NormedAddCommGroup (E →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] E) := inferInstance
private local instance : AddCommGroup (E →L[ℝ] E) :=
  (inferInstance : NormedAddCommGroup (E →L[ℝ] E)).toAddCommGroup
private local instance : Module ℝ (E →L[ℝ] E) :=
  (inferInstance : NormedSpace ℝ (E →L[ℝ] E)).toModule
private local instance : TopologicalSpace (E →L[ℝ] E) :=
  (inferInstance : PseudoMetricSpace (E →L[ℝ] E)).toUniformSpace.toTopologicalSpace
private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : AddCommGroup (U →L[ℝ] E) :=
  (inferInstance : NormedAddCommGroup (U →L[ℝ] E)).toAddCommGroup
private local instance : Module ℝ (U →L[ℝ] E) :=
  (inferInstance : NormedSpace ℝ (U →L[ℝ] E)).toModule
private local instance : TopologicalSpace (U →L[ℝ] E) :=
  (inferInstance : PseudoMetricSpace (U →L[ℝ] E)).toUniformSpace.toTopologicalSpace

variable (T : ℝ) (hT : 0 ≤ T) (m m₁ : C(Icc (0 : ℝ) T, E))
  (hne : ∀ t, m t ≠ 0) (R : U →L[ℝ] E)

/-- The time path `t ↦ P_{m(t)⊥} ∘ R` of projections onto the moving plane. -/
@[expose] def projectionPath : C(Icc (0 : ℝ) T, U →L[ℝ] E) :=
  ⟨fun t ↦ (normalProjection (m t)).comp R,
    (normalProjection_continuous m.continuous hne).clm_comp continuous_const⟩

/-- The time derivative of `projectionPath`. -/
@[expose] def projectionDerivativePath : C(Icc (0 : ℝ) T, U →L[ℝ] E) :=
  ⟨fun t ↦ (normalProjectionDerivative (m t) (m₁ t)).comp R,
    (normalProjectionDerivative_continuous m.continuous m₁.continuous hne).clm_comp
        continuous_const⟩

variable (hd : ∀ t : Icc (0 : ℝ) T,
  HasDerivWithinAt (extendPath T hT m) (m₁ t) (Icc (0 : ℝ) T) t)

include hd in
/-- `projectionPath` has derivative `projectionDerivativePath` on the closed interval. -/
private theorem projectionPath_hasDerivWithinAt (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (projectionPath T m hne R))
      (projectionDerivativePath T m m₁ hne R t) (Icc (0 : ℝ) T) t := by
  have hm : extendPath T hT m t ≠ 0 := by
    simpa only [extendPath, projIcc_of_mem hT t.property] using hne t
  have hp := normalProjection_hasDerivWithinAt (hd t) hm
  have hc := hp.clm_comp (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) R)
  convert! hc using 1
  simp only [projectionDerivativePath, ContinuousMap.coe_mk,
    extendPath, projIcc_of_mem hT t.property, comp_zero, add_zero]

/-- The projected reference map has norm at most one. -/
private theorem projectionPath_norm_le (hR : ‖R‖ ≤ 1) (t : Icc (0 : ℝ) T) :
    ‖projectionPath T m hne R t‖ ≤ 1 := by
  calc
    ‖projectionPath T m hne R t‖ ≤ ‖normalProjection (m t)‖ * ‖R‖ := opNorm_comp_le _ _
    _ ≤ 1 * 1 := mul_le_mul (normalProjection_norm_le (m t) (hne t)) hR
      (norm_nonneg R) (by norm_num)
    _ = 1 := one_mul 1

variable [CompleteSpace E]

/-- If `m_t = -Mᵀm` and `‖M‖ ≤ B`, the derivative of the projection path has norm at most `4B`. -/
private theorem projectionDerivativePath_norm_le (hR : ‖R‖ ≤ 1)
    (M : Icc (0 : ℝ) T → E →L[ℝ] E)
    (hRay : ∀ t, m₁ t = -(M t).adjoint (m t))
    (B : ℝ) (_hB : 0 ≤ B) (hM : ∀ t, ‖M t‖ ≤ B) (t : Icc (0 : ℝ) T) :
    ‖projectionDerivativePath T m m₁ hne R t‖ ≤ 4 * B := by
  calc
    ‖projectionDerivativePath T m m₁ hne R t‖ ≤
        ‖normalProjectionDerivative (m t) (m₁ t)‖ * ‖R‖ := opNorm_comp_le _ _
    _ ≤ (4 * ‖M t‖) * 1 := by
      apply mul_le_mul _ hR (norm_nonneg R) (by positivity)
      rw [hRay]
      exact normalProjectionDerivative_ray_bound (m t) (hne t) (M t)
    _ ≤ 4 * B := by nlinarith only [hM t]

/-- The trial velocity: the derivative of `t ↦ ramp T h t • P_{m(t)⊥} (R Y)`, as a map of `Y`. -/
@[expose] def activationTrial (h : ℝ) : U →L[ℝ] TimeLp T E :=
  trialDerivative T hT h (projectionPath T m hne R) (projectionDerivativePath T m m₁ hne R)

include hd in
/-- The displacement of the activation trial is the ramp times the projected reference
displacement. -/
private theorem activationTrial_primitive (h : ℝ) (Y : U) (t : Icc (0 : ℝ) T) :
    initialPrimitive T hT (activationTrial T hT m m₁ hne R h Y) t =
      ramp T h t • normalProjection (m t) (R Y) :=
  initialPrimitive_trialDerivative T hT h (projectionPath T m hne R)
    (projectionDerivativePath T m m₁ hne R)
    (projectionPath_hasDerivWithinAt T hT m m₁ hne R hd) Y t

include hd in
/-- The activation trial displacement is orthogonal to the moving normal. -/
theorem activationTrial_tangent (h : ℝ) (Y : U) (t : Icc (0 : ℝ) T) :
    ⟪m t, initialPrimitive T hT (activationTrial T hT m m₁ hne R h Y) t⟫_ℝ = 0 := by
  rw [activationTrial_primitive T hT m m₁ hne R hd, real_inner_smul_right,
    normalProjection_tangent (m t) (hne t), mul_zero]

include hd in
/-- When the layer fits in the interval, the trial reaches the prescribed terminal displacement
`R Y`. -/
theorem activationTrial_terminal (h : ℝ) (hLayer : 1 ≤ h * T)
    (hR : ∀ Y, ⟪m ⟨T, hT, le_rfl⟩, R Y⟫_ℝ = 0) (Y : U) :
    initialPrimitive T hT (activationTrial T hT m m₁ hne R h Y) ⟨T, hT, le_rfl⟩ = R Y := by
  rw [activationTrial_primitive T hT m m₁ hne R hd, ramp_terminal hLayer,
    one_smul, normalProjection_fixed _ _ (hR Y)]

omit [CompleteSpace E] in
/-- The potential term satisfies `|⟪H u, u⟫| ≤ ‖H‖ ‖u‖²`. -/
private theorem potential_abs_bound (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (u : TimeLp T E) :
    |⟪timeMultiplier T hT H u, u⟫_ℝ| ≤ ‖H‖ * ‖u‖ ^ 2 := by
  calc
    |⟪timeMultiplier T hT H u, u⟫_ℝ| ≤ ‖timeMultiplier T hT H u‖ * ‖u‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ (‖H‖ * ‖u‖) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (timeApply_bound T hT H u) (norm_nonneg u)
    _ = _ := by ring

variable [CompleteSpace U]

include hd in
/-- If `‖M‖ ≤ CM h`, `‖H‖ ≤ CH h²` and `1 ≤ h T`, the endpoint map built from the activation trial
has norm at most `(4 + 64 CM² + 2 CH) h`. -/
theorem activation_endpoint_norm
    (h : ℝ) (hh : 0 < h) (hLayer : 1 ≤ h * T)
    (hR : ‖R‖ ≤ 1) (CM CH : ℝ) (hCM : 0 ≤ CM) (hCH : 0 ≤ CH)
    (M : Icc (0 : ℝ) T → E →L[ℝ] E)
    (hRay : ∀ t, m₁ t = -(M t).adjoint (m t)) (hM : ∀ t, ‖M t‖ ≤ CM * h)
    (H : C(Icc (0 : ℝ) T, E →L[ℝ] E)) (hHs : ∀ t, (H t).IsSymmetric)
    (hHnorm : ‖H‖ ≤ CH * h ^ 2)
    (K : ℝ) (hK : 0 ≤ K) (hH : ∀ t x, ⟪H t x, x⟫_ℝ ≤ K * ‖x‖ ^ 2)
    (hsmall : K * (T ^ 2 / 2) ≤ 1 / 2) :
    ‖dirichletToNeumann T hT (fun t ↦ m t) H K hK hH hsmall
      (activationTrial T hT m m₁ hne R h)‖ ≤ (4 + 64 * CM ^ 2 + 2 * CH) * h := by
  apply dirichletToNeumann_norm_le T hT (fun t ↦ m t) H K hK hH hsmall hHs
    (activationTrial T hT m m₁ hne R h) ((4 + 64 * CM ^ 2 + 2 * CH) * h) (by positivity)
  intro Y
  have hproj := projectionPath_norm_le T m hne R hR
  have hproj₁ := projectionDerivativePath_norm_le T m m₁ hne R hR M hRay
    (CM * h) (by positivity) hM
  have hD := trialDerivative_norm_sq_le T hT h (projectionPath T m hne R)
    (projectionDerivativePath T m m₁ hne R) hh hLayer
    (4 * (CM * h)) (by positivity) hproj hproj₁ Y
  have hη := trialDisplacement_norm_sq_le T hT h (projectionPath T m hne R)
    (projectionDerivativePath T m m₁ hne R)
    (projectionPath_hasDerivWithinAt T hT m m₁ hne R hd) hh hLayer hproj Y
  change ‖activationTrial T hT m m₁ hne R h Y‖ ^ 2 ≤
    (4 * h + 4 * (4 * (CM * h)) ^ 2 / h) * ‖Y‖ ^ 2 at hD
  change ‖initialPrimitiveTimeLp T hT (activationTrial T hT m m₁ hne R h Y)‖ ^ 2 ≤
    (2 / h) * ‖Y‖ ^ 2 at hη
  let u := activationTrial T hT m m₁ hne R h Y
  let η := initialPrimitiveTimeLp T hT u
  have hp : -⟪timeMultiplier T hT H η, η⟫_ℝ ≤ CH * h ^ 2 * ‖η‖ ^ 2 := by
    exact (neg_le_abs _).trans ((potential_abs_bound T hT H η).trans
      (mul_le_mul_of_nonneg_right hHnorm (sq_nonneg _)))
  change ‖u‖ ^ 2 - ⟪timeMultiplier T hT H η, η⟫_ℝ ≤ _
  calc
    ‖u‖ ^ 2 - ⟪timeMultiplier T hT H η, η⟫_ℝ ≤ ‖u‖ ^ 2 + CH * h ^ 2 * ‖η‖ ^ 2 :=
        by linarith only [hp]
    _ ≤ (4 * h + 4 * (4 * (CM * h)) ^ 2 / h) * ‖Y‖ ^ 2 +
        CH * h ^ 2 * ((2 / h) * ‖Y‖ ^ 2) :=
      add_le_add hD (mul_le_mul_of_nonneg_left hη (by positivity))
    _ = (4 + 64 * CM ^ 2 + 2 * CH) * h * ‖Y‖ ^ 2 := by field_simp; ring

end Euler.TransverseActivationTrial
