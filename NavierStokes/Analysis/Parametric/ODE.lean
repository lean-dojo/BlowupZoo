/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import NavierStokes.Analysis.Calculus.ODE.Tangent
public import Core.Calculus.IntervalPath
public import Core.Topology.ContinuousMap

/-!
# Smooth dependence of finite-interval linear ODE solutions

The pulses of Sections 6 and 7 of the paper solve linear initial-value problems along the path
(6.21), and the text uses that their solutions depend smoothly on the coefficients, the source and
the initial data. That dependence holds for `x' = A(t) x + f(t)` on `[a, b]`.

Coefficients and sources are continuous paths with the supremum norm. The integral equation
`x = x₀ + ∫ (A x + f)` has the form `(1 - V_A) x = x₀ + ∫ f` with a Volterra operator `V_A` that is
bilinear and continuous in `(A, x)`. Some iterate of `V_A` is a contraction, so `1 - V_A` is
invertible, and smoothness of operator inversion makes the resolvent a smooth function of `A`. The
solution map is then smooth in all of its data, and it satisfies the differential equation with
one-sided derivatives at the endpoints.

## Main definitions

* `volterra`: the Volterra operator `V_A`.
* `resolvent`: the inverse `(1 - V_A)⁻¹`.
* `solution`: the solution of `x' = A x + f` with `x(a) = x₀`.

## Main results

* `contDiff_resolvent`: the resolvent is smooth in `A`.
* `solution_hasDerivWithinAt`: the solution satisfies the equation, including at the endpoints.
* `contDiffOn_solution_family`: smooth dependence on the data.
-/

public section

namespace NavierStokes.ParametricODE

noncomputable section

open Set Function Filter Metric intervalIntegral MeasureTheory
open scoped Topology NNReal Nat Interval ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Continuous paths on `[a, b]` with values in `E`, with the supremum norm. -/
abbrev Curve (a b : ℝ) (E : Type*) [TopologicalSpace E] := C(Icc a b, E)

/-- Continuous operator-valued coefficient paths on `[a, b]`. -/
abbrev Coefficient (a b : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Curve a b (E →L[ℝ] E)

variable {a b : ℝ} (hab : a ≤ b)

/-- The constant extension of a path on `[a, b]` to all of `ℝ`. -/
@[expose] def extend (f : Curve a b E) (t : ℝ) : E := f (projIcc a b hab t)

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The extension of a path is continuous. -/
theorem continuous_extend (f : Curve a b E) : Continuous (extend hab f) :=
  f.continuous.comp continuous_projIcc

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The extension agrees with the path on `[a, b]`. -/
theorem extend_coe (f : Curve a b E) (t : Icc a b) : extend hab f t = f t := by
  simp only [extend, projIcc_val]

/-- The primitive `t ↦ ∫_a^t f` as a continuous linear map of paths. -/
@[expose] def integrator : Curve a b E →L[ℝ] Curve a b E :=
  ContinuousMap.integralCLM hab

/-- Unfolding of the primitive. -/
theorem integrator_apply (f : Curve a b E) (t : Icc a b) :
    integrator hab f t = ∫ s in a..(t : ℝ), extend hab f s := by rfl

/-- The pointwise action `t ↦ A(t) u(t)` of a coefficient path on a path. -/
@[expose]
noncomputable def applyCoefficient (A : Coefficient a b E) (u : Curve a b E) : Curve a b E :=
  ContinuousLinearMap.applyContinuous ℝ (Icc a b) A u

/-- Pointwise evaluation makes the coefficient action a bounded bilinear map of paths. -/
@[expose] def coefficientAction : Coefficient a b E →L[ℝ] Curve a b E →L[ℝ] Curve a b E :=
  ContinuousLinearMap.applyContinuous ℝ (Icc a b)

/-- The Volterra operator `V_A u = ∫_a^t A u`, bilinear in `(A, u)`. -/
@[expose] def volterra : Coefficient a b E →L[ℝ] Curve a b E →L[ℝ] Curve a b E :=
  ((ContinuousLinearMap.compL ℝ (Curve a b E) (Curve a b E) (Curve a b E))
    (integrator hab)).comp (coefficientAction (E := E))

/-- The homogeneous system `x' = A(t) x` with zero initial value, in the Picard framework of
`TangentODE`. -/
def homogeneousSystem (A : Coefficient a b E) : TangentODE.IntervalSystem E := {
  left := a
  right := b
  ordered := hab
  initial := 0
  field := fun t x ↦ extend hab A t x
  lip := ‖A‖₊
  lipschitz := fun t _ ↦ (extend hab A t).lipschitzWith.weaken (A.norm_coe_le_norm _)
  continuous := by
    have he : Continuous (fun t : Icc a b ↦ extend hab A t) :=
      (continuous_extend hab A).comp continuous_subtypeVal
    exact (he.comp continuous_fst).clm_apply continuous_snd }

/-- The Volterra operator is the Picard step of the homogeneous system. -/
private theorem volterra_eq_next (A : Coefficient a b E) :
    (volterra (E := E) hab A : Curve a b E → Curve a b E) = (homogeneousSystem hab A).next := by
  funext u
  ext t
  change (∫ s in a..(t : ℝ), extend hab A s (extend hab u s)) =
    0 + ∫ s in a..(t : ℝ), extend hab A (projIcc a b hab s) (u (projIcc a b hab s))
  simp only [zero_add, extend, projIcc_val]

section AbstractInverse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

omit [CompleteSpace X] in
/-- Iterates of an affine map `x ↦ g + L x` differ by the iterates of `L`. -/
private theorem affine_iterate_sub (L : X →L[ℝ] X) (g : X) (n : ℕ) (u w : X) :
    (fun x ↦ g + L x)^[n] u - (fun x ↦ g + L x)^[n] w =
      L^[n] u - L^[n] w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [iterate_succ_apply', add_sub_add_left_eq_sub]
    rw [← L.map_sub, ih, L.map_sub]

/-- If some iterate of `L` is a contraction, then `1 - L` is invertible. -/
private theorem id_sub_isInvertible (L : X →L[ℝ] X)
    (hL : ∃ (N : ℕ) (K : ℝ≥0), ContractingWith K L^[N]) :
    (ContinuousLinearMap.id ℝ X - L).IsInvertible := by
  obtain ⟨N, K, hK⟩ := hL
  have htrans (g : X) : ContractingWith K (fun x ↦ g + L x)^[N] := by
    refine ⟨hK.1, LipschitzWith.of_dist_le_mul fun u w ↦ ?_⟩
    simpa only [dist_eq_norm, affine_iterate_sub] using hK.2.dist_le_mul u w
  have hsurj : Surjective (ContinuousLinearMap.id ℝ X - L) := by
    intro g
    let x := (htrans g).fixedPoint (fun x ↦ g + L x)^[N]
    have hf : g + L x = x := (htrans g).isFixedPt_fixedPoint_iterate.eq
    exact ⟨x, sub_eq_iff_eq_add.mpr hf.symm⟩
  have hinj : Injective (ContinuousLinearMap.id ℝ X - L) := by
    intro u w huv
    let g := (ContinuousLinearMap.id ℝ X - L) u
    have hu : IsFixedPt (fun x ↦ g + L x) u := sub_add_cancel u (L u)
    have hw : IsFixedPt (fun x ↦ g + L x) w := by
      change ((ContinuousLinearMap.id ℝ X - L) u) + L w = w
      rw [huv]
      exact sub_add_cancel _ _
    exact (htrans g).fixedPoint_unique' (hu.iterate N) (hw.iterate N)
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

end AbstractInverse

/-- The inverse of a smooth family of invertible operators is smooth. -/
private theorem contDiff_inverse_family {X Q : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (L : Q → X →L[ℝ] X) (hL : ContDiff ℝ ∞ L) (hInv : ∀ q, (L q).IsInvertible) :
    ContDiff ℝ ∞ (fun q ↦ (L q).inverse) :=
  contDiff_iff_contDiffAt.mpr fun q ↦ (hInv q).contDiffAt_map_inverse.comp q hL.contDiffAt

/-- The operator `1 - V_A` of the integral equation. -/
@[expose] def equationOperator (A : Coefficient a b E) : Curve a b E →L[ℝ] Curve a b E :=
  ContinuousLinearMap.id ℝ (Curve a b E) - volterra (E := E) hab A

/-- The integral-equation operator is invertible for every coefficient. -/
theorem equationOperator_isInvertible (A : Coefficient a b E) :
    (equationOperator hab A).IsInvertible :=
  id_sub_isInvertible _ <| by
    rw [volterra_eq_next]
    exact (homogeneousSystem hab A).exists_contracting_iterate

/-- Resolvent of the Volterra integral equation on the full finite interval. -/
@[expose] def resolvent (A : Coefficient a b E) : Curve a b E →L[ℝ] Curve a b E :=
  (equationOperator hab A).inverse

/-- The resolvent `(1 - V_A)⁻¹` is a smooth function of the coefficient path. -/
private theorem contDiff_resolvent : ContDiff ℝ ∞ (resolvent (E := E) hab) := by
  change ContDiff ℝ ∞ (fun A : Coefficient a b E ↦ (equationOperator hab A).inverse)
  apply contDiff_inverse_family (equationOperator (E := E) hab)
  · unfold equationOperator
    apply ContDiff.sub contDiff_const
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
      (E := Coefficient a b E) (F := Curve a b E →L[ℝ] Curve a b E)
      (volterra (E := E) hab)
  · exact equationOperator_isInvertible hab

/-- The constant path, as a continuous linear map of norm at most one. -/
@[expose] def constantCurve : E →L[ℝ] Curve a b E :=
  LinearMap.mkContinuous {
    toFun := ContinuousMap.const (Icc a b)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
  } 1 (fun x ↦ by
    change ‖ContinuousMap.const (Icc a b) x‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using
      (ContinuousMap.norm_le (ContinuousMap.const (Icc a b) x) (norm_nonneg x)).mpr
        (fun _ ↦ le_rfl))

/-- The right side `x₀ + ∫_a^t f` of the integral equation. -/
@[expose] def source (x₀ : E) (f : Curve a b E) : Curve a b E :=
  constantCurve x₀ + integrator hab f

/-- The solution of `x' = A x + f` with `x(a) = x₀`, defined through the resolvent. -/
@[expose] def solution (A : Coefficient a b E) (x₀ : E) (f : Curve a b E) : Curve a b E :=
  resolvent hab A (source hab x₀ f)

/-- The resolvent is a right inverse of the integral-equation operator. -/
private theorem resolvent_equation (A : Coefficient a b E) (g : Curve a b E) :
    equationOperator hab A (resolvent hab A g) = g :=
  ((equationOperator_isInvertible hab A).inverse_apply_eq.mp rfl).symm

/-- The solution satisfies the integral equation. -/
theorem solution_integralEquation (A : Coefficient a b E) (x₀ : E) (f : Curve a b E) :
    solution hab A x₀ f = constantCurve x₀ +
      integrator hab (applyCoefficient A (solution hab A x₀ f) + f) := by
  have h := resolvent_equation hab A (source hab x₀ f)
  change solution hab A x₀ f - volterra (E := E) hab A (solution hab A x₀ f) =
    source hab x₀ f at h
  rw [map_add]
  change solution hab A x₀ f = constantCurve x₀ +
    (volterra (E := E) hab A (solution hab A x₀ f) + integrator hab f)
  rw [sub_eq_iff_eq_add] at h
  calc
    _ = source hab x₀ f + volterra (E := E) hab A (solution hab A x₀ f) := h
    _ = _ := by unfold source; abel

/-- The solution takes the initial value at `a`. -/
theorem solution_initial (A : Coefficient a b E) (x₀ : E) (f : Curve a b E) :
    solution hab A x₀ f ⟨a, le_rfl, hab⟩ = x₀ := by
  have h := congrArg (fun u : Curve a b E ↦ u ⟨a, le_rfl, hab⟩)
    (solution_integralEquation hab A x₀ f)
  dsimp [constantCurve] at h
  simp only [add_apply, ContinuousMap.const_apply, integrator_apply,
    intervalIntegral.integral_same, add_zero] at h
  exact h

/-- The constant extension of the solution to all of `ℝ`. -/
@[expose] def solutionExtension (A : Coefficient a b E) (x₀ : E) (f : Curve a b E) (t : ℝ) : E :=
  x₀ + ∫ s in a..t, extend hab (applyCoefficient A (solution hab A x₀ f) + f) s

/-- The extended solution agrees with the solution on `[a, b]`. -/
theorem solutionExtension_coe (A : Coefficient a b E) (x₀ : E)
    (f : Curve a b E) (t : Icc a b) :
    solutionExtension hab A x₀ f t = solution hab A x₀ f t :=
  (congrArg (fun u : Curve a b E ↦ u t) (solution_integralEquation hab A x₀ f)).symm

/-- The constructed path has a differentiable extension satisfying the ODE
at every point of the prescribed interval. -/
theorem solutionExtension_hasDerivAt (A : Coefficient a b E) (x₀ : E)
    (f : Curve a b E) (t : Icc a b) :
    HasDerivAt (solutionExtension hab A x₀ f)
      (A t (solutionExtension hab A x₀ f t) + f t) t := by
  let g := applyCoefficient A (solution hab A x₀ f) + f
  have hd := (integral_hasDerivAt_right ((continuous_extend hab g).intervalIntegrable a t)
    ((continuous_extend hab g).stronglyMeasurableAtFilter _ _)
    (continuous_extend hab g).continuousAt).const_add x₀
  rw [extend_coe] at hd
  rw [solutionExtension_coe]
  unfold solutionExtension
  simpa only [g, add_apply, applyCoefficient,
    ContinuousLinearMap.applyContinuous_apply] using hd

/-- The solution satisfies the differential equation within `[a, b]`, including the endpoints. -/
theorem solution_hasDerivWithinAt (A : Coefficient a b E) (x₀ : E)
    (f : Curve a b E) (t : Icc a b) :
    HasDerivWithinAt (extend hab (solution hab A x₀ f))
      (A t (solution hab A x₀ f t) + f t) (Icc a b) t := by
  have hd := (solutionExtension_hasDerivAt hab A x₀ f t).hasDerivWithinAt (s := Icc a b)
  rw [solutionExtension_coe] at hd
  apply hd.congr_of_eventuallyEq_of_mem _ t.property
  filter_upwards [self_mem_nhdsWithin] with s hs
  simpa only [extend, projIcc_of_mem hab hs] using (solutionExtension_coe hab A x₀ f ⟨s, hs⟩).symm

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The solution depends smoothly on smooth families of coefficients, initial values and sources. -/
theorem contDiffOn_solution_family {s : Set P}
    (A : P → Coefficient a b E) (x₀ : P → E) (f : P → Curve a b E)
    (hA : ContDiffOn ℝ ∞ A s) (hx₀ : ContDiffOn ℝ ∞ x₀ s)
    (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun p ↦ solution hab (A p) (x₀ p) (f p)) s := by
  change ContDiffOn ℝ ∞ (fun p ↦ resolvent hab (A p)
    (constantCurve (a := a) (b := b) (x₀ p) + integrator hab (f p))) s
  exact ((contDiff_resolvent hab).comp_contDiffOn hA).clm_apply
    (((constantCurve (E := E) (a := a) (b := b)).contDiff.comp_contDiffOn hx₀).add
      ((integrator (E := E) hab).contDiff.comp_contDiffOn hf))

end

end NavierStokes.ParametricODE
