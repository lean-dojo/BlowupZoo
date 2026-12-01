/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointTimeRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.CoefficientCompatibility
public import Euler.Torus.Endpoint.MeanFubini
public import Euler.Torus.Endpoint.PressureRecovery
public import Euler.Torus.Endpoint.RecoverTime
public import Euler.Torus.Endpoint.WeakInstantaneous
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Regularity in time of the recovered velocity

Recovered from the integrated equation, the velocity is at first only continuous in time, but it is
as smooth in time as the coefficients and the source. By
`TorusEuler.contDiffOn_endpointVelocity_of_integrated`, if `v` is continuous with
`S t (v t) = c + P (∫₀ᵗ Ω v) - P (L t)` on `[0, T]`, `T > 0`, and `S`, `Ω`, `L` are of class `Cⁿ`
there, then so is `v`. The primitive gains one derivative in the induction
(`TorusEuler.contDiffOn_endpointPrimitive_succ`), and `Euler.Torus.Endpoint.JointHaarRegularity`
applies the theorem to each label derivative of the velocity.

## Motivation

The velocity recovered from the equation (A.9) of the paper is at first only continuous in
time. How smooth in time is it when the coefficients and the source are smooth? The last
paragraph of the proof of Theorem A.1 (Appendix A.2) answers: in (A.9) the term `J(Ω v)` gains
one time derivative from `v`, the inverse of `S(t) u = ℙ(K(t) u)` is as smooth in `t` as `K`,
and an induction gives all time derivatives. This module proves that argument on the closed
interval `[0, T]`, in abstract Banach spaces, together with the facts about the primitive, the
inverse and the product with a coefficient that it needs. It also shows that the residual of
the integrated equation is as smooth in time and stays in the kernel of the Leray projection,
which is the starting point for the pressure of the momentum equation.

## The idea

Write (A.9) as `S(t) v(t) = c + P ∫₀ᵗ Ω v - P L(t)` with `S(t)` invertible. If `v` is of class
`Cⁿ` in time and `Ω` is too, the primitive `∫₀ᵗ Ω v` is of class `Cⁿ⁺¹`: its derivative is the
integrand, also at the two ends of the interval, where the derivative is one-sided. If `S` and
`L` are of class `Cⁿ⁺¹`, so is the right side, and so is `t ↦ S(t)⁻¹`, because inversion is a
smooth map on the invertible operators. Hence `v(t) = S(t)⁻¹ (right side)` is of class `Cⁿ⁺¹`.
Starting from a continuous `v`, an induction on `n` gives every finite order. The operators
`S(t)` inherit their regularity in `t` from the coefficient `K(t)`, since the product of a
Hölder coefficient with a Hölder field is a bounded bilinear operation.

## Main results

* **lemma** `TorusEuler.hasDerivWithinAt_endpointPrimitive_of_continuousOn`: the primitive of a
  function that is continuous on `[0, T]` with values in a Banach space has the integrand as
  its derivative at every time of `[0, T]`, within `[0, T]`.
* **lemma** `TorusEuler.contDiffOn_endpointPrimitive_succ`: for `T > 0`, the primitive of a
  function of class `Cⁿ` on `[0, T]` is of class `Cⁿ⁺¹` on `[0, T]`.
* **lemma** `TorusEuler.contDiffOn_endpointFixedInverse`: if a family of continuous linear
  equivalences is of class `Cⁿ` in operator norm on a set of times, so is the family of the
  inverses.
* **lemma** `TorusEuler.contDiffOn_endpointVelocity_of_integrated`: let `T > 0` and let `v` be
  continuous on `[0, T]` with `S t (v t) = c + P (∫₀ᵗ Ω v) - P (L t)` on `[0, T]`. If `S`, `Ω`
  and `L` are of class `Cⁿ` on `[0, T]`, so is `v`.
* **definition** `TorusEuler.HalfHolder.coefficientMulL`: the product of a half-Hölder
  coefficient with a half-Hölder field, as a bounded linear map of the coefficient
  (`TorusEuler.HalfHolder.contDiffOn_coefficientMul` is the resulting regularity in time).
* **lemma** `TorusEuler.endpointMixedPrimitive_eq_endpointPrimitive`: for a Hölder field `w` of
  paths and a continuous curve `f` of Hölder fields with the same values at almost every time
  and label, the integral of `w` up to `t` is the primitive of `f` at `t`, for every `t` in
  `[0, T]`.
* **definition** `TorusEuler.endpointHalfHolderToContinuous`: a half-Hölder field on the torus
  as a continuous field, a bounded linear map.
* **lemma** `TorusEuler.contDiffOn_endpointIntegratedPressureResidual`: if `K`, `Ω`, `L` and
  the curve `g` of divergence-free Hölder fields are of class `Cⁿ` on `[0, T]` and satisfy the
  projected integrated equation with the constant `c`, then
  `G(t) = K g - ∫₀ᵗ Ω g + L - c` is of class `Cⁿ` as a curve of continuous fields, and the Leray
  projection of `G(t)` is zero for every `t` in `[0, T]`.

## Relations

The module uses the primitive `TorusEuler.endpointPrimitive` (`Euler.Torus.Endpoint.Primitive`),
the evaluation `TorusEuler.endpointPrimitiveEvaluation` (`Euler.Torus.Endpoint.RecoverTime`),
the product `TorusEuler.HalfHolder.coefficientMul` with its bound
(`Euler.Torus.Endpoint.CoefficientCompatibility`), the slices of
`Euler.Torus.Endpoint.MeanFubini`, and `TorusEuler.endpointProjection_residual_eq_zero`
(`Euler.Torus.Endpoint.PressureRecovery`). `Euler.Torus.Endpoint.JointHaarRegularity` uses
`contDiffOn_endpointVelocity_of_integrated`, `contDiffOn_endpointCompressedCoefficient` and
the lemmas on representatives to make each label derivative of the velocity smooth in time.
`Euler.Torus.Endpoint.InstantaneousInverse` uses `contDiffOn_endpointFixedInverse` for the
inverses at fixed times. `TorusEuler.exists_endpointPhysicalMomentumPressure_of_derivatives`
(`Euler.Torus.Endpoint.PhysicalTimeSolve`) uses
`contDiffOn_endpointIntegratedPressureResidual`. The first two lemmas are used wherever a
primitive in time is differentiated, also in the folders `Limit/`, `Terminal/` and `Paper/`.

## What stays open

The equation at every time, the invertibility of `S(t)` and the regularity in time of `S`, `Ω`
and `L` are hypotheses. The regularity is in time only, at each finite order `n`, in the norm
of the given Banach space; regularity in the label and the joint smoothness in time and label
are proved in `Euler.Torus.Endpoint.JointHaarRegularity` and
`Euler.Torus.Endpoint.JointWordRegularity`. No bounds for the time derivatives are stated
here; those are in the folder `Terminal/`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace TorusEuler

noncomputable section

section Temporal

variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

/-- A continuous Banach-valued integrand is the derivative of its primitive on
the whole closed slab. At the endpoints this is the derivative within the slab.

For `f` continuous on `[0, T]` with values in a Banach space and `t` in `[0, T]`, the primitive
`s ↦ ∫₀ˢ f` has the derivative `f t` at `t`, within `[0, T]`. The modules of the mean solve use
it to differentiate the displacement, the integrated force and the term `J(Ω v)` up to both end
times. The proof is the fundamental theorem of calculus with a one-sided derivative. -/
theorem hasDerivWithinAt_endpointPrimitive_of_continuousOn {T t : ℝ} {f : ℝ → B}
    (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (endpointPrimitive f) (f t) (Icc 0 T) t := by
  let _ : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hInt := (hf.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ := volume) ht.1
  exact intervalIntegral.integral_hasDerivWithinAt_right hInt
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf t ht)

/-- Taking the primitive gains one derivative in the Banach norm on a positive
closed interval.

For `T > 0` and `f` of class `Cⁿ` on `[0, T]` with values in a Banach space, the primitive
`t ↦ ∫₀ᵗ f` is of class `Cⁿ⁺¹` on `[0, T]`. In the paper this is the remark that `J(Ω v)` gains
one time derivative from `v`; the induction on the order in time rests on it. The proof
identifies the derivative of the primitive within `[0, T]` with `f`. -/
theorem contDiffOn_endpointPrimitive_succ {T : ℝ} (hT : 0 < T) {n : ℕ} {f : ℝ → B}
    (hf : ContDiffOn ℝ n f (Icc 0 T)) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) (endpointPrimitive f) (Icc 0 T) := by
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (endpointPrimitive f) (f t) (Icc 0 T) t :=
    hasDerivWithinAt_endpointPrimitive_of_continuousOn hf.continuousOn ht
  apply (contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hT)).mpr
  refine ⟨fun t ht => (hderiv t ht).differentiableWithinAt, by simp, ?_⟩
  exact hf.congr (fun t ht => (hderiv t ht).derivWithin (uniqueDiffOn_Icc hT t ht))

/-- The operator-norm smoothness of the fixed-time isomorphism passes to its
inverse, even when the family is given only on a closed interval.

Let `S t` be continuous linear equivalences of a Banach space such that `t ↦ S t` is of class
`Cⁿ` on a set `I` of times, in operator norm. Then `t ↦ (S t)⁻¹` is of class `Cⁿ` on `I`. In
the paper: since `K` is smooth, `S(t)⁻¹` is smooth in operator norm; for `n = 0` it is the
continuity that the paper obtains from the resolvent identity.
`Euler.Torus.Endpoint.InstantaneousInverse` uses it for the inverses at fixed times. The proof
composes with the inversion of operators, which is smooth at every invertible operator. -/
theorem contDiffOn_endpointFixedInverse {I : Set ℝ} {n : ℕ∞ω} {S : ℝ → X ≃L[ℝ] X}
    (hS : ContDiffOn ℝ n (fun t => (S t : X →L[ℝ] X)) I) :
    ContDiffOn ℝ n (fun t => ((S t).symm : X →L[ℝ] X)) I := by
  have h (t : ℝ) : Ring.inverse ((S t : X →L[ℝ] X)) = ((S t).symm : X →L[ℝ] X) :=
    Ring.inverse_unit (S t).toUnit
  intro t ht
  have hInv : ContDiffAt ℝ n (Ring.inverse : (X →L[ℝ] X) → (X →L[ℝ] X))
      (S t : X →L[ℝ] X) := contDiffAt_ringInverse ℝ (S t).toUnit
  have hComp : ContDiffWithinAt ℝ n (fun r => Ring.inverse (S r : X →L[ℝ] X)) I t :=
    ContDiffAt.comp_contDiffWithinAt (g := Ring.inverse) (f := fun r => (S r : X →L[ℝ] X))
      t hInv (hS t ht)
  exact hComp.congr_of_mem (fun r _ => (h r).symm) ht

/-- In the integrated instantaneous equation of Appendix A, the time primitive of
the velocity term supplies one more derivative. The coefficient of that term only
needs the previous order of time regularity. -/
theorem contDiffOn_endpointVelocity_succ {T : ℝ} (hT : 0 < T) {n : ℕ}
    {S : ℝ → X ≃L[ℝ] X} (P : B →L[ℝ] X) (c : X)
    {Ω : ℝ → X →L[ℝ] B} {v : ℝ → X} {L : ℝ → B}
    (hS : ContDiffOn ℝ ((n : ℕ∞ω) + 1) (fun t => (S t : X →L[ℝ] X)) (Icc 0 T))
    (hΩ : ContDiffOn ℝ n Ω (Icc 0 T))
    (hL : ContDiffOn ℝ ((n : ℕ∞ω) + 1) L (Icc 0 T))
    (hv : ContDiffOn ℝ n v (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, S t (v t) =
      c + P (endpointPrimitive (fun r => Ω r (v r)) t) - P (L t)) :
    ContDiffOn ℝ ((n : ℕ∞ω) + 1) v (Icc 0 T) := by
  let F (t : ℝ) := c + P (endpointPrimitive (fun r => Ω r (v r)) t) - P (L t)
  have hJ := contDiffOn_endpointPrimitive_succ hT (hΩ.clm_apply hv)
  have hF : ContDiffOn ℝ ((n : ℕ∞ω) + 1) F (Icc 0 T) :=
    (contDiffOn_const.add (P.contDiff.comp_contDiffOn hJ)).sub (P.contDiff.comp_contDiffOn hL)
  refine ((contDiffOn_endpointFixedInverse hS).clm_apply hF).congr ?_
  intro t ht
  change v t = (S t).symm (F t)
  have hFt : S t (v t) = F t := hEq t ht
  rw [← hFt, ContinuousLinearEquiv.symm_apply_apply]

/-- All finite time orders of the recovered velocity follow from the corresponding
orders of its fixed-time coefficient and forcing on the same closed interval.

Let `T > 0`, let `X` and `B` be Banach spaces, `P : B → X` a bounded linear map and `c` in `X`.
For `t` in `[0, T]` let `S t` be a continuous linear equivalence of `X` and `Ω t` a bounded
linear map from `X` to `B`, and let `L` be a curve in `B`. Let `v` be continuous on `[0, T]`
with `S t (v t) = c + P (∫₀ᵗ Ω v) - P (L t)` for all `t` in `[0, T]`. If `S`, `Ω` and `L` are
of class `Cⁿ` on `[0, T]`, then `v` is of class `Cⁿ` on `[0, T]`. This is the induction on time
derivatives at the end of the proof of Theorem A.1 of the paper, for the equation (A.9).
`Euler.Torus.Endpoint.JointHaarRegularity` applies it to each label derivative of the
velocity. The proof is an induction on `n` with `contDiffOn_endpointVelocity_succ`. -/
theorem contDiffOn_endpointVelocity_of_integrated {T : ℝ} (hT : 0 < T) {n : ℕ}
    {S : ℝ → X ≃L[ℝ] X} (P : B →L[ℝ] X) (c : X)
    {Ω : ℝ → X →L[ℝ] B} {v : ℝ → X} {L : ℝ → B}
    (hS : ContDiffOn ℝ n (fun t => (S t : X →L[ℝ] X)) (Icc 0 T))
    (hΩ : ContDiffOn ℝ n Ω (Icc 0 T)) (hL : ContDiffOn ℝ n L (Icc 0 T))
    (hv : ContinuousOn v (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, S t (v t) =
      c + P (endpointPrimitive (fun r => Ω r (v r)) t) - P (L t)) :
    ContDiffOn ℝ n v (Icc 0 T) := by
  induction n with
  | zero => exact contDiffOn_zero.mpr hv
  | succ n ih =>
    have hn : (n : ℕ∞ω) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hvn := ih (hS.of_le hn) (hΩ.of_le hn) (hL.of_le hn)
    rw [Nat.cast_succ] at hS hL ⊢
    exact contDiffOn_endpointVelocity_succ hT P c hS (hΩ.of_le hn) hL hvn hEq

end Temporal

section CoefficientMultiplication

variable {A E F : Type*} [MetricSpace A] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise multiplication is a bounded linear map in the half-Hölder coefficient.

It sends a half-Hölder field `K` of bounded linear maps to the operator `v ↦ K v` on
half-Hölder fields, and it is linear in `K` with norm at most `2`. So a curve of coefficients
that is smooth in time gives a curve of operators that is smooth in operator norm
(`HalfHolder.contDiffOn_coefficientMul`). -/
noncomputable def HalfHolder.coefficientMulL :
    HalfHolder A (E →L[ℝ] F) →L[ℝ] (HalfHolder A E →L[ℝ] HalfHolder A F) := by
  let L : HalfHolder A (E →L[ℝ] F) →ₗ[ℝ] (HalfHolder A E →L[ℝ] HalfHolder A F) :=
    { toFun := HalfHolder.coefficientMul
      map_add' := fun K J => ContinuousLinearMap.ext fun v =>
        HalfHolder.ext fun a => by
          simp only [_root_.add_apply, map_add, HalfHolder.eval_coefficientMul]
      map_smul' := fun c K => ContinuousLinearMap.ext fun v =>
        HalfHolder.ext fun a => by
          simp only [_root_.smul_apply, map_smul, RingHom.id_apply, HalfHolder.eval_coefficientMul] }
  have hL (K : HalfHolder A (E →L[ℝ] F)) : ‖L K‖ ≤ 2 * ‖K‖ :=
    HalfHolder.norm_coefficientMul_le K
  exact LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (E := HalfHolder A (E →L[ℝ] F))
    (F := HalfHolder A E →L[ℝ] HalfHolder A F) (σ := RingHom.id ℝ) L 2 hL

/-- The bounded linear map of the coefficient sends `K` to the multiplication operator of
`K`. -/
@[simp] theorem HalfHolder.coefficientMulL_apply (K : HalfHolder A (E →L[ℝ] F)) :
    HalfHolder.coefficientMulL K = K.coefficientMul := rfl

/-- Time regularity in the spatial half-Hölder norm passes to the induced
operator family in its operator norm.

If a curve `K` of half-Hölder coefficients is of class `Cⁿ` on a set `I` of times, then the
curve of the multiplication operators `v ↦ K(t) v` is of class `Cⁿ` on `I` in operator norm. The
regularity in time of `S(t) u = ℙ(K(t) u)` and of the terms `K v` and `Ω v` of the equation
comes from it. The proof composes `K` with the bounded linear map
`HalfHolder.coefficientMulL`. -/
theorem HalfHolder.contDiffOn_coefficientMul {n : ℕ∞ω} {I : Set ℝ}
    {K : ℝ → HalfHolder A (E →L[ℝ] F)} (hK : ContDiffOn ℝ n K I) :
    ContDiffOn ℝ n (fun t => (K t).coefficientMul) I := by
  let L : HalfHolder A (E →L[ℝ] F) →L[ℝ] (HalfHolder A E →L[ℝ] HalfHolder A F) :=
    HalfHolder.coefficientMulL
  have hL : ContDiff ℝ n L :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n) (E := HalfHolder A (E →L[ℝ] F))
      (F := HalfHolder A E →L[ℝ] HalfHolder A F) L
  exact hL.comp_contDiffOn hK

end CoefficientMultiplication

section MixedRepresentative

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "Xs" => endpointHalfHolderSolenoidal

/-- The half-Hölder fields on the torus, as a normed group. -/
local instance endpointTimeHolderNormedGroup : NormedAddCommGroup C½ := inferInstance
/-- The divergence-free half-Hölder fields, as a normed group. -/
local instance endpointTimeSolenoidalNormedGroup : NormedAddCommGroup Xs := inferInstance
/-- The half-Hölder fields on the torus, as a real normed space. -/
local instance endpointTimeHolderNormedSpace : NormedSpace ℝ C½ := inferInstance
/-- The divergence-free half-Hölder fields, as a real normed space. -/
local instance endpointTimeSolenoidalNormedSpace : NormedSpace ℝ Xs := inferInstance

/-- An almost-everywhere equality of spatial representatives of a continuous path
can also be read on almost every fixed-label time slice. -/
theorem ae_endpointTimeSlice_of_continuous_spatialSlice {T : ℝ} (hT : 0 ≤ T)
    (v : EndpointTorusL2 T) {f : ℝ → C½} (hf : ContinuousOn f (Icc 0 T))
    (hae : ∀ᵐ t ∂timeMeasure T, endpointHalfHolderToL2 (f t) = endpointSpatialSlice v t) :
    ∀ᵐ a ∂unitTorusMeasure,
      (fun t => HalfHolder.eval a (f t)) =ᵐ[timeMeasure T] fun t => v (t, a) := by
  let τ (t : ℝ) := min (max t 0) T
  have hτ : Continuous τ := (continuous_id.max continuous_const).min continuous_const
  have hτmem (t : ℝ) : τ t ∈ Icc 0 T :=
    ⟨le_min (le_max_right t 0) hT, min_le_right _ _⟩
  have hτeq (t : ℝ) (ht : t ∈ Icc 0 T) : τ t = t := by
    dsimp [τ]
    rw [max_eq_left ht.1, min_eq_left ht.2]
  let F (q : ℝ × A) := HalfHolder.eval q.2 (f (τ q.1))
  have hF : Continuous F := by
    have hc : Continuous (fun t => f (τ t)) := hf.comp_continuous hτ hτmem
    have hfst : Continuous (fun q : ℝ × A => (f (τ q.1)).val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp (hc.comp continuous_fst))
    exact continuous_eval.comp (hfst.prodMk continuous_snd)
  have hMeas : MeasurableSet {q : ℝ × A | F q = v q} :=
    measurableSet_eq_fun hF.measurable (Lp.stronglyMeasurable v).measurable
  have htime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))).mono
      fun _ ht => Ioc_subset_Icc_self ht
  have hjoint : F =ᵐ[(timeMeasure T).prod unitTorusMeasure] v := by
    apply (Measure.ae_prod_iff_ae_ae hMeas).mpr
    filter_upwards [hae, endpointSpatialSlice_apply_ae v, htime] with t ht hslice hmem
    have heval := endpointHalfHolderToL2_apply_ae (f t)
    rw [ht] at heval
    filter_upwards [heval, hslice] with a h₁ h₂
    change HalfHolder.eval a (f (τ t)) = v (t, a)
    rw [hτeq t hmem]
    exact h₁.symm.trans h₂
  filter_upwards [ae_endpointTimeSlice_congr hjoint] with a ha
  filter_upwards [ha, htime] with t ht hmem
  change F (t, a) = v (t, a) at ht
  simpa only [F, hτeq t hmem] using ht

/-- The primitive of the mixed half-Hölder field coincides in the spatial Banach
space with the primitive of any continuous, almost-everywhere matching time field.

Let `w` be a half-Hölder field on the torus with values in paths `L²((0, T]; ℝ³)`, and let `f`
be a curve of half-Hölder fields, continuous on `[0, T]`, such that for almost every label `a`
the path `w(a)` equals `t ↦ f(t)(a)` at almost every time. Then for every `t` in `[0, T]` the
field `a ↦ ∫₀ᵗ w(a)` is the primitive `∫₀ᵗ f` computed in the half-Hölder space. So the term
`J(Ω v)` of the projected problem on paths becomes the primitive of the curve `t ↦ Ω(t) v(t)`
once `v` has a continuous representative; the mean solve uses it in this way. The proof
compares the two fields at almost every label, where both are integrals of the same path. -/
theorem endpointMixedPrimitive_eq_endpointPrimitive {T : ℝ}
    (w : HalfHolder A (Lp Vec3 2 (timeMeasure T))) {f : ℝ → C½}
    (hf : ContinuousOn f (Icc 0 T))
    (hw : ∀ᵐ a ∂unitTorusMeasure,
      (fun r => HalfHolder.eval a w r) =ᵐ[timeMeasure T] fun r => HalfHolder.eval a (f r))
    (t : Icc (0 : ℝ) T) :
    HalfHolder.map (endpointPrimitiveEvaluation t) w = endpointPrimitive f t := by
  apply endpointHalfHolderToL2_injective
  apply Lp.ext
  have hInt := (hf.mono (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc
    (μ := volume) t.property.1
  filter_upwards [endpointHalfHolderToL2_apply_ae (HalfHolder.map (endpointPrimitiveEvaluation t) w),
    endpointHalfHolderToL2_apply_ae (endpointPrimitive f t), hw] with a ha hb hw'
  rw [ha, hb, HalfHolder.eval_map, endpointPrimitiveEvaluation_apply,
    endpointPrimitive_congr_ae hw' t.property]
  exact (HalfHolder.eval a).intervalIntegral_comp_comm hInt

/-- A family of fixed-time compressed kinetic maps inherits the time regularity
of its half-Hölder multiplier coefficient. -/
theorem contDiffOn_endpointCompressedCoefficient {I : Set ℝ} {n : ℕ∞ω}
    {K : ℝ → K½} (hK : ContDiffOn ℝ n K I)
    (P : C½ →L[ℝ] Xs) {S : ℝ → Xs ≃L[ℝ] Xs}
    (hS : ∀ t ∈ I, ∀ y : Xs, S t y = P ((K t).coefficientMul (y : C½))) :
    ContDiffOn ℝ n (fun t => (S t : Xs →L[ℝ] Xs)) I := by
  have hmul := HalfHolder.contDiffOn_coefficientMul hK
  have hres : ContDiffOn ℝ n (fun t =>
      (K t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL) I :=
    hmul.clm_comp contDiffOn_const
  have hcomp : ContDiffOn ℝ n (fun t =>
      P.comp ((K t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL)) I :=
    contDiffOn_const.clm_comp hres
  refine hcomp.congr fun t ht => ContinuousLinearMap.ext fun y => ?_
  exact hS t ht y

/-- The continuous representative of a half-Hölder field depends boundedly and
linearly on the field.

It is the bounded linear map from the half-Hölder fields on the torus with values in `ℝ³` to
the continuous fields with the supremum norm that forgets the Hölder seminorm. The residual of
the integrated equation is differentiated in time in this weaker norm, which is enough to
recover the pressure. -/
def endpointHalfHolderToContinuous : C½ →L[ℝ] C(A, Vec3) := by
  let L := BoundedContinuousFunction.toContinuousMapLinearMap (α := A) (β := Vec3) (𝕜 := ℝ)
  let E : BoundedContinuousFunction A Vec3 →L[ℝ] C(A, Vec3) :=
    L.mkContinuous 1 (fun f => by
      change ‖f.toContinuousMap‖ ≤ 1 * ‖f‖
      rw [BoundedContinuousFunction.norm_toContinuousMap_eq, one_mul])
  exact E.comp ((ContinuousLinearMap.fst ℝ (BoundedContinuousFunction A Vec3)
    (BoundedContinuousFunction (DistinctPairs A) Vec3)).comp (halfHolderSubspace A Vec3).toSubmodule.subtypeL)

/-- The continuous field of a half-Hölder field has the same value at every label. -/
@[simp]
theorem endpointHalfHolderToContinuous_apply (f : C½) (a : A) :
    endpointHalfHolderToContinuous f a = HalfHolder.eval a f := rfl

/-- The class in `L²` of the continuous field of a half-Hölder field is the class of the
half-Hölder field. -/
theorem endpointHalfHolderToContinuous_toLp (f : C½) :
    (endpointHalfHolderToContinuous f).toLp 2 unitTorusMeasure ℝ = endpointHalfHolderToL2 f := by
  apply Lp.ext
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) unitTorusMeasure
    (endpointHalfHolderToContinuous f), endpointHalfHolderToL2_apply_ae f] with a ha hb
  exact ha.trans ((endpointHalfHolderToContinuous_apply f a).trans hb.symm)

/-- The integrated pressure residual has the same time regularity as the
coefficients and recovered velocity. It remains in the spatial nullspace
at every time, so it is an input to differentiated pressure recovery.

Let `T > 0`, and let `P` be a bounded map from the half-Hölder fields to the divergence-free
ones that agrees with the Leray projection of `L²`. Let `K`, `Ω` be curves of half-Hölder
coefficients, `L` a curve of half-Hölder fields and `g` a curve of divergence-free half-Hölder
fields, all of class `Cⁿ` on `[0, T]`, with `P (K g) = c + P (∫₀ᵗ Ω g) - P L` on `[0, T]`. Then
the residual `G(t) = K(t) g(t) - ∫₀ᵗ Ω g + L(t) - c` is of class `Cⁿ` on `[0, T]` as a curve of
continuous fields, and the Leray projection of `G(t)` is zero for every `t` in `[0, T]`. So
`G(t)` is the gradient `∇φ` of (4.9) of the paper at every time, and its derivative in time
gives the pressure of (4.11); `Euler.Torus.Endpoint.PhysicalTimeSolve` uses it with `n = 0`.
The proof combines the regularity of products and of the primitive with
`endpointProjection_residual_eq_zero`. -/
theorem contDiffOn_endpointIntegratedPressureResidual {T : ℝ} (hT : 0 < T) {n : ℕ}
    (P : C½ →L[ℝ] Xs) (c : Xs)
    (hP : ∀ f, endpointWeakSpatialProjection (endpointHalfHolderToL2 f) =
      endpointSolenoidalEmbedding (P f))
    {K Ω : ℝ → K½} {L : ℝ → C½} {g : ℝ → Xs}
    (hK : ContDiffOn ℝ n K (Icc 0 T)) (hΩ : ContDiffOn ℝ n Ω (Icc 0 T))
    (hL : ContDiffOn ℝ n L (Icc 0 T)) (hg : ContDiffOn ℝ n g (Icc 0 T))
    (hEq : ∀ t ∈ Icc 0 T, P ((K t).coefficientMul (g t : C½)) =
      c + P (endpointPrimitive (fun r => (Ω r).coefficientMul (g r : C½)) t) - P (L t)) :
    let G (t : ℝ) := endpointHalfHolderToContinuous
      ((K t).coefficientMul (g t : C½) -
        endpointPrimitive (fun r => (Ω r).coefficientMul (g r : C½)) t + L t - (c : C½))
    ContDiffOn ℝ n G (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, endpointWeakSpatialProjection ((G t).toLp 2 unitTorusMeasure ℝ) = 0 := by
  intro G
  let F (t : ℝ) := (K t).coefficientMul (g t : C½) -
    endpointPrimitive (fun r => (Ω r).coefficientMul (g r : C½)) t + L t
  have hg' : ContDiffOn ℝ n (fun r => (g r : C½)) (Icc 0 T) :=
    endpointHalfHolderSolenoidal.subtypeL.contDiff.comp_contDiffOn hg
  have hKvg := (HalfHolder.contDiffOn_coefficientMul hK).clm_apply hg'
  have hJ := contDiffOn_endpointPrimitive_succ hT ((HalfHolder.contDiffOn_coefficientMul hΩ).clm_apply hg')
  have hF : ContDiffOn ℝ n F (Icc 0 T) := (hKvg.sub (hJ.of_le le_self_add)).add hL
  refine ⟨endpointHalfHolderToContinuous.contDiff.comp_contDiffOn (hF.sub contDiffOn_const), ?_⟩
  intro t ht
  have hf : P (F t) = c := by
    dsimp only [F]
    rw [map_add, map_sub, hEq t ht]
    abel
  change endpointWeakSpatialProjection ((endpointHalfHolderToContinuous
    (F t - (c : C½))).toLp 2 unitTorusMeasure ℝ) = 0
  rw [endpointHalfHolderToContinuous_toLp]
  exact endpointProjection_residual_eq_zero (F t) c ((hP _).trans (congrArg endpointSolenoidalEmbedding hf))

end MixedRepresentative

end

end TorusEuler
