/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMixedOperators.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.CoefficientCompatibility
public import Euler.Torus.Endpoint.MixedEmbedding

/-!
# Coefficients and the primitive in time as operators on the mixed space

A coefficient `K(t, a)` that is bounded by `M` and Hölder of exponent `1/2` in the label with
constant `M`, uniformly in time, multiplies paths in `L²(0, T; ℝ³)` at each label and so gives a
Hölder field of operators on paths. This field is `TorusEuler.endpointMixedCoefficient`, and
`TorusEuler.norm_endpointMixedCoefficient_le` bounds its Hölder norm by `M`. The primitive in time
acts at each label as `TorusEuler.endpointMixedIntegration`, of norm at most `T`.
`Euler.Torus.Endpoint.PhysicalJetData` and `Euler.Torus.Endpoint.MixedTimeRecovery` use them.

## Motivation

In the proof of Theorem A.1 of the paper (Appendix A, Subsection A.2) the operator of the
endpoint problem is `B v = K v − J(Ω v)`: multiplication by the coefficients `K(t, a)` and
`Ω(t, a)`, and the primitive `J` in time. The freezing Lemma A.2 needs `B` as a Hölder field, in
the label, of operators on the paths `L²(0, T; ℝ³)`. Does a coefficient that is bounded and
Hölder in the label, uniformly in time, define such a field, and does the primitive act on the
mixed space in a way that agrees with the primitive in `L²` of time and label? This module
answers both. It is part of the proof of Theorem 4.2.

## The idea

Fix a label `a`. Multiplication by `t ↦ K(t, a)` is a bounded operator on `L²(0, T)` whose norm
is at most the supremum `M` of `K`. For two labels the difference of the operators is the
multiplication by `K(t, a) − K(t, b)`, of norm at most `M √(dist a b)` if `K` is Hölder with
this constant at every time. So `a ↦ K(·, a)` is a Hölder field of operators of norm at most
`M`. The primitive `J` is one bounded operator on paths, of norm at most `T`, and it is applied
at each label. Under the embedding into `L²` of time and label it becomes the primitive there,
because the slices agree. At the final time the primitive is the integral over `(0, T]`.

## Main results

* **definition** `TorusEuler.endpointMixedCoefficient`: for `K(t, a)` with `‖K‖ ≤ M` and
  `‖K(t, a) − K(t, b)‖ ≤ M √(dist a b)` on `[0, T]`, measurable in time at each label, the Hölder
  field `a ↦ (v ↦ K(·, a) v)` of operators on paths.
* **lemma** `TorusEuler.endpointMixedCoefficient_apply_ae`: at each label it acts on a path as
  multiplication by `K(t, a)`, at almost every time.
* **lemma** `TorusEuler.norm_endpointMixedCoefficient_le`: its Hölder norm is at most `M`.
* **definition** `TorusEuler.endpointMixedIntegration`: the primitive in time applied at each
  label, a bounded operator on the mixed space, of norm at most `T` by
  `TorusEuler.norm_endpointMixedIntegration_le`.
* **lemma** `TorusEuler.endpointMixedToJoint_integration`: the embedding into the joint `L²`
  space carries the mixed primitive to the primitive `TorusEuler.endpointProductPrimitive`.
* **lemma** `TorusEuler.endpointMixedToJoint_terminal`: the primitive of a mixed field at the
  time `T`, as an element of `L²` of the labels, is the time integral of its joint class.

## Relations

Multiplication at one label is `TorusEuler.endpointL2Multiplier`, the primitive on paths is
`TorusEuler.endpointPrimitiveLp`, and the embedding is `TorusEuler.endpointMixedToJoint`. The
statement at the final time is `TorusEuler.endpointMixedPrimitive_terminal_eq_timeIntegral`
(`Euler.Torus.Endpoint.CoefficientCompatibility`) applied to the embedding. The coefficient is
used by `Euler.Torus.Endpoint.PhysicalJetData` to realize `K`, `Ω` and their label derivatives
in the mixed space. The primitive enters `TorusEuler.endpointMixedProductOperator` and
`TorusEuler.endpointMixedPathCoefficient`; its compatibility with the embedding is used in
`Euler.Torus.Endpoint.MixedTimeRecovery`, and the statement at the final time in
`Euler.Torus.Endpoint.StrongWeakAgreement` and `Euler.Torus.Endpoint.ConcreteProjection`.

## What stays open

The bound, the Hölder bound and the measurability of the coefficient are hypotheses;
`Euler.Torus.Endpoint.PhysicalJetData` supplies them for the coefficients of a parent. Both the
supremum and the Hölder quotient are bounded by the same number `M`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace TorusEuler

local notation "A" => UnitAddTorus (Fin 3)
local notation "ν" => unitTorusMeasure
local notation "μt" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Vt(" T ")" => Lp Vec3 2 (μt T)
local notation "W(" T ")" => HalfHolder A (Vt(T))
local notation "HOp(" T ")" => Vt(T) →L[ℝ] Vt(T)

section Coefficient

variable {T : ℝ} (K : ℝ × A → Vec3 →L[ℝ] Vec3)
  (hK : ∀ a, AEStronglyMeasurable (fun t => K (t, a)) (μt T))
  {M : ℝ}
  (hKsup : ∀ t ∈ Icc (0 : ℝ) T, ∀ a, ‖K (t, a)‖ ≤ M)
  (hKdif : ∀ t ∈ Icc (0 : ℝ) T, ∀ a b, ‖K (t, a) - K (t, b)‖ ≤ M * Real.sqrt (dist a b))

include hKsup in
/-- A coefficient bounded by `M` on `[0, T]` is bounded by `M` at almost every time of `(0, T]`,
at each label. -/
theorem endpointTimeCoefficient_ae_bound (a : A) :
    ∀ᵐ t ∂μt T, ‖K (t, a)‖ ≤ M :=
  (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hKsup t (Ioc_subset_Icc_self ht) a

/-- Multiplication of the paths in `L²(0, T; ℝ³)` by the coefficient `t ↦ K (t, a)` at the
label `a`, as a bounded operator. -/
noncomputable def endpointTimeCoefficient (a : A) : HOp(T) :=
  endpointL2Multiplier (fun t => K (t, a)) (hK a) (endpointTimeCoefficient_ae_bound K hKsup a)

private theorem endpointTimeCoefficient_apply_ae (a : A) (f : Vt(T)) :
    (fun t => endpointTimeCoefficient K hK hKsup a f t) =ᵐ[μt T] fun t => K (t, a) (f t) :=
  endpointL2Multiplier_apply_ae (fun t => K (t, a)) (hK a)
    (endpointTimeCoefficient_ae_bound K hKsup a) f

/-- The multiplication operator at a label has norm at most the bound `M ≥ 0` of the
coefficient. -/
theorem endpointTimeCoefficient_norm_le (hM : 0 ≤ M) (a : A) :
    ‖endpointTimeCoefficient K hK hKsup a‖ ≤ M :=
  norm_endpointL2Multiplier_le _ (hK a) (endpointTimeCoefficient_ae_bound K hKsup a) hM

include hKdif in
/-- If `‖K (t, a) − K (t, b)‖ ≤ M √(dist a b)` at every time of `[0, T]`, then the multiplication
operators at the labels `a` and `b` differ by at most `M √(dist a b)` in operator norm. -/
theorem endpointTimeCoefficient_norm_sub_le (hM : 0 ≤ M) (a b : A) :
    ‖endpointTimeCoefficient K hK hKsup a - endpointTimeCoefficient K hK hKsup b‖ ≤
      M * Real.sqrt (dist a b) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (Real.sqrt_nonneg _))
  intro f
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [endpointTimeCoefficient_apply_ae K hK hKsup a f,
    endpointTimeCoefficient_apply_ae K hK hKsup b f, ae_restrict_mem (μ := volume) measurableSet_Ioc,
    Lp.coeFn_sub (endpointTimeCoefficient K hK hKsup a f) (endpointTimeCoefficient K hK hKsup b f)]
    with t hat hbt ht hsub
  rw [_root_.sub_apply, hsub, Pi.sub_apply, hat, hbt, ← _root_.sub_apply]
  exact ((K (t, a) - K (t, b)).le_opNorm _).trans <|
    mul_le_mul_of_nonneg_right (hKdif t (Ioc_subset_Icc_self ht) a b) (norm_nonneg _)

include hKdif in
/-- Under the Hölder bound in the label, the multiplication operator depends continuously on
the label, for the operator norm. -/
theorem continuous_endpointTimeCoefficient (hM : 0 ≤ M) :
    Continuous (endpointTimeCoefficient K hK hKsup) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _)
    (fun b => endpointTimeCoefficient_norm_sub_le K hK hKsup hKdif hM b a) ?_
  have hc : Continuous (fun b : A => M * Real.sqrt (dist b a)) :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.dist continuous_const))
  simpa only [dist_self, Real.sqrt_zero, mul_zero] using hc.continuousAt (x := a).tendsto

/-- An operator bounded uniformly on the closed time slab with a uniform spatial
half-Hölder estimate defines a spatial half-Hölder field of temporal (L^2) operators.

Let `K (t, a)` be a field of `3 × 3` matrices that is measurable in time at each label, with
`‖K (t, a)‖ ≤ M` and `‖K (t, a) − K (t, b)‖ ≤ M √(dist a b)` for all times of `[0, T]` and all
labels. The definition is the Hölder field on the torus whose value at the label `a` is the
multiplication of paths by `t ↦ K (t, a)`. This is how a coefficient of the endpoint problem
becomes a coefficient of the mixed space; `Euler.Torus.Endpoint.PhysicalJetData` applies it to
`K`, `Ω` and their label derivatives. -/
noncomputable def endpointMixedCoefficient (hM : 0 ≤ M) : HalfHolder A (HOp(T)) :=
  HalfHolder.ofBound
    ⟨endpointTimeCoefficient K hK hKsup, continuous_endpointTimeCoefficient K hK hKsup hKdif hM⟩
    (endpointTimeCoefficient_norm_le K hK hKsup hM)
    (endpointTimeCoefficient_norm_sub_le K hK hKsup hKdif hM)

/-- At each label `a` the mixed coefficient acts on a path `f` as multiplication by `K (t, a)`,
at almost every time. This is the hypothesis on mixed coefficients that the recovery theorems
of `Euler.Torus.Endpoint.JointHaarRegularity` ask for. -/
theorem endpointMixedCoefficient_apply_ae (hM : 0 ≤ M) (a : A) (f : Vt(T)) :
    (fun t => HalfHolder.eval a (endpointMixedCoefficient K hK hKsup hKdif hM) f t) =ᵐ[μt T]
      fun t => K (t, a) (f t) :=
  endpointTimeCoefficient_apply_ae K hK hKsup a f

/-- The Hölder norm of the mixed coefficient is at most the common bound `M` of the supremum
and of the Hölder quotient of `K`. -/
theorem norm_endpointMixedCoefficient_le (hM : 0 ≤ M) :
    ‖endpointMixedCoefficient K hK hKsup hKdif hM‖ ≤ M := by
  apply (HalfHolder.norm_le_iff hM).mpr
  exact ⟨endpointTimeCoefficient_norm_le K hK hKsup hM,
    endpointTimeCoefficient_norm_sub_le K hK hKsup hKdif hM⟩

end Coefficient

/-- The mixed-space path integration operator applies the temporal (L^2)
primitive at each label: it sends a mixed field `w` to the field `a ↦ J (w(a))`, where
`J v (t) = ∫₀ᵗ v`. This is the operator `J` of Appendix A of the paper on the mixed space; the
operator `K − JΩ` of the endpoint problem is built with it. -/
noncomputable def endpointMixedIntegration {T : ℝ} (hT : 0 ≤ T) : W(T) →L[ℝ] W(T) :=
  HalfHolder.map (endpointPrimitiveLp hT)

/-- The primitive in time on the mixed space has operator norm at most `T`, the bound of the
primitive on `L²(0, T)`. -/
theorem norm_endpointMixedIntegration_le {T : ℝ} (hT : 0 ≤ T) :
    ‖endpointMixedIntegration hT‖ ≤ T :=
  (HalfHolder.norm_map_le (X := A) (endpointPrimitiveLp (E := Vec3) hT)).trans
    (norm_endpointPrimitiveLp_le (E := Vec3) hT)

/-- Applying the mixed integration operator and embedding gives exactly the
joint (L^2) primitive: for `T ≥ 0` and a mixed field `w`, the joint class of the primitive of `w`
is the primitive `endpointProductPrimitive` of the joint class of `w`. So the term `J(Ω v)` means
the same in the mixed problem and in the weak problem; `Euler.Torus.Endpoint.MixedTimeRecovery`
uses this. The proof compares the time slices at almost every label. -/
theorem endpointMixedToJoint_integration {T : ℝ} (hT : 0 ≤ T) (w : W(T)) :
    endpointMixedToJoint T (endpointMixedIntegration hT w) =
      endpointProductPrimitive ν hT (endpointMixedToJoint T w) := by
  let u := endpointMixedToJoint T w
  let Jw := endpointMixedIntegration hT w
  have hj := ae_endpointTimeSlice_congr (endpointProductPrimitive_apply_ae ν hT u)
  apply endpointJoint_eq_of_slices
  filter_upwards [endpointMixedToJoint_apply_ae w, endpointMixedToJoint_apply_ae Jw, hj] with a ha hJ hw
  have hf := endpointPrimitiveLp_apply_ae hT (HalfHolder.eval a w)
  filter_upwards [hJ, hf, hw, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t hJt hft hwt ht
  calc
    endpointMixedToJoint T Jw (t, a) = HalfHolder.eval a Jw t := hJt.symm
    _ = endpointPrimitiveLp hT (HalfHolder.eval a w) t := by
      rw [show Jw = HalfHolder.map (endpointPrimitiveLp hT) w from rfl, HalfHolder.eval_map]
    _ = endpointPrimitive (fun s => HalfHolder.eval a w s) t := hft
    _ = endpointPrimitive (fun s => u (s, a)) t :=
      endpointPrimitive_congr_ae ha (Ioc_subset_Icc_self ht)
    _ = _ := hwt.symm

/-- Integrating on the entire slab agrees with the weak time integral after
embedding the spatial field: for `T ≥ 0` and a mixed field `w`, the Hölder field
`a ↦ ∫₀ᵀ w(a)`, read as a class of `L²` of the torus, is the time integral
`endpointTorusTimeIntegral` of the joint class of `w`. It identifies the zero mean in time and
the time mean of the residual in the two formulations. It is
`endpointMixedPrimitive_terminal_eq_timeIntegral` for the embedding. -/
theorem endpointMixedToJoint_terminal {T : ℝ} (hT : 0 ≤ T) (w : W(T)) :
    endpointHalfHolderToL2 (HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT, le_rfl⟩) w) =
      endpointTorusTimeIntegral hT (endpointMixedToJoint T w) :=
  endpointMixedPrimitive_terminal_eq_timeIntegral hT w (endpointMixedToJoint T w)
    (endpointMixedToJoint_apply_ae w)

end TorusEuler
