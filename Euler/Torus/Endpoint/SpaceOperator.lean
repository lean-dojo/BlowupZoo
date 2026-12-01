/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointSpaceOperator.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.L2Multiplier
public import Euler.Torus.Endpoint.MeanFubini
public import Euler.Torus.Endpoint.PrimitiveAdjoint
public import Euler.Torus.Endpoint.ProjectedHilbertInverse
public import Euler.Torus.Endpoint.Space
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# The time primitive on `L²` of time and label

Integration in time at a fixed label, `(J v)(t, a) = ∫₀ᵗ v(s, a) ds`, is a bounded operator on `L²`
of time and label together, with `‖J v‖ ≤ T * ‖v‖`. It is `TorusEuler.endpointProductPrimitive`,
defined for `T ≥ 0` and an s-finite measure on the labels, and
`TorusEuler.endpointProductPrimitive_apply_ae` gives the formula at almost every `(t, a)`.
`Euler.Torus.Endpoint.MixedOperators` shows that the primitive of a Hölder field of paths
corresponds to it, and `Euler.Torus.Endpoint.MixedTimeRecovery` writes the term `J(Ω v)` of the weak
equation with it.

## Motivation

The operator of the endpoint problem is `B v = K v - J(Ω v)`, with `(J f)(t) = ∫₀ᵗ f(s) ds`
(Appendix A of the paper). In the weak form of the problem the unknown is a function of time
and label that is only square integrable in both variables together. Is `J`, which integrates
in time at a fixed label, a bounded operator on that space? This module constructs it, with
the bound `T`, and shows that it acts label by label as the primitive of one path. The
equation (A.9) at almost every time is written with it.

## The idea

For `v` in `L²` of the product of `(0, T]` and a measure space of labels, Fubini's theorem
shows that for almost every label `a` the path `t ↦ v(t, a)` is square integrable. For such a
label the Cauchy-Schwarz inequality gives `|∫₀ᵗ v(s, a) ds|² ≤ T ∫₀ᵀ |v(s, a)|² ds` for `t` in
`(0, T]`. Integrating in `t` and in `a` gives `‖J v‖ ≤ T ‖v‖`. The function
`(t, a) ↦ ∫₀ᵗ v(s, a) ds` is measurable in both variables as a parameter integral, and it is
additive and homogeneous in `v` up to sets of measure zero. So it defines a bounded linear
operator on `L²` of the product.

## Main results

* **definition** `TorusEuler.endpointProductPrimitive`: for `T ≥ 0` and a measure `ν` on the
  labels that is a countable sum of finite measures, the bounded linear operator on
  `L²((0, T] × A; E)` that integrates in time from `0` at each label; `E` is a real inner
  product space.
* **lemma** `TorusEuler.endpointProductPrimitive_apply_ae`: at almost every `(t, a)` the value
  of the operator on `v` is the primitive at the time `t` of the path `s ↦ v(s, a)`.
* **lemma** `TorusEuler.endpointProductPrimitiveLinear_bound`: the primitive of `v` has norm at
  most `T * ‖v‖`.

## Relations

The module uses the primitive of one path and its increment bound
`TorusEuler.norm_sq_endpointPrimitive_increment_le` (`Euler.Torus.Endpoint.Primitive`), and the
slices of a function of time and label at a fixed label,
`TorusEuler.ae_memLp_endpointTimeSlice` (`Euler.Torus.Endpoint.MeanFubini`). It is the
counterpart on the product of `TorusEuler.endpointPrimitiveLp`, which acts on one path.
That the squared norm of a class of `L²` is the integral of its squared pointwise norm is
`MeasureTheory.Lp.norm_sq_eq_integral_norm_sq` of PDEAtlas (`PDE.Analysis.MeasureTheory.LpNorm`,
imported for the proofs only). The
operator is used with `ν` the Haar measure of the torus: in
`Euler.Torus.Endpoint.CoefficientCompatibility` and `Euler.Torus.Endpoint.MixedOperators`,
which show that the primitive of a Hölder field with values in paths corresponds to it, and
in `Euler.Torus.Endpoint.StrongWeakAgreement` and `Euler.Torus.Endpoint.MixedTimeRecovery`,
where the weak equation and (A.9) are written with it.

## What stays open

Only the operator `J` is constructed here. The operator `K - JΩ` on `L²` of time and label,
its coercivity and the weak solution are in the modules named above and in
`Euler.Torus.Endpoint.MixedConcreteOperator`. The module does not use the torus: the labels
are any measure space.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

variable {A E : Type*} [MeasurableSpace A]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ν : Measure A) [SFinite ν]

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "ProductL2(" T ")" => Lp E 2 (Measure.prod (timeMeasure T) ν)

/-- The primitive obtained by integrating along the time coordinate at a fixed label. -/
noncomputable def endpointProductPrimitiveRep {T : ℝ} (v : ProductL2(T)) (q : ℝ × A) : E :=
  ∫ s in Ioc (0 : ℝ) q.1, v (s, q.2) ∂timeMeasure T

omit [SFinite ν] in
/-- At a time `t` of `[0, T]` and a label `a`, the representative of the primitive is the
primitive at `t` of the path `s ↦ v(s, a)`. -/
theorem endpointProductPrimitiveRep_eq {T : ℝ} (v : ProductL2(T)) (q : ℝ × A)
    (hq : q.1 ∈ Icc 0 T) :
    endpointProductPrimitiveRep ν v q = endpointPrimitive (fun s => v (s, q.2)) q.1 := by
  rw [endpointProductPrimitiveRep, endpointPrimitive, intervalIntegral.integral_of_le hq.1,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right hq.2)]

omit [SFinite ν] in
private theorem stronglyMeasurable_endpointProductPrimitiveRep {T : ℝ} (v : ProductL2(T)) :
    StronglyMeasurable (endpointProductPrimitiveRep ν v) := by
  let f : (ℝ × A) × ℝ → E := fun x => v (x.2, x.1.2)
  let s : Set ((ℝ × A) × ℝ) := {x | x.2 ∈ Ioc (0 : ℝ) x.1.1}
  have hs : MeasurableSet s := by
    change MeasurableSet ({x : (ℝ × A) × ℝ | 0 < x.2} ∩ {x : (ℝ × A) × ℝ | x.2 ≤ x.1.1})
    exact (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hf : StronglyMeasurable f :=
    (Lp.stronglyMeasurable v).comp_measurable
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h := (hf.indicator hs).integral_prod_right' (ν := timeMeasure T)
  convert h using 1
  ext q
  rw [endpointProductPrimitiveRep, ← integral_indicator measurableSet_Ioc]
  rfl

omit [SFinite ν] in
private theorem ae_mem_productTimeInterval (T : ℝ) :
    ∀ᵐ q ∂(timeMeasure T).prod ν, q.1 ∈ Ioc 0 T :=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)

private theorem endpointProductPrimitiveRep_sq_le {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    ∀ᵐ q ∂(timeMeasure T).prod ν, ‖endpointProductPrimitiveRep ν v q‖ ^ 2 ≤
      T * ∫ s in Ioc (0 : ℝ) T, ‖v (s, q.2)‖ ^ 2 := by
  have hLp := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := ν)).ae (ae_memLp_endpointTimeSlice (Lp.memLp v))
  filter_upwards [ae_mem_productTimeInterval ν T, hLp] with q hq hv
  rw [endpointProductPrimitiveRep_eq ν v q (Ioc_subset_Icc_self hq)]
  have h := norm_sq_endpointPrimitive_increment_le hv (a := 0) (b := q.1)
    ⟨le_rfl, hT⟩ (Ioc_subset_Icc_self hq) hq.1.le
  rw [endpointPrimitive_zero, sub_zero, sub_zero, intervalIntegral.integral_of_le hT] at h
  exact h.trans (mul_le_mul_of_nonneg_right hq.2 (integral_nonneg fun _ => sq_nonneg _))

omit [InnerProductSpace ℝ E] in
private theorem integrable_sq_endpointProductPrimitiveRep_bound {T : ℝ} (v : ProductL2(T)) :
    Integrable (fun q => T * ∫ s in Ioc (0 : ℝ) T, ‖v (s, q.2)‖ ^ 2) ((timeMeasure T).prod ν) := by
  have hsq : Integrable (fun q => ‖v q‖ ^ 2) ((timeMeasure T).prod ν) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  exact (hsq.integral_prod_right.const_mul T).comp_snd (timeMeasure T)


/-- For `T ≥ 0` and `v` in `L²` of time and label, the function `(t, a) ↦ ∫₀ᵗ v(s, a) ds` is
square integrable in time and label. -/
theorem memLp_endpointProductPrimitiveRep {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    MemLp (endpointProductPrimitiveRep ν v) 2 ((timeMeasure T).prod ν) := by
  have hm : AEStronglyMeasurable (endpointProductPrimitiveRep ν v) ((timeMeasure T).prod ν) :=
    (stronglyMeasurable_endpointProductPrimitiveRep ν v).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  exact (integrable_sq_endpointProductPrimitiveRep_bound ν v).mono
    (hm.norm.pow 2)
    ((endpointProductPrimitiveRep_sq_le ν hT v).mono fun _ h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact h.trans (le_abs_self _))

/-- The primitive in time of `v`, as an element of `L²` of time and label. -/
noncomputable def endpointProductPrimitiveValue {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    ProductL2(T) :=
  (memLp_endpointProductPrimitiveRep ν hT v).toLp (endpointProductPrimitiveRep ν v)

private theorem endpointProductPrimitiveValue_apply_ae {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    (endpointProductPrimitiveValue ν hT v : ℝ × A → E) =ᵐ[(timeMeasure T).prod ν]
      endpointProductPrimitiveRep ν v :=
  (memLp_endpointProductPrimitiveRep ν hT v).coeFn_toLp

/-- The primitive in time as a linear map of `L²` of time and label into itself, before its
bound is used. -/
noncomputable def endpointProductPrimitiveLinear {T : ℝ} (hT : 0 ≤ T) :
    ProductL2(T) →ₗ[ℝ] ProductL2(T) where
  toFun := endpointProductPrimitiveValue ν hT
  map_add' v w := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := ν)).ae (ae_endpointTimeSlice_congr (Lp.coeFn_add v w))
    have hv := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := ν)).ae (ae_memLp_endpointTimeSlice (Lp.memLp v))
    have hw := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := ν)).ae (ae_memLp_endpointTimeSlice (Lp.memLp w))
    filter_upwards [endpointProductPrimitiveValue_apply_ae ν hT (v + w),
      endpointProductPrimitiveValue_apply_ae ν hT v, endpointProductPrimitiveValue_apply_ae ν hT w,
      Lp.coeFn_add (endpointProductPrimitiveValue ν hT v) (endpointProductPrimitiveValue ν hT w),
      h, hv, hw] with q hsum hvq hwq hadd hs hvLp hwLp
    rw [hsum, hadd, Pi.add_apply, hvq, hwq]
    simp only [endpointProductPrimitiveRep]
    have hr := hs.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioc (0 : ℝ) q.1)))
    rw [integral_congr_ae hr]
    exact integral_add (hvLp.integrable one_le_two).restrict (hwLp.integrable one_le_two).restrict
  map_smul' c v := by
    apply Lp.ext
    have h := (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T) (ν := ν)).ae (ae_endpointTimeSlice_congr (Lp.coeFn_smul c v))
    filter_upwards [endpointProductPrimitiveValue_apply_ae ν hT (c • v),
      endpointProductPrimitiveValue_apply_ae ν hT v,
      Lp.coeFn_smul c (endpointProductPrimitiveValue ν hT v), h] with q hsmul hvq hlp hs
    rw [hsmul, RingHom.id_apply, hlp, Pi.smul_apply, hvq]
    simp only [endpointProductPrimitiveRep]
    have hr := hs.filter_mono (ae_mono (Measure.restrict_le_self (s := Ioc (0 : ℝ) q.1)))
    rw [integral_congr_ae hr]
    exact integral_smul c _

/-- For `T ≥ 0` and `v` in `L²` of time and label, the primitive in time of `v` has norm at most
`T * ‖v‖`. This makes the primitive a bounded operator of norm at most `T`, as the time
integration of the paper, which has norm at most `T ≤ 1`. The proof bounds
`|∫₀ᵗ v(s, a) ds|²` by `T ∫₀ᵀ |v(s, a)|² ds` at almost every `(t, a)` and integrates. -/
theorem endpointProductPrimitiveLinear_bound {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    ‖endpointProductPrimitiveLinear ν hT v‖ ≤ T * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hT (norm_nonneg _))
  rw [mul_pow, Lp.norm_sq_eq_integral_norm_sq, Lp.norm_sq_eq_integral_norm_sq]
  change (∫ q, ‖endpointProductPrimitiveValue ν hT v q‖ ^ 2 ∂(timeMeasure T).prod ν) ≤ _
  have hae := endpointProductPrimitiveValue_apply_ae ν hT v
  rw [integral_congr_ae (hae.mono fun _ h => congrArg (fun z : E => ‖z‖ ^ 2) h)]
  have hsq : Integrable (fun q => ‖v q‖ ^ 2) ((timeMeasure T).prod ν) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  calc
    _ ≤ ∫ q : ℝ × A, T * (∫ s, ‖v (s, q.2)‖ ^ 2 ∂timeMeasure T) ∂(timeMeasure T).prod ν :=
      integral_mono_ae
        ((memLp_two_iff_integrable_sq_norm
          (stronglyMeasurable_endpointProductPrimitiveRep ν v).aestronglyMeasurable).mp
          (memLp_endpointProductPrimitiveRep ν hT v))
        (integrable_sq_endpointProductPrimitiveRep_bound ν v)
        (endpointProductPrimitiveRep_sq_le ν hT v)
    _ = _ := by
      rw [integral_fun_snd (fun a => T * ∫ s, ‖v (s, a)‖ ^ 2 ∂timeMeasure T),
        timeMeasure_real_univ hT, integral_const_mul,
        ← integral_prod_symm _ hsq, smul_eq_mul, sq, mul_assoc]

/-- The joint (L²) primitive integrates in time and leaves the label fixed.

For `T ≥ 0` and a measure `ν` on the labels, it is the bounded linear operator on `L²` of the
product of `(0, T]` and the labels that sends `v` to `(t, a) ↦ ∫₀ᵗ v(s, a) ds`. It is the
operator `J` of Appendix A of the paper in the weak form of the endpoint problem; the term
`J(Ω v)` of (A.9) is written with it. Its bound is `endpointProductPrimitiveLinear_bound`. -/
noncomputable def endpointProductPrimitive {T : ℝ} (hT : 0 ≤ T) : ProductL2(T) →L[ℝ] ProductL2(T) :=
  (endpointProductPrimitiveLinear ν hT).mkContinuous T (endpointProductPrimitiveLinear_bound ν hT)

/-- At almost every `(t, a)` of the product of `(0, T]` and the labels, the value of the joint
primitive on `v` is `∫₀ᵗ v(s, a) ds`, the primitive of the path at the label `a`. The modules
that compare the weak and the Hölder forms of `J(Ω v)` use this description. It holds by the
construction of the operator. -/
theorem endpointProductPrimitive_apply_ae {T : ℝ} (hT : 0 ≤ T) (v : ProductL2(T)) :
    (endpointProductPrimitive ν hT v : ℝ × A → E) =ᵐ[(timeMeasure T).prod ν]
      fun q => endpointPrimitive (fun s => v (s, q.2)) q.1 :=
  (endpointProductPrimitiveValue_apply_ae ν hT v).trans <|
    (ae_mem_productTimeInterval ν T).mono fun q hq =>
      endpointProductPrimitiveRep_eq ν v q (Ioc_subset_Icc_self hq)

variable [CompleteSpace E]

end TorusEuler
