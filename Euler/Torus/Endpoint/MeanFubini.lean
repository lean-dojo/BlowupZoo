/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMeanFubini.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Primitive
public import Euler.Torus.Fourier.TorusFourier
public import Mathlib.MeasureTheory.Integral.Prod
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# The integral in time of a square integrable field of time and label

The partial integral `a ↦ ∫₀ᵀ v(t, a) dt` of a square integrable function `v` of time and label is a
square integrable function of the label. The main result is
`TorusEuler.endpointTimeIntegralLinear_bound`: for `T ≥ 0` its norm in `L²` of the labels is at most
`√T ‖v‖`. This gives the bounded operator `TorusEuler.endpointTimeIntegral`, whose kernel consists
of the fields with integral zero in time at almost every label.
`Euler.Torus.Endpoint.ConcreteProjection` and `Euler.Torus.Endpoint.RecoveryAssembly` use this
description of the kernel.

## Motivation

In the endpoint problem (4.9) of the paper the displacement vanishes at the final time, so the
label velocity `v` has integral zero in time at each label. Appendix A works with `v` as a
square integrable function of time and label together. There the condition, and the constant
field `c = ℙ ∫ (B v + L) dt` in the proof of Theorem A.1, need the partial integral
`a ↦ ∫₀ᵀ v(t, a) dt`. Is it a bounded operator into the square integrable functions of the
label, and which fields does it send to zero? This module answers for a general measure space
of labels and then for the torus. The operator is part of the proof of Theorem 4.2.

## The idea

By Fubini's theorem a square integrable function on the product is square integrable in time
for almost every label. For such a label the Cauchy-Schwarz inequality gives
`|∫₀ᵀ v(t, a) dt|² ≤ T ∫₀ᵀ |v(t, a)|² dt`. Integrating over the labels gives
`‖∫₀ᵀ v dt‖ ≤ √T ‖v‖`. The integral of a class does not depend on the representative, since two
representatives have the same time slice at almost every label.

## Main results

* **lemma** `TorusEuler.ae_endpointTimeSlice_congr`: two functions on the product of `(0, T]`
  and a measure space that agree almost everywhere have the same time slice, up to a null set
  of times, at almost every label.
* **lemma** `TorusEuler.endpointTimeIntegralLinear_bound`: for `T ≥ 0` the partial integral in
  time of a class `v` of `L²` of the product has norm at most `√T ‖v‖` in `L²` of the labels.
* **definition** `TorusEuler.endpointTimeIntegral`: the partial integral in time as a bounded
  operator from `L²` of the product to `L²` of the labels, for an s-finite measure on the labels.
* **lemma** `TorusEuler.endpointTimeIntegral_eq_zero_iff`: a class is in the kernel exactly when
  its integral in time vanishes at almost every label.
* **definition** `TorusEuler.endpointTorusTimeIntegral`: the same operator for the torus with its
  Haar probability measure, with `TorusEuler.endpointTorusTimeIntegral_apply_ae` and
  `TorusEuler.endpointTorusTimeIntegral_eq_zero_iff` written with interval integrals.

## Relations

The Cauchy-Schwarz step is `TorusEuler.norm_sq_intervalIntegral_le_of_memLp` of
`Euler.Torus.Endpoint.Primitive`, and the measure of the torus is `TorusEuler.unitTorusMeasure`.
That the squared norm of a class of `L²` is the integral of its squared pointwise norm is
`MeasureTheory.Lp.norm_sq_eq_integral_norm_sq` of PDEAtlas (`PDE.Analysis.MeasureTheory.LpNorm`,
imported for the proofs only).
The slice lemma is used throughout the folder to compare fields on the product with their
slices, for instance in `Euler.Torus.Endpoint.MixedEmbedding`. The operator on the torus gives
the time mean of the residual in `Euler.Torus.Endpoint.WeakInstantaneous` and
`Euler.Torus.Endpoint.RecoveryAssembly`, and the description of the kernel gives the zero mean
in time of the solutions in `Euler.Torus.Endpoint.ConcreteProjection` and
`Euler.Torus.Paper.MeanStatements`.

## What stays open

Nothing of interest. The statements are general facts of measure theory and have no hypotheses
that other modules must supply. The operator norm `√T` is not shown to be attained.
-/

@[expose] public section

open MeasureTheory Set

namespace TorusEuler

local notation "timeVolume" T => volume.restrict (Ioc (0 : ℝ) T)

section Product

variable {A E : Type*} [MeasurableSpace A]
variable {ν : Measure A} [SFinite ν] {T : ℝ}

/-- Equality almost everywhere on the product implies equality on almost every time slice: if
`v` and `w` agree almost everywhere on the product of `(0, T]` with an s-finite measure space of
labels, then for almost every label `a` the functions `t ↦ v (t, a)` and `t ↦ w (t, a)` agree at
almost every time. The folder uses this each time a class of the joint `L²` space is compared
with a formula for its values. It is Fubini's theorem for null sets. -/
theorem ae_endpointTimeSlice_congr {v w : ℝ × A → E} (h : v =ᵐ[(timeVolume T).prod ν] w) :
    ∀ᵐ a ∂ν, (fun t => v (t, a)) =ᵐ[timeVolume T] (fun t => w (t, a)) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h)

variable [NormedAddCommGroup E]

/-- A square-integrable joint velocity is square integrable in time for almost every label. -/
theorem ae_memLp_endpointTimeSlice {v : ℝ × A → E} (hv : MemLp v 2 ((timeVolume T).prod ν)) :
    ∀ᵐ a ∂ν, MemLp (fun t => v (t, a)) 2 (timeVolume T) := by
  have hsq := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  filter_upwards [hv.aestronglyMeasurable.prodMk_right, hsq.prod_left_ae] with a hmeas hint
  exact (memLp_two_iff_integrable_sq_norm hmeas).mpr hint

variable [NormedSpace ℝ E]

/-- Integration in time sends joint `L²` velocities to square-integrable label fields. -/
theorem memLp_endpointTimeIntegral (hT : 0 ≤ T) {v : ℝ × A → E}
    (hv : MemLp v 2 ((timeVolume T).prod ν)) :
    MemLp (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) 2 ν := by
  have hmeas : AEStronglyMeasurable (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) ν :=
    hv.aestronglyMeasurable.prod_swap.integral_prod_right'
  have hsq := (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr
    ((hsq.integral_prod_right.const_mul T).mono' (hmeas.norm.pow 2) ?_)
  filter_upwards [ae_memLp_endpointTimeSlice hv] with a ha
  simpa only [Real.norm_of_nonneg (sq_nonneg _), intervalIntegral.integral_of_le hT, sub_zero] using
    norm_sq_intervalIntegral_le_of_memLp hT ha

/-- The class in `L²` of the labels of the function `a ↦ ∫₀ᵀ v (t, a) dt`, for a class `v` of `L²`
of the product. -/
noncomputable def endpointTimeIntegralValue (hT : 0 ≤ T)
    (v : Lp E 2 ((timeVolume T).prod ν)) : Lp E 2 ν :=
  (memLp_endpointTimeIntegral hT (Lp.memLp v)).toLp (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a))

private theorem endpointTimeIntegralValue_apply_ae (hT : 0 ≤ T)
    (v : Lp E 2 ((timeVolume T).prod ν)) :
    (endpointTimeIntegralValue hT v : A → E) =ᵐ[ν] (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) :=
  (memLp_endpointTimeIntegral hT (Lp.memLp v)).coeFn_toLp

/-- The partial integral in time `endpointTimeIntegralValue` as a linear map, before its bound
is proved. -/
noncomputable def endpointTimeIntegralLinear (hT : 0 ≤ T) :
    Lp E 2 ((timeVolume T).prod ν) →ₗ[ℝ] Lp E 2 ν where
  toFun := endpointTimeIntegralValue hT
  map_add' v w := by
    apply Lp.ext
    filter_upwards [endpointTimeIntegralValue_apply_ae hT (v + w),
      endpointTimeIntegralValue_apply_ae hT v, endpointTimeIntegralValue_apply_ae hT w,
      Lp.coeFn_add (endpointTimeIntegralValue hT v) (endpointTimeIntegralValue hT w),
      ae_endpointTimeSlice_congr (Lp.coeFn_add v w), ae_memLp_endpointTimeSlice (Lp.memLp v),
      ae_memLp_endpointTimeSlice (Lp.memLp w)] with a hsum hv hw hadd hslice hvl hwl
    rw [hsum, hadd, Pi.add_apply, hv, hw, integral_congr_ae hslice]
    exact integral_add (hvl.integrable one_le_two) (hwl.integrable one_le_two)
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [endpointTimeIntegralValue_apply_ae hT (c • v),
      endpointTimeIntegralValue_apply_ae hT v,
      Lp.coeFn_smul c (endpointTimeIntegralValue hT v),
      ae_endpointTimeSlice_congr (Lp.coeFn_smul c v)] with a hsmul hv hsmul' hslice
    rw [hsmul, RingHom.id_apply, hsmul', Pi.smul_apply, hv, integral_congr_ae hslice]
    exact integral_smul c (fun t => v (t, a))

/-- For `T ≥ 0` and a class `v` of `L²` of the product of `(0, T]` with the labels, the partial
integral in time has norm at most `√T ‖v‖` in `L²` of the labels. This bound makes
`endpointTimeIntegral` a bounded operator. The proof applies the Cauchy-Schwarz inequality in
time at almost every label and integrates over the labels. -/
theorem endpointTimeIntegralLinear_bound (hT : 0 ≤ T)
    (v : Lp E 2 ((timeVolume T).prod ν)) :
    ‖endpointTimeIntegralLinear hT v‖ ≤ Real.sqrt T * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg T) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt hT, Lp.norm_sq_eq_integral_norm_sq, Lp.norm_sq_eq_integral_norm_sq]
  change (∫ a, ‖endpointTimeIntegralValue hT v a‖ ^ 2 ∂ν) ≤ _
  rw [integral_congr_ae ((endpointTimeIntegralValue_apply_ae hT v).mono fun a ha =>
    congrArg (fun x : E => ‖x‖ ^ 2) ha)]
  have hsq := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hmean := memLp_endpointTimeIntegral hT (Lp.memLp v)
  rw [integral_prod_symm _ hsq, ← integral_const_mul]
  apply integral_mono_ae ((memLp_two_iff_integrable_sq_norm hmean.aestronglyMeasurable).mp hmean)
    (hsq.integral_prod_right.const_mul T)
  filter_upwards [ae_memLp_endpointTimeSlice (Lp.memLp v)] with a ha
  simpa only [intervalIntegral.integral_of_le hT, sub_zero] using
    norm_sq_intervalIntegral_le_of_memLp hT ha

/-- The bounded partial time integral on the product `L²` space: the operator
`v ↦ (a ↦ ∫₀ᵀ v (t, a) dt)` from `L²` of the product of `(0, T]` with an s-finite measure space
of labels to `L²` of the labels, for `T ≥ 0`. Its kernel is the constraint of zero mean in time
of the endpoint problem. It is `endpointTimeIntegralLinear` with the bound `√T`. -/
noncomputable def endpointTimeIntegral (ν : Measure A) [SFinite ν] {T : ℝ} (hT : 0 ≤ T) :
    Lp E 2 ((timeVolume T).prod ν) →L[ℝ] Lp E 2 ν :=
  (endpointTimeIntegralLinear hT).mkContinuous (Real.sqrt T) (endpointTimeIntegralLinear_bound hT)

/-- At almost every label `a` the value of `endpointTimeIntegral ν hT v` is the integral of
`t ↦ v (t, a)` over `(0, T]`. -/
theorem endpointTimeIntegral_apply_ae (hT : 0 ≤ T) (v : Lp E 2 ((timeVolume T).prod ν)) :
    (endpointTimeIntegral ν hT v : A → E) =ᵐ[ν] (fun a => ∫ t in Ioc (0 : ℝ) T, v (t, a)) :=
  endpointTimeIntegralValue_apply_ae hT v

/-- The kernel of partial time integration consists of paths whose time integral
vanishes for almost every label: for `T ≥ 0`, `endpointTimeIntegral ν hT v = 0` if and only if
`∫₀ᵀ v (t, a) dt = 0` for almost every label `a`. `Euler.Torus.Endpoint.RecoveryAssembly` and
`Euler.Torus.Endpoint.ConcreteProjection` use it to pass between the two forms of the zero mean
in time. It restates `endpointTimeIntegral_apply_ae`. -/
theorem endpointTimeIntegral_eq_zero_iff (hT : 0 ≤ T) (v : Lp E 2 ((timeVolume T).prod ν)) :
    endpointTimeIntegral ν hT v = 0 ↔
      ∀ᵐ a ∂ν, (∫ t in Ioc (0 : ℝ) T, v (t, a)) = 0 := by
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact ⟨(endpointTimeIntegral_apply_ae hT v).symm.trans, (endpointTimeIntegral_apply_ae hT v).trans⟩

end Product

/-- Time integration of a joint time–torus velocity, with values in spatial `L²`: the operator
`endpointTimeIntegral` for labels on the torus `𝕋³` with its Haar probability measure and
values in `ℝ³`. Divided by `T` it is the time mean that the proof of Theorem A.1 of the paper
uses to recover the constant field `c` of the endpoint problem. -/
noncomputable def endpointTorusTimeIntegral {T : ℝ} (hT : 0 ≤ T) :
    Lp Vec3 2 ((timeVolume T).prod unitTorusMeasure) →L[ℝ] Lp Vec3 2 unitTorusMeasure :=
  endpointTimeIntegral unitTorusMeasure hT

/-- At almost every label `a` of the torus the value of `endpointTorusTimeIntegral hT v` is the
interval integral `∫₀ᵀ v (t, a) dt`. -/
theorem endpointTorusTimeIntegral_apply_ae {T : ℝ} (hT : 0 ≤ T)
    (v : Lp Vec3 2 ((timeVolume T).prod unitTorusMeasure)) :
    (endpointTorusTimeIntegral hT v : UnitAddTorus (Fin 3) → Vec3) =ᵐ[unitTorusMeasure]
      fun a => ∫ t in (0 : ℝ)..T, v (t, a) := by
  simpa only [endpointTorusTimeIntegral, intervalIntegral.integral_of_le hT] using
    endpointTimeIntegral_apply_ae hT v

/-- On the torus, `endpointTorusTimeIntegral hT v = 0` if and only if the interval integral
`∫₀ᵀ v (t, a) dt` vanishes for almost every label `a`. `Euler.Torus.Paper.MeanStatements` uses
it for the zero mean in time of the solution of the endpoint problem. It is the case of the
torus of `endpointTimeIntegral_eq_zero_iff`. -/
theorem endpointTorusTimeIntegral_eq_zero_iff {T : ℝ} (hT : 0 ≤ T)
    (v : Lp Vec3 2 ((timeVolume T).prod unitTorusMeasure)) :
    endpointTorusTimeIntegral hT v = 0 ↔
      ∀ᵐ a ∂unitTorusMeasure, (∫ t in (0 : ℝ)..T, v (t, a)) = 0 := by
  simpa only [endpointTorusTimeIntegral, intervalIntegral.integral_of_le hT] using
    endpointTimeIntegral_eq_zero_iff hT v

end TorusEuler
