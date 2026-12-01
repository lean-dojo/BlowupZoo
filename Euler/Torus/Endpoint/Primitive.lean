/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointPrimitive.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import PDE.Analysis.MeasureTheory.LpNorm

/-!
# The time primitive: from a label velocity to its displacement

The displacement of a label velocity `v` is its time primitive `t ↦ ∫₀ᵗ v(s) ds`, defined here as
`TorusEuler.endpointPrimitive` for `v` with values in a normed space.
`TorusEuler.norm_sq_endpointPrimitive_increment_le` bounds it for `v` square integrable on `(0, T]`:
`‖z b - z a‖² ≤ (b - a) * ∫₀ᵀ ‖v‖²` for `0 ≤ a ≤ b ≤ T`, where `z` is the primitive. So the
primitive is a bounded operator on `L²((0, T]; E)` of norm at most `T`
(`TorusEuler.endpointPrimitiveLp`, `TorusEuler.norm_endpointPrimitiveLp_le`), which
`Euler.Torus.Endpoint.MixedConcreteOperator` uses for the operator `K - JΩ`.

## Motivation

In the endpoint problem of Section 4 of the paper the unknown is a displacement `z` with
`z(0) = z(T) = 0`, and its velocity is `v = ∂ₜz`. Appendix A writes `z = J v` with
`(J f)(t) = ∫₀ᵗ f(s) ds`. What is true of `J v` when `v` is only square integrable in time?
This module defines the primitive and proves the facts that the endpoint problem uses: the
pointwise bound behind (4.5), which enters the coercivity of Lemma 4.1, and the boundedness of
`J` on `L²(0, T)`, which makes `K - JΩ` an operator on paths in the proof of Theorem A.1.

## The idea

Let `v` be square integrable on `(0, T]` with values in a normed space, and `z(t) = ∫₀ᵗ v`.
Then `z` is continuous on `[0, T]`, absolutely continuous, and has the derivative `v` at almost
every time. The Cauchy-Schwarz inequality gives `|z(b) - z(a)|² ≤ (b - a) ∫₀ᵀ |v|²` for
`0 ≤ a ≤ b ≤ T`. When `z` vanishes at `T`, the case `b = T` is the first inequality of (4.5),
`|z(t)|² ≤ (T - t) ∫₀ᵀ |∂ₜz|²`. With `a = 0` and an integration in `t` it gives
`∫₀ᵀ |z|² ≤ T² ∫₀ᵀ |v|²`, so `J` is a bounded operator on `L²(0, T)` of norm at most `T`.

## Main results

* **definition** `TorusEuler.endpointPrimitive`: the function `t ↦ ∫₀ᵗ v(s) ds`.
* **lemma** `TorusEuler.norm_sq_endpointPrimitive_increment_le`: for `v` in `L²(0, T)` and
  `0 ≤ a ≤ b ≤ T`, `‖z b - z a‖² ≤ (b - a) * ∫₀ᵀ ‖v‖²`.
* **lemma** `TorusEuler.continuousOn_endpointPrimitive`,
  `TorusEuler.absolutelyContinuousOnInterval_endpointPrimitive` and
  `TorusEuler.ae_hasDerivAt_endpointPrimitive`: for `v` integrable on `(0, T)`, the primitive is
  continuous on `[0, T]`, absolutely continuous, and has the derivative `v` at almost every
  time (the last for values in a Banach space).
* **lemma** `TorusEuler.norm_sq_intervalIntegral_le_of_memLp`: `‖∫ₐᵇ v‖² ≤ (b - a) * ∫ₐᵇ ‖v‖²`.
* **definition** `TorusEuler.endpointPrimitiveLp`: the primitive as a bounded linear operator
  on `L²((0, T]; E)`.
* **lemma** `TorusEuler.norm_endpointPrimitiveLp_le` and
  `TorusEuler.endpointPrimitiveLp_apply_ae`: its norm is at most `T`, and its value on `v` is
  almost everywhere the primitive of `v`.

## Relations

The module imports Mathlib and, for one proof, a module of PDEAtlas. That the squared norm of a
class of `L²` is the integral of its squared pointwise norm is
`MeasureTheory.Lp.norm_sq_eq_integral_norm_sq` of PDEAtlas (`PDE.Analysis.MeasureTheory.LpNorm`,
imported for the proofs only).
In the folder `Endpoint/` the primitive is used throughout:
`Euler.Torus.Endpoint.PrimitiveAdjoint` (the adjoint of `J` on paths of mean zero),
`Euler.Torus.Endpoint.L2Coercivity` (Lemma 4.1 for velocities in `L²`),
`Euler.Torus.Endpoint.MixedConcreteOperator` (the operator `K - JΩ`,
`TorusEuler.endpointMixedPathCoefficient`), `Euler.Torus.Endpoint.RecoverTime` (the modulus
`√|t - s|` in time of a primitive), `Euler.Torus.Endpoint.SpaceOperator` (the primitive on `L²`
of time and label together), and the modules of the mean solve, where `endpointPrimitive` is
the displacement and the integrated force. The folders `Limit/`, `Terminal/` and `Paper/` use
`endpointPrimitive` for integrals in time.

## What stays open

Everything here is about one path in time; the label is fixed and no torus enters. The
condition `z(T) = 0` at the final time is not imposed: it is the condition `∫₀ᵀ v = 0` on the
velocity, which `Euler.Torus.Endpoint.PrimitiveAdjoint` and
`Euler.Torus.Endpoint.TerminalPoincare` treat. The bound `∫₀ᵀ |z|² ≤ T² ∫₀ᵀ |v|²` uses only
`z(0) = 0`; the constant `T² / 2` of (4.5) is proved in `Euler.Torus.Endpoint.TerminalPoincare`.
-/

@[expose] public section

open Filter MeasureTheory Set

namespace TorusEuler

variable {E : Type*} [NormedAddCommGroup E]

/-- A function that is square integrable on `(a, b]`, `a ≤ b`, is integrable on the interval. -/
theorem intervalIntegrable_velocity_of_memLp {a b : ℝ} {v : ℝ → E} (hab : a ≤ b)
    (hv : MemLp v 2 (volume.restrict (Ioc a b))) : IntervalIntegrable v volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hv.integrable one_le_two)

/-- For a function that is square integrable on `(a, b]`, `a ≤ b`, the square of its norm is
integrable on the interval. -/
theorem intervalIntegrable_sq_velocity_of_memLp {a b : ℝ} {v : ℝ → E} (hab : a ≤ b)
    (hv : MemLp v 2 (volume.restrict (Ioc a b))) :
    IntervalIntegrable (fun s => ‖v s‖ ^ 2) volume a b :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
    ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv)

variable [NormedSpace ℝ E]

/-- The displacement obtained by integrating the label velocity from the initial time.

It is `t ↦ ∫₀ᵗ v(s) ds`, the operator `J` of Appendix A of the paper, for a function `v` of time
with values in a real normed space. In the endpoint problem it gives the displacement `z = J v`
of a label velocity, the term `J(Ω v)` of the integrated equation (4.9), and the source
`-J((DₐX)ᵀ f)` of a force. -/
noncomputable def endpointPrimitive (v : ℝ → E) (t : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, v s

/-- The primitive vanishes at the initial time. -/
@[simp] theorem endpointPrimitive_zero (v : ℝ → E) : endpointPrimitive v 0 = 0 :=
  intervalIntegral.integral_same

/-- Two functions that agree at almost every time of `(0, T]` have the same primitive at every
time of `[0, T]`. -/
theorem endpointPrimitive_congr_ae {T : ℝ} {v w : ℝ → E}
    (hvw : v =ᵐ[volume.restrict (Ioc 0 T)] w) {t : ℝ} (ht : t ∈ Icc 0 T) :
    endpointPrimitive v t = endpointPrimitive w t := by
  have hsub : Ioc 0 t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  simpa only [endpointPrimitive, intervalIntegral.integral_of_le ht.1] using
    integral_congr_ae (hvw.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))

/-- The primitive of an integrable velocity is continuous up to both endpoints.

For `T ≥ 0` and `v` integrable on `(0, T)`, the primitive is continuous on `[0, T]`. This makes
the displacement a function with values at both end times, and gives its measurability and
square integrability. The proof is the continuity of an integral in its upper limit. -/
theorem continuousOn_endpointPrimitive {T : ℝ} {v : ℝ → E} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T) :
    ContinuousOn (endpointPrimitive v) (Icc 0 T) := by
  change ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, v s) (Icc 0 T)
  simpa only [uIcc_of_le hT] using
    intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc

/-- For a continuous velocity the derivative identity holds at every time. -/
theorem hasDerivAt_endpointPrimitive [CompleteSpace E] {v : ℝ → E} (hv : Continuous v) (t : ℝ) :
    HasDerivAt (endpointPrimitive v) (v t) t :=
  intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 t)
    hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt

/-- The velocity is the derivative of its primitive almost everywhere in time.

For `T ≥ 0`, values in a Banach space and `v` integrable on `(0, T)`: at almost every time `t`
of `(0, T]` the primitive has the derivative `v t`. The integration by parts in time of
`Euler.Torus.Endpoint.PrimitiveAdjoint` uses it. The proof is the differentiation theorem of
Lebesgue for interval integrals. -/
theorem ae_hasDerivAt_endpointPrimitive [CompleteSpace E] {T : ℝ} {v : ℝ → E} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 T), HasDerivAt (endpointPrimitive v) (v t) t := by
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hv.ae_hasDerivAt_integral] with t ht hIoc
  exact ht (by rw [uIcc_of_le hT]; exact Ioc_subset_Icc_self hIoc) 0 left_mem_uIcc

/-- A primitive on a bounded time interval is square integrable. -/
theorem memLp_endpointPrimitive {T : ℝ} {v : ℝ → E} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T) :
    MemLp (endpointPrimitive v) 2 (volume.restrict (Ioc 0 T)) := by
  have hcont := continuousOn_endpointPrimitive hT hv
  refine (memLp_two_iff_integrable_sq_norm ?_).2 ?_
  · exact (hcont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact ((hcont.norm.pow 2).intervalIntegrable_of_Icc hT).1

/-- For `v` integrable on `(0, T)` and two times `a`, `b` of `[0, T]`, the increment of the
primitive from `a` to `b` is the integral of `v` from `a` to `b`. -/
theorem endpointPrimitive_sub_eq_intervalIntegral {T : ℝ} {v : ℝ → E} {a b : ℝ}
    (hv : IntervalIntegrable v volume 0 T) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    endpointPrimitive v b - endpointPrimitive v a = ∫ s in a..b, v s := by
  have hv0a : IntervalIntegrable v volume 0 a := by
    refine hv.mono_set ?_
    rw [uIcc_of_le ha.1, uIcc_of_le (ha.1.trans ha.2)]
    exact Icc_subset_Icc le_rfl ha.2
  have hvab : IntervalIntegrable v volume a b := by
    refine hv.mono_set ?_
    rw [uIcc_of_le (ha.1.trans ha.2)]
    exact uIcc_subset_Icc ha hb
  exact sub_eq_of_eq_add' (intervalIntegral.integral_add_adjacent_intervals hv0a hvab).symm

/-- The primitive of an interval-integrable velocity is absolutely continuous.

For `T ≥ 0` and `v` integrable on `(0, T)`, the primitive is absolutely continuous on `[0, T]`.
`Euler.Torus.Endpoint.PrimitiveAdjoint` uses it to integrate by parts in time. The proof
compares the increments of the primitive with those of the primitive of `‖v‖`, which is
absolutely continuous. -/
theorem absolutelyContinuousOnInterval_endpointPrimitive {T : ℝ} {v : ℝ → E} (hT : 0 ≤ T)
    (hv : IntervalIntegrable v volume 0 T) :
    AbsolutelyContinuousOnInterval (endpointPrimitive v) 0 T := by
  rw [absolutelyContinuousOnInterval_iff]
  have hnorm : AbsolutelyContinuousOnInterval (endpointPrimitive fun t => ‖v t‖) 0 T :=
    hv.norm.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  rw [absolutelyContinuousOnInterval_iff] at hnorm
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hnorm ε hε
  refine ⟨δ, hδ, fun intervals hIntervals hlen => ?_⟩
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i hi => ?_) (hbound intervals hIntervals hlen)
  obtain ⟨ha, hb⟩ := hIntervals.1 i hi
  rw [uIcc_of_le hT] at ha hb
  rw [dist_eq_norm, endpointPrimitive_sub_eq_intervalIntegral hv hb ha, Real.dist_eq,
    endpointPrimitive_sub_eq_intervalIntegral hv.norm hb ha]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The squared norm of an interval integral is bounded by the interval length
times the squared `L²` norm of the integrand.

For `a ≤ b` and `v` square integrable on `(a, b]`: `‖∫ₐᵇ v‖² ≤ (b - a) * ∫ₐᵇ ‖v‖²`. The bound for
the increments of a primitive and the time integral of `Euler.Torus.Endpoint.MeanFubini` rest
on it. The proof applies Hölder's inequality with the exponents `2` and `2` to the functions `1`
and `‖v‖`. -/
theorem norm_sq_intervalIntegral_le_of_memLp {a b : ℝ} {v : ℝ → E} (hab : a ≤ b)
    (hv : MemLp v 2 (volume.restrict (Ioc a b))) :
    ‖∫ s in a..b, v s‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖v s‖ ^ 2 := by
  let μ := volume.restrict (Ioc a b)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (f := fun _ => (1 : ℝ)) (g := fun s => ‖v s‖) Real.HolderConjugate.two_two
    (ae_of_all _ fun _ => zero_le_one) (ae_of_all _ fun s => norm_nonneg (v s))
    (by simpa only [ENNReal.ofReal_ofNat] using (memLp_const (μ := μ) (p := 2) (1 : ℝ)))
    (by simpa only [ENNReal.ofReal_ofNat] using hv.norm)
  simp only [one_mul, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow] at hholder
  have hlength : (∫ _ : ℝ, (1 : ℝ) ∂μ) = b - a := by
    rw [show (∫ _ : ℝ, (1 : ℝ) ∂μ) = (∫ _ in a..b, (1 : ℝ)) from
      (intervalIntegral.integral_of_le hab).symm]
    simp [intervalIntegral.integral_const]
  rw [hlength, ← Real.sqrt_mul (sub_nonneg.mpr hab)] at hholder
  calc
    ‖∫ s in a..b, v s‖ ^ 2 ≤ (∫ s in a..b, ‖v s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := v) hab) 2
    _ ≤ (b - a) * ∫ s in a..b, ‖v s‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (integral_nonneg fun s => norm_nonneg (v s)) hholder 2
      rw [Real.sq_sqrt (mul_nonneg (sub_nonneg.mpr hab)
        (integral_nonneg fun s => sq_nonneg ‖v s‖))] at hsq
      simpa only [intervalIntegral.integral_of_le hab] using hsq

private theorem norm_sq_intervalIntegral_le_on {T a b : ℝ} {v : ℝ → E}
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T) :
    ‖∫ s in a..b, v s‖ ^ 2 ≤ (b - a) * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  have hv' : MemLp v 2 (volume.restrict (Ioc a b)) :=
    hv.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc ha hb) le_rfl)
  calc
    ‖∫ s in a..b, v s‖ ^ 2 ≤ (b - a) * ∫ s in a..b, ‖v s‖ ^ 2 :=
      norm_sq_intervalIntegral_le_of_memLp hab hv'
    _ ≤ (b - a) * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval ha hab hb
        (ae_of_all _ fun s => sq_nonneg ‖v s‖)
        (intervalIntegrable_sq_velocity_of_memLp (ha.trans (hab.trans hb)) hv))
        (sub_nonneg.mpr hab)

/-- The squared increment of the primitive is bounded by the elapsed time times
the total squared `L²` norm of the velocity.

For `v` square integrable on `(0, T]` and `0 ≤ a ≤ b ≤ T`, with `z` the primitive of `v`:
`‖z b - z a‖² ≤ (b - a) * ∫₀ᵀ ‖v‖²`. When `z` vanishes at `T` and `b = T`, this is the first
inequality of (4.5) of the paper. `Euler.Torus.Endpoint.RecoverTime` uses it for the modulus
`√|t - s|` in time of a primitive, and `Euler.Torus.Endpoint.SpaceOperator` for the bound of
the primitive on `L²` of time and label. The proof is the Cauchy-Schwarz inequality on
`(a, b)`. -/
theorem norm_sq_endpointPrimitive_increment_le {T a b : ℝ} {v : ℝ → E}
    (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T)
    (hab : a ≤ b) :
    ‖endpointPrimitive v b - endpointPrimitive v a‖ ^ 2 ≤
      (b - a) * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  rw [endpointPrimitive_sub_eq_intervalIntegral
    (intervalIntegrable_velocity_of_memLp (ha.1.trans ha.2) hv) ha hb]
  exact norm_sq_intervalIntegral_le_on hv ha.1 hab hb.2

private theorem integral_endpointPrimitive_norm_sq_le {T : ℝ} {v : ℝ → E}
    (hT : 0 ≤ T) (hv : MemLp v 2 (volume.restrict (Ioc 0 T))) :
    (∫ t in (0 : ℝ)..T, ‖endpointPrimitive v t‖ ^ 2) ≤
      T ^ 2 * ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2 := by
  let energy := ∫ s in (0 : ℝ)..T, ‖v s‖ ^ 2
  have henergy : 0 ≤ energy :=
    intervalIntegral.integral_nonneg_of_forall hT (fun s => sq_nonneg ‖v s‖)
  have hcont := continuousOn_endpointPrimitive hT (intervalIntegrable_velocity_of_memLp hT hv)
  calc
    (∫ t in (0 : ℝ)..T, ‖endpointPrimitive v t‖ ^ 2) ≤ ∫ _ in (0 : ℝ)..T, T * energy := by
      apply intervalIntegral.integral_mono_on hT ((hcont.norm.pow 2).intervalIntegrable_of_Icc hT)
        (continuous_const.intervalIntegrable _ _)
      intro t ht
      have hpoint : ‖endpointPrimitive v t‖ ^ 2 ≤ t * energy := by
        simpa only [endpointPrimitive_zero, sub_zero] using
          norm_sq_endpointPrimitive_increment_le hv ⟨le_rfl, hT⟩ ht ht.1
      exact hpoint.trans (mul_le_mul_of_nonneg_right ht.2 henergy)
    _ = T ^ 2 * energy := by rw [intervalIntegral.integral_const]; simp [smul_eq_mul, sq, mul_assoc]

omit [NormedSpace ℝ E] in
/-- The squared norm of an `L²` function on `(0, T]` is the interval integral of its squared
pointwise norm. It is the lemma `MeasureTheory.Lp.norm_sq_eq_integral_norm_sq` of PDEAtlas for the
measure of `(0, T]`, written as an interval integral. -/
theorem lp_two_norm_sq_eq_intervalIntegral {T : ℝ} (hT : 0 ≤ T)
    (v : Lp E 2 (volume.restrict (Ioc 0 T))) :
    ‖v‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖v t‖ ^ 2 := by
  rw [Lp.norm_sq_eq_integral_norm_sq, intervalIntegral.integral_of_le hT]

/-- The primitive of an element `v` of `L²((0, T]; E)`, as an element of the same space. -/
noncomputable def endpointPrimitiveLpValue {T : ℝ} (hT : 0 ≤ T)
    (v : Lp E 2 (volume.restrict (Ioc 0 T))) : Lp E 2 (volume.restrict (Ioc 0 T)) :=
  (memLp_endpointPrimitive hT
    (intervalIntegrable_velocity_of_memLp hT (Lp.memLp v))).toLp (endpointPrimitive v)

private theorem endpointPrimitiveLpValue_apply_ae {T : ℝ} (hT : 0 ≤ T)
    (v : Lp E 2 (volume.restrict (Ioc 0 T))) :
    (endpointPrimitiveLpValue hT v : ℝ → E) =ᵐ[volume.restrict (Ioc 0 T)] endpointPrimitive v :=
  (memLp_endpointPrimitive hT
    (intervalIntegrable_velocity_of_memLp hT (Lp.memLp v))).coeFn_toLp

/-- The primitive as a linear map of `L²((0, T]; E)` into itself, before its bound is used. -/
noncomputable def endpointPrimitiveLpLinear {T : ℝ} (hT : 0 ≤ T) :
    Lp E 2 (volume.restrict (Ioc 0 T)) →ₗ[ℝ] Lp E 2 (volume.restrict (Ioc 0 T)) where
  toFun := endpointPrimitiveLpValue hT
  map_add' v w := by
    apply Lp.ext
    filter_upwards [endpointPrimitiveLpValue_apply_ae hT (v + w),
      endpointPrimitiveLpValue_apply_ae hT v, endpointPrimitiveLpValue_apply_ae hT w,
      Lp.coeFn_add (endpointPrimitiveLpValue hT v) (endpointPrimitiveLpValue hT w),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
      with t hsum hv hw hLpAdd ht
    rw [hsum, hLpAdd, Pi.add_apply, hv, hw]
    have hvs : IntervalIntegrable v volume 0 t :=
      intervalIntegrable_velocity_of_memLp ht.1.le
        ((Lp.memLp v).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
    have hws : IntervalIntegrable w volume 0 t :=
      intervalIntegrable_velocity_of_memLp ht.1.le
        ((Lp.memLp w).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
    exact (endpointPrimitive_congr_ae (Lp.coeFn_add v w) (Ioc_subset_Icc_self ht)).trans
      (intervalIntegral.integral_add hvs hws)
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [endpointPrimitiveLpValue_apply_ae hT (c • v),
      endpointPrimitiveLpValue_apply_ae hT v, Lp.coeFn_smul c (endpointPrimitiveLpValue hT v),
      ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))]
      with t hs hv hLpSmul ht
    rw [hs, RingHom.id_apply, hLpSmul, Pi.smul_apply, hv]
    exact (endpointPrimitive_congr_ae (Lp.coeFn_smul c v) (Ioc_subset_Icc_self ht)).trans
      (intervalIntegral.integral_smul c v)

/-- The primitive of `v` has `L²` norm at most `T` times that of `v`: at each time
`‖z t‖² ≤ t * ∫₀ᵀ ‖v‖²`, and the integral over `(0, T)` of the right side is at most
`T² * ∫₀ᵀ ‖v‖²`. -/
theorem endpointPrimitiveLpLinear_bound {T : ℝ} (hT : 0 ≤ T)
    (v : Lp E 2 (volume.restrict (Ioc 0 T))) :
    ‖endpointPrimitiveLpLinear hT v‖ ≤ T * ‖v‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hT (norm_nonneg _))
  rw [mul_pow, lp_two_norm_sq_eq_intervalIntegral hT, lp_two_norm_sq_eq_intervalIntegral hT]
  rw [intervalIntegral.integral_of_le hT]
  have hae := endpointPrimitiveLpValue_apply_ae hT v
  change (∫ t in Ioc 0 T, ‖endpointPrimitiveLpValue hT v t‖ ^ 2) ≤ _
  rw [integral_congr_ae (hae.mono fun t ht => congrArg (fun x : E => ‖x‖ ^ 2) ht)]
  simpa only [intervalIntegral.integral_of_le hT] using
    integral_endpointPrimitive_norm_sq_le hT (Lp.memLp v)

/-- The bounded integration operator on the label velocity space.

It is the operator `J`, `(J v)(t) = ∫₀ᵗ v`, as a bounded linear operator on `L²((0, T]; E)` for
`T ≥ 0`. The coefficient `K - JΩ` of the proof of Theorem A.1 of the paper is built from it
(`endpointMixedPathCoefficient`), and Lemma 4.1 for velocities in `L²` is stated with it. -/
noncomputable def endpointPrimitiveLp {T : ℝ} (hT : 0 ≤ T) :
    Lp E 2 (volume.restrict (Ioc 0 T)) →L[ℝ] Lp E 2 (volume.restrict (Ioc 0 T)) :=
  (endpointPrimitiveLpLinear hT).mkContinuous T (endpointPrimitiveLpLinear_bound hT)

/-- The operator norm of the primitive on `L²((0, T]; E)` is at most `T`. In the paper this is
the remark that time integration has norm at most `T ≤ 1` (proof of Proposition 5.2). The
bounds for `K - JΩ` in `Euler.Torus.Endpoint.MixedOperators` and
`Euler.Torus.Endpoint.MixedConcreteOperator` use it. It follows from
`endpointPrimitiveLpLinear_bound`. -/
theorem norm_endpointPrimitiveLp_le {T : ℝ} (hT : 0 ≤ T) :
    ‖endpointPrimitiveLp (E := E) hT‖ ≤ T :=
  LinearMap.mkContinuous_norm_le _ hT _

/-- The value of the operator on `v` is, at almost every time of `(0, T]`, the primitive
`∫₀ᵗ v` of `v`. The identities for `K - JΩ` and the adjoint of the operator are proved through
this representative. It holds by the construction of the operator. -/
theorem endpointPrimitiveLp_apply_ae {T : ℝ} (hT : 0 ≤ T)
    (v : Lp E 2 (volume.restrict (Ioc 0 T))) :
    (endpointPrimitiveLp hT v : ℝ → E) =ᵐ[volume.restrict (Ioc 0 T)] endpointPrimitive v :=
  endpointPrimitiveLpValue_apply_ae hT v

end TorusEuler
