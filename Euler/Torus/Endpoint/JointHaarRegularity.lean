/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointJointHaarRegularity.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteSpatialBootstrap
public import Euler.Torus.Endpoint.JointWordRegularity
public import Euler.Torus.Endpoint.MixedConcreteOperator
public import Euler.Torus.Endpoint.MixedSource
public import Euler.Torus.Endpoint.MixedTimeRecovery
public import Euler.Torus.Endpoint.TimeRegularity
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Spatial derivatives of the time-continuous representative of a mixed field

We show when the spatial derivatives of a solution in the mixed space, Hölder in the label and `L²`
in time, are smooth in time. By `TorusEuler.exists_endpointSpatialJetTimeRecovery`, if the data of
the differentiated equations are `Cⁿ` curves on `[0, T]` and the base coefficient is uniformly
coercive, Lipschitz and bounded, each of these derivatives has a `Cⁿ` representative.
`Euler.Torus.Endpoint.PhysicalMeanSolve` uses it with
`TorusEuler.exists_endpointMixedSolveSpatialJets`, which gives the derivatives in the mixed space.

## Motivation

The endpoint problem of Section 4 of the paper is first solved in a mixed space: Hölder of
exponent one half in the label, square integrable in time. Theorem A.1 of the paper ends with the
assertion that smooth coefficients and a smooth source give a smooth solution. This module carries
the step of that assertion that passes from the mixed space to curves in time. Are the spatial
derivatives of the mixed solution the spatial derivatives, at every time of `[0, T]`, of its
representative that is continuous in time, and are they smooth in time? The smooth mean
correction of Theorem 4.2 needs this at every level of the expansion of Section 5.

## The idea

A mixed field `w` gives a path `w(a)` in `L²(0, T)` at each label `a`. A curve `f` of Hölder
fields represents `w` when, at almost every label, `w(a)` is the path `t ↦ f(t)(a)`. Suppose that
`w` has the derivative `dw` along the lines of direction `u`, and that `f` and `df` are continuous
curves that represent `w` and `dw`. Along a line, the difference quotient of `w` over a segment is
the average of `dw` over that segment. The primitive in time up to `r` is a bounded map on paths,
so the same identity holds for the primitives of `f` and `df`, for every `r` of `[0, T]`.
Differentiating in `r` gives the identity for `f(t)` and `df(t)` at every time, both ends
included. The Hölder modulus of `df(t)` then turns the identity into a derivative. The same
argument, with a derivative in time in place of the primitive, shows that derivatives in time
and in space commute.

The main theorem is an induction over derivative words (lists of directions). The mixed solution
differentiated along a word `q` solves the projected equation whose source is the differentiated
source plus the Leibniz terms in which at least one derivative falls on a coefficient. These
terms involve only shorter words, which already have representatives that are smooth in time. So
the source has one, the time recovery of `Euler.Torus.Endpoint.MixedTimeRecovery` gives a
continuous representative with zero displacement at both ends, and the equation at each fixed
time raises it to the order of smoothness of the data.

## Main results

* **definition** `TorusEuler.EndpointMixedRepresents`: a curve `f` of Hölder fields represents
  the mixed field `w` when, for almost every label `a`, the path `w(a)` equals `t ↦ f(t)(a)` at
  almost every time of `(0, T]`.
* **lemma** `TorusEuler.endpointTorusHasSpatialDerivative_of_sqrtRemainder`: if the difference
  quotients of a Hölder field `f` in a direction `u` differ from a field `df` by at most
  `C √(|h| ‖u‖)` at every point, then `df` is the derivative of `f` in the direction `u`. The
  values may lie in any normed space.
* **lemma** `TorusEuler.endpointRecoveredTimeSlice_hasSpatialDerivative`: for `T > 0`, if the
  mixed field `w` has the derivative `dw` in the direction `u`, and `f`, `df` are continuous on
  `[0, T]` and have, at almost every time, the spatial slices of `w`, `dw` as their `L²` classes,
  then `df(t)` is the derivative of `f(t)` in the direction `u` at every `t` of `[0, T]`.
* **lemma** `TorusEuler.ae_endpointMixedCoefficient_spatialSlice_of_pathAction`: a mixed
  coefficient that acts on paths, at almost every label, as multiplication by a coefficient curve
  `K` that is continuous on `[0, T]`, acts on almost every spatial slice as multiplication by
  `K(t)`.
* **lemma** `TorusEuler.exists_endpointMixedSolveSpatialJets`: let `P` be the mixed projection
  (Leray in the label, zero mean in time) and `J` the primitive in time. Every solution `v = Pv`
  of `P((K − JΩ)v + F) = 0` whose coefficients and source have derivatives along all words of
  length at most `N` has such derivatives too, if the compression of `K − JΩ` to the range of `P`
  is invertible and `K − JΩ` is coercive at each label on that range. Each derivative is fixed by
  `P`, solves the projected equation with the Leibniz terms as a further source, and is bounded
  by the norm of the inverse times the norms of its sources.
* **lemma** `TorusEuler.exists_endpointSpatialJetTimeRecovery`: let `T > 0` and let `w q` be
  derivative words of a mixed solution as in the previous result: successive derivatives, fixed
  by `P`, solving the projected equations with the Leibniz terms. If the coefficients and
  sources of all words of length at most `N` are `Cⁿ` curves on `[0, T]` that represent the mixed
  data, and the base coefficient `K` is coercive, Lipschitz in the label and bounded, uniformly
  on `[0, T]`, then every `w q` has a representative that is `Cⁿ` on `[0, T]` with values in the
  divergence-free Hölder fields and whose primitive vanishes at `0` and at `T`. For `m ≤ n` the
  `m`-th time derivatives of these representatives are again successive spatial derivatives, at
  every time of `[0, T]`.

## Relations

The derivative words of the mixed solution come from
`TorusEuler.endpointStrongMixedLeray_allSpatialDerivatives`. The representative of each word comes
from `TorusEuler.exists_endpointMixedTimeRecovery`, with the fixed-time inverses of
`TorusEuler.exists_endpointInstantaneousInverseFamily`, and its smoothness in time from
`TorusEuler.contDiffOn_endpointVelocity_of_integrated`. The segment identity is
`TorusEuler.HalfHolder.eval_torusDifference_eq_integral`. The two existence theorems are used by
`TorusEuler.exists_endpointJointVelocity_of_matchedSpatialData_withWords`, which builds the
jointly smooth label velocity of the mean correction. `TorusEuler.EndpointMixedRepresents` and
the slice lemma are also used in `Euler.Torus.Endpoint.PhysicalJetEstimates` and in
`Euler.Torus.Paper.MeanStatements`. The criterion
`TorusEuler.endpointTorusHasSpatialDerivative_of_sqrtRemainder` is used here for the recovered
fields, through the average of the derivative over a segment, and in
`Euler.Torus.Endpoint.PhysicalJetData` for the mixed coefficients. That a time derivative
within the slab preserves the relation between a field and its directional derivative, at every
order, is
`TorusEuler.endpointTorusHasSpatialDerivative_of_hasDerivWithinAt` and
`TorusEuler.endpointTorusHasSpatialDerivative_iteratedDerivWithin`
(`Euler.Torus.Endpoint.JointWordRegularity`), for any normed space of values.

## What stays open

The module is about an abstract family of coefficients. It takes as inputs the inverse of the
compressed mixed operator and its coercivity (from `Euler.Torus.Endpoint.ConcreteInverses` and
`TorusEuler.endpointMixedPathCoefficient_coercive`) and the derivative words of the coefficients
and of the source with their time curves (from `TorusEuler.exists_endpointPhysicalJetData`). The
smoothness in time is qualitative: the only bound stated here is the one for the mixed words.
The weighted bounds are in `Euler.Torus.Endpoint.PhysicalJetEstimates`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "μt" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Paths(" T ")" => Lp Vec3 2 (μt T)
local notation "Mixed(" T ")" => HalfHolder A Paths(T)
local notation "MixedCoefficient(" T ")" => HalfHolder A (Paths(T) →L[ℝ] Paths(T))
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)

/-- A time curve of spatial fields gives the same time path at almost every label: the curve `f`
of Hölder fields represents the mixed field `w` when, for almost every label `a`, the path `w(a)`
in `L²(0, T)` equals `t ↦ f(t)(a)` at almost every time. This is the relation between a solution
of the projected problem in the mixed space and its representative that is continuous in time.
The recovery theorems of this module and of `Euler.Torus.Endpoint.PhysicalMeanSolve` are stated
with it. -/
def EndpointMixedRepresents {T : ℝ} (w : Mixed(T)) (f : ℝ → C½) : Prop :=
  ∀ᵐ a ∂unitTorusMeasure, (fun t => HalfHolder.eval a w t) =ᵐ[μt T]
    fun t => HalfHolder.eval a (f t)

/-- If `f` is continuous on `[0, T]` and, at almost every time, the `L²` class of `f t` is the
spatial slice of the joint field of `w`, then `f` represents `w`. -/
theorem EndpointMixedRepresents.of_spatialSlice {T : ℝ} (hT : 0 ≤ T)
    {w : Mixed(T)} {f : ℝ → C½} (hf : ContinuousOn f (Icc 0 T))
    (h : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (f t) =
      endpointSpatialSlice (endpointMixedToJoint T w) t) : EndpointMixedRepresents w f := by
  filter_upwards [endpointMixedToJoint_apply_ae w,
    ae_endpointTimeSlice_of_continuous_spatialSlice hT (endpointMixedToJoint T w) hf h]
    with a hw hf'
  exact hw.trans hf'.symm

/-- A mixed field and its continuous time representative have the same
primitive in the spatial half-Hölder space, throughout the closed slab. -/
theorem endpointMixedPrimitive_eq_of_spatialRepresentative {T : ℝ} (hT : 0 ≤ T)
    (w : Mixed(T)) {f : ℝ → C½} (hf : ContinuousOn f (Icc 0 T))
    (hRep : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (f t) =
      endpointSpatialSlice (endpointMixedToJoint T w) t) (t : Icc (0 : ℝ) T) :
    HalfHolder.map (endpointPrimitiveEvaluation t) w = endpointPrimitive f t :=
  endpointMixedPrimitive_eq_endpointPrimitive w hf
    (EndpointMixedRepresents.of_spatialSlice hT hf hRep) t

/-- A half-Hölder field on the torus is continuous along the torus segment from a label with
lifted displacement `h • u`, in its affine parameter. -/
theorem continuous_endpointSpatialSegmentEval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (z : HalfHolder A E) (a : A) (u : Vec3) (h : ℝ) :
    Continuous (fun s : ℝ => HalfHolder.eval (a + toUnitTorus ((s * h) • u)) z) :=
  z.val.1.continuous.comp
    (continuous_const.add (lipschitzWith_toUnitTorus.continuous.comp
      ((continuous_id.mul continuous_const).smul continuous_const)))

/-- Average the evaluation operators along the torus segment with lifted displacement
`h • u`, using its affine parameter on the unit interval. -/
def endpointSpatialSegmentAverage (a : A) (u : Vec3) (h : ℝ) :
    HalfHolder A Vec3 →L[ℝ] Vec3 := by
  let avg : HalfHolder A Vec3 →ₗ[ℝ] Vec3 :=
    { toFun := fun f => ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) f
      map_add' := by
        intro f g
        simp only [map_add]
        exact intervalIntegral.integral_add
          ((continuous_endpointSpatialSegmentEval f a u h).intervalIntegrable 0 1)
          ((continuous_endpointSpatialSegmentEval g a u h).intervalIntegrable 0 1)
      map_smul' := by
        intro c f
        simp only [map_smul, RingHom.id_apply, intervalIntegral.integral_smul] }
  refine avg.mkContinuous 1 fun f => ?_
  change ‖∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) f‖ ≤ 1 * ‖f‖
  have hbound := (HalfHolder.norm_le_iff (norm_nonneg f)).mp (le_refl ‖f‖)
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun s => HalfHolder.eval (a + toUnitTorus ((s * h) • u)) f)
    (fun s _ => hbound.1 (a + toUnitTorus ((s * h) • u)))
  simpa only [one_mul, sub_zero, abs_one, mul_one] using hb

/-- The segment average of `f` is the integral over `s` in `[0, 1]` of the values of `f` at the
points `a + s h u` of the torus. -/
theorem endpointSpatialSegmentAverage_apply (a : A) (u : Vec3) (h : ℝ) (f : HalfHolder A Vec3) :
    endpointSpatialSegmentAverage a u h f =
      ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) f :=
  rfl

private theorem norm_interval_average_sub_le (z : C½) (a : A) (u : Vec3) (h : ℝ) :
    ‖(∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) z) -
        HalfHolder.eval a z‖ ≤ ‖z‖ * Real.sqrt (|h| * ‖u‖) := by
  have hZ := (continuous_endpointSpatialSegmentEval z a u h).intervalIntegrable (μ := volume) (0 : ℝ) 1
  have heval : (∫ _s in (0 : ℝ)..1, HalfHolder.eval a z) = HalfHolder.eval a z := by simp
  nth_rw 1 [← heval]
  rw [← intervalIntegral.integral_sub hZ intervalIntegrable_const]
  have hbound (s : ℝ) (hs : s ∈ Set.uIoc (0 : ℝ) 1) :
      ‖HalfHolder.eval (a + toUnitTorus ((s * h) • u)) z - HalfHolder.eval a z‖ ≤
        ‖z‖ * Real.sqrt (|h| * ‖u‖) := by
    rw [uIoc_of_le zero_le_one] at hs
    have hstep : ‖(s * h) • u‖ ≤ |h| * ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs.1.le]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 (abs_nonneg h))
        (norm_nonneg u)
    exact (HalfHolder.norm_eval_torusTranslate_lift_sub_le z ((s * h) • u) a).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hstep) (norm_nonneg z))
  simpa only [sub_zero, abs_one, mul_one] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

set_option maxHeartbeats 800000 in
/-- On the full closed slab, the spatial difference quotient of a recovered
field is the segment average of the recovered derivative field. -/
theorem endpointRecoveredTimeSlice_difference_eq_segmentAverage {T : ℝ} (hT : 0 < T)
    (w dw : Mixed(T)) (u : Vec3) (hDw : endpointTorusHasSpatialDerivative u w dw)
    {f df : ℝ → C½} (hf : ContinuousOn f (Icc 0 T)) (hdf : ContinuousOn df (Icc 0 T))
    (hFRep : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (f t) =
      endpointSpatialSlice (endpointMixedToJoint T w) t)
    (hDFRep : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (df t) =
      endpointSpatialSlice (endpointMixedToJoint T dw) t)
    (t : ℝ) (ht : t ∈ Icc 0 T) (a : A) {h : ℝ} (hh : h ≠ 0) :
    h⁻¹ • (HalfHolder.eval (a + toUnitTorus (h • u)) (f t) - HalfHolder.eval a (f t)) =
      ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) (df t) := by
  let D : C½ →L[ℝ] Vec3 :=
    h⁻¹ • (HalfHolder.eval (a + toUnitTorus (h • u)) - HalfHolder.eval a)
  let J := endpointSpatialSegmentAverage a u h
  have hD (z : C½) :
      D z = h⁻¹ • (HalfHolder.eval (a + toUnitTorus (h • u)) z - HalfHolder.eval a z) := rfl
  have hJ (z : C½) : J z =
      ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) z :=
    endpointSpatialSegmentAverage_apply a u h z
  have heq (r : ℝ) (hr : r ∈ Icc 0 T) :
      D (endpointPrimitive f r) = J (endpointPrimitive df r) := by
    let r' : Icc (0 : ℝ) T := ⟨r, hr⟩
    let L : Paths(T) →L[ℝ] Vec3 := endpointPrimitiveEvaluation r'
    have hF := endpointMixedPrimitive_eq_of_spatialRepresentative hT.le w hf hFRep r'
    have hDF := endpointMixedPrimitive_eq_of_spatialRepresentative hT.le dw hdf hDFRep r'
    change D (endpointPrimitive f r') = J (endpointPrimitive df r')
    rw [← hF, ← hDF, hD, hJ]
    change h⁻¹ • (HalfHolder.eval (a + toUnitTorus (h • u)) (HalfHolder.map L w) -
        HalfHolder.eval a (HalfHolder.map L w)) =
      ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) (HalfHolder.map L dw)
    simp only [HalfHolder.eval_map, ← map_sub, ← map_smul]
    rw [← eval_halfHolderTorusDifference,
      HalfHolder.eval_torusDifference_eq_integral w dw u hDw hh a,
      ← L.intervalIntegral_comp_comm
        ((continuous_endpointSpatialSegmentEval dw a u h).intervalIntegrable (0 : ℝ) 1)]
  have hFDer := D.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_endpointPrimitive_of_continuousOn hf ht)
  have hDFDer := J.hasFDerivAt.comp_hasDerivWithinAt t
    (hasDerivWithinAt_endpointPrimitive_of_continuousOn hdf ht)
  have hDFDer' := hDFDer.congr_of_mem heq ht
  have hunique := uniqueDiffOn_Icc hT t ht
  have htEq : D (f t) = J (df t) :=
    ((hFDer.derivWithin hunique).symm.trans (hDFDer'.derivWithin hunique))
  rwa [hD, hJ] at htEq

/-- A quantitative finite difference remainder in the value norm gives the
actual derivative along each translated torus line: if the difference quotient of `f` in the
direction `u` with step `h` differs from `df` at every point by at most `C √(|h| ‖u‖)`, for every
`h ≠ 0`, then `df` is the derivative of `f` in the direction `u`. The fields may take values in
any normed space. It is the criterion by which this folder recognizes spatial derivatives of
recovered fields and of mixed coefficients. The proof squeezes the difference quotient along a
line between zero and the bound, which tends to zero with `h`. -/
theorem endpointTorusHasSpatialDerivative_of_sqrtRemainder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Vec3) (f df : HalfHolder A E) (C : ℝ)
    (hResidual : ∀ (a : A) (h : ℝ), h ≠ 0 →
      ‖HalfHolder.eval a (halfHolderTorusDifference u h f - df)‖ ≤
        C * Real.sqrt (|h| * ‖u‖)) :
    endpointTorusHasSpatialDerivative u f df := by
  intro a s
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let b := a + toUnitTorus (s • u)
  let R (h : ℝ) := C * Real.sqrt (|h| * ‖u‖)
  have hR : Continuous R :=
    continuous_const.mul (Real.continuous_sqrt.comp (continuous_abs.mul continuous_const))
  have hZero : R 0 = 0 := by simp only [R, abs_zero, zero_mul, Real.sqrt_zero, mul_zero]
  have hLim : Tendsto R (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have h := (hR.continuousAt (x := 0)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa only [hZero] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hLim
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hStep : a + toUnitTorus ((s + h) • u) = b + toUnitTorus (h • u) := by
    rw [add_smul, toUnitTorus_add, ← add_assoc]
  change ‖h⁻¹ • (HalfHolder.eval (a + toUnitTorus ((s + h) • u)) f -
    HalfHolder.eval b f) - HalfHolder.eval b df‖ ≤ R h
  rw [hStep, ← eval_halfHolderTorusDifference, ← map_sub]
  exact hResidual b h hh

private theorem endpointTorusHasSpatialDerivative_of_segmentAverage (u : Vec3) (f df : C½)
    (hAverage : ∀ (a : A) (h : ℝ), h ≠ 0 →
      h⁻¹ • (HalfHolder.eval (a + toUnitTorus (h • u)) f - HalfHolder.eval a f) =
        ∫ s in (0 : ℝ)..1, HalfHolder.eval (a + toUnitTorus ((s * h) • u)) df) :
    endpointTorusHasSpatialDerivative u f df := by
  refine endpointTorusHasSpatialDerivative_of_sqrtRemainder u f df ‖df‖ fun a h hh => ?_
  rw [map_sub, eval_halfHolderTorusDifference, hAverage a h hh]
  exact norm_interval_average_sub_le df a u h

/-- A pair of continuous representatives of a mixed field and its derivative
retains the actual spatial derivative at every time, including both endpoints.

Let `T > 0`, let the mixed field `w` have the derivative `dw` along the lines of direction `u`,
and let `f`, `df` be continuous on `[0, T]` with values in the Hölder fields, such that at almost
every time the `L²` classes of `f t` and `df t` are the spatial slices of `w` and `dw`. Then
`df t` is the derivative of `f t` in the direction `u` for every `t` of `[0, T]`. The recovery of
the derivative words, `exists_endpointSpatialJetTimeRecovery`, rests on this. The proof shows
that the difference quotient of `f t` over a segment is the average of `df t` over it, by
differentiating in time the same identity for the primitives, and then uses the Hölder modulus
of `df t`. -/
theorem endpointRecoveredTimeSlice_hasSpatialDerivative {T : ℝ} (hT : 0 < T)
    (w dw : Mixed(T)) (u : Vec3) (hDw : endpointTorusHasSpatialDerivative u w dw)
    {f df : ℝ → C½} (hf : ContinuousOn f (Icc 0 T)) (hdf : ContinuousOn df (Icc 0 T))
    (hFRep : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (f t) =
      endpointSpatialSlice (endpointMixedToJoint T w) t)
    (hDFRep : ∀ᵐ t ∂μt T, endpointHalfHolderToL2 (df t) =
      endpointSpatialSlice (endpointMixedToJoint T dw) t) :
    ∀ t ∈ Icc 0 T, endpointTorusHasSpatialDerivative u (f t) (df t) := by
  intro t ht
  apply endpointTorusHasSpatialDerivative_of_segmentAverage u (f t) (df t)
  exact fun a _ hh => endpointRecoveredTimeSlice_difference_eq_segmentAverage hT w dw u hDw
    hf hdf hFRep hDFRep t ht a hh

/-- The compatibility result applies to every edge of a recovered spatial
derivative hierarchy, including mixed edges. -/
theorem endpointRecoveredSpatialHierarchy {T : ℝ} (hT : 0 < T) {I : Type*}
    (w : List I → Mixed(T)) (f : List I → ℝ → C½) (u : I → Vec3) (N : ℕ)
    (hDw : ∀ (i : I) (k : List I), k.length < N →
      endpointTorusHasSpatialDerivative (u i) (w k) (w (i :: k)))
    (hf : ∀ (k : List I), k.length ≤ N → ContinuousOn (f k) (Icc 0 T))
    (hRep : ∀ (k : List I), k.length ≤ N → ∀ᵐ t ∂μt T,
      endpointHalfHolderToL2 (f k t) = endpointSpatialSlice (endpointMixedToJoint T (w k)) t) :
    ∀ (t : ℝ), t ∈ Icc 0 T → ∀ (i : I) (k : List I), k.length < N →
      endpointTorusHasSpatialDerivative (u i) (f k t) (f (i :: k) t) := by
  intro t ht i k hk
  have hk' : (i :: k).length ≤ N := Nat.succ_le_of_lt hk
  exact endpointRecoveredTimeSlice_hasSpatialDerivative hT (w k) (w (i :: k)) (u i) (hDw i k hk)
    (hf k hk.le) (hf (i :: k) hk') (hRep k hk.le) (hRep (i :: k) hk') t ht

section TemporalBootstrap

variable {I X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The terms in a differentiated product in which at least one spatial
direction hits the coefficient, evaluated at a fixed time. -/
def endpointTemporalSpatialCorrection
    (C : List I → ℝ → X →L[ℝ] B) (v : List I → ℝ → X) (q : List I) (t : ℝ) : B :=
  ((endpointMixedCorrectionPairs q).map fun p => C p.1 t (v p.2 t)).sum

private theorem contDiffOn_endpointTemporalListCorrection
    {n : ℕ∞ω} {s : Set ℝ}
    (C : List I → ℝ → X →L[ℝ] B) (v : List I → ℝ → X) (l : List (List I × List I))
    (hC : ∀ p ∈ l, ContDiffOn ℝ n (C p.1) s)
    (hv : ∀ p ∈ l, ContDiffOn ℝ n (v p.2) s) :
    ContDiffOn ℝ n (fun t => (l.map fun p => C p.1 t (v p.2 t)).sum) s := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using
      (contDiffOn_const : ContDiffOn ℝ n (fun _ : ℝ => (0 : B)) s)
  | cons p l ih =>
    have hhead := (hC p List.mem_cons_self).clm_apply (hv p List.mem_cons_self)
    have htail := ih (fun r hr => hC r (List.mem_cons_of_mem _ hr))
      (fun r hr => hv r (List.mem_cons_of_mem _ hr))
    simpa only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_def] using hhead.add htail

/-- The correction of a word `q` is `Cⁿ` in time on a set `s` when the coefficients of the words
of length at most that of `q` and the fields of the words shorter than `q` are `Cⁿ` on `s`. -/
theorem contDiffOn_endpointTemporalSpatialCorrection
    {n : ℕ∞ω} {s : Set ℝ}
    (C : List I → ℝ → X →L[ℝ] B) (v : List I → ℝ → X) (q : List I)
    (hC : ∀ l : List I, l.length ≤ q.length → ContDiffOn ℝ n (C l) s)
    (hv : ∀ l : List I, l.length < q.length → ContDiffOn ℝ n (v l) s) :
    ContDiffOn ℝ n (endpointTemporalSpatialCorrection C v q) s := by
  apply contDiffOn_endpointTemporalListCorrection C v (endpointMixedCorrectionPairs q)
  · intro p hp
    have h := (endpointMixedCorrectionPairs_mem hp).2.1
    exact hC p.1 (by omega)
  · intro p hp
    exact hv p.2 (endpointMixedCorrectionPairs_mem hp).2.2

variable [CompleteSpace X] [CompleteSpace B]

end TemporalBootstrap

/-- The converse of `EndpointMixedRepresents.of_spatialSlice`: if a curve `f` that is continuous
on `[0, T]` represents `w`, then at almost every time the spatial slice of the joint field of `w`
is the `L²` class of `f t`. -/
theorem EndpointMixedRepresents.spatialSlice {T : ℝ} (hT : 0 ≤ T)
    {w : Mixed(T)} {f : ℝ → C½} (h : EndpointMixedRepresents w f)
    (hf : ContinuousOn f (Icc 0 T)) : ∀ᵐ t ∂μt T,
    endpointSpatialSlice (endpointMixedToJoint T w) t = endpointHalfHolderToL2 (f t) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  obtain ⟨z, _, hz, hzs⟩ := exists_endpointMixedSource hT (le_max_left 0 M) f hf
    (fun t ht => (hM t ht).trans (le_max_right 0 M))
  have hEq : endpointMixedToJoint T w = endpointMixedToJoint T z := by
    apply endpointJoint_eq_of_slices
    filter_upwards [h, endpointMixedToJoint_apply_ae w, endpointMixedToJoint_apply_ae z]
      with a hwa hwj hzj
    exact hwj.symm.trans (hwa.trans ((hz a).symm.trans hzj))
  rwa [hEq]

/-- The zero curve represents the zero mixed field. -/
theorem EndpointMixedRepresents.zero {T : ℝ} :
    EndpointMixedRepresents (0 : Mixed(T)) (fun _ => 0) := by
  apply ae_of_all
  intro a
  filter_upwards [Lp.coeFn_zero (E := Vec3) (p := 2) (μ := μt T)] with t ht
  simpa only [map_zero, Pi.zero_apply] using ht

/-- If `f` represents `v` and `g` represents `w`, then `f + g` represents `v + w`. -/
theorem EndpointMixedRepresents.add {T : ℝ} {v w : Mixed(T)} {f g : ℝ → C½}
    (hv : EndpointMixedRepresents v f) (hw : EndpointMixedRepresents w g) :
    EndpointMixedRepresents (v + w) (fun t => f t + g t) := by
  filter_upwards [hv, hw] with a hv' hw'
  have hAdd := Lp.coeFn_add (HalfHolder.eval a v) (HalfHolder.eval a w)
  filter_upwards [hv', hw', hAdd] with t ht hs ha
  simpa only [map_add, Pi.add_apply, ht, hs] using ha

/-- If `f` represents `v` and `g` represents `w`, then `f - g` represents `v - w`. -/
theorem EndpointMixedRepresents.sub {T : ℝ} {v w : Mixed(T)} {f g : ℝ → C½}
    (hv : EndpointMixedRepresents v f) (hw : EndpointMixedRepresents w g) :
    EndpointMixedRepresents (v - w) (fun t => f t - g t) := by
  filter_upwards [hv, hw] with a hv' hw'
  have hSub := Lp.coeFn_sub (HalfHolder.eval a v) (HalfHolder.eval a w)
  filter_upwards [hv', hw', hSub] with t ht hs ha
  simpa only [map_sub, Pi.sub_apply, ht, hs] using ha

/-- If `f` represents `w`, and the mixed coefficient `Cmix` acts on paths, at almost every
label, as multiplication by the coefficient curve `C`, then `t ↦ C(t) f(t)` represents
`Cmix w`. -/
theorem EndpointMixedRepresents.coefficientMul {T : ℝ} {w : Mixed(T)} {f : ℝ → C½}
    {Cmix : MixedCoefficient(T)} {C : ℝ → K½}
    (hw : EndpointMixedRepresents w f)
    (hC : ∀ᵐ a ∂unitTorusMeasure, ∀ v : Paths(T),
      (fun r => HalfHolder.eval a Cmix v r) =ᵐ[μt T]
        fun r => HalfHolder.eval a (C r) (v r)) :
    EndpointMixedRepresents (Cmix.coefficientMul w) (fun t => (C t).coefficientMul (f t)) := by
  filter_upwards [hw, hC] with a hwa hCa
  filter_upwards [hwa, hCa (HalfHolder.eval a w)] with t hwt hCt
  rw [HalfHolder.eval_coefficientMul, hCt, hwt, HalfHolder.eval_coefficientMul]

/-- If a curve `f` that is continuous on `[0, T]` represents `w`, then its primitive in time
`t ↦ ∫₀ᵗ f` represents the mixed primitive of `w`. -/
theorem EndpointMixedRepresents.integration {T : ℝ} (hT : 0 ≤ T)
    {w : Mixed(T)} {f : ℝ → C½} (hw : EndpointMixedRepresents w f)
    (hf : ContinuousOn f (Icc 0 T)) :
    EndpointMixedRepresents (endpointMixedIntegration hT w) (endpointPrimitive f) := by
  filter_upwards [hw] with a hwa
  filter_upwards [endpointPrimitiveLp_apply_ae hT (HalfHolder.eval a w),
    ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := 0) (b := T))] with t ht htmem
  have hs := Ioc_subset_Icc_self htmem
  have hInt := (hf.mono (Icc_subset_Icc_right hs.2)).intervalIntegrable_of_Icc (μ := volume) hs.1
  rw [endpointMixedIntegration, HalfHolder.eval_map, ht, endpointPrimitive_congr_ae hwa hs]
  exact (HalfHolder.eval a).intervalIntegral_comp_comm hInt

/-- Let `K` be a curve of Hölder matrix fields that is continuous on `[0, T]`, and let the mixed
coefficient `Kmix` act on paths, at almost every label `a`, as multiplication by `K(t)(a)`. Then
for every mixed field `v` and almost every time `t`, the spatial slice of `Kmix v` is the `L²`
multiplication by `K t` applied to the spatial slice of `v`. This is the hypothesis on the
coefficient that `exists_endpointMixedTimeRecovery` asks for. The continuity of `K` supplies the
joint measurability and the bound that `ae_endpointMixedCoefficient_spatialSlice` needs. -/
theorem ae_endpointMixedCoefficient_spatialSlice_of_pathAction {T : ℝ}
    (K : ℝ → K½) (Kmix : MixedCoefficient(T)) (hK : ContinuousOn K (Icc 0 T))
    (hMix : ∀ᵐ a ∂unitTorusMeasure, ∀ f : Paths(T),
      (fun r => HalfHolder.eval a Kmix f r) =ᵐ[μt T]
        fun r => HalfHolder.eval a (K r) (f r))
    (v : Mixed(T)) :
    ∀ᵐ t ∂μt T, endpointSpatialSlice (endpointMixedToJoint T (Kmix.coefficientMul v)) t =
      endpointWeakCoefficient (K t) (endpointSpatialSlice (endpointMixedToJoint T v) t) := by
  let Kjoint (q : ℝ × A) := HalfHolder.eval q.2 (K q.1)
  let slab := Icc (0 : ℝ) T ×ˢ (univ : Set A)
  have hKslab : ContinuousOn Kjoint slab := by
    have hs : ContinuousOn (fun q : ℝ × A => K q.1) slab :=
      hK.comp continuous_fst.continuousOn (fun _ hq => hq.1)
    have hb : ContinuousOn (fun q : ℝ × A => (K q.1).val.1) slab :=
      continuous_subtype_val.fst.comp_continuousOn hs
    exact hb.eval continuous_snd.continuousOn
  have hCompact : IsCompact slab := isCompact_Icc.prod isCompact_univ
  have hTime : ∀ᵐ q ∂endpointTorusMeasure T, q.1 ∈ Ioc (0 : ℝ) T :=
    (Measure.quasiMeasurePreserving_fst (μ := μt T) (ν := unitTorusMeasure)).ae
      (ae_restrict_mem measurableSet_Ioc)
  have hSlab : ∀ᵐ q ∂endpointTorusMeasure T, q ∈ slab :=
    hTime.mono fun q hq => ⟨Ioc_subset_Icc_self hq, mem_univ q.2⟩
  have hMeas := hKslab.aestronglyMeasurable_of_isCompact (μ := endpointTorusMeasure T)
    hCompact (measurableSet_Icc.prod MeasurableSet.univ)
  rw [Measure.restrict_eq_self_of_ae_mem hSlab] at hMeas
  obtain ⟨C, hBound⟩ := hCompact.exists_bound_of_continuousOn hKslab
  exact ae_endpointMixedCoefficient_spatialSlice K Kjoint Kmix hMeas (hSlab.mono hBound)
    (Filter.Eventually.of_forall (fun _ => rfl)) hMix v

/-- The Leibniz correction for the path coefficients `K − JΩ` (with `J` the primitive in time)
is the correction for the coefficients `K` minus the primitive in time of the correction for the
coefficients `Ω`. -/
theorem endpointMixedCorrection_pathCoefficient {I : Type*} {T : ℝ} (hT : 0 ≤ T)
    (K Ω : List I → MixedCoefficient(T)) (v : List I → Mixed(T)) (q : List I) :
    endpointMixedCorrection (fun t => endpointMixedPathCoefficient hT (K t) (Ω t)) v q =
      endpointMixedCorrection K v q - endpointMixedIntegration hT (endpointMixedCorrection Ω v q) := by
  simp only [endpointMixedCorrection, endpointMixedPathCoefficient_coefficientMul,
    endpointMixedProductOperator, _root_.sub_apply, ContinuousLinearMap.comp_apply]
  generalize endpointMixedCorrectionPairs q = pairs
  induction pairs with
  | nil => simp
  | cons p pairs ih =>
    simp only [List.map_cons, List.sum_cons, ih, map_add]
    abel

/-- The differentiated equation with the projected forcing is precisely the
vanishing projected residual needed for time recovery of the derivative. -/
theorem endpointProjectedMixedResidual_zero_of_spatialHierarchy {I : Type*} {T : ℝ}
    (hT : 0 ≤ T) (K Ω : List I → MixedCoefficient(T)) (w F : List I → Mixed(T))
    (q : List I)
    (hEq : endpointStrongMixedLeray T
      ((endpointMixedPathCoefficient hT (K []) (Ω [])).coefficientMul (w q)) =
        -endpointStrongMixedLeray T (F q) - endpointStrongMixedLeray T
          (endpointMixedCorrection (fun r => endpointMixedPathCoefficient hT (K r) (Ω r)) w q)) :
    endpointStrongMixedLeray T
      (endpointMixedProductOperator hT (K []) (Ω []) (w q) + F q +
        endpointMixedCorrection (fun r => endpointMixedPathCoefficient hT (K r) (Ω r)) w q) = 0 := by
  rw [← endpointMixedPathCoefficient_coefficientMul hT (K []) (Ω []), map_add, map_add, hEq]
  abel

section MixedSolveSpatialJets

local notation "PathOp(" T ")" => (Paths(T) →L[ℝ] Paths(T))
local notation "P[" T "]" => endpointStrongMixedLeray T

private theorem endpointMixedPathCoefficient_hasSpatialDerivative {T : ℝ} (hT : 0 ≤ T)
    (u : Vec3) (K Ω dK dΩ : MixedCoefficient(T))
    (hK : endpointTorusHasSpatialDerivative u K dK)
    (hΩ : endpointTorusHasSpatialDerivative u Ω dΩ) :
    endpointTorusHasSpatialDerivative u (endpointMixedPathCoefficient hT K Ω)
      (endpointMixedPathCoefficient hT dK dΩ) := by
  intro a s
  have : ContinuousAdd Paths(T) := inferInstance
  let J := (ContinuousLinearMap.mul ℝ (PathOp(T))) (endpointPrimitiveLp hT)
  have hJ : HasDerivAt (fun r : ℝ =>
      HalfHolder.eval (a + toUnitTorus (r • u)) (HalfHolder.map J Ω))
      (HalfHolder.eval (a + toUnitTorus (s • u)) (HalfHolder.map J dΩ)) s := by
    simpa only [HalfHolder.eval_map, Function.comp_def] using
      J.hasFDerivAt.comp_hasDerivAt s (hΩ a s)
  have h := (hK a s).sub hJ
  change HasDerivAt (fun r : ℝ => HalfHolder.eval (a + toUnitTorus (r • u)) K -
    HalfHolder.eval (a + toUnitTorus (r • u)) (HalfHolder.map J Ω)) _ s at h
  simpa only [endpointMixedPathCoefficient, ContinuousLinearMap.map_sub, J] using h

private theorem endpointStrongMixedLeray_neg_hasSpatialDerivative {T : ℝ} (hT : 0 < T)
    (u : Vec3) (f df : Mixed(T)) (h : endpointTorusHasSpatialDerivative u f df) :
    endpointTorusHasSpatialDerivative u (-(P[T] f)) (-(P[T] df)) := by
  intro a s
  have hp := freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound
    (H := Paths(T)) P[T] 1 zero_le_one
    (fun z => by simpa only [one_mul] using endpointStrongMixedLeray_haar_norm_le hT z)
    u (fun r z => endpointStrongMixedLeray_torusTranslate T (toUnitTorus (r • u)) z) f df h
  have hn := (hp a s).neg
  change HasDerivAt
    (fun r : ℝ => -(HalfHolder.eval (a + toUnitTorus (r • u)) (P[T] f))) _ s at hn
  simpa only [map_neg] using hn

set_option maxHeartbeats 800000 in
/-- The spatial derivative words of a base mixed solve satisfy the projected
path residual with the kinetic and vorticity commutators.

Let `T > 0`, let `P` be the mixed projection and `J` the primitive in time. Let `v = P v` solve
`P ((K − JΩ) v + F) = 0` for the base coefficients `K []`, `Ω []` and the base source `F []`.
Assume that the compression of `K − JΩ` to the range of `P` is the invertible operator `S`, that
`K − JΩ` is coercive with a constant `μ > 0` at each label on the fields of that range, and that
`K q`, `Ω q` and `F q` are successive spatial derivatives along the words `q` of length at most
`N`. Then there are mixed fields `w q` with `w [] = v` that are successive spatial derivatives,
are fixed by `P`, and solve `P ((K − JΩ) (w q) + F q + correction) = 0`, where the correction is
the sum of the Leibniz terms with at least one derivative on the coefficient. Each `w q` is
bounded by the norm of `S⁻¹` times the norms of its sources. This is the higher-order part of
Lemma A.2 of the paper for the path operator, and `exists_endpointSpatialJetTimeRecovery` starts
from its conclusion. The proof applies `endpointStrongMixedLeray_allSpatialDerivatives` to the
coefficient `K − JΩ` and the source `−P F`. These have derivatives because `J` is one bounded
operator on paths, applied at each label, and `P` commutes with the translations of the torus. -/
theorem exists_endpointMixedSolveSpatialJets {I : Type*} {T : ℝ} (hT : 0 < T)
    (K Ω : List I → MixedCoefficient(T)) (F : List I → Mixed(T)) (v : Mixed(T)) (u : I → Vec3)
    (hv : P[T] v = v)
    (hProjected : P[T] (endpointMixedProductOperator hT.le (K []) (Ω []) v + F []) = 0)
    (S : freezingFixedSpace P[T] ≃L[ℝ] freezingFixedSpace P[T])
    (hS : (S : freezingFixedSpace P[T] →L[ℝ] freezingFixedSpace P[T]) =
      freezingCompression P[T] (endpointMixedPathCoefficient hT.le (K []) (Ω [])).coefficientMul
        (endpointStrongMixedLeray_idempotent hT))
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercive : ∀ (z : freezingFixedSpace P[T]) a,
      μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a (endpointMixedPathCoefficient hT.le (K []) (Ω []))
          (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ)
    (N : ℕ)
    (hK : ∀ (i : I) (q : List I), q.length < N →
      endpointTorusHasSpatialDerivative (u i) (K q) (K (i :: q)))
    (hΩ : ∀ (i : I) (q : List I), q.length < N →
      endpointTorusHasSpatialDerivative (u i) (Ω q) (Ω (i :: q)))
    (hF : ∀ (i : I) (q : List I), q.length < N →
      endpointTorusHasSpatialDerivative (u i) (F q) (F (i :: q))) :
    ∃ w : List I → Mixed(T), w [] = v ∧ (∀ q : List I, q.length ≤ N → P[T] (w q) = w q) ∧
      (∀ q : List I, q.length ≤ N → P[T]
        (endpointMixedProductOperator hT.le (K []) (Ω []) (w q) + F q +
          endpointMixedCorrection (fun r => endpointMixedPathCoefficient hT.le (K r) (Ω r)) w q) = 0) ∧
      (∀ (i : I) (q : List I), q.length < N →
        endpointTorusHasSpatialDerivative (u i) (w q) (w (i :: q))) ∧
      (∀ q : List I, q.length ≤ N →
        ‖w q‖ ≤ ‖(S.symm : freezingFixedSpace P[T] →L[ℝ] freezingFixedSpace P[T])‖ *
          (‖P[T] (F q)‖ + ‖P[T]‖ * ((endpointMixedCorrectionPairs q).map fun p =>
            2 * ‖endpointMixedPathCoefficient hT.le (K p.1) (Ω p.1)‖ * ‖w p.2‖).sum)) := by
  let B (q : List I) := endpointMixedPathCoefficient hT.le (K q) (Ω q)
  let f (q : List I) := -(P[T] (F q))
  have hBase : P[T] ((B []).coefficientMul v) = f [] := by
    rw [map_add] at hProjected
    change P[T] ((endpointMixedPathCoefficient hT.le (K []) (Ω [])).coefficientMul v) = f []
    rw [endpointMixedPathCoefficient_coefficientMul]
    exact eq_neg_of_add_eq_zero_left hProjected
  have hB (i : I) (q : List I) (hq : q.length < N) :
      endpointTorusHasSpatialDerivative (u i) (B q) (B (i :: q)) :=
    endpointMixedPathCoefficient_hasSpatialDerivative hT.le (u i) _ _ _ _ (hK i q hq) (hΩ i q hq)
  have hf (i : I) (q : List I) (hq : q.length < N) :
      endpointTorusHasSpatialDerivative (u i) (f q) (f (i :: q)) :=
    endpointStrongMixedLeray_neg_hasSpatialDerivative hT (u i) _ _ (hF i q hq)
  obtain ⟨w, hw, hFixed, hEq, hD, hBound⟩ :=
    endpointStrongMixedLeray_allSpatialDerivatives hT B f v u hv hBase S hS hμ hcoercive N hB hf
  refine ⟨w, hw, hFixed, ?_, hD, ?_⟩
  · intro q hq
    exact endpointProjectedMixedResidual_zero_of_spatialHierarchy hT.le K Ω w F q (hEq q hq)
  · intro q hq
    simpa only [f, B, norm_neg] using hBound q hq

end MixedSolveSpatialJets

section MixedJetRecovery

local notation "S" => endpointHalfHolderSolenoidal

/-- The norm of the divergence-free Hölder fields `S`, as a subspace of the Hölder fields. It is
named here so that instance search finds it at once in this section. -/
local instance jetSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the divergence-free Hölder fields `S`, named for the
same reason as `jetSolenoidalNormedGroup`. -/
local instance jetSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private theorem EndpointMixedRepresents.list_sum {I : Type*} {T : ℝ}
    (l : List I) (w : I → Mixed(T)) (g : I → ℝ → C½)
    (h : ∀ i ∈ l, EndpointMixedRepresents (w i) (g i)) :
    EndpointMixedRepresents (l.map w).sum (fun t => (l.map fun i => g i t).sum) := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using EndpointMixedRepresents.zero (T := T)
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

/-- If the curves `g r` represent the mixed fields `w r` for all words `r` shorter than `q`, and
the mixed coefficients `Cmix r` act on paths as multiplication by the coefficient curves `C r`
for all words `r` of length at most that of `q`, then the Leibniz correction of `q` formed at
each time from `C` and `g` represents the mixed correction of `q` formed from `Cmix` and `w`. -/
theorem EndpointMixedRepresents.spatialCorrection {I : Type*} {T : ℝ}
    (Cmix : List I → MixedCoefficient(T)) (C : List I → ℝ → K½)
    (w : List I → Mixed(T)) (g : List I → ℝ → S) (q : List I)
    (hg : ∀ r : List I, r.length < q.length → EndpointMixedRepresents (w r) (fun t => (g r t).val))
    (hC : ∀ r : List I, r.length ≤ q.length → ∀ᵐ a ∂unitTorusMeasure, ∀ v : Paths(T),
      (fun t => HalfHolder.eval a (Cmix r) v t) =ᵐ[μt T]
        fun t => HalfHolder.eval a (C r t) (v t)) :
    EndpointMixedRepresents (endpointMixedCorrection Cmix w q)
      (endpointTemporalSpatialCorrection
        (fun r t => (C r t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL) g q) := by
  apply EndpointMixedRepresents.list_sum
  intro p hp
  have hpair := endpointMixedCorrectionPairs_mem hp
  exact (hg p.2 hpair.2.2).coefficientMul (hC p.1 (by omega))

set_option maxHeartbeats 2400000 in
/-- The mixed projected equations of spatial derivative words recover
time-smooth representatives on the full slab, including zero displacement
at both endpoints. The recovered time jets retain the spatial derivative
relations, and lower spatial derivatives supply the commutator sources.

Let `T > 0`, let `n` be an order of smoothness in time (finite or `∞`) and `N` a bound for the
length of the words. The mixed data are coefficients `Kmix q`, `Ωmix q`, sources `Fmix q` and
fields `w q`. The `w q` are successive spatial derivatives, are fixed by the mixed projection, and
solve the projected equations of `exists_endpointMixedSolveSpatialJets`. The time data are curves
`K q`, `Ω q` of Hölder matrix fields and `F q` of Hölder fields that are `Cⁿ` on `[0, T]`, such
that `F q` represents `Fmix q` and `Kmix q`, `Ωmix q` act on paths, at almost every label, as
multiplication by `K q`, `Ω q`. The base coefficient `K []` is coercive with a constant `μ > 0`,
Lipschitz in the label with a constant `L`, and bounded by `M`, at every time of `[0, T]`.

Then there are curves `g q` with values in the divergence-free Hölder fields, for the words of
length at most `N`, that are `Cⁿ` on `[0, T]`, have at almost every time the spatial slice of
`w q` as their `L²` class, and whose primitive in time vanishes at `0` and at `T`. Moreover, for
every `m ≤ n` and every time of `[0, T]`, the `m`-th time derivative of `g (i :: q)` is the
derivative in the direction `u i` of the `m`-th time derivative of `g q`.

This is the smoothness assertion of Theorem A.1 of the paper, in the form that
`exists_endpointJointVelocity_of_matchedSpatialData_withWords` uses to build the smooth label
velocity. The proof is a strong induction on the length of `q`. The shorter words give `Cⁿ`
representatives of the Leibniz corrections, so the source of `q` has one,
`exists_endpointMixedTimeRecovery` gives a continuous representative with both end conditions and
the equation at each time, and `contDiffOn_endpointVelocity_of_integrated` makes it `Cⁿ`. -/
theorem exists_endpointSpatialJetTimeRecovery {I : Type*} {T μ L M : ℝ} (hT : 0 < T)
    {n : ℕ∞} {N : ℕ}
    (Kmix Ωmix : List I → MixedCoefficient(T)) (w Fmix : List I → Mixed(T)) (u : I → Vec3)
    (hDw : ∀ (i : I) (q : List I), q.length < N →
      endpointTorusHasSpatialDerivative (u i) (w q) (w (i :: q)))
    (K Ω : List I → ℝ → K½) (F : List I → ℝ → C½)
    (hK : ∀ q : List I, q.length ≤ N → ContDiffOn ℝ n (K q) (Icc 0 T))
    (hΩ : ∀ q : List I, q.length ≤ N → ContDiffOn ℝ n (Ω q) (Icc 0 T))
    (hF : ∀ q : List I, q.length ≤ N → ContDiffOn ℝ n (F q) (Icc 0 T))
    (hFmix : ∀ q : List I, q.length ≤ N → EndpointMixedRepresents (Fmix q) (F q))
    (hKmix : ∀ q : List I, q.length ≤ N → ∀ᵐ a ∂unitTorusMeasure, ∀ v : Paths(T),
      (fun t => HalfHolder.eval a (Kmix q) v t) =ᵐ[μt T]
        fun t => HalfHolder.eval a (K q t) (v t))
    (hΩmix : ∀ q : List I, q.length ≤ N → ∀ᵐ a ∂unitTorusMeasure, ∀ v : Paths(T),
      (fun t => HalfHolder.eval a (Ωmix q) v t) =ᵐ[μt T]
        fun t => HalfHolder.eval a (Ω q t) (v t))
    (hFixed : ∀ q : List I, q.length ≤ N → endpointStrongMixedLeray T (w q) = w q)
    (hProjected : ∀ q : List I, q.length ≤ N → endpointStrongMixedLeray T
      (endpointMixedProductOperator hT.le (Kmix []) (Ωmix []) (w q) + Fmix q +
        endpointMixedCorrection (fun r => endpointMixedPathCoefficient hT.le (Kmix r) (Ωmix r)) w q) = 0)
    (hμ : 0 < μ) (hL : 0 ≤ L)
    (hLip : ∀ t ∈ Icc 0 T, ∀ a b,
      ‖HalfHolder.eval a (K [] t) - HalfHolder.eval b (K [] t)‖ ≤ L * dist a b)
    (hPos : ∀ t ∈ Icc 0 T, ∀ a v, μ * ‖v‖ ^ 2 ≤ ⟪HalfHolder.eval a (K [] t) v, v⟫_ℝ)
    (hM : ∀ t ∈ Icc 0 T, ‖(K [] t).val.1‖ ≤ M) :
    ∃ g : List I → ℝ → S,
      (∀ q : List I, q.length ≤ N →
        ContDiffOn ℝ n (g q) (Icc 0 T) ∧
        (∀ᵐ t ∂μt T, endpointHalfHolderToL2 (g q t).val =
          endpointSpatialSlice (endpointMixedToJoint T (w q)) t) ∧
        endpointPrimitive (g q) 0 = 0 ∧ endpointPrimitive (g q) T = 0) ∧
      ∀ (m : ℕ), (m : ℕ∞) ≤ n → ∀ t ∈ Icc 0 T, ∀ (i : I) (q : List I), q.length < N →
        endpointTorusHasSpatialDerivative (u i)
          (iteratedDerivWithin m (fun r => (g q r).val) (Icc 0 T) t)
          (iteratedDerivWithin m (fun r => (g (i :: q) r).val) (Icc 0 T) t) := by
  classical
  let : CompleteSpace S := isClosed_endpointHalfHolderSolenoidal.completeSpace_coe
  let P := endpointStrongSpatialProjection
  -- the coefficients as operators from the divergence-free fields to the Hölder fields
  let Kops (q : List I) (t : ℝ) : S →L[ℝ] C½ :=
    (K q t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL
  let Ωops (q : List I) (t : ℝ) : S →L[ℝ] C½ :=
    (Ω q t).coefficientMul.comp endpointHalfHolderSolenoidal.subtypeL
  have hKops (q : List I) (hq : q.length ≤ N) : ContDiffOn ℝ n (Kops q) (Icc 0 T) :=
    (HalfHolder.contDiffOn_coefficientMul (hK q hq)).clm_comp contDiffOn_const
  have hΩops (q : List I) (hq : q.length ≤ N) : ContDiffOn ℝ n (Ωops q) (Icc 0 T) :=
    (HalfHolder.contDiffOn_coefficientMul (hΩ q hq)).clm_comp contDiffOn_const
  have hK0 := hK [] (Nat.zero_le N)
  -- the fixed-time operators `v ↦ P (K [] t v)` on the divergence-free fields, `Cⁿ` in time
  obtain ⟨_, _, e, he, _, _⟩ := exists_endpointInstantaneousInverseFamily hμ hL hK0 hLip hPos hM
  have heC := contDiffOn_endpointCompressedCoefficient hK0 P he
  -- what a representative `g` of the word `q` has to satisfy
  let Good (q : List I) (g : ℝ → S) : Prop :=
    ContDiffOn ℝ n g (Icc 0 T) ∧
      (∀ᵐ t ∂μt T, endpointHalfHolderToL2 (g t).val =
        endpointSpatialSlice (endpointMixedToJoint T (w q)) t) ∧
      endpointPrimitive g 0 = 0 ∧ endpointPrimitive g T = 0
  -- strong induction on the length of the word
  have hMain (m : ℕ) : ∀ q : List I, q.length = m → q.length ≤ N → ∃ g, Good q g := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro q hqm hq
      -- representatives of the shorter words, from the induction hypothesis
      have hLower (l : List I) (hl : l.length < q.length) : ∃ g, Good l g :=
        ih l.length (by omega) l rfl (by omega)
      let g (l : List I) : ℝ → S :=
        if hl : l.length < q.length then Classical.choose (hLower l hl) else fun _ => 0
      have hg (l : List I) (hl : l.length < q.length) : Good l (g l) := by
        simpa only [g, dite_eq_left hl] using Classical.choose_spec (hLower l hl)
      have hgrep (l : List I) (hl : l.length < q.length) :
          EndpointMixedRepresents (w l) (fun t => (g l t).val) :=
        EndpointMixedRepresents.of_spatialSlice hT.le
          (endpointHalfHolderSolenoidal.subtypeL.continuous.comp_continuousOn
            (hg l hl).1.continuousOn) (hg l hl).2.1
      -- the Leibniz corrections of `q` at each time: `Cⁿ` curves that represent the mixed ones
      let corrK := endpointTemporalSpatialCorrection Kops g q
      let corrΩ := endpointTemporalSpatialCorrection Ωops g q
      have hkc : ContDiffOn ℝ n corrK (Icc 0 T) :=
        contDiffOn_endpointTemporalSpatialCorrection Kops g q
          (fun l hl => hKops l (hl.trans hq)) (fun l hl => (hg l hl).1)
      have hωc : ContDiffOn ℝ n corrΩ (Icc 0 T) :=
        contDiffOn_endpointTemporalSpatialCorrection Ωops g q
          (fun l hl => hΩops l (hl.trans hq)) (fun l hl => (hg l hl).1)
      have hKrep : EndpointMixedRepresents (endpointMixedCorrection Kmix w q) corrK :=
        EndpointMixedRepresents.spatialCorrection Kmix K w g q hgrep
          (fun l hl => hKmix l (hl.trans hq))
      have hΩrep : EndpointMixedRepresents (endpointMixedCorrection Ωmix w q) corrΩ :=
        EndpointMixedRepresents.spatialCorrection Ωmix Ω w g q hgrep
          (fun l hl => hΩmix l (hl.trans hq))
      -- the full source of the word `q`: its own source plus the corrections
      let F₁ (t : ℝ) := F q t + corrK t - endpointPrimitive corrΩ t
      let Fmix₁ := Fmix q + endpointMixedCorrection Kmix w q -
        endpointMixedIntegration hT.le (endpointMixedCorrection Ωmix w q)
      have hΩPrimitive : ContDiffOn ℝ n (endpointPrimitive corrΩ) (Icc 0 T) := by
        refine contDiffOn_iff_forall_nat_le.mpr fun m hm => ?_
        exact (contDiffOn_endpointPrimitive_succ hT
          (contDiffOn_iff_forall_nat_le.mp hωc m hm)).of_le le_self_add
      have hF₁ : ContDiffOn ℝ n F₁ (Icc 0 T) :=
        ((hF q hq).add hkc).sub hΩPrimitive
      have hF₁rep : EndpointMixedRepresents Fmix₁ F₁ :=
        ((hFmix q hq).add hKrep).sub (hΩrep.integration hT.le hωc.continuousOn)
      -- the projected equation of `w q` with this source
      have hProjected₁ : endpointStrongMixedLeray T
          (endpointMixedProductOperator hT.le (Kmix []) (Ωmix []) (w q) + Fmix₁) = 0 := by
        have hProj := hProjected q hq
        rw [endpointMixedCorrection_pathCoefficient hT.le Kmix Ωmix w q] at hProj
        convert hProj using 2
        dsimp only [Fmix₁]
        abel
      obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hF₁.continuousOn
      -- a continuous representative `z` of `w q`, with both end conditions and the equation
      -- `P (K z) = c + P ∫₀ᵗ Ω z − P F₁` at every time
      obtain ⟨z, hzc, hzEq, hzRep, hz0, hzT, _⟩ := exists_endpointMixedTimeRecovery hT
        (Kmix []) (Ωmix []) (w q) Fmix₁ (K []) F₁ (hFixed q hq) hProjected₁
        hμ hL (contDiffOn_zero.mpr hK0.continuousOn) hLip hPos hM hF₁.continuousOn hM₁
        (ae_endpointMixedCoefficient_spatialSlice_of_pathAction (K []) (Kmix [])
          hK0.continuousOn (hKmix [] (Nat.zero_le N)) (w q))
        (hF₁rep.spatialSlice hT.le hF₁.continuousOn)
      let Jz := (Ωmix []).coefficientMul (w q)
      let residual := endpointMixedProductOperator hT.le (Kmix []) (Ωmix []) (w q) + Fmix₁
      let c := P (T⁻¹ • HalfHolder.map (endpointPrimitiveEvaluation ⟨T, hT.le, le_rfl⟩) residual)
      have hΩzC : ContinuousOn (fun t => Ωops [] t (z t)) (Icc 0 T) :=
        (hΩops [] (Nat.zero_le N)).continuousOn.clm_apply hzc
      have hzPath : EndpointMixedRepresents (w q) (fun t => (z t).val) :=
        EndpointMixedRepresents.of_spatialSlice hT.le
          (endpointHalfHolderSolenoidal.subtypeL.continuous.comp_continuousOn hzc) hzRep
      have hΩzPath : EndpointMixedRepresents Jz (fun t => Ωops [] t (z t)) :=
        hzPath.coefficientMul (hΩmix [] (Nat.zero_le N))
      -- the equation at each time raises `z` from continuous to `Cⁿ`
      have hzCn : ContDiffOn ℝ n z (Icc 0 T) := by
        refine contDiffOn_iff_forall_nat_le.mpr fun m hm => ?_
        apply contDiffOn_endpointVelocity_of_integrated hT P c
          (contDiffOn_iff_forall_nat_le.mp heC m hm)
          (contDiffOn_iff_forall_nat_le.mp (hΩops [] (Nat.zero_le N)) m hm)
          (contDiffOn_iff_forall_nat_le.mp hF₁ m hm) hzc
        intro t ht
        rw [he t ht, ← endpointMixedPrimitive_eq_endpointPrimitive Jz hΩzC hΩzPath ⟨t, ht⟩]
        exact hzEq ⟨t, ht⟩
      exact ⟨z, hzCn, hzRep, hz0, hzT⟩
  -- one representative for every word of length at most `N`
  choose g hg using fun q (hq : q.length ≤ N) => hMain q.length q rfl hq
  let G (q : List I) (t : ℝ) := if hq : q.length ≤ N then g q hq t else 0
  have hG (q : List I) (hq : q.length ≤ N) : Good q (G q) := by
    simpa only [G, dite_eq_left hq] using hg q hq
  let V (q : List I) (t : ℝ) : C½ := (G q t).val
  have hV (q : List I) (hq : q.length ≤ N) : ContDiffOn ℝ n (V q) (Icc 0 T) :=
    endpointHalfHolderSolenoidal.subtypeL.contDiff.comp_contDiffOn (hG q hq).1
  -- the representatives are successive spatial derivatives at every time, and so are their
  -- time derivatives
  have hSpatial := endpointRecoveredSpatialHierarchy hT w V u N hDw
    (fun q hq => (hV q hq).continuousOn) (fun q hq => (hG q hq).2.1)
  refine ⟨G, hG, ?_⟩
  intro m hm t ht i q hq
  exact endpointTorusHasSpatialDerivative_iteratedDerivWithin hT (u i)
    (contDiffOn_iff_forall_nat_le.mp (hV q hq.le) m hm)
    (contDiffOn_iff_forall_nat_le.mp (hV (i :: q) (Nat.succ_le_of_lt hq)) m hm)
    (fun r hr => hSpatial r hr i q hq) m le_rfl t ht

end MixedJetRecovery

end

end TorusEuler
