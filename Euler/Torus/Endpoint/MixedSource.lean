/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointMixedSource.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.MixedEmbedding
public import Mathlib.Topology.Order.ProjIcc

/-!
# A continuous curve of Hölder fields as a source in the mixed space

A curve `F(t)` that is continuous on `[0, T]` with values in the Hölder fields on the torus, and
bounded there by `M`, gives a Hölder field of paths `a ↦ (t ↦ F(t)(a))` in `L²(0, T)`. This is
`TorusEuler.exists_endpointMixedSource`: the mixed field `f` has `‖f‖ ≤ √T M`, and its joint class
in `L²` of time and label has the slice `F(t)` at almost every time.
`Euler.Torus.Endpoint.PhysicalJetData` and `Euler.Torus.Endpoint.JointHaarRegularity` use it to
bring sources that are curves in time into the mixed space.

## Motivation

Theorem A.1 of the paper takes the source `L` of the endpoint problem (4.9) in `C(I; C^{0,1/2})`:
continuous in time with values in the Hölder space of the labels. The freezing Lemma A.2 is
applied in the mixed space `C^{0,1/2}ₐ(L²ₜ)` of Hölder fields of paths. Is every such source a
mixed field, how large is it there, and is it still the same function of time and label? This
module answers. It is used each time a source or a correction term that is known as a curve in
time has to enter the projected equation, in the proof of Theorem 4.2 and of its smoothness
assertion.

## The idea

Let `F(t)` be continuous on `[0, T]` with values in the Hölder fields and bounded there by `M`.
At a label `a` the function `t ↦ F(t)(a)` is continuous and bounded by `M`, so it is a path in
`L²(0, T)` of norm at most `√T M`. For two labels the difference of the paths is bounded at
each time by `M √(dist a b)`, so the paths differ by at most `√T M √(dist a b)` in `L²`. Hence
`a ↦ (t ↦ F(t)(a))` is a Hölder field of paths of norm at most `√T M`. The function
`(t, a) ↦ F(t)(a)` is continuous in both variables, so it represents the joint class of this
mixed field, and its slice at almost every time is the `L²` class of `F(t)`.

## Main results

* **lemma** `TorusEuler.endpointTimeLp_norm_le`: a path of `L²(0, T)` that is bounded by `C`
  almost everywhere has norm at most `√T C`.
* **lemma** `TorusEuler.exists_endpointMixedSource`: for `T ≥ 0`, `M ≥ 0` and a curve `F` that is
  continuous on `[0, T]` with values in the Hölder fields on the torus and with `‖F(t)‖ ≤ M`
  there, there is a mixed field `f` with `‖f‖ ≤ √T M`, whose path at every label `a` is
  `t ↦ F(t)(a)` at almost every time, and whose joint class has the slice `F(t)` at almost every
  time.

## Relations

The embedding into the joint space and its slices are `TorusEuler.endpointMixedToJoint` and
`TorusEuler.endpointSpatialSlice`. The theorem is used by
`TorusEuler.EndpointMixedRepresents.spatialSlice`, by
`TorusEuler.exists_endpointMixedSource_jets` for the derivative words of a source, by
`Euler.Torus.Endpoint.PhysicalJetEstimates`, and by `Euler.Torus.Paper.MeanStatements` for the
source of Theorem 4.2.

## What stays open

The mixed field is not shown to be unique here; uniqueness follows from
`TorusEuler.endpointMixedToJoint_injective` and `TorusEuler.endpointJoint_eq_of_slices`. The
bound uses the supremum in time of the Hölder norms, as in the norm of `C(I; C^{0,1/2})`.
-/

@[expose] public section

open BoundedContinuousFunction ContinuousLinearMap MeasureTheory Set
open scoped ENNReal

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "C½" => HalfHolder A Vec3
local notation "timeμ" T => volume.restrict (Ioc (0 : ℝ) T)
local notation "Paths(" T ")" => Lp Vec3 2 (timeμ T)

/-- For `0 ≤ T` and `0 ≤ C`, a square-integrable path on `(0, T]` that is bounded by `C`
almost everywhere has `L²` norm at most `√T * C`. -/
theorem endpointTimeLp_norm_le {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    (v : Paths(T)) (hv : ∀ᵐ t ∂timeμ T, ‖v t‖ ≤ C) : ‖v‖ ≤ Real.sqrt T * C := by
  have h := Lp.norm_le_of_ae_bound hC hv
  have hmeasure : (measureUnivNNReal (timeμ T) : ℝ) = T := by
    rw [measureUnivNNReal, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_ofReal hT]
  simpa [hmeasure, Real.sqrt_eq_rpow, one_div] using h

/-- A continuous source on the slab has the canonical mixed representative.
Its norm is bounded by the spatial supremum times the square root of the
duration, and the joint embedding has the given spatial slices.

Let `T ≥ 0` and `M ≥ 0`, and let `F` be a curve of Hölder fields on the torus that is continuous
on `[0, T]` with `‖F t‖ ≤ M` there. Then there is a Hölder field `f` of paths in `L²(0, T; ℝ³)`
with `‖f‖ ≤ √T * M`, such that at every label `a` the path `f(a)` equals `t ↦ F t (a)` at almost
every time, and such that at almost every time the spatial slice of the joint class of `f` is
the `L²` class of `F t`. This is how a source of the class `C(I; C^{0,1/2})` of Theorem A.1 of
the paper enters the mixed problem of Lemma A.2; `EndpointMixedRepresents.spatialSlice` and
`Euler.Torus.Paper.MeanStatements` use it. The proof bounds the path at each label and the
difference of the paths at two labels in `L²(0, T)`, and reads the slices from the function
`(t, a) ↦ F t (a)`, which is continuous in both variables. -/
theorem exists_endpointMixedSource {T M : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (F : ℝ → C½) (hFc : ContinuousOn F (Icc 0 T)) (hF : ∀ t ∈ Icc 0 T, ‖F t‖ ≤ M) :
    ∃ f : HalfHolder A Paths(T),
      ‖f‖ ≤ Real.sqrt T * M ∧
      (∀ a, (fun t => HalfHolder.eval a f t) =ᵐ[timeμ T] fun t => HalfHolder.eval a (F t)) ∧
      (∀ᵐ t ∂timeμ T, endpointSpatialSlice (endpointMixedToJoint T f) t =
        endpointHalfHolderToL2 (F t)) := by
  -- extend `F` to all times by freezing it outside `[0, T]`
  let clamp := fun t => (projIcc 0 T hT t : ℝ)
  have hclamp : Continuous clamp := continuous_subtype_val.comp continuous_projIcc
  have hclampEq {t : ℝ} (ht : t ∈ Icc 0 T) : clamp t = t :=
    congrArg Subtype.val (projIcc_of_mem hT ht)
  let Fc := F ∘ clamp
  have hFc' : Continuous Fc := hFc.comp_continuous hclamp (fun t => (projIcc 0 T hT t).property)
  have hB (t : ℝ) : ‖Fc t‖ ≤ M := hF (clamp t) (projIcc 0 T hT t).property
  let toBCF : C½ →L[ℝ] (A →ᵇ Vec3) :=
    (fst ℝ (A →ᵇ Vec3) (DistinctPairs A →ᵇ Vec3)).comp
      (halfHolderSubspace A Vec3).toSubmodule.subtypeL
  have hJoint : Continuous (fun q : ℝ × A => HalfHolder.eval q.2 (Fc q.1)) := by
    have hEval : Continuous (fun p : (A →ᵇ Vec3) × A => p.1 p.2) := continuous_eval
    exact hEval.comp ((toBCF.continuous.comp hFc').prodMap continuous_id)
  have hlabel (a : A) : Continuous (fun t => HalfHolder.eval a (Fc t)) :=
    (HalfHolder.eval a).continuous.comp hFc'
  have hEval (a : A) (t : ℝ) : ‖HalfHolder.eval a (Fc t)‖ ≤ M :=
    ((HalfHolder.norm_le_iff hM).mp (hB t)).1 a
  have hDiff (a b : A) (t : ℝ) :
      ‖HalfHolder.eval a (Fc t) - HalfHolder.eval b (Fc t)‖ ≤ M * Real.sqrt (dist a b) :=
    ((HalfHolder.norm_le_iff hM).mp (hB t)).2 a b
  -- the path at each label, its bound and its Hölder bound in the label
  have hmem (a : A) : MemLp (fun t => HalfHolder.eval a (Fc t)) 2 (timeμ T) :=
    (hlabel a).aestronglyMeasurable |> fun h => MemLp.of_bound h M (Filter.Eventually.of_forall (hEval a))
  let v (a : A) : Paths(T) := (hmem a).toLp _
  have hv (a : A) : v a =ᵐ[timeμ T] fun t => HalfHolder.eval a (Fc t) :=
    (hmem a).coeFn_toLp
  have hvB (a : A) : ‖v a‖ ≤ Real.sqrt T * M :=
    endpointTimeLp_norm_le hT hM _ ((hv a).mono fun t ht => by rw [ht]; exact hEval a t)
  have hvD (a b : A) : ‖v a - v b‖ ≤ (Real.sqrt T * M) * Real.sqrt (dist a b) := by
    apply (endpointTimeLp_norm_le (C := M * Real.sqrt (dist a b))
      hT (by positivity) (v a - v b) ?_).trans_eq
    · ring
    · filter_upwards [hv a, hv b, Lp.coeFn_sub (v a) (v b)] with t ha hb hs
      rw [hs, Pi.sub_apply, ha, hb]
      exact hDiff a b t
  have hvc : Continuous v := by
    refine continuous_iff_continuousAt.mpr (fun a => ?_)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun b => hvD b a) ?_
    have h : Continuous (fun b : A => (Real.sqrt T * M) * Real.sqrt (dist b a)) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.dist continuous_const))
    simpa only [dist_self, Real.sqrt_zero, mul_zero] using h.continuousAt (x := a).tendsto
  -- the mixed field, then its paths and the slices of its joint class
  let f : HalfHolder A Paths(T) := HalfHolder.ofBound ⟨v, hvc⟩ hvB hvD
  have hfEval (a : A) : HalfHolder.eval a f = v a := rfl
  refine ⟨f, (HalfHolder.norm_le_iff (by positivity)).mpr ⟨hvB, hvD⟩, ?_, ?_⟩
  · intro a
    rw [hfEval]
    filter_upwards [hv a, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht hdom
    simpa only [Fc, Function.comp_apply, hclampEq (Ioc_subset_Icc_self hdom)] using ht
  · let u := endpointMixedToJoint T f
    let u0 := (Lp.aestronglyMeasurable u).mk u
    have h0 : (u : ℝ × A → Vec3) =ᵐ[endpointTorusMeasure T] u0 :=
      (Lp.aestronglyMeasurable u).ae_eq_mk
    have hMeas : MeasurableSet {p : ℝ × A | u0 p = HalfHolder.eval p.2 (Fc p.1)} :=
      measurableSet_eq_fun (Lp.aestronglyMeasurable u).measurable_mk hJoint.measurable
    have ha : ∀ᵐ a ∂unitTorusMeasure, ∀ᵐ t ∂timeμ T, u0 (t, a) = HalfHolder.eval a (Fc t) := by
      filter_upwards [ae_endpointTimeSlice_congr h0, endpointMixedToJoint_apply_ae f] with a h0a hfa
      filter_upwards [h0a, hfa, hv a] with t h0t hft hvt
      exact h0t.symm.trans (hft.symm.trans (by simpa only [hfEval] using hvt))
    have h' : u0 =ᵐ[endpointTorusMeasure T] fun q => HalfHolder.eval q.2 (Fc q.1) :=
      (Measure.ae_prod_iff_ae_ae hMeas).mpr ((Measure.ae_ae_comm hMeas).mpr ha)
    filter_upwards [endpointSpatialSlice_apply_ae u, Measure.ae_ae_of_ae_prod (h0.trans h'),
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht heq ht0
    apply Lp.ext
    filter_upwards [ht, heq, endpointHalfHolderToL2_apply_ae (F t)] with a ha hb hc
    exact ha.trans (hb.trans (by
      simpa only [Fc, Function.comp_apply, hclampEq (Ioc_subset_Icc_self ht0)] using hc.symm))

end

end TorusEuler
