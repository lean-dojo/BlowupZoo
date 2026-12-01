/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointRecoverTime.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.Density
public import Euler.Torus.Endpoint.HalfHolderSpace
public import Euler.Torus.Endpoint.L2Multiplier
public import Euler.Torus.Endpoint.Primitive
public import Euler.Torus.Endpoint.ProjectedHilbertInverse
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Recovering the velocity at each time: the two abstract steps

A weak solution that is only square integrable in time gets a continuous representative. By
`TorusEuler.exists_endpointContinuousRepresentative`, if `(S t)⁻¹`, `JΩ t` and `L t` are continuous
in `t` and the weak operators are injective and compatible with `S t`, then
`v t = (S t)⁻¹ (c + P (JΩ t) - P (L t))` is continuous on `[0, T]` and equals the weak solution
almost everywhere. `Euler.Torus.Endpoint.RecoveryAssembly` applies it on the torus, and
`TorusEuler.endpointPrimitiveEvaluation`, the map `v ↦ ∫₀ᵗ v` with modulus `√|t - s|`, is used
throughout the folder.

## Motivation

The solution of the projected problem of Appendix A of the paper is at first only square
integrable in time. How does one obtain a velocity that is defined and continuous at every
time? The paper uses the equation (A.9), `ℙ(K v) = c + ℙ J(Ω v) - ℙ L`: its right side is
continuous in time, and the inverse of `S(t) u = ℙ(K(t) u)` then gives a continuous
representative with the bound (A.3) (Appendix A.2, proof of Theorem A.1). This module proves
the two steps of that argument for abstract spaces: the modulus of continuity in time of a
primitive, and the recovery of the representative with its two end conditions.

## The idea

For a path `v` in `L²(0, T)` the Cauchy-Schwarz inequality gives
`|∫ₛᵗ v| ≤ |t - s|^(1/2) ‖v‖`. So evaluation of the primitive at the time `t` is a bounded linear
map on `L²(0, T)` of norm at most `√t`, and it depends on `t` continuously in operator norm, with
the modulus `√|t - s|`. Applying it at each label to a Hölder field with values in paths shows
that `J(Ω v)` is a continuous curve of Hölder fields.

For the recovery let `X` be a strong space and `Y` a weak space with an injective bounded
embedding `X → Y`; in the application `X` is the space of divergence-free Hölder fields and `Y`
the divergence-free fields of `L²`. Let `S(t)` be invertible on `X`, with inverses that are
continuous in `t` and bounded by `M`, and let the right side `g(t) = c + P JΩ(t) - P L(t)` be
continuous. Put `v(t) = S(t)⁻¹ g(t)`. It is continuous, solves `S(t) v(t) = g(t)` at every time
and is bounded by `M` times the bound of `g`. If the weak operator at each time is injective and
compatible with `S(t)` under the embedding, then a weak solution of the same equation at almost
every time equals the image of `v(t)` at almost every time. If the weak solution has time
integral zero, so has `v`, and its primitive vanishes at both ends.

## Main results

* **definition** `TorusEuler.endpointPrimitiveEvaluation`: for `t` in `[0, T]`, the bounded
  linear map `v ↦ ∫₀ᵗ v` from `L²((0, T]; E)` to `E`.
* **lemma** `TorusEuler.norm_endpointPrimitiveEvaluation_le` and
  `TorusEuler.norm_endpointPrimitiveEvaluation_sub_le`: its norm is at most `√t`, and the norm
  of the difference of the maps at `t` and at `s` is at most `√|t - s|`.
* **lemma** `TorusEuler.continuous_and_norm_sub_le_endpointHalfHolderPrimitive`: for a Hölder
  field `w` on a metric space with values in `L²((0, T]; E)`, the primitive `t ↦ J w(t)` is
  continuous on `[0, T]` in the Hölder norm, and `‖J w(t) - J w(s)‖ ≤ √|t - s| * ‖w‖`.
* **lemma** `TorusEuler.endpointMixedPrimitive_continuousOn_and_bound`: the same continuity for
  any bounded postcomposition, with the bound `‖post‖ * √T * ‖w‖` on `[0, T]`.
* **lemma** `TorusEuler.exists_endpointContinuousRepresentative`: the recovery described above:
  a continuous `v` with `S t (v t) = c + P (JΩ t) - P (L t)` on `[0, T]`, equal to the weak
  solution at almost every time, and with `‖v t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL))`.
* **lemma** `TorusEuler.endpointRecoveredPrimitive_hasDerivWithinAt_and_zero_endpoints`: if a
  continuous `v` agrees almost everywhere, under an injective embedding, with a path of time
  integral zero, then its primitive vanishes at `0` and at `T` and has the derivative `v t` at
  every time of `[0, T]`.

## Relations

The module uses `TorusEuler.norm_sq_endpointPrimitive_increment_le`
(`Euler.Torus.Endpoint.Primitive`) and the postcomposition `TorusEuler.HalfHolder.map` of
Hölder fields (`Euler.Torus.Endpoint.HalfHolderSpace`).
`TorusEuler.exists_endpointTorusContinuousRepresentative` in
`Euler.Torus.Endpoint.RecoveryAssembly` applies the last two lemmas to the Hölder and `L²`
spaces of the torus, and `TorusEuler.exists_endpointMixedTimeRecovery`
(`Euler.Torus.Endpoint.MixedTimeRecovery`) supplies the continuity of `J(Ω v)` through
`endpointMixedPrimitive_continuousOn_and_bound`. The map `endpointPrimitiveEvaluation` is used
in most later modules of the folder to write the primitive of a field with values in paths.

## What stays open

The inverses `S(t)⁻¹` with their continuity and bound, the injectivity of the weak operators,
their compatibility with `S(t)`, and the weak equation at almost every time are hypotheses.
They are supplied by the freezing inverse at a fixed time (`Euler.Torus.Endpoint.ConcreteInverses`),
by `Euler.Torus.Endpoint.CoefficientCompatibility`, and by
`Euler.Torus.Endpoint.WeakInstantaneous`. No derivative in time of the velocity is obtained
here; that is `Euler.Torus.Endpoint.TimeRegularity`.
-/

@[expose] public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace TorusEuler

local notation "timeMeasure" T => volume.restrict (Ioc (0 : ℝ) T)

section PrimitiveEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_endpointPrimitive_increment_le {T : ℝ} (v : Lp E 2 (timeMeasure T))
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (hst : s ≤ t) :
    ‖endpointPrimitive v t - endpointPrimitive v s‖ ≤ Real.sqrt (t - s) * ‖v‖ := by
  have h := norm_sq_endpointPrimitive_increment_le (Lp.memLp v) hs ht hst
  rw [← lp_two_norm_sq_eq_intervalIntegral (hs.1.trans hs.2) v] at h
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rwa [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hst)]

/-- Integrating from time zero to a fixed time defines a continuous linear evaluation
of an `L²` path.

For a time `t` of `[0, T]` it is the bounded linear map `v ↦ ∫₀ᵗ v` from `L²((0, T]; E)` to `E`.
Applied at each label to a field with values in paths, it gives the value at the time `t` of
the primitive `J` of the paper; the term `J(Ω v)` of (A.9) is written with it throughout the
folder. Boundedness is the Cauchy-Schwarz inequality, with the constant `√t`. -/
noncomputable def endpointPrimitiveEvaluation {T : ℝ} (t : Icc (0 : ℝ) T) :
    Lp E 2 (timeMeasure T) →L[ℝ] E := by
  let J : Lp E 2 (timeMeasure T) →ₗ[ℝ] E :=
    { toFun := fun v => endpointPrimitive v t
      map_add' := fun v w => by
        have hv := (Lp.memLp v).mono_measure (Measure.restrict_mono
          (Ioc_subset_Ioc_right t.property.2) le_rfl)
        have hw := (Lp.memLp w).mono_measure (Measure.restrict_mono
          (Ioc_subset_Ioc_right t.property.2) le_rfl)
        exact (endpointPrimitive_congr_ae (Lp.coeFn_add v w) t.property).trans
          (intervalIntegral.integral_add (intervalIntegrable_velocity_of_memLp t.property.1 hv)
            (intervalIntegrable_velocity_of_memLp t.property.1 hw))
      map_smul' := fun c v =>
        (endpointPrimitive_congr_ae (Lp.coeFn_smul c v) t.property).trans
          (intervalIntegral.integral_smul c (⇑v)) }
  exact J.mkContinuous (Real.sqrt (t : ℝ)) fun v => by
    simpa only [J, LinearMap.coe_mk, AddHom.coe_mk, endpointPrimitive_zero, sub_zero] using
      norm_endpointPrimitive_increment_le v ⟨le_rfl, t.property.1.trans t.property.2⟩
        t.property t.property.1

/-- The evaluation map at the time `t` sends `v` to its primitive `∫₀ᵗ v`. -/
@[simp] theorem endpointPrimitiveEvaluation_apply {T : ℝ} (t : Icc (0 : ℝ) T)
    (v : Lp E 2 (timeMeasure T)) : endpointPrimitiveEvaluation t v = endpointPrimitive v t := rfl

/-- The evaluation of the primitive at the time `t` has operator norm at most `√t` on
`L²((0, T]; E)`. The bounds of `Euler.Torus.Endpoint.PhysicalJetEstimates` for the term
`J(Ω v)` use it. It is the Cauchy-Schwarz inequality on `(0, t)`. -/
theorem norm_endpointPrimitiveEvaluation_le {T : ℝ} (t : Icc (0 : ℝ) T) :
    ‖endpointPrimitiveEvaluation (E := E) t‖ ≤ Real.sqrt (t : ℝ) := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  simpa only [endpointPrimitiveEvaluation_apply, endpointPrimitive_zero, sub_zero] using
    norm_endpointPrimitive_increment_le v ⟨le_rfl, t.property.1.trans t.property.2⟩
      t.property t.property.1

/-- Cauchy–Schwarz gives a half-power time modulus in operator norm for primitive evaluation.

For two times `s`, `t` of `[0, T]`, the evaluations of the primitive at `t` and at `s` differ
in operator norm by at most `√|t - s|`. This is the bound of the paper for the time increment
of `J(Ω v)`, in the proof of Theorem A.1 after (A.9). The continuity in time of the primitive
of a field with values in paths follows from it. The proof bounds `∫ₛᵗ v` by `√(t - s) ‖v‖`. -/
theorem norm_endpointPrimitiveEvaluation_sub_le {T : ℝ} (s t : Icc (0 : ℝ) T) :
    ‖endpointPrimitiveEvaluation (E := E) t - endpointPrimitiveEvaluation s‖ ≤
      Real.sqrt |(t : ℝ) - s| := by
  apply opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro v
  rw [sub_apply, endpointPrimitiveEvaluation_apply, endpointPrimitiveEvaluation_apply]
  rcases le_total (s : ℝ) t with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact norm_endpointPrimitive_increment_le v s.property t.property h
  · rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact norm_endpointPrimitive_increment_le v t.property s.property h

/-- The evaluation of the primitive depends continuously on the time `t` of `[0, T]`, in the
operator norm. -/
theorem continuous_endpointPrimitiveEvaluation (T : ℝ) :
    Continuous (endpointPrimitiveEvaluation (E := E) (T := T)) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => norm_endpointPrimitiveEvaluation_sub_le s t) ?_
  have h : Continuous (fun t : Icc (0 : ℝ) T => Real.sqrt |(t : ℝ) - s|) :=
    Real.continuous_sqrt.comp (continuous_subtype_val.sub continuous_const).abs
  simpa only [sub_self, abs_zero, Real.sqrt_zero] using h.continuousAt (x := s).tendsto

variable {X B : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Postcomposition by primitive evaluation turns a mixed-space path into a continuous
time path in the spatial Banach space. `post` is the bounded postcomposition map. -/
theorem continuous_endpointMixedPrimitive {T : ℝ}
    (post : (Lp E 2 (timeMeasure T) →L[ℝ] E) →L[ℝ] (X →L[ℝ] B)) (w : X) :
    Continuous (fun t : Icc (0 : ℝ) T => post (endpointPrimitiveEvaluation t) w) :=
  (post.continuous.comp (continuous_endpointPrimitiveEvaluation T)).clm_apply continuous_const

/-- A real-parameter representative of the mixed-space primitive is continuous on the
closed time interval, with the uniform bound used in the instantaneous equation.

Let `post` be a bounded linear map that turns a bounded map `L²((0, T]; E) → E` into a bounded
map `X → B`, let `w` be in `X`, and let `JΩ` be a function of a real time that equals
`post (endpointPrimitiveEvaluation t) w` for `t` in `[0, T]`. Then `JΩ` is continuous on
`[0, T]` and `‖JΩ t‖ ≤ ‖post‖ * √T * ‖w‖` there. With `post` the postcomposition on Hölder
fields and `w = Ω v`, this is the continuity and the bound of `J(Ω v)` that
`exists_endpointMixedTimeRecovery` feeds into the recovery. The proof composes the continuity
of the evaluation in `t` with the bounded map `post`. -/
theorem endpointMixedPrimitive_continuousOn_and_bound {T : ℝ}
    (post : (Lp E 2 (timeMeasure T) →L[ℝ] E) →L[ℝ] (X →L[ℝ] B)) (w : X)
    {JΩ : ℝ → B} (hJΩ : ∀ t : Icc (0 : ℝ) T, JΩ t = post (endpointPrimitiveEvaluation t) w) :
    ContinuousOn JΩ (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, ‖JΩ t‖ ≤ ‖post‖ * Real.sqrt T * ‖w‖ := by
  constructor
  · rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_endpointMixedPrimitive post w).congr (fun t => (hJΩ t).symm)
  · intro t ht
    rw [hJΩ ⟨t, ht⟩]
    exact ((post (endpointPrimitiveEvaluation ⟨t, ht⟩)).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right ((post.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ((norm_endpointPrimitiveEvaluation_le ⟨t, ht⟩).trans
          (Real.sqrt_le_sqrt ht.2)) (norm_nonneg _))) (norm_nonneg _))

/-- The primitive of a spatial half-Hölder field of time paths is continuous
in the spatial norm, with the half-power time modulus used in (A.9).

Let `w` be a half-Hölder field on a metric space with values in `L²((0, T]; E)`, and let
`J w(t)` be the half-Hölder field with values in `E` obtained by integrating each path from `0`
to `t`. Then `t ↦ J w(t)` is continuous on `[0, T]` in the half-Hölder norm, and
`‖J w(t) - J w(s)‖ ≤ √|t - s| * ‖w‖` for all `s`, `t`. In the paper this is the statement that
the right side of (A.9) is continuous in time with values in `C^(0,1/2)`. The proof applies
the bound for the difference of two evaluations of the primitive at each label; postcomposition
with a bounded map does not increase the half-Hölder norm by more than its operator norm. -/
theorem continuous_and_norm_sub_le_endpointHalfHolderPrimitive {A : Type*} [MetricSpace A]
    {T : ℝ} (w : HalfHolder A (Lp E 2 (timeMeasure T))) :
    let Jw (t : Icc (0 : ℝ) T) : HalfHolder A E :=
      HalfHolder.map (endpointPrimitiveEvaluation t) w
    Continuous Jw ∧ ∀ s t : Icc (0 : ℝ) T,
      ‖Jw t - Jw s‖ ≤ Real.sqrt |(t : ℝ) - s| * ‖w‖ := by
  let post : (Lp E 2 (timeMeasure T) →L[ℝ] E) →L[ℝ]
      (HalfHolder A (Lp E 2 (timeMeasure T)) →L[ℝ] HalfHolder A E) := HalfHolder.postcomp
  refine ⟨continuous_endpointMixedPrimitive post w, fun s t => ?_⟩
  let D : Lp E 2 (timeMeasure T) →L[ℝ] E :=
    endpointPrimitiveEvaluation t - endpointPrimitiveEvaluation s
  have hD : HalfHolder.map D w = HalfHolder.map (endpointPrimitiveEvaluation t) w -
      HalfHolder.map (endpointPrimitiveEvaluation s) w := by
    apply HalfHolder.ext
    intro a
    rw [map_sub, HalfHolder.eval_map, HalfHolder.eval_map, HalfHolder.eval_map]
    rfl
  change ‖HalfHolder.map (endpointPrimitiveEvaluation t) w -
    HalfHolder.map (endpointPrimitiveEvaluation s) w‖ ≤ _
  rw [← hD]
  exact ((HalfHolder.map D).le_opNorm w).trans (mul_le_mul_of_nonneg_right
    ((HalfHolder.norm_map_le (X := A) D).trans (norm_endpointPrimitiveEvaluation_sub_le s t))
    (norm_nonneg _))

end PrimitiveEvaluation

section InstantRecovery

variable {X B Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Apply the fixed-time inverse to the continuous right side. Its value agrees
almost everywhere with the incoming weak solution by weak elliptic injectivity.

Let `X`, `B`, `Y` be normed spaces with bounded maps `emb : X → Y` and `P : B → X`. For `t` in
`[0, T]` let `S t` be a continuous linear equivalence of `X` whose inverse is continuous in `t`
in operator norm and bounded by `M`, and let `Sweak t` be an injective bounded operator on `Y`
with `Sweak t (emb v) = emb (S t v)`. Let `JΩ` and `L` be continuous on `[0, T]` with values in
`B`, bounded by `CJ` and `CL`, and let `w` satisfy `Sweak t (w t) = emb (c + P (JΩ t) - P (L t))`
at almost every time. Then `v t = (S t)⁻¹ (c + P (JΩ t) - P (L t))` is continuous on `[0, T]`,
satisfies `S t (v t) = c + P (JΩ t) - P (L t)` at every time, `emb (v t) = w t` at almost every
time, and `‖v t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL))`. This is the passage from (A.9) to the
continuous representative and to the bound (A.3) in the proof of Theorem A.1 of the paper;
`exists_endpointTorusContinuousRepresentative` applies it. The identification with `w` is the
injectivity of the weak operator, which stands for the test of the paper against the
difference of the two solutions. -/
theorem exists_endpointContinuousRepresentative {T : ℝ} {S : ℝ → X ≃L[ℝ] X}
    {Sweak : ℝ → Y →L[ℝ] Y} (emb : X →L[ℝ] Y) (P : B →L[ℝ] X)
    (c : X) {JΩ L : ℝ → B} {w : ℝ → Y} {M CJ CL : ℝ}
    (hInv : ContinuousOn (fun t => ((S t).symm : X →L[ℝ] X)) (Icc 0 T))
    (hJ : ContinuousOn JΩ (Icc 0 T)) (hL : ContinuousOn L (Icc 0 T))
    (hM : 0 ≤ M) (hBound : ∀ t ∈ Icc 0 T, ‖((S t).symm : X →L[ℝ] X)‖ ≤ M)
    (hJBound : ∀ t ∈ Icc 0 T, ‖JΩ t‖ ≤ CJ) (hLBound : ∀ t ∈ Icc 0 T, ‖L t‖ ≤ CL)
    (hCompat : ∀ t ∈ Icc 0 T, ∀ v, Sweak t (emb v) = emb (S t v))
    (hWeakInjective : ∀ t ∈ Icc 0 T, Function.Injective (Sweak t))
    (hWeak : ∀ᵐ t ∂timeMeasure T, Sweak t (w t) = emb (c + P (JΩ t) - P (L t))) :
    ∃ v : ℝ → X, ContinuousOn v (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, S t (v t) = c + P (JΩ t) - P (L t)) ∧
      ((fun t => emb (v t)) =ᵐ[timeMeasure T] w) ∧
      ∀ t ∈ Icc 0 T, ‖v t‖ ≤ M * (‖c‖ + ‖P‖ * (CJ + CL)) := by
  let g (t : ℝ) := c + P (JΩ t) - P (L t)
  let v (t : ℝ) := (S t).symm (g t)
  have hg : ContinuousOn g (Icc 0 T) :=
    (continuousOn_const.add (P.continuous.comp_continuousOn hJ)).sub
      (P.continuous.comp_continuousOn hL)
  have hv : ∀ t, S t (v t) = g t := fun t => (S t).apply_symm_apply (g t)
  refine ⟨v, hInv.clm_apply hg, fun t _ => hv t, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc, hWeak] with t ht hw
    have htc := Ioc_subset_Icc_self ht
    exact hWeakInjective t htc ((hCompat t htc (v t)).trans ((congrArg emb (hv t)).trans hw.symm))
  · intro t ht
    have hgBound : ‖g t‖ ≤ ‖c‖ + ‖P‖ * (CJ + CL) := by
      calc
        ‖g t‖ ≤ (‖c‖ + ‖P (JΩ t)‖) + ‖P (L t)‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (‖c‖ + ‖P‖ * CJ) + ‖P‖ * CL :=
          add_le_add (add_le_add le_rfl ((P.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hJBound t ht) (norm_nonneg _))))
            ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hLBound t ht) (norm_nonneg _)))
        _ = _ := by rw [mul_add, add_assoc]
    exact (((S t).symm : X →L[ℝ] X).le_opNorm (g t)).trans
      ((mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hgBound hM))

/-- Taking the time primitive of the recovered velocity preserves the zero endpoint
condition and gives the recovered velocity as its derivative at every time.

Let `T ≥ 0`, let `emb : X → Y` be an injective bounded map of Banach spaces, let `v` be
continuous on `[0, T]` with values in `X`, and let `w` be a path in `Y` with `emb (v t) = w t`
at almost every time and `∫₀ᵀ w = 0`. Then the primitive `z(t) = ∫₀ᵗ v` satisfies `z 0 = 0`,
`z T = 0`, and has the derivative `v t` at every `t` of `[0, T]`, within `[0, T]`. In the paper:
the continuous representative has the same time mean zero, so `z = J v` satisfies both end
conditions. `endpointRecoveredPrimitive_of_joint` applies it. The proof moves the embedding
through the integral and uses its injectivity. -/
theorem endpointRecoveredPrimitive_hasDerivWithinAt_and_zero_endpoints [CompleteSpace X]
    [CompleteSpace Y] {T : ℝ} (hT : 0 ≤ T) {v : ℝ → X} {w : ℝ → Y}
    (emb : X →L[ℝ] Y) (hEmb : Function.Injective emb) (hv : ContinuousOn v (Icc 0 T))
    (hRep : (fun t => emb (v t)) =ᵐ[timeMeasure T] w)
    (hMean : (∫ t in (0 : ℝ)..T, w t) = 0) :
    endpointPrimitive v 0 = 0 ∧ endpointPrimitive v T = 0 ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (endpointPrimitive v) (v t) (Icc 0 T) t := by
  have hvInt := hv.intervalIntegrable_of_Icc (μ := volume) hT
  have hMean' : endpointPrimitive (fun t => emb (v t)) T = endpointPrimitive w T :=
    endpointPrimitive_congr_ae hRep ⟨hT, le_rfl⟩
  have hComm := emb.intervalIntegral_comp_comm hvInt
  have hZero : endpointPrimitive v T = 0 := by
    apply hEmb
    rw [map_zero]
    exact hComm.symm.trans (hMean'.trans hMean)
  refine ⟨endpointPrimitive_zero v, hZero, fun t ht => ?_⟩
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hInt : IntervalIntegrable v volume 0 t :=
    (hv.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  exact intervalIntegral.integral_hasDerivWithinAt_right hInt
    (hv.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hv t ht)

end InstantRecovery

end TorusEuler
