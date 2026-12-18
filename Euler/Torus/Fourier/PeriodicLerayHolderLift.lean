/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicLerayHolderLift.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteProjection
public import Euler.Torus.Endpoint.SpatialRegularity
public import Euler.Torus.Fourier.TruncatedParentResidual
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Leray projection on periodic fields of class `C^{1,1/2}`

A periodic field of class `C^{0,1/2}` on `ℝ³` is the lift of a function of that class on the torus,
with comparable norms, so the Leray projection `ℙ` of the torus acts on such fields.
`TorusEuler.periodicLerayHolderLift_holder_one`: for every periodic vector field `f` of class
`C^{1,1/2}`, `ℙf` is of that class and `‖ℙf‖_{C^{1,1/2}} ≤ 2√2 ‖ℙ‖ ‖f‖_{C^{1,1/2}}`. Here `ℙ` is
`TorusEuler.periodicLerayHolderLift`, and `‖ℙ‖` is the operator norm of the projection on
`C^{0,1/2}` of the torus, which is not computed. `Euler.Torus.Induction.TruncatedChildStage` uses
the bound, and `Euler.Torus.Fourier.PeriodicLerayHigherJets` extends it to every order.

## Motivation

Is the periodic Leray projection `ℙ` bounded on vector fields of class `C^{1,1/2}`, in the spatial
lift norms in which Proposition 5.11 of the paper measures the residual? The proof of that
proposition uses that `ℙ` is a multiplier of order zero, bounded on `C^{0,1/2}`, that commutes with
derivatives, and it concludes a bound for the residual in `C^{1,1/2}` from formula (5.58). The
folder `Endpoint` constructs `ℙ` as a bounded operator on the Banach space of functions of class
`C^{0,1/2}` on the torus. This module transfers it to periodic fields on `ℝ³` with the norms
`spatialHolderHalfNorm` and proves the bound at the order one. The estimate of (5.58) takes that
bound as a hypothesis.

## The idea

A periodic field on `ℝ³` of class `C^{0,1/2}` is the lift of a function of that class on the torus,
and the two norms are comparable. Two points of the torus at distance `d` have lifts at distance at
most `2d`, which costs a factor `√2` in the seminorm in one direction; the other direction costs
nothing, because the map to the torus does not increase distances. So an operator `P` on the torus
space acts on periodic lifts. Suppose that `P` commutes with differentiation along straight lines,
as a Fourier multiplier does. Then for a field `f` of class `C^{1,1/2}` the derivative of `Pf` in a
direction `v` is `P` applied to the derivative of `f` in the direction `v`. These directional
derivatives are continuous, so `Pf` is of class `C¹`, and its derivative is obtained by applying `P`
to the columns of `Df`. Both `Pf` and its derivative are then bounded in `C^{0,1/2}` by the operator
norm of `P`. The Leray projection commutes with the translations of the torus and agrees with the
projection on `L²`; this gives the commutation with derivatives along lines.

## Main results

* **lemma** `TorusEuler.exists_halfHolder_of_spatialHolderHalf_zero`: every periodic field `f` of
  class `C^{0,1/2}` on `ℝ³` is the lift of an element `u` of the Hölder space of the torus with
  `‖u‖ ≤ √2 ‖f‖_{C^{0,1/2}}`.
* **lemma** `TorusEuler.spatialHolderHalf_zero_of_halfHolder`: the lift of an element `u` of the
  Hölder space of the torus is of class `C^{0,1/2}` on `ℝ³` with norm at most `2 ‖u‖`.
* **lemma** `TorusEuler.spatialHolderHalf_one_iff`: a field is of class `C^{1,1/2}` exactly when it
  is of class `C¹` and the field and its derivative are of class `C^{0,1/2}`.
* **lemma** `TorusEuler.hasFDerivAt_of_continuous_lineDerivatives`: a continuous field of linear
  maps that gives all derivatives of `f` along lines is the derivative of `f`.
* **definition** `TorusEuler.halfHolderProjectionLift`: an operator on the Hölder space of the
  torus, applied to periodic lifts of class `C^{0,1/2}`; it is zero on other functions.
* **lemma** `TorusEuler.spatialHolderHalf_one_halfHolderProjectionLift`: if a bounded operator `P`
  on the Hölder space of the torus commutes with differentiation along lines, then for every
  periodic field `f` of class `C^{1,1/2}` the field `Pf` is of that class with norm at most
  `2√2 ‖P‖ ‖f‖_{C^{1,1/2}}`.
* **definition** `TorusEuler.periodicLerayHolderLift`: the Leray projection on periodic vector
  fields of class `C^{0,1/2}` on `ℝ³`.
* **lemma** `TorusEuler.periodicLerayHolderLift_holder_one`: for every periodic vector field `f` of
  class `C^{1,1/2}`, `‖ℙf‖_{C^{1,1/2}} ≤ 2√2 ‖ℙ‖ ‖f‖_{C^{1,1/2}}`, where `‖ℙ‖` is the operator norm
  on `C^{0,1/2}` of the torus.

## Relations

The module uses the Leray projection `endpointStrongSpatialLeray` on the space `HalfHolder` of the
torus (`Euler.Torus.Endpoint.ConcreteProjection`), its commutation with translations through
`freezingProjection_preserves_torusDirectionalDerivative`
(`Euler.Torus.Endpoint.SpatialRegularity`), `torusDist_le_lift` and `exists_close_lifts`
(`Euler.Torus.Endpoint.HalfHolderFourierMultiplier`), and the norms of
`Euler.Torus.Fourier.HolderTail`. `periodicLerayHolderLift_holder_one` supplies the hypothesis on
the projection of `truncatedEulerProjectedResidual_holder_bound`
(`Euler.Torus.Fourier.TruncatedParentResidual`) in `Euler.Torus.Induction.TruncatedChildStage`.
`Euler.Torus.Fourier.PeriodicLerayHigherJets` extends the bound to every order.
`periodicLerayHolderLift` is the projection in the residual formulas of
`Euler.Torus.Fourier.TruncatedParentProjectedMomentum`,
`Euler.Torus.Fourier.TruncatedParentPoissonPressure` and `Euler.Torus.Limit.PeriodicEulerLimit`. The
two passages between the torus and the lift are used in the folders `Endpoint`, `Induction`, `Limit`
and `Paper`.

## What stays open

The bound of `ℙ` on `C^{0,1/2}` of the torus is not proved here. It is the operator norm of
`endpointStrongSpatialLeray`, a finite constant that is not computed. Only the orders zero and one
are treated; the higher orders are in `Euler.Torus.Fourier.PeriodicLerayHigherJets`.
`periodicLerayHolderLift f` is the zero function when `f` is not periodic or not of class
`C^{0,1/2}`, so the statements about it carry these hypotheses.
-/

@[expose] public section

open Filter Set UnitAddTorus
open scoped ContDiff Topology

namespace TorusEuler

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem quotient_iteratedFDeriv_zero (f : Vec3 → E) :
    spatialHolderHalfQuotient (iteratedFDeriv ℝ 0 f) = spatialHolderHalfQuotient f := by
  funext p
  rw [iteratedFDeriv_zero_eq_comp]
  let e := (continuousMultilinearCurryFin0 ℝ Vec3 E).symm
  change ‖e (f (p.1 + p.2)) - e (f p.1)‖ / Real.sqrt ‖p.2‖ = _
  rw [← e.map_sub, e.norm_map]
  rfl

/-- The lift's order-zero half-Hölder norm is the sum of the supremum and seminorm. -/
theorem spatialHolderHalfNorm_zero_eq (f : Vec3 → E) :
    spatialHolderHalfNorm 0 f = spatialSupNorm f + spatialHolderHalfSeminorm f := by
  simp only [spatialHolderHalfNorm, Nat.zero_add, Finset.sum_range_one, spatialSupNorm,
    norm_iteratedFDeriv_zero, spatialHolderHalfSeminorm, quotient_iteratedFDeriv_zero]

/-- Bounds on the field and its increments are equivalent to membership in lift order zero. -/
theorem spatialHolderHalf_zero_iff (f : Vec3 → E) :
    SpatialHolderHalf 0 f ↔ Continuous f ∧ BddAbove (range (fun x => ‖f x‖)) ∧
      BddAbove (range (spatialHolderHalfQuotient f)) := by
  unfold SpatialHolderHalf
  rw [show (↑(0 : ℕ) : ℕ∞ω) = 0 from rfl, contDiff_zero]
  constructor
  · rintro ⟨hc, hb⟩
    refine ⟨hc, ?_⟩
    simpa only [norm_iteratedFDeriv_zero, quotient_iteratedFDeriv_zero] using (hb 0 le_rfl)
  · rintro ⟨hc, hb⟩
    refine ⟨hc, fun j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    simpa only [norm_iteratedFDeriv_zero, quotient_iteratedFDeriv_zero] using hb

/-- Pullback to the Euclidean lift is bounded by twice the quotient half-Hölder norm: for an element
`u` of the space `HalfHolder` on the torus, its lift `x ↦ u (toUnitTorus x)` is of class `C^{0,1/2}`
on `ℝ³`, and its norm `spatialHolderHalfNorm 0` is at most `2 ‖u‖`. This returns the results of
operators on the torus to the lift norms; it is the converse of
`exists_halfHolder_of_spatialHolderHalf_zero`. The supremum and the seminorm are each at most `‖u‖`,
because the map to the torus does not increase distances. -/
theorem spatialHolderHalf_zero_of_halfHolder (u : HalfHolder CTorus E) :
    let f := fun x => HalfHolder.eval (toUnitTorus x) u
    SpatialHolderHalf 0 f ∧ spatialHolderHalfNorm 0 f ≤ 2 * ‖u‖ := by
  let f := fun x => HalfHolder.eval (toUnitTorus x) u
  have hL : LipschitzWith 1 toUnitTorus := LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using torusDist_le_lift x y
  have hu := (HalfHolder.norm_le_iff (norm_nonneg u)).mp le_rfl
  have hval (x : Vec3) : ‖f x‖ ≤ ‖u‖ := hu.1 (toUnitTorus x)
  have hquot (p : Vec3 × Vec3) : spatialHolderHalfQuotient f p ≤ ‖u‖ := by
    rcases p with ⟨x, v⟩
    by_cases hv : v = 0
    · simp [spatialHolderHalfQuotient, hv]
    · apply (div_le_iff₀ (Real.sqrt_pos_of_pos (norm_pos_iff.mpr hv))).2
      refine (hu.2 (toUnitTorus (x + v)) (toUnitTorus x)).trans ?_
      apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (norm_nonneg u)
      simpa only [add_sub_cancel_left] using torusDist_le_lift (x + v) x
  refine ⟨(spatialHolderHalf_zero_iff f).2 ⟨u.val.1.continuous.comp hL.continuous,
    ⟨‖u‖, forall_mem_range.mpr hval⟩, ⟨‖u‖, forall_mem_range.mpr hquot⟩⟩, ?_⟩
  rw [spatialHolderHalfNorm_zero_eq, two_mul]
  exact add_le_add (ciSup_le hval) (ciSup_le hquot)

/-- A periodic order-zero half-Hölder field descends with a bound in the quotient norm: for a
periodic field `f` on `ℝ³` of class `C^{0,1/2}` with values in a real normed space there is an
element `u` of the space `HalfHolder` on the torus with `u (toUnitTorus x) = f x` for all `x` and
`‖u‖ ≤ √2 ‖f‖_{C^{0,1/2}}`. In this way the periodic fields of the construction enter the multiplier
theory of the folder `Endpoint`; many modules use it. The factor `√2` comes from
`exists_close_lifts`. -/
theorem exists_halfHolder_of_spatialHolderHalf_zero {f : Vec3 → E} (hper : SpatiallyPeriodic f)
    (hf : SpatialHolderHalf 0 f) :
    ∃ u : HalfHolder CTorus E, (∀ x, HalfHolder.eval (toUnitTorus x) u = f x) ∧
      ‖u‖ ≤ Real.sqrt 2 * spatialHolderHalfNorm 0 f := by
  obtain ⟨hc, hs, hh⟩ := (spatialHolderHalf_zero_iff f).1 hf
  obtain ⟨g, hg⟩ := hper.exists_continuousTorusFunction hc
  let S := spatialSupNorm f
  let H := spatialHolderHalfSeminorm f
  have hS : 0 ≤ S := (norm_nonneg _).trans (norm_le_spatialSupNorm hs 0)
  have hH : 0 ≤ H := by
    have h := le_ciSup hh ((0 : Vec3), (0 : Vec3))
    rw [show spatialHolderHalfQuotient f (0, 0) = 0 by simp [spatialHolderHalfQuotient]] at h
    exact h
  have hsqrt : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  let M := Real.sqrt 2 * (S + H)
  have hM : 0 ≤ M := by positivity
  have hSM : S ≤ M := by
    calc
      S ≤ Real.sqrt 2 * S := le_mul_of_one_le_left hS hsqrt
      _ ≤ M := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH) (Real.sqrt_nonneg _)
  have hHM : H * Real.sqrt 2 ≤ M := by
    rw [mul_comm H]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hS) (Real.sqrt_nonneg _)
  have hv (z : CTorus) : ‖g z‖ ≤ M := by
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective z
    rw [hg]
    exact (norm_le_spatialSupNorm hs x).trans hSM
  have hD (z w : CTorus) : ‖g z - g w‖ ≤ M * Real.sqrt (dist z w) := by
    obtain ⟨x, y, hx, hy, hdist⟩ := exists_close_lifts z w
    have hvalx : g z = f x := by rw [← hx, hg]
    have hvaly : g w = f y := by rw [← hy, hg]
    rw [hvalx, hvaly]
    have hinn := norm_increment_le_spatialHolderHalfSeminorm hh y (x - y)
    rw [add_sub_cancel] at hinn
    calc
      _ ≤ H * Real.sqrt ‖x - y‖ := hinn
      _ ≤ H * Real.sqrt (2 * dist z w) := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) hH
      _ = (H * Real.sqrt 2) * Real.sqrt (dist z w) := by
        rw [Real.sqrt_mul (by norm_num), mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hHM (Real.sqrt_nonneg _)
  let u := HalfHolder.ofBound g hv hD
  refine ⟨u, fun x => ?_, ?_⟩
  · exact hg x
  · rw [spatialHolderHalfNorm_zero_eq]
    exact (HalfHolder.norm_le_iff hM).2 ⟨hv, hD⟩


private theorem iteratedFDeriv_one_eq_curry (f : Vec3 → E) (x : Vec3) :
    iteratedFDeriv ℝ 1 f x = (continuousMultilinearCurryFin1 ℝ Vec3 E).symm (fderiv ℝ f x) := by
  ext v
  rw [iteratedFDeriv_one_apply, continuousMultilinearCurryFin1_symm_apply]

private theorem quotient_iteratedFDeriv_one (f : Vec3 → E) :
    spatialHolderHalfQuotient (iteratedFDeriv ℝ 1 f) = spatialHolderHalfQuotient (fderiv ℝ f) := by
  funext p
  unfold spatialHolderHalfQuotient
  rw [iteratedFDeriv_one_eq_curry, iteratedFDeriv_one_eq_curry]
  let e := (continuousMultilinearCurryFin1 ℝ Vec3 E).symm
  change ‖e (fderiv ℝ f (p.1 + p.2)) - e (fderiv ℝ f p.1)‖ / Real.sqrt ‖p.2‖ = _
  rw [← e.map_sub, e.norm_map]

/-- The first-order lift norm is the sum of the order-zero norms of the field and derivative. -/
theorem spatialHolderHalfNorm_one_eq (f : Vec3 → E) :
    spatialHolderHalfNorm 1 f = spatialHolderHalfNorm 0 f + spatialHolderHalfNorm 0 (fderiv ℝ f) := by
  rw [spatialHolderHalfNorm_zero_eq, spatialHolderHalfNorm_zero_eq]
  simp only [spatialHolderHalfNorm, Nat.reduceAdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    spatialSupNorm, spatialHolderHalfSeminorm, norm_iteratedFDeriv_zero, norm_iteratedFDeriv_one,
    quotient_iteratedFDeriv_zero, quotient_iteratedFDeriv_one]

/-- A continuously differentiable lift has first-order half-Hölder regularity when both its value
and spatial derivative have order-zero half-Hölder regularity. The statement is an equivalence: a
field is of class `C^{1,1/2}` exactly when it is of class `C¹` and both the field and its derivative
are of class `C^{0,1/2}`. It reduces the bound of an operator at the order one to the order zero. -/
theorem spatialHolderHalf_one_iff (f : Vec3 → E) :
    SpatialHolderHalf 1 f ↔ ContDiff ℝ 1 f ∧ SpatialHolderHalf 0 f ∧ SpatialHolderHalf 0 (fderiv ℝ f) := by
  rw [spatialHolderHalf_zero_iff, spatialHolderHalf_zero_iff]
  constructor
  · rintro ⟨hc, h⟩
    refine ⟨hc, ⟨hc.continuous, ?_⟩, ⟨hc.continuous_fderiv one_ne_zero, ?_⟩⟩
    · simpa only [norm_iteratedFDeriv_zero, quotient_iteratedFDeriv_zero] using h 0 (by decide)
    · simpa only [norm_iteratedFDeriv_one, quotient_iteratedFDeriv_one] using h 1 le_rfl
  · rintro ⟨hc, ⟨_, hv⟩, ⟨_, hd⟩⟩
    refine ⟨hc, fun j hj => ?_⟩
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl | rfl
    · simpa only [norm_iteratedFDeriv_zero, quotient_iteratedFDeriv_zero] using hv
    · simpa only [norm_iteratedFDeriv_one, quotient_iteratedFDeriv_one] using hd


/-- A continuous linear field giving all line derivatives is the Fréchet derivative. Let `D` be a
continuous field of linear maps on `ℝ³` such that, for all `x`, `v` and `t`, the function
`s ↦ f (x + s • v)` has the derivative `D (x + t • v) v` at `t`. Then `f` is differentiable at every
point, with derivative `D`. It turns the commutation of an operator with derivatives along lines
into the differentiability of the projected field. The proof is the mean value inequality on the
segment from `x` to `x + v`. -/
theorem hasFDerivAt_of_continuous_lineDerivatives {f : Vec3 → E}
    {D : Vec3 → Vec3 →L[ℝ] E} (hD : Continuous D)
    (hline : ∀ (x v : Vec3) (t : ℝ),
      HasDerivAt (fun s : ℝ => f (x + s • v)) (D (x + t • v) v) t) (x : Vec3) :
    HasFDerivAt f (D x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hnear : ∀ᶠ y in 𝓝 x, ‖D y - D x‖ < ε := by
    filter_upwards [(Metric.tendsto_nhds.mp (hD.continuousAt (x := x))) ε hε] with y hy
    simpa only [dist_eq_norm] using hy
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun v hv => ?_⟩
  have hvδ : ‖v‖ < δ := by simpa only [Metric.mem_ball, dist_zero_right] using hv
  let g (t : ℝ) := f (x + t • v) - t • D x v
  have hg (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g ((D (x + t • v) - D x) v) (Icc 0 1) t := by
    have h := (hline x v t).sub ((hasDerivAt_id t).smul_const (D x v))
    have hfun : ((fun s : ℝ => f (x + s • v)) - (fun s : ℝ => s • D x v)) = g := rfl
    simp only [id_eq] at h
    rw [hfun] at h
    simpa only [one_smul, sub_apply] using h.hasDerivWithinAt (s := Icc 0 1)
  have hb (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) : ‖(D (x + t • v) - D x) v‖ ≤ ε * ‖v‖ := by
    have hsmall : x + t • v ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) ht.2.le).trans_lt hvδ
    exact ((D (x + t • v) - D x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right (hball hsmall).le (norm_nonneg v))
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hg hb
  change ‖f (x + v) - f x - D x v‖ ≤ ε * ‖v‖
  simpa only [g, one_smul, zero_smul, add_zero, sub_zero, sub_right_comm] using h


/-- A continuous linear input derivative evaluated in a spatial direction. -/
def torusHalfHolderDirection (v : Vec3) (H : HalfHolder CTorus (Vec3 →L[ℝ] E)) :
    HalfHolder CTorus E := HalfHolder.map (ContinuousLinearMap.apply ℝ E v) H

/-- At each point, the directional field is the operator field applied to the direction `v`. -/
@[simp]
theorem eval_torusHalfHolderDirection (v : Vec3) (H : HalfHolder CTorus (Vec3 →L[ℝ] E))
    (a : CTorus) : HalfHolder.eval a (torusHalfHolderDirection v H) = (HalfHolder.eval a H) v := rfl

/-- Apply a scalar-domain spatial operator to the columns of a derivative field. -/
def torusHalfHolderProjectedDerivative (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (H : HalfHolder CTorus (Vec3 →L[ℝ] E)) : HalfHolder CTorus (Vec3 →L[ℝ] E) :=
  ∑ i : Fin 3, HalfHolder.map (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec3 E (EuclideanSpace.proj i))
    (P (torusHalfHolderDirection (EuclideanSpace.single i 1) H))

/-- Projecting the columns agrees with projecting any directional derivative. -/
theorem eval_torusHalfHolderProjectedDerivative
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (H : HalfHolder CTorus (Vec3 →L[ℝ] E)) (a : CTorus) (v : Vec3) :
    HalfHolder.eval a (torusHalfHolderProjectedDerivative P H) v =
      HalfHolder.eval a (P (torusHalfHolderDirection v H)) := by
  have hbasis : (∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ)) = v := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hd : torusHalfHolderDirection v H =
      ∑ i : Fin 3, v i • torusHalfHolderDirection (EuclideanSpace.single i 1) H := by
    apply HalfHolder.ext
    intro b
    simp only [eval_torusHalfHolderDirection, map_sum, map_smul]
    conv_lhs => rw [← hbasis, map_sum]
    simp only [map_smul]
  rw [hd]
  simp only [torusHalfHolderProjectedDerivative, map_sum, map_smul, HalfHolder.eval_map,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply, sum_apply]
  rfl

/-- Projecting all directional derivatives costs at most the operator norm of the projection. -/
theorem norm_torusHalfHolderProjectedDerivative_le
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (H : HalfHolder CTorus (Vec3 →L[ℝ] E)) :
    ‖torusHalfHolderProjectedDerivative P H‖ ≤ ‖P‖ * ‖H‖ := by
  let G := torusHalfHolderProjectedDerivative P H
  let M := ‖P‖ * ‖H‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hb (v : Vec3) : ‖P (torusHalfHolderDirection v H)‖ ≤ M * ‖v‖ := by
    have heval : ‖(ContinuousLinearMap.apply ℝ E v : (Vec3 →L[ℝ] E) →L[ℝ] E)‖ ≤ ‖v‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun L => by
        simpa only [ContinuousLinearMap.apply_apply, mul_comm ‖v‖ ‖L‖] using L.le_opNorm v
    have hmap := (HalfHolder.map (X := CTorus) (ContinuousLinearMap.apply ℝ E v)).le_opNorm H
    have hnorm := HalfHolder.norm_map_le (X := CTorus) (ContinuousLinearMap.apply ℝ E v)
    have hdir : ‖torusHalfHolderDirection v H‖ ≤ ‖v‖ * ‖H‖ :=
      hmap.trans (mul_le_mul_of_nonneg_right (hnorm.trans heval) (norm_nonneg H))
    exact ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left hdir (norm_nonneg P))).trans_eq (by
      dsimp only [M]; ring)
  apply (HalfHolder.norm_le_iff hM).2
  constructor
  · intro a
    change ‖HalfHolder.eval a G‖ ≤ M
    apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro v
    rw [eval_torusHalfHolderProjectedDerivative]
    exact (((HalfHolder.norm_le_iff (norm_nonneg (P (torusHalfHolderDirection v H)))).1 le_rfl).1 a).trans (hb v)
  · intro a b
    change ‖HalfHolder.eval a G - HalfHolder.eval b G‖ ≤ M * Real.sqrt (dist a b)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM (Real.sqrt_nonneg _))
    intro v
    rw [sub_apply, eval_torusHalfHolderProjectedDerivative, eval_torusHalfHolderProjectedDerivative]
    have h := ((HalfHolder.norm_le_iff (norm_nonneg (P (torusHalfHolderDirection v H)))).1 le_rfl).2 a b
    exact (h.trans (mul_le_mul_of_nonneg_right (hb v) (Real.sqrt_nonneg _))).trans_eq (by ring)


/-- Apply a torus operator to the descent of a periodic half-Hölder lift: for a bounded operator `P`
on the space `HalfHolder` of the torus and a function `f` on `ℝ³` that is periodic and of class
`C^{0,1/2}`, the result is the lift of `P u`, where `u` is the function on the torus with lift `f`.
For every other function `f` the result is the zero function. `periodicLerayHolderLift` is the case
of the Leray projection. -/
def halfHolderProjectionLift (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (f : Vec3 → E) : Vec3 → E := by
  classical
  exact if hf : SpatiallyPeriodic f ∧ SpatialHolderHalf 0 f then
    fun x => HalfHolder.eval (toUnitTorus x)
      (P (exists_halfHolder_of_spatialHolderHalf_zero hf.1 hf.2).choose)
  else fun _ => 0

/-- An order-zero torus operator commuting with line differentiation is bounded on periodic
first-order half-Hölder lifts. Let `P` be a bounded operator on `HalfHolder` of the torus such that,
whenever `du` is the derivative of `u` along the lines of a direction `v`, `P du` is the derivative
of `P u` along these lines. Then for every periodic field `f` of class `C^{1,1/2}`,
`halfHolderProjectionLift P f` is of class `C^{1,1/2}` and its norm is at most
`2√2 ‖P‖ ‖f‖_{C^{1,1/2}}`. Applied to the Leray projection it gives
`periodicLerayHolderLift_holder_one`. The derivative of the projected field is `P` applied to the
columns of `Df`; each of the two orders costs `‖P‖` and the constants `√2` and `2` of the passage
between the torus and the lift. -/
theorem spatialHolderHalf_one_halfHolderProjectionLift
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (hP : ∀ (v : Vec3) (u du : HalfHolder CTorus E),
      (∀ (a : CTorus) (t : ℝ), HasDerivAt
        (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) u)
        (HalfHolder.eval (a + toUnitTorus (t • v)) du) t) →
      ∀ (a : CTorus) (t : ℝ), HasDerivAt
        (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) (P u))
        (HalfHolder.eval (a + toUnitTorus (t • v)) (P du)) t)
    {f : Vec3 → E} (hfper : SpatiallyPeriodic f) (hf : SpatialHolderHalf 1 f) :
    SpatialHolderHalf 1 (halfHolderProjectionLift P f) ∧
      spatialHolderHalfNorm 1 (halfHolderProjectionLift P f) ≤
        (2 * Real.sqrt 2 * ‖P‖) * spatialHolderHalfNorm 1 f := by
  classical
  obtain ⟨hfDiff, hf0, hfD0⟩ := (spatialHolderHalf_one_iff f).mp hf
  have hfDper : SpatiallyPeriodic (fderiv ℝ f) := by
    intro n x
    rw [← fderiv_comp_add_right]
    exact congrArg (fun g : Vec3 → E => fderiv ℝ g x) (funext (hfper n))
  -- descend `f` and its derivative to the torus
  let u := (exists_halfHolder_of_spatialHolderHalf_zero hfper hf0).choose
  let du := (exists_halfHolder_of_spatialHolderHalf_zero hfDper hfD0).choose
  have hu : (∀ x, HalfHolder.eval (toUnitTorus x) u = f x) ∧
      ‖u‖ ≤ Real.sqrt 2 * spatialHolderHalfNorm 0 f :=
    (exists_halfHolder_of_spatialHolderHalf_zero hfper hf0).choose_spec
  have hdu : (∀ x, HalfHolder.eval (toUnitTorus x) du = fderiv ℝ f x) ∧
      ‖du‖ ≤ Real.sqrt 2 * spatialHolderHalfNorm 0 (fderiv ℝ f) :=
    (exists_halfHolder_of_spatialHolderHalf_zero hfDper hfD0).choose_spec
  let g := fun x => HalfHolder.eval (toUnitTorus x) (P u)
  let D := fun x => HalfHolder.eval (toUnitTorus x) (torusHalfHolderProjectedDerivative P du)
  have hgProj : halfHolderProjectionLift P f = g := by
    unfold halfHolderProjectionLift
    rw [dite_eq_left (show SpatiallyPeriodic f ∧ SpatialHolderHalf 0 f from ⟨hfper, hf0⟩)]
  rw [hgProj]
  have hg0 := spatialHolderHalf_zero_of_halfHolder (P u)
  have hD0 := spatialHolderHalf_zero_of_halfHolder (torusHalfHolderProjectedDerivative P du)
  -- along every line, the derivative of the projected field is `P` applied to the directional
  -- derivative of `f`
  have hline (x v : Vec3) (t : ℝ) :
      HasDerivAt (fun s : ℝ => g (x + s • v)) (D (x + t • v) v) t := by
    have hin (a : CTorus) (r : ℝ) : HasDerivAt
        (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) u)
        (HalfHolder.eval (a + toUnitTorus (r • v)) (torusHalfHolderDirection v du)) r := by
      obtain ⟨y, rfl⟩ := toUnitTorus_surjective a
      simp only [← toUnitTorus_add, hu.1, eval_torusHalfHolderDirection, hdu.1]
      have hw : HasDerivAt (fun s : ℝ => y + s • v) v r := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add y
      exact ((hfDiff.differentiable one_ne_zero (y + r • v)).hasFDerivAt).comp_hasDerivAt r hw
    have hout := hP v u (torusHalfHolderDirection v du) hin (toUnitTorus x) t
    simpa only [g, D, toUnitTorus_add, eval_torusHalfHolderProjectedDerivative] using hout
  -- so the projected field is differentiable, with the continuous derivative `D`
  have hDiff (x : Vec3) : HasFDerivAt g (D x) x :=
    hasFDerivAt_of_continuous_lineDerivatives ((spatialHolderHalf_zero_iff D).1 hD0.1).1 hline x
  have hDeq : fderiv ℝ g = D := funext fun x => (hDiff x).fderiv
  have hCg : ContDiff ℝ 1 g := contDiff_one_iff_fderiv.mpr
    ⟨fun x => (hDiff x).differentiableAt, by rw [hDeq]; exact ((spatialHolderHalf_zero_iff D).1 hD0.1).1⟩
  constructor
  · apply (spatialHolderHalf_one_iff g).2
    exact ⟨hCg, hg0.1, hDeq.symm ▸ hD0.1⟩
  -- the norm at the order one is the sum of the norms at the order zero of the field and of its
  -- derivative
  · rw [spatialHolderHalfNorm_one_eq, spatialHolderHalfNorm_one_eq, hDeq, mul_add]
    apply add_le_add
    · calc
        _ ≤ 2 * ‖P u‖ := hg0.2
        _ ≤ 2 * (‖P‖ * (Real.sqrt 2 * spatialHolderHalfNorm 0 f)) :=
          mul_le_mul_of_nonneg_left ((P.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left hu.2 (norm_nonneg P))) (by norm_num)
        _ = _ := by ring
    · calc
        _ ≤ 2 * ‖torusHalfHolderProjectedDerivative P du‖ := hD0.2
        _ ≤ 2 * (‖P‖ * (Real.sqrt 2 * spatialHolderHalfNorm 0 (fderiv ℝ f))) :=
          mul_le_mul_of_nonneg_left ((norm_torusHalfHolderProjectedDerivative_le P du).trans
            (mul_le_mul_of_nonneg_left hdu.2 (norm_nonneg P))) (by norm_num)
        _ = _ := by ring

end

end TorusEuler

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)

/-- The actual periodic Leray projection commutes with differentiation along torus lines. -/
theorem endpointStrongSpatialLeray_preserves_torusDirectionalDerivative
    (v : Vec3) (f df : HalfHolder Labels Vec3)
    (hf : ∀ (a : Labels) (t : ℝ), HasDerivAt
      (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) f)
      (HalfHolder.eval (a + toUnitTorus (t • v)) df) t) :
    ∀ (a : Labels) (t : ℝ), HasDerivAt
      (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) (endpointStrongSpatialLeray f))
      (HalfHolder.eval (a + toUnitTorus (t • v)) (endpointStrongSpatialLeray df)) t :=
  freezingProjection_preserves_torusDirectionalDerivative endpointStrongSpatialLeray periodicRealLeray
    endpointStrongSpatialLeray_agrees_L2 v
    (fun h f => endpointStrongSpatialLeray_torusTranslate (toUnitTorus (h • v)) f) f df hf

/-- The actual half-Hölder Leray projection, expressed as a map on periodic Euclidean lifts: for a
periodic vector field `f` of class `C^{0,1/2}` on `ℝ³`, `periodicLerayHolderLift f` is the lift of
the Leray projection `endpointStrongSpatialLeray` of the function on the torus with lift `f`; for
every other function it is zero. This is the operator `ℙ` of formula (5.58) of the paper as the
library uses it. The residual of a truncated stage and the momentum of the limit solution are
written with it. -/
def periodicLerayHolderLift : (Vec3 → Vec3) → (Vec3 → Vec3) :=
  halfHolderProjectionLift endpointStrongSpatialLeray

/-- On the lift of a torus half-Hölder field, the projection is its actual torus Leray projection. -/
theorem periodicLerayHolderLift_pullback (u : HalfHolder Labels Vec3) :
    periodicLerayHolderLift (fun x => HalfHolder.eval (toUnitTorus x) u) =
      fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray u) := by
  classical
  let f := fun x => HalfHolder.eval (toUnitTorus x) u
  have hf : SpatiallyPeriodic f := by
    intro n _
    exact congrArg (fun a => HalfHolder.eval a u) ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  have hf0 := (spatialHolderHalf_zero_of_halfHolder u).1
  let h := exists_halfHolder_of_spatialHolderHalf_zero hf hf0
  have hs : h.choose = u := by
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    exact h.choose_spec.1 x
  unfold periodicLerayHolderLift halfHolderProjectionLift
  rw [dite_eq_left (show SpatiallyPeriodic f ∧ SpatialHolderHalf 0 f from ⟨hf, hf0⟩)]
  exact congrArg (fun w => fun x => HalfHolder.eval (toUnitTorus x) (endpointStrongSpatialLeray w)) hs

/-- The actual periodic Leray lift is additive on its spatial half-Hölder domain. -/
theorem periodicLerayHolderLift_add {f g : Vec3 → Vec3}
    (hfper : SpatiallyPeriodic f) (hgper : SpatiallyPeriodic g)
    (hf : SpatialHolderHalf 0 f) (hg : SpatialHolderHalf 0 g) :
    periodicLerayHolderLift (f + g) = periodicLerayHolderLift f + periodicLerayHolderLift g := by
  obtain ⟨u, hu, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hfper hf
  obtain ⟨v, hv, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hgper hg
  have huv (x : Vec3) : HalfHolder.eval (toUnitTorus x) (u + v) = (f + g) x := by rw [map_add, hu, hv]; rfl
  rw [← funext huv, ← funext hu, ← funext hv, periodicLerayHolderLift_pullback,
    periodicLerayHolderLift_pullback, periodicLerayHolderLift_pullback, map_add]
  funext x
  exact (HalfHolder.eval (toUnitTorus x)).map_add _ _

/-- The periodic Leray Hölder bound used in the estimate of (5.58): for every periodic vector field
`f` on `ℝ³` of class `C^{1,1/2}`, the field `periodicLerayHolderLift f` is of class `C^{1,1/2}` and
its norm is at most `2√2 ‖endpointStrongSpatialLeray‖ ‖f‖_{C^{1,1/2}}`, with the operator norm of
the Leray projection on `C^{0,1/2}` of the torus. This is the boundedness of `ℙ` that the proof of
Proposition 5.11 of the paper uses for the residual in `C^{1,1/2}`.
`Euler.Torus.Induction.TruncatedChildStage` inserts it into
`truncatedEulerProjectedResidual_holder_bound`. It is
`spatialHolderHalf_one_halfHolderProjectionLift` for the Leray projection, which commutes with
derivatives along lines. -/
theorem periodicLerayHolderLift_holder_one (f : Vec3 → Vec3) (hfper : SpatiallyPeriodic f)
    (hf : SpatialHolderHalf 1 f) : SpatialHolderHalf 1 (periodicLerayHolderLift f) ∧
      spatialHolderHalfNorm 1 (periodicLerayHolderLift f) ≤
        (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) * spatialHolderHalfNorm 1 f :=
  spatialHolderHalf_one_halfHolderProjectionLift endpointStrongSpatialLeray
    endpointStrongSpatialLeray_preserves_torusDirectionalDerivative hfper hf

end

end TorusEuler
