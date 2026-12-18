/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PeriodicLerayHigherJets.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Fourier.PeriodicLerayHolderLift

/-!
# The Leray projection on periodic fields of class `C^{m,1/2}`, for every order

A bounded operator `P` on the Hölder space `C^{0,1/2}` of the torus that commutes with derivatives
along lines acts on periodic fields of class `C^{m,1/2}` with norm at most `2√2 ‖P‖`, for every `m`.
`TorusEuler.spatialHolderHalf_periodicLerayHolderLift` is the case of the Leray projection:
`‖ℙf‖_{C^{m,1/2}} ≤ 2√2 ‖ℙ‖ ‖f‖_{C^{m,1/2}}` for every periodic vector field `f` of class
`C^{m,1/2}`. The general statement is `TorusEuler.spatialHolderHalf_halfHolderProjectionLift`, an
induction on `m` in which `P` acts on the columns of `Df`.
`Euler.Torus.Limit.PeriodicEulerMomentumJets` and `Euler.Torus.Paper.AppendixAInverse` use the Leray
case.

## Motivation

Does the bound of the periodic Leray projection in `C^{1,1/2}` extend to every class `C^{m,1/2}`
with the same constant? The paper uses that `ℙ` is bounded on `C^{0,1/2}` and commutes with
derivatives: in Proposition 5.11 for the residual, in the limit of Section 8 for the time derivative
of the velocity at every spatial order, and in the higher-order statement of Lemma A.2 for the
projections of the endpoint problem. This module iterates the estimate for directional derivatives
of the periodic half-Hölder Leray lift and proves the bound at every order.

## The idea

Let `P` be a bounded operator on the functions of class `C^{0,1/2}` on the torus that commutes with
differentiation along lines. Then the derivative of `Pf` is obtained by applying `P` to each column
of `Df`. This column-wise operator acts on fields with values in linear maps. Its norm is at most
the norm of `P`, and it again commutes with differentiation along lines. A field is of class
`C^{m+1,1/2}` exactly when it is of class `C^{0,1/2}` and its derivative is of class `C^{m,1/2}`,
and the norm is the sum of the two norms. An induction on `m`, over all spaces of values at once,
gives the bound `2√2 ‖P‖` at every order.

## Main results

* **definition** `TorusEuler.CommutesTorusLineDerivatives`: the property of an operator `P` on the
  Hölder space of the torus that `P df` is the derivative of `P f` along the lines of a direction
  whenever `df` is the derivative of `f` along these lines.
* **definition** `TorusEuler.torusHalfHolderDerivativeOperator`: the operator on fields of linear
  maps that applies `P` to each column. Its norm is at most `‖P‖`
  (`TorusEuler.norm_torusHalfHolderDerivativeOperator_le`).
* **lemma** `TorusEuler.CommutesTorusLineDerivatives.derivativeOperator`: if `P` commutes with
  derivatives along lines, so does the column-wise operator.
* **lemma** `TorusEuler.fderiv_halfHolderProjectionLift`: for such a `P` and a periodic field `f` of
  class `C^{1,1/2}`, the derivative of `Pf` is the column-wise operator applied to `Df`.
* **lemma** `TorusEuler.spatialHolderHalf_succ_iff`: a field is of class `C^{m+1,1/2}` exactly when
  it is differentiable, of class `C^{0,1/2}`, and its derivative is of class `C^{m,1/2}`.
* **lemma** `TorusEuler.spatialHolderHalf_halfHolderProjectionLift`: for every `m`, every bounded
  `P` that commutes with derivatives along lines and every periodic field `f` of class `C^{m,1/2}`,
  `Pf` is of class `C^{m,1/2}` with norm at most `2√2 ‖P‖ ‖f‖_{C^{m,1/2}}`.
* **lemma** `TorusEuler.spatialHolderHalf_periodicLerayHolderLift`: for every `m` and every periodic
  vector field `f` of class `C^{m,1/2}`, `‖ℙf‖_{C^{m,1/2}} ≤ 2√2 ‖ℙ‖ ‖f‖_{C^{m,1/2}}`.
* **lemma** `TorusEuler.spatiallyPeriodic_periodicLerayHolderLift`: `ℙf` is periodic, for every
  function `f`.

## Relations

The module builds on `Euler.Torus.Fourier.PeriodicLerayHolderLift`: `halfHolderProjectionLift`, the
case of the order one `spatialHolderHalf_one_halfHolderProjectionLift`,
`hasFDerivAt_of_continuous_lineDerivatives`, `norm_torusHalfHolderProjectedDerivative_le`, and
`endpointStrongSpatialLeray_preserves_torusDirectionalDerivative` for the Leray projection.
`spatialHolderHalf_periodicLerayHolderLift` strengthens `periodicLerayHolderLift_holder_one`, which
is its case `m = 1`. `Euler.Torus.Limit.PeriodicEulerMomentumJets` uses it for the momentum of the
limit solution at every spatial order, and `Euler.Torus.Paper.AppendixAInverse` for Appendix A.
`Euler.Torus.Paper.AppendixAFreezingBounded` and `Euler.Torus.Paper.AppendixAFreezingHolder` use
`spatialHolderHalf_halfHolderProjectionLift` for the projections of Lemma A.2 at higher orders.

## What stays open

The constant contains the operator norm of the projection on `C^{0,1/2}` of the torus, which is not
computed. That an operator commutes with derivatives along lines is a hypothesis of the general
statement. For the Leray projection it is proved in `Euler.Torus.Fourier.PeriodicLerayHolderLift`;
for another operator it has to be supplied.
-/

@[expose] public section

open Set UnitAddTorus
open scoped ContDiff

namespace TorusEuler

noncomputable section

universe u

/-- A torus operator projects a derivative field by acting on its spatial directions: for a bounded
operator `P` on `HalfHolder` of the torus with values in `E`, this is the bounded operator on fields
of linear maps from `ℝ³` to `E` that applies `P` to each of the three columns. The derivative of a
projected field is this operator applied to the derivative of the field
(`fderiv_halfHolderProjectionLift`), which makes the induction on the order possible. -/
def torusHalfHolderDerivativeOperator {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) :
    HalfHolder CTorus (Vec3 →L[ℝ] E) →L[ℝ] HalfHolder CTorus (Vec3 →L[ℝ] E) :=
  ∑ i : Fin 3, (HalfHolder.map (X := CTorus)
    (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec3 E (EuclideanSpace.proj i))).comp
    (P.comp (HalfHolder.map (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1))))

/-- The column-wise operator applied to a field `H` is `torusHalfHolderProjectedDerivative P H`. -/
@[simp]
theorem torusHalfHolderDerivativeOperator_apply {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
    (H : HalfHolder CTorus (Vec3 →L[ℝ] E)) :
    torusHalfHolderDerivativeOperator P H = torusHalfHolderProjectedDerivative P H := by
  simp [torusHalfHolderDerivativeOperator, torusHalfHolderProjectedDerivative, torusHalfHolderDirection]

/-- Directionwise extension costs no additional operator-norm constant. -/
theorem norm_torusHalfHolderDerivativeOperator_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) :
    ‖torusHalfHolderDerivativeOperator P‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ P.opNorm_nonneg
  intro H
  rw [torusHalfHolderDerivativeOperator_apply]
  exact norm_torusHalfHolderProjectedDerivative_le P H

/-- The directional differentiation property on actual torus lines: an operator `P` on `HalfHolder`
of the torus has it when, for every direction `v` and all `f`, `df` such that `df` is the derivative
of `f` along every line `t ↦ a + t v` of the torus, `P df` is the derivative of `P f` along these
lines. The Leray projection has this property
(`endpointStrongSpatialLeray_preserves_torusDirectionalDerivative`). It is the hypothesis of the
bounds at every order. -/
def CommutesTorusLineDerivatives {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) : Prop :=
  ∀ (v : Vec3) (f df : HalfHolder CTorus E),
    (∀ (a : CTorus) (t : ℝ), HasDerivAt
      (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) f)
      (HalfHolder.eval (a + toUnitTorus (t • v)) df) t) →
    ∀ (a : CTorus) (t : ℝ), HasDerivAt
      (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) (P f))
      (HalfHolder.eval (a + toUnitTorus (t • v)) (P df)) t

/-- The directionwise extension still commutes with actual differentiation along torus lines: if `P`
commutes with derivatives along lines, so does `torusHalfHolderDerivativeOperator P`. The induction
of `spatialHolderHalf_halfHolderProjectionLift` applies its hypothesis to this operator. The proof
differentiates each column. -/
theorem CommutesTorusLineDerivatives.derivativeOperator {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E}
    (hP : CommutesTorusLineDerivatives P) :
    CommutesTorusLineDerivatives (torusHalfHolderDerivativeOperator P) := by
  intro v f df hline a t
  let e (i : Fin 3) := EuclideanSpace.single i (1 : ℝ)
  let L (i : Fin 3) := ContinuousLinearMap.smulRightL ℝ ℝ ℝ Vec3 E (EuclideanSpace.proj i)
  have hin (i : Fin 3) (b : CTorus) (r : ℝ) : HasDerivAt
      (fun s : ℝ => HalfHolder.eval (b + toUnitTorus (s • v)) (torusHalfHolderDirection (e i) f))
      (HalfHolder.eval (b + toUnitTorus (r • v)) (torusHalfHolderDirection (e i) df)) r := by
    exact ((ContinuousLinearMap.apply ℝ E (e i)).hasFDerivAt).comp_hasDerivAt r (hline b r)
  have hterm (i : Fin 3) : HasDerivAt
      (fun s : ℝ => L i (HalfHolder.eval (a + toUnitTorus (s • v))
        (P (torusHalfHolderDirection (e i) f))))
      (L i (HalfHolder.eval (a + toUnitTorus (t • v))
        (P (torusHalfHolderDirection (e i) df)))) t :=
    (L i).hasFDerivAt.comp_hasDerivAt t
      (hP v (torusHalfHolderDirection (e i) f) (torusHalfHolderDirection (e i) df) (hin i) a t)
  simpa only [torusHalfHolderDerivativeOperator_apply, torusHalfHolderProjectedDerivative, map_sum,
    HalfHolder.eval_map, e, L] using
    (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hterm i))

/-- The lifted order-zero projection determines the same torus representative pointwise. -/
theorem halfHolderProjectionLift_eq_of_descent {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) {f : Vec3 → E}
    (hper : SpatiallyPeriodic f) (hf : SpatialHolderHalf 0 f)
    (w : HalfHolder CTorus E) (hw : ∀ x, HalfHolder.eval (toUnitTorus x) w = f x) :
    halfHolderProjectionLift P f = fun x => HalfHolder.eval (toUnitTorus x) (P w) := by
  classical
  let h := exists_halfHolder_of_spatialHolderHalf_zero hper hf
  have heq : h.choose = w := by
    apply HalfHolder.ext
    intro a
    obtain ⟨x, rfl⟩ := toUnitTorus_surjective a
    exact (h.choose_spec.1 x).trans (hw x).symm
  unfold halfHolderProjectionLift
  rw [dite_eq_left (show SpatiallyPeriodic f ∧ SpatialHolderHalf 0 f from ⟨hper, hf⟩)]
  exact congrArg (fun z => fun x => HalfHolder.eval (toUnitTorus x) (P z)) heq

/-- Differentiating the lift commutes with projecting its actual derivative field: for an operator
`P` that commutes with derivatives along lines and a periodic field `f` of class `C^{1,1/2}`, the
derivative of `halfHolderProjectionLift P f` is `halfHolderProjectionLift
(torusHalfHolderDerivativeOperator P) (fderiv ℝ f)`. This is the statement that `P` commutes with
the derivative, in the form that the induction on the order uses. The proof computes the derivatives
along lines and applies `hasFDerivAt_of_continuous_lineDerivatives`. -/
theorem fderiv_halfHolderProjectionLift {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) (hP : CommutesTorusLineDerivatives P)
    {f : Vec3 → E} (hper : SpatiallyPeriodic f) (hf : SpatialHolderHalf 1 f) :
    fderiv ℝ (halfHolderProjectionLift P f) =
      halfHolderProjectionLift (torusHalfHolderDerivativeOperator P) (fderiv ℝ f) := by
  obtain ⟨hfDiff, hf0, hfD0⟩ := (spatialHolderHalf_one_iff f).mp hf
  have hperD := fderiv_is_periodic hper
  obtain ⟨q, hq, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hper hf0
  obtain ⟨dq, hdq, _⟩ := exists_halfHolder_of_spatialHolderHalf_zero hperD hfD0
  rw [halfHolderProjectionLift_eq_of_descent P hper hf0 q hq,
    halfHolderProjectionLift_eq_of_descent (torusHalfHolderDerivativeOperator P) hperD hfD0 dq hdq]
  let g := fun x => HalfHolder.eval (toUnitTorus x) (P q)
  let D := fun x => HalfHolder.eval (toUnitTorus x) (torusHalfHolderDerivativeOperator P dq)
  have hD0 := spatialHolderHalf_zero_of_halfHolder (torusHalfHolderDerivativeOperator P dq)
  have hline (x v : Vec3) (t : ℝ) :
      HasDerivAt (fun s : ℝ => g (x + s • v)) (D (x + t • v) v) t := by
    have hin (a : CTorus) (r : ℝ) : HasDerivAt
        (fun s : ℝ => HalfHolder.eval (a + toUnitTorus (s • v)) q)
        (HalfHolder.eval (a + toUnitTorus (r • v)) (torusHalfHolderDirection v dq)) r := by
      obtain ⟨y, rfl⟩ := toUnitTorus_surjective a
      simp only [← toUnitTorus_add, hq, eval_torusHalfHolderDirection, hdq]
      have hw : HasDerivAt (fun s : ℝ => y + s • v) v r := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const v).const_add y
      exact ((hfDiff.differentiable one_ne_zero (y + r • v)).hasFDerivAt).comp_hasDerivAt r hw
    have hout := hP v q (torusHalfHolderDirection v dq) hin (toUnitTorus x) t
    simpa only [g, D, toUnitTorus_add, torusHalfHolderDerivativeOperator_apply,
      eval_torusHalfHolderProjectedDerivative] using hout
  funext x
  exact (hasFDerivAt_of_continuous_lineDerivatives
    ((spatialHolderHalf_zero_iff D).1 hD0.1).1 hline x).fderiv


section Order

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem holderJet_succ_sup_eq (f : Vec3 → E) (j : ℕ) :
    (fun x => ‖iteratedFDeriv ℝ j (fderiv ℝ f) x‖) =
      fun x => ‖iteratedFDeriv ℝ (j + 1) f x‖ :=
  funext fun _ => norm_iteratedFDeriv_fderiv

private theorem holderJet_succ_quotient_eq (f : Vec3 → E) (j : ℕ) :
    spatialHolderHalfQuotient (iteratedFDeriv ℝ j (fderiv ℝ f)) =
      spatialHolderHalfQuotient (iteratedFDeriv ℝ (j + 1) f) := by
  funext p
  unfold spatialHolderHalfQuotient
  let c := (continuousMultilinearCurryRightEquiv' ℝ j Vec3 E).symm
  rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
  change _ = ‖c (iteratedFDeriv ℝ j (fderiv ℝ f) (p.1 + p.2)) -
    c (iteratedFDeriv ℝ j (fderiv ℝ f) p.1)‖ / Real.sqrt ‖p.2‖
  rw [← c.map_sub, c.norm_map]

/-- Higher-order lift regularity splits into order zero and one fewer derivative of the gradient: a
field `f` is of class `C^{m+1,1/2}` exactly when it is differentiable, of class `C^{0,1/2}`, and its
derivative is of class `C^{m,1/2}`. With `spatialHolderHalfNorm_succ_eq` for the norms, this is the
step of an induction on the order of a Hölder class. -/
theorem spatialHolderHalf_succ_iff (m : ℕ) (f : Vec3 → E) :
    SpatialHolderHalf (m + 1) f ↔ Differentiable ℝ f ∧
      SpatialHolderHalf 0 f ∧ SpatialHolderHalf m (fderiv ℝ f) := by
  have hc : ContDiff ℝ (↑(m + 1 : ℕ)) f ↔
      Differentiable ℝ f ∧ ContDiff ℝ m (fderiv ℝ f) := by
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    simp
  rw [SpatialHolderHalf, hc]
  constructor
  · rintro ⟨⟨h, hD⟩, hj⟩
    refine ⟨h, ⟨contDiff_zero.mpr h.continuous, fun j hk => ?_⟩, ⟨hD, fun j hk => ?_⟩⟩
    · exact hj j (hk.trans (Nat.zero_le _))
    · rw [holderJet_succ_sup_eq, holderJet_succ_quotient_eq]
      exact hj (j + 1) (Nat.succ_le_succ hk)
  · rintro ⟨h, h0, hD⟩
    refine ⟨⟨h, hD.1⟩, fun j hj => ?_⟩
    cases j with
    | zero => exact h0.2 0 le_rfl
    | succ j =>
      rw [← holderJet_succ_sup_eq, ← holderJet_succ_quotient_eq]
      exact hD.2 j (Nat.le_of_succ_le_succ hj)

/-- The higher-order norm splits into the order-zero norm and the norm of the derivative. -/
theorem spatialHolderHalfNorm_succ_eq (m : ℕ) (f : Vec3 → E) :
    spatialHolderHalfNorm (m + 1) f = spatialHolderHalfNorm 0 f + spatialHolderHalfNorm m (fderiv ℝ f) := by
  unfold spatialHolderHalfNorm
  rw [Finset.sum_range_succ', add_comm]
  simp only [Nat.zero_add, Finset.sum_range_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold spatialSupNorm spatialHolderHalfSeminorm
  rw [holderJet_succ_sup_eq, holderJet_succ_quotient_eq]

/-- The lift of an order-zero torus operator is periodic. -/
theorem spatiallyPeriodic_halfHolderProjectionLift
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) (f : Vec3 → E) :
    SpatiallyPeriodic (halfHolderProjectionLift P f) := by
  classical
  unfold halfHolderProjectionLift
  split
  · intro n x
    exact congrArg _ ((toUnitTorus_eq_iff _ _).mpr ⟨n, rfl⟩)
  · exact fun _ _ => rfl

private theorem halfHolderProjectionLift_orderZero
    (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E) {f : Vec3 → E}
    (hper : SpatiallyPeriodic f) (hf : SpatialHolderHalf 0 f) :
    SpatialHolderHalf 0 (halfHolderProjectionLift P f) ∧
      spatialHolderHalfNorm 0 (halfHolderProjectionLift P f) ≤
        (2 * Real.sqrt 2 * ‖P‖) * spatialHolderHalfNorm 0 f := by
  obtain ⟨u, hu, hNu⟩ := exists_halfHolder_of_spatialHolderHalf_zero hper hf
  rw [halfHolderProjectionLift_eq_of_descent P hper hf u hu]
  have h := spatialHolderHalf_zero_of_halfHolder (P u)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    _ ≤ 2 * (‖P‖ * (Real.sqrt 2 * spatialHolderHalfNorm 0 f)) :=
      mul_le_mul_of_nonneg_left ((P.le_opNorm u).trans (mul_le_mul_of_nonneg_left hNu (norm_nonneg P)))
        (by norm_num)
    _ = _ := by ring

/-- The finite spatial half-Hölder norm is nonnegative on its domain. -/
theorem nonneg_spatialHolderHalfNorm (m : ℕ) (f : Vec3 → E) (hf : SpatialHolderHalf m f) :
    0 ≤ spatialHolderHalfNorm m f := by
  unfold spatialHolderHalfNorm
  apply Finset.sum_nonneg
  intro j hj
  have h := hf.2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  refine add_nonneg ((norm_nonneg _).trans (norm_le_spatialSupNorm h.1 0)) ?_
  have hp := le_ciSup h.2 ((0 : Vec3), (0 : Vec3))
  rw [show spatialHolderHalfQuotient (iteratedFDeriv ℝ j f) (0, 0) = 0 by
    simp [spatialHolderHalfQuotient]] at hp
  exact hp

end Order

/-- Every Hölder jet is bounded by the same operator-norm coefficient: for every order `m`, every
real normed space `E`, every bounded operator `P` on `HalfHolder` of the torus that commutes with
derivatives along lines, and every periodic field `f` of class `C^{m,1/2}`, the field
`halfHolderProjectionLift P f` is of class `C^{m,1/2}` with norm at most `2√2 ‖P‖ ‖f‖_{C^{m,1/2}}`.
`Euler.Torus.Paper.AppendixAFreezingHolder` uses it for the projections of Lemma A.2 of the paper at
higher orders. The proof is an induction on `m` over all `E`: the derivative of the projected field
is the column-wise operator applied to `Df`, and that operator has norm at most `‖P‖`. -/
theorem spatialHolderHalf_halfHolderProjectionLift (m : ℕ) :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E],
    ∀ (P : HalfHolder CTorus E →L[ℝ] HalfHolder CTorus E)
      (_ : CommutesTorusLineDerivatives P) {f : Vec3 → E}
      (_ : SpatiallyPeriodic f) (_ : SpatialHolderHalf m f),
      SpatialHolderHalf m (halfHolderProjectionLift P f) ∧
        spatialHolderHalfNorm m (halfHolderProjectionLift P f) ≤
          (2 * Real.sqrt 2 * ‖P‖) * spatialHolderHalfNorm m f := by
  induction m with
  | zero =>
    intro E _ _ P _ _ hfper hf
    exact halfHolderProjectionLift_orderZero P hfper hf
  | succ m ih =>
    intro E _ _ P hP f hfper hf
    obtain ⟨_, hf0, hfD⟩ := (spatialHolderHalf_succ_iff m f).mp hf
    have hf1 : SpatialHolderHalf 1 f := by
      refine ⟨hf.1.of_le ?_, fun j hj => hf.2 j (hj.trans (Nat.succ_le_succ (Nat.zero_le _)))⟩
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
    have hG0 := halfHolderProjectionLift_orderZero P hfper hf0
    have hG1 := spatialHolderHalf_one_halfHolderProjectionLift P hP hfper hf1
    have hDer := fderiv_halfHolderProjectionLift P hP hfper hf1
    have hD := ih (torusHalfHolderDerivativeOperator P) hP.derivativeOperator
      (fderiv_is_periodic hfper) hfD
    constructor
    · exact (spatialHolderHalf_succ_iff m _).mpr
        ⟨hG1.1.1.differentiable one_ne_zero, hG0.1, hDer.symm ▸ hD.1⟩
    · rw [spatialHolderHalfNorm_succ_eq, spatialHolderHalfNorm_succ_eq, hDer, mul_add]
      apply add_le_add hG0.2
      exact hD.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (norm_torusHalfHolderDerivativeOperator_le P) (by positivity))
        (nonneg_spatialHolderHalfNorm m (fderiv ℝ f) hfD))


/-- The actual periodic Leray projection preserves every spatial half-Hölder order: for every `m`
and every periodic vector field `f` on `ℝ³` of class `C^{m,1/2}`, the field
`periodicLerayHolderLift f` is of class `C^{m,1/2}` and its norm is at most
`2√2 ‖endpointStrongSpatialLeray‖ ‖f‖_{C^{m,1/2}}`. The case `m = 1` is
`periodicLerayHolderLift_holder_one`. `Euler.Torus.Limit.PeriodicEulerMomentumJets` uses it to bound
the projected momentum at every spatial order. It is `spatialHolderHalf_halfHolderProjectionLift`
for the Leray projection. -/
theorem spatialHolderHalf_periodicLerayHolderLift {m : ℕ} {f : Vec3 → Vec3}
    (hfper : SpatiallyPeriodic f) (hf : SpatialHolderHalf m f) :
    SpatialHolderHalf m (periodicLerayHolderLift f) ∧
      spatialHolderHalfNorm m (periodicLerayHolderLift f) ≤
        (2 * Real.sqrt 2 * ‖endpointStrongSpatialLeray‖) * spatialHolderHalfNorm m f :=
  spatialHolderHalf_halfHolderProjectionLift m endpointStrongSpatialLeray
    endpointStrongSpatialLeray_preserves_torusDirectionalDerivative hfper hf

/-- The actual Leray lift is spatially periodic, for every function `f`: on a periodic field of
class `C^{0,1/2}` it is the lift of a function on the torus, and on any other function it is
zero. -/
theorem spatiallyPeriodic_periodicLerayHolderLift (f : Vec3 → Vec3) :
    SpatiallyPeriodic (periodicLerayHolderLift f) :=
  spatiallyPeriodic_halfHolderProjectionLift endpointStrongSpatialLeray f

end

end TorusEuler
