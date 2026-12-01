/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointConcreteSpatialBootstrap.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteProjection
public import Euler.Torus.Endpoint.SpatialDerivativeHierarchy

/-!
# Spatial derivatives of the solutions of the two projected equations

A half-Hölder solution `v = P v` of a projected equation `P (B v) = f` on the torus has the spatial
derivatives that `B` and `f` have. `TorusEuler.endpointStrongSpatialLeray_allSpatialDerivatives`
proves it up to an order `N`, with bounds, for the Leray projection `P` on fields with values in
`ℝ³`, when `B` is coercive and `w ↦ P (B w)` is invertible on the fields fixed by `P`.
`TorusEuler.endpointStrongMixedLeray_allSpatialDerivatives` is the same for fields with values in
paths in time, and `Euler.Torus.Paper.AppendixAFreezing` uses both.

## Motivation

The last assertion of Lemma A.2 of the paper (Appendix A) says that for a coefficient `B` of class
`C^{k,1/2}` the operator `v ↦ R (B v)` is also an isomorphism of `R C^{k,1/2}`. Its proof
differentiates the equation: derivatives in the label commute with `R`, so
`R (B ∂^ν v) = ∂^ν (R (B v)) - R ([∂^ν, B] v)`, and the commutator contains only lower derivatives
of `v`. Does a solution of `R (B v) = f` have the derivatives that `B` and `f` have, and how large
are they? This module answers for the two Leray projections of the library, the one on fields
with values in `ℝ³` and the one on fields with values in paths in time. The step gives the
smoothness assertions of Theorem A.1 and Theorem 4.2 and the derivative bounds for the mean
corrections.

## The idea

A derivative is named by a word, a finite list of indices; the index `i` stands for a direction
`u i`, and prepending `i` to a word means one more derivative in that direction. The general
theorem, for an abstract projection, asks three things of the projection: it commutes with the
translations of the torus, so that difference quotients of a projected field are projected; it
does not increase the `L²` norm; and it is symmetric for the `L²` pairing with the fields it
fixes. For the two Leray projections the first follows from their action on Fourier
coefficients, and the other two from their agreement with orthogonal projections of `L²`.

Differentiating `R (B v) = f` along a word `t` gives `R (B w_t) = f_t - R (Σ B_p w_q)`, where
`w_t` is the derivative of `v` along `t` and the sum runs over the ways to put a nonempty part
`p` of the derivatives on the coefficient and the rest `q` on the solution. Applying the inverse
`S⁻¹` of the equation of order zero gives
`‖w_t‖ ≤ ‖S⁻¹‖ (‖f_t‖ + ‖R‖ Σ 2 ‖B_p‖ ‖w_q‖)`. So each order costs the same inverse once, and
the right side contains only derivatives of `v` of lower order.

## Main results

* **lemma** `TorusEuler.endpointStrongSpatialLeray_allSpatialDerivatives`: let `B t` and `f t` be
  half-Hölder coefficients and right sides indexed by words such that, for words of length less
  than `N`, `B (i :: t)` and `f (i :: t)` are the derivatives of `B t` and `f t` in the direction
  `u i` at every point. Let `v = P v` solve `P (B [] v) = f []`, let the compression of `B []`
  have an inverse `S⁻¹`, and let `B []` be coercive with a constant `μ > 0` on the values of
  fields fixed by `P`. Then there are fields `w t` with `w [] = v`, fixed by `P` for words of
  length at most `N`, each the derivative of the previous one, that solve
  `P (B [] (w t)) = f t - P (Σ B p (w q))` and obey the bound above.
* **lemma** `TorusEuler.endpointStrongMixedLeray_allSpatialDerivatives`: the same statement for
  `T > 0` and the path-valued projection `R = P Q`.
* **lemma** `TorusEuler.endpointStrongMixedLeray_torusTranslate`: the path-valued projection
  commutes with every translation of the torus.
* **lemma** `TorusEuler.endpointStrongSpatialLeray_haar_norm_le` and
  `TorusEuler.endpointStrongMixedLeray_haar_norm_le`: neither projection increases the `L²` norm
  of a half-Hölder field; the second for `T > 0`.

## Relations

The two main statements are `TorusEuler.endpointSpatialAllFiniteMixedDerivatives` together with
`TorusEuler.norm_endpointSpatialMixedDerivative_le_of_equation`
(`Euler.Torus.Endpoint.SpatialDerivativeHierarchy`), applied to the projections
`TorusEuler.endpointStrongSpatialLeray` and `TorusEuler.endpointStrongMixedLeray` with their
properties from `Euler.Torus.Endpoint.ConcreteProjection`.
`Euler.Torus.Endpoint.JointHaarRegularity` uses the path-valued statement for the label
derivatives of the label velocity of the mean correction.
`Euler.Torus.Paper.AppendixAFreezing` uses both for the higher-order part of Lemma A.2, and
`Euler.Torus.Terminal.MeanSpatialInverse` uses the spatial one for the auxiliary theorem.

## What stays open

The inverse `S⁻¹` of the compression, the coercivity of `B []` and the derivatives of `B` and `f`
are hypotheses; the inverse is provided by `Euler.Torus.Endpoint.ConcreteInverses`. The bound is
a recursion over the order and is not solved here: `Euler.Torus.Endpoint.MeanDerivativeLifting`
turns it into a bound with weights. The derivatives are derivatives along lines at every point
of the torus, and no norm of `C^{k,1/2}` appears; the statement of the paper in these spaces is
`TorusEuler.paperLemmaA2_spatial_holder_higher` in `Euler.Torus.Paper.AppendixAFreezingHolder`.
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder A Vec3
local notation "M" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "TimePaths(" T ")" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) T))
local notation "WT(" T ")" => HalfHolder A TimePaths(T)
local notation "MT(" T ")" => HalfHolder A (TimePaths(T) →L[ℝ] TimePaths(T))

/-- Imposing a zero time mean preserves commutation with spatial translations: the path-valued
projection `endpointStrongMixedLeray T` commutes with the translation of half-Hölder fields by
every point `b` of the torus. So difference quotients of a projected field are projected, which
is how the differentiated equations are obtained. It holds because the projection is a Fourier
multiplier: it acts on each Fourier coefficient by an operator that does not depend on the
field (`endpointStrongMixedLeray_complexCoefficient`). -/
theorem endpointStrongMixedLeray_torusTranslate (T : ℝ) (b : A) (z : WT(T)) :
    endpointStrongMixedLeray T (HalfHolder.torusTranslate b z) =
      HalfHolder.torusTranslate b (endpointStrongMixedLeray T z) :=
  let X := endpointL2Complexification (volume.restrict (Ioc 0 T))
  halfHolder_torusTranslate_commutes_of_complexFourierCoefficient X
    (endpointStrongMixedLeray T) (fun k => X.extendOperator (angularTimeLeray T (latticeVector k)))
    (endpointStrongMixedLeray_complexCoefficient T) b z

/-- The fixed-time strong projector contracts the Haar L² norm: for every half-Hölder field `z`
with values in `ℝ³`, the `L²` norm of its Leray projection is at most the `L²` norm of `z`. The
differentiation theorem asks for this bound, with the constant one. It holds because the class
of the projected field is an orthogonal projection of the class of `z`
(`endpointStrongSpatialLeray_agrees_L2`). -/
theorem endpointStrongSpatialLeray_haar_norm_le (z : W) :
    ‖freezingHaarEmbedding (endpointStrongSpatialLeray z)‖ ≤ ‖freezingHaarEmbedding z‖ := by
  change ‖endpointHalfHolderToL2 (endpointStrongSpatialLeray z)‖ ≤ ‖endpointHalfHolderToL2 z‖
  rw [endpointStrongSpatialLeray_agrees_L2]
  simpa only [one_mul] using
    periodicRealLeray.le_of_opNorm_le norm_periodicRealLeray_le (endpointHalfHolderToL2 z)

private theorem endpointMixedToJoint_norm_eq_freezingHaarEmbedding {T : ℝ} (z : WT(T)) :
    ‖endpointMixedToJoint T z‖ = ‖freezingHaarEmbedding z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [endpointMixedToJoint_norm_sq, norm_freezingHaarEmbedding_eq, Real.sq_sqrt]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- The combined spatial Leray and time-mean projector contracts the Haar L² norm: for `T > 0`
and every half-Hölder field `z` with values in the paths `L²((0, T]; ℝ³)`, the norm of the
projected field in `L²` of the torus with values in paths is at most that of `z`. The
differentiation theorem asks for this bound. It holds because in `L²` of time and label, which
has the same norm, the projection is orthogonal (`endpointStrongMixedLeray_agrees_L2`). -/
theorem endpointStrongMixedLeray_haar_norm_le {T : ℝ} (hT : 0 < T) (z : WT(T)) :
    ‖freezingHaarEmbedding (endpointStrongMixedLeray T z)‖ ≤ ‖freezingHaarEmbedding z‖ := by
  rw [← endpointMixedToJoint_norm_eq_freezingHaarEmbedding,
    ← endpointMixedToJoint_norm_eq_freezingHaarEmbedding, endpointStrongMixedLeray_agrees_L2 hT]
  let : CompleteSpace (endpointTorusSpace T) :=
    (isClosed_endpointTorusSpace T).completeSpace_coe
  exact (endpointTorusSpace T).norm_starProjection_apply_le (endpointMixedToJoint T z)

section Spatial

local notation "P" => endpointStrongSpatialLeray

set_option maxHeartbeats 800000 in
/-- Mixed spatial derivatives of every order through the data cutoff, with
the exact projected equations and the lower-order commutator bound. Here `P` is the Leray
projection on half-Hölder fields with values in `ℝ³`. The coefficients `B t` and the right sides
`f t` are indexed by words `t` of indices, and for words of length less than `N` the fields
`B (i :: t)` and `f (i :: t)` are the derivatives of `B t` and `f t` in the direction `u i`. Let
`v = P v` solve `P (B [] v) = f []`, let `S` be an equivalence that equals the compression
`w ↦ P (B [] w)` on the fields fixed by `P`, and let `B []` be coercive with a constant `μ > 0`
on the values of such fields. Then there is a family `w` with `w [] = v` such that, for words of
length at most `N`, `w t` is fixed by `P` and solves
`P (B [] (w t)) = f t - P (endpointMixedCorrection B w t)`, the Leibniz terms with at least one
derivative on the coefficient; `w (i :: t)` is the derivative of `w t` in the direction `u i`;
and `‖w t‖ ≤ ‖S⁻¹‖ (‖f t‖ + ‖P‖ Σ 2 ‖B p‖ ‖w q‖)` over the pairs `(p, q)` of the correction.
This is the higher-order step in the proof of Lemma A.2; `Euler.Torus.Paper.AppendixAFreezing`
and `Euler.Torus.Terminal.MeanSpatialInverse` use it. The proof applies
`endpointSpatialAllFiniteMixedDerivatives` to `P`, which commutes with translations, contracts
the `L²` norm and satisfies the pairing identity, and then
`norm_endpointSpatialMixedDerivative_le_of_equation`. -/
theorem endpointStrongSpatialLeray_allSpatialDerivatives {I : Type*}
    (B : List I → M) (f : List I → W) (v : W) (u : I → Vec3)
    (hv : P v = v) (heq : P ((B []).coefficientMul v) = f [])
    (S : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P)
    (hS : (S : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
      freezingCompression P (B []).coefficientMul endpointStrongSpatialLeray_idempotent)
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercive : ∀ (z : freezingFixedSpace P) a, μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
      ⟪HalfHolder.eval a (B []) (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ)
    (N : ℕ)
    (hB : ∀ (i : I) (t : List I), t.length < N →
      endpointTorusHasSpatialDerivative (u i) (B t) (B (i :: t)))
    (hf : ∀ (i : I) (t : List I), t.length < N →
      endpointTorusHasSpatialDerivative (u i) (f t) (f (i :: t))) :
    ∃ w : List I → W, w [] = v ∧ (∀ t : List I, t.length ≤ N → P (w t) = w t) ∧
      (∀ t : List I, t.length ≤ N →
        P ((B []).coefficientMul (w t)) = f t - P (endpointMixedCorrection B w t)) ∧
      (∀ (i : I) (t : List I), t.length < N →
        endpointTorusHasSpatialDerivative (u i) (w t) (w (i :: t))) ∧
      (∀ t : List I, t.length ≤ N →
        ‖w t‖ ≤ ‖(S.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P)‖ *
          (‖f t‖ + ‖P‖ * ((endpointMixedCorrectionPairs t).map fun p =>
            2 * ‖B p.1‖ * ‖w p.2‖).sum)) := by
  obtain ⟨w, hw, hfix, hEq, hd⟩ := endpointSpatialAllFiniteMixedDerivatives (H := Vec3)
    P endpointStrongSpatialLeray_idempotent 1 zero_le_one
    (fun z => by simpa only [one_mul] using endpointStrongSpatialLeray_haar_norm_le z)
    endpointStrongSpatialLeray_pairing B f v u
    (fun i h z => endpointStrongSpatialLeray_torusTranslate (toUnitTorus (h • u i)) z)
    hv heq S hS hμ hcoercive N hB hf
  exact ⟨w, hw, hfix, hEq, hd, fun t ht => norm_endpointSpatialMixedDerivative_le_of_equation
    P endpointStrongSpatialLeray_idempotent B f w t (hfix t ht) (hEq t ht) S hS⟩

end Spatial

section Mixed

local notation "P[" T "]" => endpointStrongMixedLeray T

set_option maxHeartbeats 800000 in
/-- Mixed spatial derivatives of every order through the data cutoff, with
the exact projected equations and the lower-order commutator bound. This is the statement of
`endpointStrongSpatialLeray_allSpatialDerivatives` for `T > 0` and the path-valued projection
`R = endpointStrongMixedLeray T`: the coefficients `B t` are half-Hölder fields of operators on
the paths `L²((0, T]; ℝ³)`, the fields `f t`, `v` and `w t` have values in these paths, and the
derivatives are taken in the label. From a solution `v = R v` of `R (B [] v) = f []`, an inverse
of the compression of `B []`, coercivity of `B []` on the values of fields fixed by `R`, and
derivatives of `B` and `f` along words of length up to `N`, it gives the derivatives `w t` of
`v` along these words, their projected equations with the Leibniz correction, and the bound
`‖w t‖ ≤ ‖S⁻¹‖ (‖f t‖ + ‖R‖ Σ 2 ‖B p‖ ‖w q‖)`. `Euler.Torus.Endpoint.JointHaarRegularity` uses
it for the label derivatives of the label velocity of the mean correction. The proof is the same
as in the spatial case, with `endpointStrongMixedLeray_torusTranslate`,
`endpointStrongMixedLeray_haar_norm_le` and `endpointStrongMixedLeray_pairing`. -/
theorem endpointStrongMixedLeray_allSpatialDerivatives {I : Type*} {T : ℝ} (hT : 0 < T)
    (B : List I → MT(T)) (f : List I → WT(T)) (v : WT(T)) (u : I → Vec3)
    (hv : P[T] v = v) (heq : P[T] ((B []).coefficientMul v) = f [])
    (S : freezingFixedSpace P[T] ≃L[ℝ] freezingFixedSpace P[T])
    (hS : (S : freezingFixedSpace P[T] →L[ℝ] freezingFixedSpace P[T]) =
      freezingCompression P[T] (B []).coefficientMul (endpointStrongMixedLeray_idempotent hT))
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercive : ∀ (z : freezingFixedSpace P[T]) a, μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
      ⟪HalfHolder.eval a (B []) (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ)
    (N : ℕ)
    (hB : ∀ (i : I) (t : List I), t.length < N →
      endpointTorusHasSpatialDerivative (u i) (B t) (B (i :: t)))
    (hf : ∀ (i : I) (t : List I), t.length < N →
      endpointTorusHasSpatialDerivative (u i) (f t) (f (i :: t))) :
    ∃ w : List I → WT(T), w [] = v ∧ (∀ t : List I, t.length ≤ N → P[T] (w t) = w t) ∧
      (∀ t : List I, t.length ≤ N →
        P[T] ((B []).coefficientMul (w t)) = f t - P[T] (endpointMixedCorrection B w t)) ∧
      (∀ (i : I) (t : List I), t.length < N →
        endpointTorusHasSpatialDerivative (u i) (w t) (w (i :: t))) ∧
      (∀ t : List I, t.length ≤ N →
        ‖w t‖ ≤ ‖(S.symm : freezingFixedSpace P[T] →L[ℝ] freezingFixedSpace P[T])‖ *
          (‖f t‖ + ‖P[T]‖ * ((endpointMixedCorrectionPairs t).map fun p =>
            2 * ‖B p.1‖ * ‖w p.2‖).sum)) := by
  obtain ⟨w, hw, hfix, hEq, hd⟩ := endpointSpatialAllFiniteMixedDerivatives (H := TimePaths(T))
    P[T] (endpointStrongMixedLeray_idempotent hT) 1 zero_le_one
    (fun z => by simpa only [one_mul] using endpointStrongMixedLeray_haar_norm_le hT z)
    (endpointStrongMixedLeray_pairing hT) B f v u
    (fun i h z => endpointStrongMixedLeray_torusTranslate T (toUnitTorus (h • u i)) z)
    hv heq S hS hμ hcoercive N hB hf
  exact ⟨w, hw, hfix, hEq, hd, fun t ht => norm_endpointSpatialMixedDerivative_le_of_equation
    P[T] (endpointStrongMixedLeray_idempotent hT) B f w t (hfix t ht) (hEq t ht) S hS⟩

end Mixed

end

end TorusEuler
