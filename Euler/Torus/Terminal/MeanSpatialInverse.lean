/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanSpatialInverse.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteSpatialBootstrap
public import Euler.Torus.Endpoint.InstantaneousInverse
public import Euler.Torus.Endpoint.MeanDerivativeLifting
public import Euler.Torus.Endpoint.PhysicalJetEstimates

/-!
# The inverse of `v ↦ ℙ(K v)` at a fixed time, with spatial derivatives of every order

Differentiating `ℙ(K v) = ℙ F` along a word `q` of directions gives the same equation for the
derivative `v q`, with source `F q` and lower derivatives of `v`.
`TorusEuler.terminalMeanSpatialInverse_wordBounds` concludes
`ℓ^|q| ‖v q‖ ≤ Ainv ‖ℙ‖ B (1 + 2^N C)^|q|` for words of length at most `N`, when `ℓ^|q| ‖F q‖ ≤ B`
and, for `|q| ≥ 1`, `Ainv ℓ^|q| (2 ‖ℙ‖ ‖K q‖) ≤ C`. Here `Ainv` bounds the inverse of `z ↦ ℙ(K z)`
on divergence-free fields. `Euler.Torus.Terminal.MeanTimeBounds` applies it at each time.

## Motivation

The induction on the time order for the mean, in Section 2 of the auxiliary note on terminal
smoothness, solves at each step and at each fixed time an equation `ℙ(K w) = ℙ F` for a time
derivative `w` of the label velocity. How do the label derivatives of `w` depend on those of
`F`? The note quotes Lemma D.3 of the paper in its Hölder form: the bound of order zero holds at
every order, with one factor of the inverse. This module proves that form of the lemma for the
operator `v ↦ ℙ(K v)`. It serves the auxiliary theorem on terminal smoothness, through equation
(2.3) of the note.

## The idea

Differentiate `ℙ(K w) = ℙ F` along a word `q` of directions. The Leray projection commutes with
derivatives, and the product rule gives `ℙ(K ∂^q w) = ℙ(∂^q F)` minus the projection of the
terms in which at least one derivative falls on `K`. So the inverse of order zero applies to
`∂^q w`, and its source contains only derivatives of `w` of lower order. Weight a derivative of
order `m` by `ℓ ^ m`. If the weighted derivatives of positive order of `K`, multiplied by the
bound of the inverse, are at most a constant `C`, then an induction on the length of the word
gives the bound of order zero times `(1 + 2 ^ N C) ^ |q|`. The bound of the inverse enters once.
The given derivatives of `w` are identified with the ones that the differentiated equation
produces, because a derivative along a line is unique.

## Main results

* **lemma** `TorusEuler.endpointStrongSpatialLeray_preservesSpatialDerivative`: if the
  half-Hölder field `df` is the derivative of `f` in the direction `u` along every line of the
  torus, then `ℙ df` is the derivative of `ℙ f` in the same sense.
* **lemma** `TorusEuler.terminalMeanSpatialInverse_wordRecurrence`: let `K`, `F` and `v` be
  families of half-Hölder coefficients, fields and divergence-free fields, indexed by words of
  directions, such that the member of `i :: q` is the derivative of the member of `q` for words
  of length less than `N`. Let `K []` be coercive with a constant `μ > 0`, let `e` be an
  isomorphism of the divergence-free fields with `e z = ℙ(K [] z)` and `‖e⁻¹‖ ≤ Ainv`, and let
  `ℙ(K [] v []) = ℙ(F [])`. Then for every word `q` of length at most `N`, `‖v q‖` is at most
  `Ainv` times `‖ℙ‖ ‖F q‖` plus the sum of `2 ‖ℙ‖ ‖K q₁‖ ‖v q₂‖` over the terms of the product
  rule for `q` with a derivative on `K`.
* **lemma** `TorusEuler.terminalMeanSpatialInverse_wordBounds`: under the same hypotheses, if
  `ℓ ^ |q| ‖F q‖ ≤ B` for the words of length at most `N` and
  `Ainv ℓ ^ |q| (2 ‖ℙ‖ ‖K q‖) ≤ C` for the words of length between `1` and `N`, then
  `ℓ ^ |q| ‖v q‖ ≤ Ainv ‖ℙ‖ B (1 + 2 ^ N C) ^ |q|` for every word of length at most `N`.

## Relations

The recurrence comes from `TorusEuler.endpointStrongSpatialLeray_allSpatialDerivatives`
(`Euler.Torus.Endpoint.ConcreteSpatialBootstrap`), which differentiates a solution of the
projected equation and bounds each derivative by the inverse. The weighted bound is the
recurrence followed by `TorusEuler.meanDerivativeLifting`
(`Euler.Torus.Endpoint.MeanDerivativeLifting`), the scalar induction of Lemma D.3. The first
lemma is `TorusEuler.freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound`
(`Euler.Torus.Endpoint.SpatialRegularity`) for the Leray projection. Later use:
`TorusEuler.terminalMeanWords_timeJet_bound` applies `terminalMeanSpatialInverse_wordBounds` at
each time and at each step of its induction on the time order, with `F` the time-differentiated
right side of the mean equation.

## What stays open

The isomorphism `e`, the bound of its inverse and the coercivity of `K []` are hypotheses. For
the parent of a step they are the data `TorusEuler.TerminalMeanParentInverseData`, produced by
`TorusEuler.exists_terminalMeanParentInverseCaps`. The smallness of the weighted derivatives of
`K` is also a hypothesis; it holds when the label radius is a large negative power of the bound
of the parent. The statements are at one fixed time and contain no time derivative.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder A Vec3
local notation "K½" => HalfHolder A (Vec3 →L[ℝ] Vec3)
local notation "P" => endpointStrongSpatialLeray
local notation "S" => endpointHalfHolderSolenoidal
local notation "Fixed" => freezingFixedSpace P

/-- The norm of the space of divergence-free half-Hölder fields on the torus, as a named local
instance. -/
local instance meanSpatialSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the space of divergence-free half-Hölder fields on the
torus, as a named local instance. -/
local instance meanSpatialSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

/-- The actual periodic Leray projection commutes with each spatial direction: if the
half-Hölder field `df` is the derivative of `f` in the direction `u` along every line of the
torus, then `ℙ df` is the derivative of `ℙ f` in the same sense. The recurrence below uses this to
differentiate the projected equation. The proof uses that the projection commutes with
translations of the torus and does not increase the `L²` norm. -/
theorem endpointStrongSpatialLeray_preservesSpatialDerivative {u : Vec3} {f df : W}
    (h : endpointTorusHasSpatialDerivative u f df) :
    endpointTorusHasSpatialDerivative u (P f) (P df) :=
  freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound P 1 zero_le_one
    (fun z => by simpa only [one_mul] using endpointStrongSpatialLeray_haar_norm_le z)
    u (fun r z => endpointStrongSpatialLeray_torusTranslate (toUnitTorus (r • u)) z) f df h

private def fixedIso : Fixed ≃ₗᵢ[ℝ] S where
  toLinearEquiv := LinearEquiv.ofEq _ _ endpointStrongSpatialLeray_fixedSpace
  norm_map' := fun _ => rfl

private theorem fixedIso_val (v : Fixed) : (fixedIso v).val = v.val :=
  LinearEquiv.coe_ofEq_apply endpointStrongSpatialLeray_fixedSpace v

private theorem fixedIso_symm_val (v : S) : (fixedIso.symm v).val = v.val := by
  simpa only [fixedIso_val] using congrArg Subtype.val (fixedIso.apply_symm_apply v)

set_option maxHeartbeats 1000000 in
/-- Each word of the actual label velocity satisfies the fixed-time projected
equation, with lower-order corrections given by the ordered spatial Leibniz rule. In detail: let
`K`, `F` and `v` be families of half-Hölder coefficients, fields and divergence-free fields,
indexed by words of directions `u i`, such that the member of `i :: q` is the derivative in the
direction `u i` of the member of `q`, for all words `q` of length less than `N`. Let `K []` be
coercive with a constant `μ > 0`, let `e` be an isomorphism of the divergence-free fields with
`e z = ℙ(K [] z)` and `‖e⁻¹‖ ≤ Ainv`, and let `ℙ(K [] v []) = ℙ(F [])`. Then for every word `q`
of length at most `N`, `‖v q‖` is at most `Ainv` times the sum of `‖ℙ‖ * ‖F q‖` and of the terms
`2 * ‖ℙ‖ * ‖K p.1‖ * ‖v p.2‖` over the pairs `p` of `endpointMixedCorrectionPairs q`, the terms
of the product rule for `q` with at least one derivative on `K`. This is the differentiated
equation of Lemma D.3 of the paper for the operator `v ↦ ℙ(K v)`;
`terminalMeanSpatialInverse_wordBounds` sums it. The proof differentiates the solution with
`endpointStrongSpatialLeray_allSpatialDerivatives` and identifies the derivatives so obtained
with the given `v q`, by uniqueness of the derivative along a line. -/
theorem terminalMeanSpatialInverse_wordRecurrence {I : Type*} (N : ℕ) (u : I → Vec3)
    (K : List I → K½) (F : List I → W) (v : List I → S)
    (e : S ≃L[ℝ] S)
    (he : ∀ z : S, e z = endpointStrongSpatialProjection ((K []).coefficientMul z.val))
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercive : ∀ a (z : Vec3), μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (K []) z, z⟫_ℝ)
    (hEq : P ((K []).coefficientMul (v []).val) = P (F []))
    (hK : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (K q) (K (i :: q)))
    (hF : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (F q) (F (i :: q)))
    (hv : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (v q).val (v (i :: q)).val)
    {Ainv : ℝ} (hAinv : ‖(e.symm : S →L[ℝ] S)‖ ≤ Ainv) :
    ∀ q : List I, q.length ≤ N → ‖v q‖ ≤ Ainv *
      (‖P‖ * ‖F q‖ + ((endpointMixedCorrectionPairs q).map fun p =>
        (2 * ‖P‖ * ‖K p.1‖) * ‖v p.2‖).sum) := by
  -- `e` on the fixed space of the projection: there it is the compression of `z ↦ K [] z`
  let iso := fixedIso.toContinuousLinearEquiv
  let E := iso.trans (e.trans iso.symm)
  have hE_forward : (E : Fixed →L[ℝ] Fixed) =
      freezingCompression P (K []).coefficientMul endpointStrongSpatialLeray_idempotent := by
    ext v₀ : 1
    apply Subtype.ext
    change (fixedIso.symm (e (fixedIso v₀))).val =
      P ((K []).coefficientMul v₀.val)
    rw [fixedIso_symm_val, he, fixedIso_val]
    rfl
  have hA : 0 ≤ Ainv := (norm_nonneg (e.symm : S →L[ℝ] S)).trans hAinv
  have hE_inv : ‖(E.symm : Fixed →L[ℝ] Fixed)‖ ≤ Ainv := by
    apply ContinuousLinearMap.opNorm_le_bound _ hA
    intro z
    change ‖fixedIso.symm (e.symm (fixedIso z))‖ ≤ Ainv * ‖z‖
    rw [LinearIsometryEquiv.norm_map]
    exact ((e.symm : S →L[ℝ] S).le_of_opNorm_le hAinv (fixedIso z)).trans_eq
      (by rw [LinearIsometryEquiv.norm_map])
  have hv₀ : P (v []).val = (v []).val :=
    (endpointStrongSpatialLeray_fixed_iff _).mpr (v []).property
  -- the derivatives `w q` of the solution that the differentiated equation produces
  obtain ⟨w, hBase, _, _, hD, hbound⟩ := endpointStrongSpatialLeray_allSpatialDerivatives
    K (fun q => P (F q)) (v []).val u hv₀ hEq E hE_forward hμ
    (fun z a => hcoercive a (HalfHolder.eval a z.val)) N hK
    (fun i q hq => endpointStrongSpatialLeray_preservesSpatialDerivative (hF i q hq))
  -- they are the given derivatives `v q`, by uniqueness of the derivative along a line
  have hSame (q : List I) (hq : q.length ≤ N) : w q = (v q).val := by
    induction q with
    | nil => exact hBase
    | cons i q ih =>
      have hq' : q.length < N := by simp only [List.length_cons] at hq; omega
      have hd := hD i q hq'
      rw [ih hq'.le] at hd
      exact endpointTorusHasSpatialDerivative_unique_values hd (hv i q hq')
  -- rewrite the bound for `w q` in terms of `v` and of the bound `Ainv` of the inverse
  intro q hq
  have hSum :
      ‖P‖ * ((endpointMixedCorrectionPairs q).map fun p => 2 * ‖K p.1‖ * ‖w p.2‖).sum =
        ((endpointMixedCorrectionPairs q).map fun p =>
          (2 * ‖P‖ * ‖K p.1‖) * ‖v p.2‖).sum := by
    rw [← List.sum_map_mul_left]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    have hlen := (endpointMixedCorrectionPairs_mem hp).2.2
    rw [hSame p.2 (hlen.le.trans hq), Submodule.norm_coe]
    ring
  have h := hbound q hq
  rw [hSame q hq, Submodule.norm_coe, hSum] at h
  refine h.trans (mul_le_mul hE_inv (add_le_add (endpointStrongSpatialLeray.le_opNorm _) le_rfl) ?_ hA)
  apply add_nonneg (norm_nonneg _)
  apply List.sum_nonneg
  intro k hk
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hk
  positivity

set_option maxHeartbeats 700000 in
/-- A weighted estimate for spatial derivatives of a fixed-time kinetic
solve. Once the positive coefficient words pay the radius threshold, only
one copy of the inverse cap multiplies the source bound. In detail: under the hypotheses of
`terminalMeanSpatialInverse_wordRecurrence`, let `ℓ ≥ 0`, `B ≥ 0` and `C ≥ 0`. If
`ℓ ^ q.length * ‖F q‖ ≤ B` for all words of length at most `N`, and
`Ainv * (ℓ ^ q.length * (2 * ‖ℙ‖ * ‖K q‖)) ≤ C` for all words of length between `1` and `N`, then
`ℓ ^ q.length * ‖v q‖ ≤ Ainv * (‖ℙ‖ * B) * (1 + 2 ^ N * C) ^ q.length` for all words of length at
most `N`. This is Lemma D.3 of the paper in its Hölder form for the equation `ℙ(K w) = ℙ F` at
one time. `terminalMeanWords_timeJet_bound` applies it to each time derivative of the label
velocity of the mean. The proof inserts the recurrence into `meanDerivativeLifting`. -/
theorem terminalMeanSpatialInverse_wordBounds {I : Type*} (N : ℕ) (u : I → Vec3)
    (K : List I → K½) (F : List I → W) (v : List I → S)
    (e : S ≃L[ℝ] S)
    (he : ∀ z : S, e z = endpointStrongSpatialProjection ((K []).coefficientMul z.val))
    {μ : ℝ} (hμ : 0 < μ)
    (hcoercive : ∀ a (z : Vec3), μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (K []) z, z⟫_ℝ)
    (hEq : P ((K []).coefficientMul (v []).val) = P (F []))
    (hK : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (K q) (K (i :: q)))
    (hF : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (F q) (F (i :: q)))
    (hv : ∀ i q, q.length < N → endpointTorusHasSpatialDerivative (u i) (v q).val (v (i :: q)).val)
    {ℓ Ainv B C : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hAinv : ‖(e.symm : S →L[ℝ] S)‖ ≤ Ainv)
    (hRHS : ∀ q, q.length ≤ N → ℓ ^ q.length * ‖F q‖ ≤ B)
    (hCoeff : ∀ q, 1 ≤ q.length → q.length ≤ N →
      Ainv * (ℓ ^ q.length * (2 * ‖P‖ * ‖K q‖)) ≤ C) :
    ∀ q : List I, q.length ≤ N →
      ℓ ^ q.length * ‖v q‖ ≤ Ainv * (‖P‖ * B) * (1 + (2 : ℝ) ^ N * C) ^ q.length := by
  have hA : 0 ≤ Ainv := (norm_nonneg (e.symm : S →L[ℝ] S)).trans hAinv
  have hR (q : List I) (hq : q.length ≤ N) : ℓ ^ q.length * (‖P‖ * ‖F q‖) ≤ ‖P‖ * B := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hRHS q hq) endpointStrongSpatialLeray.opNorm_nonneg
  exact meanDerivativeLifting N (fun q => ‖v q‖) (fun q => ‖P‖ * ‖F q‖)
    (fun q => 2 * ‖P‖ * ‖K q‖) hℓ hA (mul_nonneg endpointStrongSpatialLeray.opNorm_nonneg hB) hC
    (fun _ => norm_nonneg _) hR hCoeff
    (terminalMeanSpatialInverse_wordRecurrence N u K F v e he hμ hcoercive hEq hK hF hv hAinv)

end

end TorusEuler
