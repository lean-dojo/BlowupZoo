/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/EndpointSpatialDerivativeHierarchy.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.SpatialRegularity

/-!
# All label derivatives of the solution of a projected equation

Label derivatives up to order `N` pass from the data `B`, `f` of a projected equation `P (B v) = f`
to its solution `v`. `TorusEuler.endpointSpatialAllFiniteMixedDerivatives` gives the derivatives
`w t` of `v` along words `t` of length at most `N`, with
`P (B [] (w t)) = f t - P (endpointMixedCorrection B w t)`. It assumes `P` idempotent, commuting
with translations, bounded in `L²` and symmetric there against its fixed fields, and `B []` coercive
with an invertible compression. `Euler.Torus.Endpoint.ConcreteSpatialBootstrap` applies it to both
Leray projections.

## Motivation

Lemma A.2 of the paper asserts that for a coefficient `B` with `k` derivatives the operator
`ℛB` is also an isomorphism on fields with `k` derivatives. Its proof differentiates the
equation, `ℛ B ∂^ν v = ∂^ν (ℛ B v) - ℛ [∂^ν, B] v`, observes that the commutator contains only
lower derivatives of `v`, and argues by induction (Appendix A.1). Which equations do the
derivatives of `v` satisfy, and do they exist? This module carries out the induction: from one
derivative to all derivatives up to a given order, each with its projected equation and a
bound. The smoothness of the solution of the endpoint problem for smooth data, and the
estimates of Proposition 5.2, are built on these equations.

## The idea

A derivative is indexed by a word of directions: the word `i :: t` stands for the derivative
in the direction `i` of the derivative indexed by `t`. The coefficient and the right side are
given with their derivatives `B t` and `f t` for all words up to length `N`. By the Leibniz
rule the derivative of `B v` along `t` is `B ∂ᵗv` plus a sum of terms `(B p₁) (∂^p₂ v)`, one for
each way of sending a nonempty part `p₁` of the letters of `t` to the coefficient and the rest
`p₂` to `v`. This sum is the correction; it has `2^|t| - 1` terms and contains `v` only with
words shorter than `t`. So the derivative `w t` of `v` must satisfy
`ℛ (B (w t)) = f t - ℛ (correction)`, and the system of these equations is triangular: the
equation of a word involves only shorter words. The induction on the length runs as follows.
If the `w t` are known up to length `N`, the right side of the equation of a word `t` of
length `N` has a derivative in each direction `i`, because the correction is a finite sum of
products of differentiable factors and `ℛ` commutes with differentiation. The theorem for one
derivative then gives the derivative of `w t` in the direction `i`, and its equation is the
equation of the word `i :: t`. The inverse of order zero bounds each `w t` by its right side.

## Main results

* **definition** `TorusEuler.endpointTorusHasSpatialDerivative`: `df` is the derivative of the
  half-Hölder field `f` on the torus in the direction `u`, along every line `r ↦ a + r u`.
* **definition** `TorusEuler.endpointMixedCorrectionPairs` and
  `TorusEuler.endpointMixedCorrection`: the splittings `(p₁, p₂)` of a word with `p₁` nonempty,
  and the sum of the terms `(B p₁) (w p₂)` over them.
* **lemma** `TorusEuler.endpointMixedCorrectionPairs_length_add_one`: a word of length `n` has
  `2 ^ n - 1` such splittings.
* **lemma** `TorusEuler.endpointMixedCorrection_hasSpatialDerivative`: the correction of a word
  `t` is differentiable in a direction `i` when the coefficients and the `w s` with `s`
  shorter than `t` are.
* **lemma** `TorusEuler.endpointSpatialAllFiniteMixedDerivatives`: let `P` be a bounded
  idempotent operator on the half-Hölder fields on `𝕋³` with values in a real Hilbert space
  that commutes with the translations in the directions `u i`, is bounded for the `L²` norm
  and is symmetric in `L²` against its fixed fields. Let `B t` and `f t` be given with
  `B (i :: t)` and `f (i :: t)` the derivatives of `B t` and `f t` in the direction `u i`, for
  words of length less than `N`. Let `v` satisfy `P v = v` and `P (B [] v) = f []`, let the
  compression of `B []` to the fixed fields of `P` be invertible, and let `B []` be coercive at
  every label on the values of fixed fields. Then there are fields `w t` with `w [] = v` such
  that, for words of length at most `N`, `P (w t) = w t` and
  `P (B [] (w t)) = f t - P (endpointMixedCorrection B w t)`, and `w (i :: t)` is the
  derivative of `w t` in the direction `u i` for words of length less than `N`.
* **lemma** `TorusEuler.norm_endpointSpatialMixedDerivative_le_of_equation`: a field `w t` that
  satisfies its equation has norm at most the norm of the inverse of the compression times
  `‖f t‖ + ‖P‖ * ∑ 2 * ‖B p₁‖ * ‖w p₂‖`, the sum over the splittings of `t`.
* **lemma** `TorusEuler.norm_endpointMixedCorrection_le`: the correction has norm at most
  `∑ 2 * ‖B p₁‖ * ‖w p₂‖`.

## Relations

The step of the induction is `TorusEuler.endpointSpatialDerivative_of_haar_bound`, and the
fact that the projection commutes with differentiation is
`TorusEuler.freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound`, both in
`Euler.Torus.Endpoint.SpatialRegularity`. The fixed fields and the compression are
`TorusEuler.freezingFixedSpace` and `TorusEuler.freezingCompression`
(`Euler.Torus.Endpoint.FreezingSolvability`).
`TorusEuler.endpointStrongSpatialLeray_allSpatialDerivatives` and
`TorusEuler.endpointStrongMixedLeray_allSpatialDerivatives`
(`Euler.Torus.Endpoint.ConcreteSpatialBootstrap`) apply the two main lemmas to the two
projections of Lemma A.2. The correction and its pairs are used by
`Euler.Torus.Endpoint.JointHaarRegularity`, `Euler.Torus.Endpoint.PhysicalMeanSolve` and
`Euler.Torus.Endpoint.PhysicalJetEstimates` for the derivatives of the mean correction, by
`Euler.Torus.Endpoint.MeanDerivativeLifting` and `Euler.Torus.Paper.AppendixDLifting` for the
weighted sums of Lemma D.3, and in the folder `Terminal/`
(`Euler.Torus.Terminal.MeanSpatialWordProduct`).

## What stays open

The derivatives of the coefficient and of the right side are hypotheses, given as families
indexed by words, and so is the inverse of the compressed operator of order zero, which comes
from the freezing argument. The bound is a recursion in the length of the word; it is closed
with weights in `Euler.Torus.Endpoint.MeanDerivativeLifting`. Derivatives are indexed by words
and not by multi-indices: nothing is said here about the equality of `w (i :: j :: t)` and
`w (j :: i :: t)`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

/-- The derivative of a periodic field along every line in a fixed direction.

For half-Hölder fields `f` and `df` on the torus `𝕋³` and a vector `u`, it says that for every
label `a` the function `r ↦ f(a + r u)` has at every `s` the derivative `df(a + s u)`: `df` is
the derivative of `f` in the direction `u`, at every point. The derivatives of the
coefficients, of the sources and of the solutions of the endpoint problem are all stated in
this form. -/
def endpointTorusHasSpatialDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Vec3) (f df : HalfHolder (UnitAddTorus (Fin 3)) E) : Prop :=
  ∀ (a : UnitAddTorus (Fin 3)) (s : ℝ), HasDerivAt
    (fun r : ℝ => HalfHolder.eval (a + toUnitTorus (r • u)) f)
    (HalfHolder.eval (a + toUnitTorus (s • u)) df) s

private theorem hasDerivAt_list_map_sum {α H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (l : List α) (F : α → ℝ → H) (D : α → H) (s : ℝ)
    (h : ∀ p ∈ l, HasDerivAt (F p) (D p) s) :
    HasDerivAt (fun r => (l.map fun p => F p r).sum) (l.map D).sum s := by
  induction l with
  | nil => simpa only [List.map_nil, List.sum_nil] using hasDerivAt_const s (0 : H)
  | cons p l ih =>
    have htail := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simpa only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.add_def] using
      (h p List.mem_cons_self).add htail

/-- Ordered pairs of derivative words in the product rule with a positive coefficient order.

For a word `t` of directions it is the list of the splittings `(p₁, p₂)` of the letters of `t`,
in their order, into a nonempty word `p₁` and a word `p₂`. These are the terms of the Leibniz
rule for the derivative along `t` of a product `B v` in which at least one derivative falls on
`B`: the letters of `p₁` differentiate `B` and those of `p₂` differentiate `v`. Splittings that
give the same pair of words are listed once each, so no binomial coefficients appear. -/
def endpointMixedCorrectionPairs {I : Type*} : List I → List (List I × List I)
  | [] => []
  | i :: t => ([i], t) :: (endpointMixedCorrectionPairs t).flatMap
    (fun p => [(i :: p.1, p.2), (p.1, i :: p.2)])

/-- For a splitting `(p₁, p₂)` of a word `t`: `p₁` is not empty, the lengths of `p₁` and `p₂`
add up to the length of `t`, and `p₂` is shorter than `t`. -/
theorem endpointMixedCorrectionPairs_mem {I : Type*} {t : List I} {p : List I × List I}
    (h : p ∈ endpointMixedCorrectionPairs t) :
    1 ≤ p.1.length ∧ p.1.length + p.2.length = t.length ∧ p.2.length < t.length := by
  induction t generalizing p with
  | nil => simp [endpointMixedCorrectionPairs] at h
  | cons i t ih =>
    simp only [endpointMixedCorrectionPairs, List.mem_cons, List.mem_flatMap] at h
    rcases h with rfl | ⟨⟨v, w⟩, hvw, hp⟩
    · simp [Nat.add_comm]
    · obtain ⟨hv, heq, hw⟩ := ih hvw
      simp only [List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp only [List.length_cons] at * <;> omega

/-- The sum of a function over the splittings of the word `i :: t`: the term of `([i], t)`,
plus, for each splitting `(p₁, p₂)` of `t`, the two terms in which the letter `i` goes to
`p₁` or to `p₂`. This is the product rule for one more derivative. -/
theorem endpointMixedCorrectionPairs_sum_cons {I W : Type*} [AddMonoid W]
    (i : I) (t : List I) (F : List I × List I → W) :
    ((endpointMixedCorrectionPairs (i :: t)).map F).sum =
      F ([i], t) + ((endpointMixedCorrectionPairs t).map
        (fun p => F (i :: p.1, p.2) + F (p.1, i :: p.2))).sum := by
  simp only [endpointMixedCorrectionPairs, List.map_cons, List.sum_cons]
  congr 1
  generalize endpointMixedCorrectionPairs t = l
  induction l with
  | nil => rfl
  | cons p l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]

/-- Including the zeroth coefficient derivative gives all binary choices
of factors for an ordered derivative word.

A word of length `n` has `2 ^ n - 1` splittings in `endpointMixedCorrectionPairs`: each letter
goes to the coefficient or to the solution, and the choice in which all letters go to the
solution is left out. The weighted estimates use this count to bound the number of Leibniz
terms. The proof is an induction on the word with the rule for one more letter. -/
theorem endpointMixedCorrectionPairs_length_add_one {I : Type*} (w : List I) :
    (endpointMixedCorrectionPairs w).length + 1 = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have h := endpointMixedCorrectionPairs_sum_cons (W := ℕ) i w (fun _ => 1)
    simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at h
    norm_num at h
    simp only [List.length_cons, pow_succ]
    omega

section AllMixedSpatialOrders

local notation "A" => UnitAddTorus (Fin 3)

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "W" => HalfHolder A H
local notation "M" => HalfHolder A (H →L[ℝ] H)

/-- The iterated Leibniz terms involving at least one coefficient derivative.

For families `B` of coefficient fields and `w` of fields indexed by words, it is the sum of
`(B p₁) (w p₂)` over the splittings `(p₁, p₂)` of the word `t`. When `B p` and `w p` are the
derivatives of `B []` and `w []` along `p`, it is the derivative of the product along `t`
minus `(B []) (w t)`: the commutator `[∂ᵗ, B] v` of the proof of Lemma A.2 of the paper. The
equation of the derivative `w t` has `-ℛ` of it on its right side. -/
noncomputable def endpointMixedCorrection (B : List I → M) (w : List I → W) (t : List I) : W :=
  ((endpointMixedCorrectionPairs t).map fun p => (B p.1).coefficientMul (w p.2)).sum

omit [CompleteSpace H] in
private theorem endpointMixedCorrection_congr (B : List I → M) {v w : List I → W} (t : List I)
    (h : ∀ s : List I, s.length < t.length → v s = w s) :
    endpointMixedCorrection B v t = endpointMixedCorrection B w t := by
  unfold endpointMixedCorrection
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [h p.2 (endpointMixedCorrectionPairs_mem hp).2.2]

omit [CompleteSpace H] in
/-- Differentiate each lower-order term of the spatial Leibniz rule in the
same direction, preserving the ordered word multiplicities.

Let `t` be a word and `i` a direction. If `B (i :: s)` is the derivative of `B s` in the
direction `u i` for the words `s` of length at most `|t|`, and `w (i :: s)` is the derivative
of `w s` for the words `s` shorter than `t`, then the correction of `t` has in the direction
`u i` the derivative `∑ ((B (i :: p₁)) (w p₂) + (B p₁) (w (i :: p₂)))` over the splittings of
`t`. The induction on the order differentiates the right side of an equation with it. The
proof is the product rule for each term of the finite sum. -/
theorem endpointMixedCorrection_hasSpatialDerivative
    (B : List I → M) (w : List I → W) (u : I → Vec3) (i : I) (t : List I)
    (hB : ∀ s : List I, s.length ≤ t.length →
      endpointTorusHasSpatialDerivative (u i) (B s) (B (i :: s)))
    (hw : ∀ s : List I, s.length < t.length →
      endpointTorusHasSpatialDerivative (u i) (w s) (w (i :: s))) :
    endpointTorusHasSpatialDerivative (u i) (endpointMixedCorrection B w t)
      (((endpointMixedCorrectionPairs t).map fun p =>
        (B (i :: p.1)).coefficientMul (w p.2) +
          (B p.1).coefficientMul (w (i :: p.2))).sum) := by
  intro a s
  let F (p : List I × List I) (r : ℝ) :=
    HalfHolder.eval (a + toUnitTorus (r • u i)) ((B p.1).coefficientMul (w p.2))
  let D (p : List I × List I) :=
    HalfHolder.eval (a + toUnitTorus (s • u i))
      ((B (i :: p.1)).coefficientMul (w p.2) +
        (B p.1).coefficientMul (w (i :: p.2)))
  have hterm (p : List I × List I) (hp : p ∈ endpointMixedCorrectionPairs t) :
      HasDerivAt (F p) (D p) s := by
    have hmem := endpointMixedCorrectionPairs_mem hp
    have hi : p.1.length ≤ t.length := by omega
    simpa only [F, D, map_add, HalfHolder.eval_coefficientMul] using
      (hB p.1 hi a s).clm_apply (hw p.2 hmem.2.2 a s)
  simpa only [endpointMixedCorrection, map_list_sum, List.map_map, F, D, Function.comp_def] using
    hasDerivAt_list_map_sum (endpointMixedCorrectionPairs t) F D s hterm

/-- Corresponding coefficient and forcing derivatives give actual half-Hölder
solution derivatives for every word of directions up to the same finite order.
Prepending an index means differentiating in that direction.

Let `P` be a bounded operator on the half-Hölder fields on `𝕋³` with values in a real Hilbert
space, with `P ∘ P = P`. Assume that `P` is bounded for the `L²` norm with a constant `C₂`,
that the `L²` inner product of `P z` with a field fixed by `P` equals that of `z` with it, and
that `P` commutes with the translations along the directions `u i`. Let `B t` and `f t` be
fields indexed by words such that `B (i :: t)` and `f (i :: t)` are the derivatives of `B t`
and `f t` in the direction `u i`, for `|t| < N`. Let `v` satisfy `P v = v` and
`P (B [] v) = f []`. Assume that the compression of multiplication by `B []` to the fields
fixed by `P` is an equivalence `S`, and that `μ |z(a)|² ≤ ⟨B [](a) z(a), z(a)⟩` at every label
`a` for every fixed field `z`, with `μ > 0`. Then there are fields `w t` with `w [] = v` such
that, for `|t| ≤ N`, `P (w t) = w t` and
`P (B [] (w t)) = f t - P (endpointMixedCorrection B w t)`, and such that `w (i :: t)` is the
derivative of `w t` in the direction `u i` for `|t| < N`. This is the higher-order part of
Lemma A.2 of the paper for an abstract projection: the solution has as many derivatives as the
data, and each derivative solves the differentiated equation.
`Euler.Torus.Endpoint.ConcreteSpatialBootstrap` applies it to the two Leray projections. The
proof is an induction on `N`: for a word `t` of length `N` the right side of its equation is
differentiable in the direction `u i`, and `endpointSpatialDerivative_of_haar_bound` gives the
derivative of `w t` with the equation of `i :: t`. -/
theorem endpointSpatialAllFiniteMixedDerivatives
    (P : W →L[ℝ] W) (hP : ∀ z, P (P z) = P z)
    (C₂ : ℝ) (hC₂ : 0 ≤ C₂)
    (hWeak : ∀ z, ‖freezingHaarEmbedding (P z)‖ ≤ C₂ * ‖freezingHaarEmbedding z‖)
    (hpair : ∀ z (w : freezingFixedSpace P),
      ⟪freezingHaarEmbedding (P z), freezingHaarEmbedding w.val⟫_ℝ =
        ⟪freezingHaarEmbedding z, freezingHaarEmbedding w.val⟫_ℝ)
    (B : List I → M) (f : List I → W) (v : W) (u : I → Vec3)
    (hcomm : ∀ (i : I) (h : ℝ) z, P (HalfHolder.torusTranslate (toUnitTorus (h • u i)) z) =
      HalfHolder.torusTranslate (toUnitTorus (h • u i)) (P z))
    (hv : P v = v)
    (heq : P ((B []).coefficientMul v) = f [])
    (S : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P)
    (hS : (S : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
      freezingCompression P (B []).coefficientMul hP)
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
        endpointTorusHasSpatialDerivative (u i) (w t) (w (i :: t))) := by
  induction N with
  | zero =>
    -- order zero: the empty word, with the given equation and an empty correction
    refine ⟨fun _ => v, rfl, fun _ _ => hv, ?_, fun _ t ht => (Nat.not_lt_zero t.length ht).elim⟩
    intro t ht
    have h : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht)
    subst t
    simpa only [endpointMixedCorrection, endpointMixedCorrectionPairs, List.map_nil,
      List.sum_nil, map_zero, sub_zero] using heq
  | succ N ih =>
    obtain ⟨w, hw0, hfix, hEq, hD⟩ :=
      ih (fun i t ht => hB i t (by omega)) (fun i t ht => hf i t (by omega))
    -- one more derivative: for a word `t` of length `N` and a direction `i`, the derivative
    -- of `w t` exists and satisfies the equation of the word `i :: t`
    have hstep (i : I) (t : List I) (ht : t.length = N) :
        ∃ z : W, P z = z ∧
          P ((B []).coefficientMul z) = f (i :: t) - P (endpointMixedCorrection B w (i :: t)) ∧
          endpointTorusHasSpatialDerivative (u i) (w t) z := by
      let c := endpointMixedCorrection B w t
      let dc := ((endpointMixedCorrectionPairs t).map fun p =>
        (B (i :: p.1)).coefficientMul (w p.2) + (B p.1).coefficientMul (w (i :: p.2))).sum
      let g := f t - P c
      let dg := f (i :: t) - P dc
      -- the right side `g` of the equation of `t` has the derivative `dg`
      have hc : endpointTorusHasSpatialDerivative (u i) c dc :=
        endpointMixedCorrection_hasSpatialDerivative B w u i t
          (fun l hl => hB i l (by omega)) (fun l hl => hD i l (by omega))
      have hPc := freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound
        P C₂ hC₂ hWeak (u i) (hcomm i) c dc hc
      have hg : endpointTorusHasSpatialDerivative (u i) g dg := by
        intro a s
        have h := (hf i t (by omega) a s).sub (hPc a s)
        change HasDerivAt (fun r : ℝ => HalfHolder.eval (a + toUnitTorus (r • u i)) (f t) -
          HalfHolder.eval (a + toUnitTorus (r • u i)) (P c)) _ s at h
        simpa only [g, dg, map_sub] using h
      -- the theorem for one derivative, applied to `w t`
      obtain ⟨z, hzfix, hzEq, _, hz⟩ := endpointSpatialDerivative_of_haar_bound P hP C₂ hC₂ hWeak hpair
        (B []) (B [i]) (w t) g dg (u i) (hcomm i) (hfix t (by omega)) (hEq t (by omega))
        S hS hμ hcoercive hg (hB i [] (Nat.succ_pos N))
      have hzD : endpointTorusHasSpatialDerivative (u i) (w t) z :=
        (HalfHolder.hasLineDerivAt_lift_iff_torusLine_hasDerivAt (w t) z (u i)).mp hz
      have hrow : endpointMixedCorrection B w (i :: t) = (B [i]).coefficientMul (w t) + dc :=
        endpointMixedCorrectionPairs_sum_cons i t fun p => (B p.1).coefficientMul (w p.2)
      refine ⟨z, hzfix, ?_, hzD⟩
      rw [hzEq, hrow, map_add]
      dsimp [dg]
      abel
    classical
    -- the new family: the old one, with the new derivatives at the words of length `N + 1`
    let w' : List I → W
      | [] => w []
      | i :: t => if ht : t.length = N then Classical.choose (hstep i t ht) else w (i :: t)
    have hsame (t : List I) (ht : t.length ≤ N) : w' t = w t := by
      cases t with
      | nil => rfl
      | cons i t =>
        have hne : t.length ≠ N := by
          simp only [List.length_cons] at ht
          omega
        simp only [w', dite_eq_right hne]
    have hnew (i : I) (t : List I) (ht : t.length = N) :
        w' (i :: t) = Classical.choose (hstep i t ht) := by
      simp only [w', dite_eq_left ht]
    refine ⟨w', hw0, ?_, ?_, ?_⟩
    · intro t ht
      by_cases hold : t.length ≤ N
      · rw [hsame t hold]
        exact hfix t hold
      · cases t with
        | nil => exact (hold (Nat.zero_le N)).elim
        | cons i t =>
          simp only [List.length_cons] at ht hold
          have h : t.length = N := by omega
          rw [hnew i t h]
          exact (Classical.choose_spec (hstep i t h)).1
    · intro t ht
      rw [endpointMixedCorrection_congr B t (fun l hl => hsame l (by omega))]
      by_cases hold : t.length ≤ N
      · rw [hsame t hold]
        exact hEq t hold
      · cases t with
        | nil => exact (hold (Nat.zero_le N)).elim
        | cons i t =>
          simp only [List.length_cons] at ht hold
          have h : t.length = N := by omega
          rw [hnew i t h]
          exact (Classical.choose_spec (hstep i t h)).2.1
    · intro i t ht
      rw [hsame t (by omega)]
      by_cases h : t.length = N
      · rw [hnew i t h]
        exact (Classical.choose_spec (hstep i t h)).2.2
      · rw [hsame (i :: t) (by simp only [List.length_cons]; omega)]
        exact hD i t (by omega)

set_option maxHeartbeats 800000 in
omit [CompleteSpace H] in
/-- Bound the lower-order terms in the spatial Leibniz rule by the coefficient
and velocity norms. The pairs retain the multiplicities of repeated derivatives.

The half-Hölder norm of the correction of a word `t` is at most the sum of
`2 * ‖B p₁‖ * ‖w p₂‖` over the splittings `(p₁, p₂)` of `t`. The factor `2` is the constant of
the product of two half-Hölder fields. The bound for a derivative of the solution uses it. The
proof is the triangle inequality. -/
theorem norm_endpointMixedCorrection_le (B : List I → M) (w : List I → W) (t : List I) :
    ‖endpointMixedCorrection B w t‖ ≤
      ((endpointMixedCorrectionPairs t).map fun p => 2 * ‖B p.1‖ * ‖w p.2‖).sum := by
  unfold endpointMixedCorrection
  generalize endpointMixedCorrectionPairs t = pairs
  induction pairs with
  | nil => simp only [List.map_nil, List.sum_nil, norm_zero, le_refl]
  | cons p pairs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (norm_add_le _ _).trans (add_le_add
      ((B p.1).coefficientMul.le_of_opNorm_le (HalfHolder.norm_coefficientMul_le _) _) ih)

set_option maxHeartbeats 800000 in
omit [CompleteSpace H] in
/-- At every differentiated order, the same inverse controls the solution
by the forcing at that order and lower-order velocity derivatives.

Let `P` be a bounded idempotent operator on half-Hölder fields and let the compression of
multiplication by `B []` to the fields fixed by `P` be an equivalence `S`. If `w t` is fixed by
`P` and `P (B [] (w t)) = f t - P (endpointMixedCorrection B w t)`, then
`‖w t‖ ≤ ‖S⁻¹‖ * (‖f t‖ + ‖P‖ * ∑ 2 * ‖B p₁‖ * ‖w p₂‖)`, the sum over the splittings of `t`. This
is the recursion of the proof of Lemma A.2 of the paper for the norms of the derivatives: the
inverse of order zero occurs once, and the sum contains only words shorter than `t`. The proofs
of the estimates at every order start from it. The proof applies `S⁻¹` to the equation and
bounds the correction by `norm_endpointMixedCorrection_le`. -/
theorem norm_endpointSpatialMixedDerivative_le_of_equation
    (P : W →L[ℝ] W) (hP : ∀ z, P (P z) = P z)
    (B : List I → M) (f : List I → W) (w : List I → W) (t : List I)
    (hw : P (w t) = w t)
    (heq : P ((B []).coefficientMul (w t)) = f t - P (endpointMixedCorrection B w t))
    (S : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P)
    (hS : (S : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
      freezingCompression P (B []).coefficientMul hP) :
    ‖w t‖ ≤ ‖(S.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P)‖ *
      (‖f t‖ + ‖P‖ * ((endpointMixedCorrectionPairs t).map fun p =>
        2 * ‖B p.1‖ * ‖w p.2‖).sum) := by
  let z : freezingFixedSpace P := ⟨w t, (mem_freezingFixedSpace P _).mpr hw⟩
  let L : freezingFixedSpace P →L[ℝ] freezingFixedSpace P := S.symm
  have hz : (S z).val = f t - P (endpointMixedCorrection B w t) := by
    rw [show S z = freezingCompression P (B []).coefficientMul hP z from
      DFunLike.congr_fun hS z, freezingCompression_val]
    exact heq
  have hbound : ‖w t‖ ≤ ‖L‖ * ‖f t - P (endpointMixedCorrection B w t)‖ := by
    have h := L.le_opNorm (S z)
    change ‖S.symm (S z)‖ ≤ ‖L‖ * ‖S z‖ at h
    rw [S.symm_apply_apply, ← Submodule.norm_coe z, ← Submodule.norm_coe (S z), hz] at h
    exact h
  refine hbound.trans (mul_le_mul_of_nonneg_left ?_ L.opNorm_nonneg)
  apply (norm_sub_le _ _).trans
  exact add_le_add le_rfl ((P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (norm_endpointMixedCorrection_le B w t) P.opNorm_nonneg))

end AllMixedSpatialOrders

end

end TorusEuler
