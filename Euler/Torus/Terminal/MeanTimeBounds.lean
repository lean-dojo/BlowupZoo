/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/TerminalMeanTimeBounds.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.PhysicalJetData
public import Euler.Torus.Endpoint.PhysicalMeanEstimate
public import Euler.Torus.Terminal.HalfHolderTimeProduct
public import Euler.Torus.Terminal.MeanSpatialInverse
public import Euler.Torus.Terminal.MeanSpatialWordProduct
public import Euler.Torus.Terminal.MeanTimeCalculus
public import Mathlib.Data.Nat.Choose.Sum

/-!
# Bounds for the time derivatives of the label velocity of the mean

By induction on the time order, the label velocity `v` of a mean is bounded in half-Hölder norms,
with its source one time order behind. `TorusEuler.terminalMeanWords_timeJet_bound`: if the equation
for `ℙ(K ∂ₜⁿ⁺¹v)` holds for `n < q` and `∂ₜⁱg` is at most `G` for `i < q`, then `∂ₜⁱv` is at most
`(1 + A (1 + B))^(i+1) G` for `i ≤ q`. Here `A` comes from the order zero and the inverse of
`z ↦ ℙ(K z)`, and `B` from the caps for `K` and `Ω`. `Euler.Torus.Terminal.MeanGain` applies it.

## Motivation

How large are the time derivatives of the label velocity `v` of a mean correction, with all
their label derivatives, compared with the source? Section 2 of the auxiliary note on terminal
smoothness answers by an induction over the time order that starts from the bound (5.14) of the
paper for `v` and ends with equation (2.3) of the note. This module carries out the induction
for the label derivative words in the half-Hölder space, on the closed time slab `[0, T]`. It
serves the auxiliary theorem on terminal smoothness.

## The idea

Write `g = (DₐX)ᵀ f` for the source in labels and let `G` bound its weighted words. At the time
order zero the integrated equation, with the inverse on paths and the inverse at a fixed time,
bounds the weighted words of `v` by a constant times `G`. For the step from the orders `≤ n` to
the order `n + 1`, the equation `ℙ(K ∂ₜⁿ⁺¹v) = ℙ Fₙ` holds with a right side `Fₙ` made of `∂ₜⁿg`
and of products of a time derivative of `K` or `Ω` with a time derivative of `v` of order at
most `n`. The product rule for words bounds the weighted words of `Fₙ` by `G + B C`, where `C`
bounds the lower time derivatives of `v` and `B` the coefficients. The inverse at a fixed time,
at every spatial order, then gives `∂ₜⁿ⁺¹v ≤ A (G + B C)`. This recursion has the solution
`(1 + A (1 + B)) ^ (i + 1) G` at the time order `i`. The exponent depends on the time order
only, and the source enters with one time derivative less than `v`.

## Main results

* **lemma** `TorusEuler.terminalMeanProductWords_timeJet_bound`: let `K`, `f`, `g` be families of
  curves of half-Hölder coefficients and fields on `[0, T]`, indexed by words, smooth in time
  and each the label derivative of the previous, with `g [] = (K []) (f [])`. If the weighted
  words of the time derivatives of order at most `q` of `K` and of `f` are at most `A` and `B`,
  for words of length at most `N`, then those of `g` are at most `2 ^ (N + 1 + q) A B`.
* **lemma** `TorusEuler.terminalMeanWords_timeJet_bound`: let `K`, `Ω`, `g`, `v` be such families,
  `v` with divergence-free values, such that the equation for `ℙ(K ∂ₜⁿ⁺¹v)` holds for `n < q`.
  Let `e t` be the isomorphism `z ↦ ℙ(K(t) z)` with inverse bounded by `Ainv`, and `K []`
  coercive. If the weighted words of positive length of `K`, times `Ainv` and `2 ‖ℙ‖`, are at
  most `Kcost`, the weighted time derivatives up to order `q` of `K` and `Ω` at most `Ccoef`,
  those of `g` of order less than `q` at most `G`, and the weighted words of `v` at most `A₀ G`,
  then the weighted time derivative of order `i ≤ q` of every word of `v` of length at most `N`
  is at most `(1 + A (1 + B)) ^ (i + 1) G`, with
  `A = max A₀ (Ainv ‖ℙ‖ (1 + 2 ^ N Kcost) ^ N)` and `B = 2 ^ (N + 1) (2 ^ q + 2 ^ q) Ccoef`.
* **family** `TorusEuler.EndpointPhysicalMeanRecovery.terminalInitialWordBounds`: for a record of
  a mean solve on `[0, T]`, `T ≤ 1`, whose source words are minus the primitives in time of
  curves `g w`, and for inverses of budget at most `Cap`: if `Cap` times the weighted coefficient
  words of positive length is at most `Kcost` and the weighted `g w` are at most `G`, then the
  weighted words of the label velocity of length at most `N` are at most
  `Cap (1 + 2 ^ N Kcost) ^ N G` at every time.

## Relations

The step of the induction uses `TorusEuler.terminalMeanSpatialInverse_wordBounds` (the inverse
at a fixed time at every order), `TorusEuler.terminalMeanWordProduct_norm_le` and
`TorusEuler.terminalMeanWordProduct_spatialDerivative` (the product rule for words),
`TorusEuler.endpointTorusHasSpatialDerivative_iteratedDerivWithin` (time and label derivatives
commute; `Euler.Torus.Endpoint.JointWordRegularity`),
`TorusEuler.terminalTimeJet_coefficientMul` (the Leibniz rule in time) and
`TorusEuler.terminalMeanTimeBound` (the scalar recursion). The time order zero uses
`TorusEuler.endpointPhysicalJetNormRecurrence` and
`TorusEuler.endpointWeightedPhysicalMeanEstimate`
(`Euler.Torus.Endpoint.PhysicalJetEstimates`), the estimate behind (5.14). All three results
are used in `TorusEuler.HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps`:
the first for `g = (DₐX)ᵀ f` and for the mean `B = (DₐX) v`, the third for the base of the
induction and the second for the induction.

## What stays open

All bounds on the coefficients, on the inverses and on the source are hypotheses, and so is the
equation for `ℙ(K ∂ₜⁿ⁺¹v)`, which is proved in
`TorusEuler.EndpointPhysicalMeanRecovery.exists_terminalTimeEquation`. The constants are
explicit and not optimized. The results bound the label velocity and products with
coefficients, in half-Hölder norms; the passage to the mean in the norms of the hierarchy is
made in `Euler.Torus.Terminal.MeanGain`.
-/

@[expose] public section

open Set
open MeasureTheory
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "Labels" => UnitAddTorus (Fin 3)
local notation "W" => HalfHolder Labels Vec3
local notation "S" => endpointHalfHolderSolenoidal
local notation "Coeff" => HalfHolder Labels (Vec3 →L[ℝ] Vec3)
local notation "P" => endpointStrongSpatialProjection
local notation "Leray" => endpointStrongSpatialLeray
local notation "Time(" T ")" => Icc (0 : ℝ) T
local notation "Path(" T ")" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) T))
local notation "MixedFixed(" T ")" => freezingFixedSpace (endpointStrongMixedLeray T)

/-- The norm of the space of divergence-free half-Hölder fields on the torus, as a named local
instance. -/
local instance terminalMeanBoundsSolenoidalNormedGroup : NormedAddCommGroup S := inferInstance
/-- The real normed space structure of the space of divergence-free half-Hölder fields on the
torus, as a named local instance. -/
local instance terminalMeanBoundsSolenoidalNormedSpace : NormedSpace ℝ S := inferInstance

private theorem terminalMeanWordDeriv_sum {I : Type*} {u : Vec3} (V : Finset I)
    (k : I → ℕ) (f g : I → W)
    (h : ∀ i ∈ V, endpointTorusHasSpatialDerivative u (f i) (g i)) :
    endpointTorusHasSpatialDerivative u
      (∑ i ∈ V, k i • f i) (∑ i ∈ V, k i • g i) :=
  endpointTorusHasSpatialDerivative.finset_sum V _ _ (fun i hi => (h i hi).nsmul (k i))

private theorem terminalMeanWordDeriv_add_sub {u : Vec3} {a a' b b' c c' : W}
    (ha : endpointTorusHasSpatialDerivative u a a')
    (hb : endpointTorusHasSpatialDerivative u b b')
    (hc : endpointTorusHasSpatialDerivative u c c') :
    endpointTorusHasSpatialDerivative u (a + b - c) (a' + b' - c') :=
  (ha.add hb).sub hc

private theorem terminalMeanWeightedSum_norm_le {I : Type*} (s : Finset I) (k : I → ℕ) (f : I → W)
    {a B : ℝ} (ha : 0 ≤ a) (h : ∀ i ∈ s, a * ‖f i‖ ≤ B) :
    a * ‖∑ i ∈ s, k i • f i‖ ≤ (∑ i ∈ s, (k i : ℝ)) * B := by
  calc
    _ ≤ a * ∑ i ∈ s, ‖k i • f i‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha
    _ = ∑ i ∈ s, (k i : ℝ) * (a * ‖f i‖) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [RCLike.norm_nsmul (K := ℝ), nsmul_eq_mul]
      ring
    _ ≤ ∑ i ∈ s, (k i : ℝ) * B :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem terminalMeanChooseSum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
  exact_mod_cast Nat.sum_range_choose n

private theorem terminalMeanChoosePositiveSum (n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), ((n + 1).choose (i + 1) : ℝ)) ≤ (2 : ℝ) ^ (n + 1) := by
  have h := terminalMeanChooseSum (n + 1)
  rw [Finset.sum_range_succ'] at h
  exact (le_add_of_nonneg_right (Nat.cast_nonneg ((n + 1).choose 0))).trans_eq h

set_option maxHeartbeats 2200000 in
/-- The differentiated physical product has the exact time–space Leibniz
words and a finite-order constant with no loss of spatial orders. In detail: let `K`, `f` and `g`
be families of curves on `[0, T]`, `T > 0`, of half-Hölder coefficients and fields, indexed by
words of directions `u j`. Assume that for words of length at most `N` the curves are smooth in
time, that for words `w` of length less than `N` the members of `j :: w` are the derivatives in
the direction `u j` of the members of `w` at every time, and that `g [] = (K []) (f [])` on
`[0, T]`. Let `ℓ`, `A`, `B` be nonnegative. If `ℓ ^ w.length` times the norm of the `i`-th time
derivative of `K w`, respectively of `f w`, is at most `A`, respectively `B`, for all `i ≤ q`,
all words of length at most `N` and all times, then `ℓ ^ w.length` times the norm of the `i`-th
time derivative of `g w` is at most `2 ^ (N + 1 + q) * A * B` for the same `i`, `w` and times.
`HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps` uses this for
`g = (DₐX)ᵀ f` and for the mean `B = (DₐX) v`. The proof identifies the time derivative of
`g w` with the sum of the Leibniz rule in time of the product words of the time derivatives,
and bounds each product word by `terminalMeanWordProduct_norm_le`. -/
theorem terminalMeanProductWords_timeJet_bound {I : Type*} {T : ℝ} (hT : 0 < T)
    (u : I → Vec3) (N q : ℕ)
    (K : List I → ℝ → Coeff) (f g : List I → ℝ → W)
    (hK : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (K w) Time(T))
    (hf : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (f w) Time(T))
    (hg : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (g w) Time(T))
    (hKd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (K w t) (K (j :: w) t))
    (hfd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (f w t) (f (j :: w) t))
    (hgd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (g w t) (g (j :: w) t))
    (hEq : EqOn (g []) (fun t => (K [] t).coefficientMul (f [] t)) Time(T))
    {ℓ A B : ℝ} (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hKcap : ∀ i ≤ q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (K w) t‖ ≤ A)
    (hFcap : ∀ i ≤ q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (f w) t‖ ≤ B) :
    ∀ i ≤ q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (g w) t‖ ≤ (2 : ℝ) ^ (N + 1 + q) * A * B := by
  intro i hi w hw t ht
  let K' (j : ℕ) (r : List I) := terminalTimeJet T j (K r) t
  let f' (j : ℕ) (r : List I) := terminalTimeJet T j (f r) t
  let g' (j : ℕ) (r : List I) := terminalTimeJet T j (g r) t
  -- `X r`: the Leibniz rule in time, each term a product word of two time derivatives
  let X (r : List I) := ∑ j ∈ Finset.range (i + 1), i.choose j •
    terminalMeanWordProduct (K' j) (f' (i - j)) r
  -- time derivatives of the words are label derivatives of one another
  have hSp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (y : List I → ℝ → HalfHolder Labels E)
      (hy : ∀ r, r.length ≤ N → ContDiffOn ℝ ∞ (y r) Time(T))
      (hyd : ∀ j r, r.length < N → ∀ s ∈ Time(T),
        endpointTorusHasSpatialDerivative (u j) (y r s) (y (j :: r) s))
      (n : ℕ) (j : I) (r : List I) (hr : r.length < N) :
      endpointTorusHasSpatialDerivative (u j) (terminalTimeJet T n (y r) t)
        (terminalTimeJet T n (y (j :: r)) t) :=
    endpointTorusHasSpatialDerivative_iteratedDerivWithin hT (u j)
      ((hy r hr.le).of_le (by simp : (n : ℕ∞ω) ≤ ∞))
      ((hy (j :: r) (by simpa only [List.length_cons] using Nat.succ_le_of_lt hr)).of_le
        (by simp : (n : ℕ∞ω) ≤ ∞)) (hyd j r hr) n le_rfl t ht
  have hXd (j : I) (r : List I) (hr : r.length < N) :
      endpointTorusHasSpatialDerivative (u j) (X r) (X (j :: r)) :=
    terminalMeanWordDeriv_sum _ _ _ _ (fun k _ =>
      terminalMeanWordProduct_spatialDerivative u (K' k) (f' (i - k))
        (hSp K hK hKd k) (hSp f hf hfd (i - k)) j r hr)
  -- the time derivative of `g w` is `X w`: at the empty word by the Leibniz rule in time,
  -- then by induction on the word, because both sides have the same label derivatives
  have hBase : g' i [] = X [] := by
    have hEqTime := iteratedDerivWithin_congr (n := i) hEq ht
    have hh := terminalTimeJet_coefficientMul hT (hK [] (by simp)) (hf [] (by simp)) i t ht
    simpa only [g', X, K', f', terminalMeanWordProduct_nil] using hEqTime.trans hh
  have hWord (r : List I) (hr : r.length ≤ N) : g' i r = X r := by
    induction r with
    | nil => exact hBase
    | cons j r ih =>
        have hl : r.length < N := Nat.lt_of_succ_le hr
        have hh := hSp g hg hgd i j r hl
        change endpointTorusHasSpatialDerivative (u j) (g' i r) (g' i (j :: r)) at hh
        rw [ih hl.le] at hh
        apply HalfHolder.ext
        intro a
        simpa only [zero_smul, toUnitTorus_zero, add_zero] using
          (hh a 0).unique (hXd j r hl a 0)
  change ℓ ^ w.length * ‖g' i w‖ ≤ _
  rw [hWord w hw]
  -- each product word costs `2 ^ (N + 1) * A * B`; the binomial coefficients add up to `2 ^ i`
  have hProd (j : ℕ) (hj : j ∈ Finset.range (i + 1)) :
      ℓ ^ w.length * ‖terminalMeanWordProduct (K' j) (f' (i - j)) w‖ ≤
        (2 : ℝ) ^ (N + 1) * A * B := by
    have hs := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (terminalMeanWordProduct_norm_le (K' j) (f' (i - j)) w hℓ hA hB
      (fun r hr => hKcap j (hs.trans hi) r (hr.trans hw) t ht)
      (fun r hr => hFcap (i - j) ((Nat.sub_le _ _).trans hi) r (hr.trans hw) t ht)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hw)) hA) hB
  refine (terminalMeanWeightedSum_norm_le _ _ _ (pow_nonneg hℓ _) hProd).trans ?_
  rw [terminalMeanChooseSum]
  calc
    _ ≤ (2 : ℝ) ^ q * ((2 : ℝ) ^ (N + 1) * A * B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hi) (by positivity)
    _ = _ := by rw [pow_add (2 : ℝ) (N + 1) q]; ring

set_option maxHeartbeats 3200000 in
/-- Once the fixed-time inverse and the spatial commutators are controlled,
the higher time derivatives of the same label velocity cost no further
spatial derivatives of the source. In detail: let `K`, `Ω`, `g` and `v` be families of curves on
`[0, T]` of half-Hölder coefficients, fields and divergence-free fields, indexed by words, smooth
in time for words of length at most `N`, each member of `j :: w` being the derivative in the
direction `u j` of the member of `w` for words of length less than `N`. Assume the equation
`ℙ(K ∂ₜⁿ⁺¹v) = ℙ(∑ᵢ (n choose i) (∂ₜⁱΩ) ∂ₜⁿ⁻ⁱv + ∂ₜⁿg - ∑ᵢ (n+1 choose i+1) (∂ₜⁱ⁺¹K) ∂ₜⁿ⁻ⁱv)`
for the words of length zero, for all `n < q` and all times. Let `e t` be an isomorphism of the
divergence-free fields equal to `z ↦ ℙ(K(t) z)`, with inverse of norm at most `Ainv`, and let
`K [] t` be coercive with a constant `μ > 0`. All caps carry the weight `ℓ ^ w.length`, for
words of length at most `N` and all times: `hK0` bounds the words of positive length of `K`,
times `Ainv` and `2 * ‖ℙ‖`, by `Kcost`; `hCoeff` bounds the time derivatives up to order `q` of
`K` and `Ω` by `Ccoef`; `hGcap` bounds the time derivatives of order less than `q` of `g` by `G`;
`hV0` bounds `v` by `A₀ * G`. Then the time derivative of order `i ≤ q` of every word of `v` is
at most `(1 + A * (1 + B)) ^ (i + 1) * G`, with `A` and `B` as in the statement.

This is the induction on the time order of Section 2 of the auxiliary note: the source is used
with one time derivative less than `v`, and the exponent depends on the time order only.
`HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps` applies it to the mean
of a step. The proof is the scalar recursion `terminalMeanTimeBound`; its step differentiates
the right side of the equation along words, bounds it by the product rule, and inverts
`ℙ K` at the fixed time with `terminalMeanSpatialInverse_wordBounds`. -/
theorem terminalMeanWords_timeJet_bound {I : Type*} {T : ℝ} (hT : 0 < T)
    (u : I → Vec3) (N q : ℕ)
    (K Ω : List I → ℝ → Coeff) (g : List I → ℝ → W) (v : List I → ℝ → S)
    (hK : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (K w) Time(T))
    (hΩ : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (Ω w) Time(T))
    (hg : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (g w) Time(T))
    (hv : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (v w) Time(T))
    (hKd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (K w t) (K (j :: w) t))
    (hΩd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (Ω w t) (Ω (j :: w) t))
    (hgd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (g w t) (g (j :: w) t))
    (hvd : ∀ j w, w.length < N → ∀ t ∈ Time(T),
      endpointTorusHasSpatialDerivative (u j) (v w t).val (v (j :: w) t).val)
    (hEq : ∀ n < q, ∀ t ∈ Time(T),
      P ((K [] t).coefficientMul (terminalTimeJet T (n + 1) (v []) t).val) = P
        ((∑ i ∈ Finset.range (n + 1), n.choose i • (terminalTimeJet T i (Ω []) t).coefficientMul
          (terminalTimeJet T (n - i) (v []) t).val) + terminalTimeJet T n (g []) t -
          ∑ i ∈ Finset.range (n + 1), (n + 1).choose (i + 1) •
            (terminalTimeJet T (i + 1) (K []) t).coefficientMul (terminalTimeJet T (n - i) (v []) t).val))
    (e : ℝ → S ≃L[ℝ] S)
    (he : ∀ t ∈ Time(T), ∀ z : S, e t z = P ((K [] t).coefficientMul z.val))
    {μ : ℝ} (hμ : 0 < μ)
    (hPos : ∀ t ∈ Time(T), ∀ a z, μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (K [] t) z, z⟫_ℝ)
    {ℓ Ainv Kcost Ccoef G A₀ : ℝ} (hℓ : 0 ≤ ℓ)
    (hInv : ∀ t ∈ Time(T), ‖((e t).symm : S →L[ℝ] S)‖ ≤ Ainv)
    (hKcost : 0 ≤ Kcost) (hCoe : 0 ≤ Ccoef) (hG : 0 ≤ G) (hInit : 0 ≤ A₀)
    (hK0 : ∀ w, 1 ≤ w.length → w.length ≤ N → ∀ t ∈ Time(T),
      Ainv * (ℓ ^ w.length * (2 * ‖Leray‖ * ‖K w t‖)) ≤ Kcost)
    (hCoeff : ∀ i ≤ q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (K w) t‖ ≤ Ccoef ∧
        ℓ ^ w.length * ‖terminalTimeJet T i (Ω w) t‖ ≤ Ccoef)
    (hGcap : ∀ i < q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (g w) t‖ ≤ G)
    (hV0 : ∀ w, w.length ≤ N → ∀ t ∈ Time(T), ℓ ^ w.length * ‖v w t‖ ≤ A₀ * G) :
    let A := max A₀ (Ainv * ‖Leray‖ * (1 + (2 : ℝ) ^ N * Kcost) ^ N)
    let B := (2 : ℝ) ^ (N + 1) * ((2 : ℝ) ^ q + (2 : ℝ) ^ q) * Ccoef
    ∀ i ≤ q, ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖terminalTimeJet T i (v w) t‖ ≤ (1 + A * (1 + B)) ^ (i + 1) * G := by
  intro A B
  have hAinv : 0 ≤ Ainv := (norm_nonneg _).trans (hInv 0 ⟨le_rfl, hT.le⟩)
  have hA : 0 ≤ A := hInit.trans (le_max_left _ _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  -- `V i C`: the weighted time derivatives of order `i` of all words of `v` are at most `C`
  let V (i : ℕ) (C : ℝ) : Prop := ∀ w : List I, w.length ≤ N → ∀ t ∈ Time(T),
    ℓ ^ w.length * ‖terminalTimeJet T i (v w) t‖ ≤ C
  -- the scalar recursion: monotonicity in `C`, the time order zero, and the step
  apply terminalMeanTimeBound (V := V) hA hB hG
  · intro i C C' hcc hh w hw t ht
    exact (hh w hw t ht).trans hcc
  · intro w hw t ht
    simpa only [terminalTimeJet, iteratedDerivWithin_zero] using
      (hV0 w hw t ht).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hG)
  -- the step: the orders `≤ n` are at most `C`; bound the order `n + 1` at the time `t`
  intro n hn C hC hLower w hw t ht
  let U (i : ℕ) (w : List I) : S := terminalTimeJet T i (v w) t
  let U' (i : ℕ) (w : List I) : W := (U i w).val
  let K' (i : ℕ) (w : List I) : Coeff := terminalTimeJet T i (K w) t
  let Ω' (i : ℕ) (w : List I) : Coeff := terminalTimeJet T i (Ω w) t
  let G' (w : List I) : W := terminalTimeJet T n (g w) t
  let R₀ (i : ℕ) (w : List I) : W := terminalMeanWordProduct (Ω' i) (U' (n - i)) w
  let R₁ (i : ℕ) (w : List I) : W := terminalMeanWordProduct (K' (i + 1)) (U' (n - i)) w
  -- `F w`: the label derivative along `w` of the right side of the equation of order `n + 1`
  let F (w : List I) : W :=
    (∑ i ∈ Finset.range (n + 1), n.choose i • R₀ i w) + G' w -
      ∑ i ∈ Finset.range (n + 1), (n + 1).choose (i + 1) • R₁ i w
  have hUf (i : ℕ) (w : List I) (hw : w.length ≤ N) :
      U' i w = terminalTimeJet T i (fun r => (v w r).val) t :=
    (terminalIteratedDerivWithin_clm (uniqueDiffOn_Icc hT) endpointHalfHolderSolenoidal.subtypeL
      (hv w hw) i ht).symm
  have hSp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : List I → ℝ → HalfHolder Labels E)
      (hf : ∀ w, w.length ≤ N → ContDiffOn ℝ ∞ (f w) Time(T))
      (hfd : ∀ j w, w.length < N → ∀ r ∈ Time(T),
        endpointTorusHasSpatialDerivative (u j) (f w r) (f (j :: w) r))
      (i : ℕ) (j : I) (w : List I) (hw : w.length < N) :
      endpointTorusHasSpatialDerivative (u j) (terminalTimeJet T i (f w) t)
        (terminalTimeJet T i (f (j :: w)) t) :=
    endpointTorusHasSpatialDerivative_iteratedDerivWithin hT (u j)
      ((hf w hw.le).of_le (by simp : (i : ℕ∞ω) ≤ ∞))
      ((hf (j :: w) (by simpa only [List.length_cons] using Nat.succ_le_of_lt hw)).of_le
        (by simp : (i : ℕ∞ω) ≤ ∞)) (hfd j w hw) i le_rfl t ht
  have hUd (i : ℕ) (j : I) (w : List I) (hw : w.length < N) :
      endpointTorusHasSpatialDerivative (u j) (U' i w) (U' i (j :: w)) := by
    rw [hUf i w hw.le, hUf i (j :: w) (by simpa only [List.length_cons] using Nat.succ_le_of_lt hw)]
    exact hSp (fun w r => (v w r).val)
      (fun z hz => endpointHalfHolderSolenoidal.subtypeL.contDiff.comp_contDiffOn (hv z hz)) hvd i j w hw
  have hFd (j : I) (w : List I) (hw : w.length < N) :
      endpointTorusHasSpatialDerivative (u j) (F w) (F (j :: w)) := by
    apply terminalMeanWordDeriv_add_sub
    · exact terminalMeanWordDeriv_sum _ _ _ _ (fun i _ =>
        terminalMeanWordProduct_spatialDerivative u (Ω' i) (U' (n - i))
          (hSp Ω hΩ hΩd i) (hUd (n - i)) j w hw)
    · exact hSp g hg hgd n j w hw
    · exact terminalMeanWordDeriv_sum _ _ _ _ (fun i _ =>
        terminalMeanWordProduct_spatialDerivative u (K' (i + 1)) (U' (n - i))
          (hSp K hK hKd (i + 1)) (hUd (n - i)) j w hw)
  -- the weighted words of the right side are at most `G + B * C`, by the product rule
  have hBudget (r : List I) (hr : r.length ≤ N) :
      ℓ ^ r.length * ‖F r‖ ≤ G + B * C := by
    let a := ℓ ^ r.length
    let d := (2 : ℝ) ^ (N + 1) * Ccoef * C
    let R := Finset.range (n + 1)
    let A₁ := ∑ i ∈ R, n.choose i • R₀ i r
    let A₂ := ∑ i ∈ R, (n + 1).choose (i + 1) • R₁ i r
    have ha : 0 ≤ a := pow_nonneg hℓ _
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    have hCap (Kword : List I → Coeff) (i : ℕ)
        (hW : ∀ s, s.length ≤ r.length → ℓ ^ s.length * ‖Kword s‖ ≤ Ccoef) :
        a * ‖terminalMeanWordProduct Kword (U' (n - i)) r‖ ≤ d := by
      refine (terminalMeanWordProduct_norm_le Kword (U' (n - i)) r hℓ hCoe hC hW
        (fun s hs => hLower _ (Nat.sub_le _ _) s (hs.trans hr) t ht)).trans ?_
      dsimp only [d]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ one_le_two (Nat.succ_le_succ hr)) hCoe) hC
    have h₀ : a * ‖A₁‖ ≤ (2 : ℝ) ^ q * d := by
      refine (terminalMeanWeightedSum_norm_le R (fun i => n.choose i) (fun i => R₀ i r) (B := d) ha ?_).trans ?_
      · intro i hi
        have hiN : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        exact hCap (Ω' i) i (fun s hs => (hCoeff i (hiN.trans hn.le) s (hs.trans hr) t ht).2)
      change (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) * d ≤ _
      rw [terminalMeanChooseSum]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hn.le) hd
    have h₁ : a * ‖A₂‖ ≤ (2 : ℝ) ^ q * d := by
      refine (terminalMeanWeightedSum_norm_le R (fun i => (n + 1).choose (i + 1)) (fun i => R₁ i r)
        (B := d) ha ?_).trans ?_
      · intro i hi
        have hiN : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hiQ : i + 1 ≤ q := (Nat.succ_le_succ hiN).trans (Nat.succ_le_of_lt hn)
        exact hCap (K' (i + 1)) i (fun s hs => (hCoeff (i + 1) hiQ s (hs.trans hr) t ht).1)
      exact mul_le_mul_of_nonneg_right ((terminalMeanChoosePositiveSum n).trans
        (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hn))) hd
    change a * ‖A₁ + G' r - A₂‖ ≤ _
    calc
      _ ≤ a * (‖A₁‖ + ‖G' r‖ + ‖A₂‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) ha
      _ ≤ (2 : ℝ) ^ q * d + G + (2 : ℝ) ^ q * d := by
        simp only [mul_add]
        exact add_le_add (add_le_add h₀ (hGcap n hn r hr t ht)) h₁
      _ = _ := by dsimp only [B, d]; ring
  have hEqF : P ((K [] t).coefficientMul (U (n + 1) []).val) = P (F []) := by
    simpa only [U, U', F, R₀, R₁, K', Ω', G', terminalMeanWordProduct_nil] using hEq n hn t ht
  have hEqLeray : Leray ((K [] t).coefficientMul (U (n + 1) []).val) = Leray (F []) :=
    congrArg (fun z : S => z.val) hEqF
  -- invert `z ↦ ℙ(K(t) z)` at the time `t`, at every spatial order
  have hh := terminalMeanSpatialInverse_wordBounds N u (fun r => K r t) F (U (n + 1))
    (e t) (he t ht) hμ (hPos t ht) hEqLeray (fun i r hr => hKd i r hr t ht) hFd (hUd (n + 1))
    hℓ (add_nonneg hG (mul_nonneg hB hC)) hKcost (hInv t ht) hBudget
    (fun r hpos hr => hK0 r hpos hr t ht) w hw
  refine hh.trans ?_
  calc
    _ ≤ Ainv * (‖Leray‖ * (G + B * C)) * (1 + (2 : ℝ) ^ N * Kcost) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hw) (by positivity)
    _ = (Ainv * ‖Leray‖ * (1 + (2 : ℝ) ^ N * Kcost) ^ N) * (G + B * C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg hG (mul_nonneg hB hC))

set_option maxHeartbeats 2600000 in
/-- The integrated negative primitive supplies the order-zero bound of
the same spatial words used in the higher time estimate. In detail: let `rec` be the record of
a mean solve on `[0, T]`, `T ≤ 1`, let `words` be the label derivative words of its label
velocity up to the length `N`, and let `g w` be continuous curves of half-Hölder fields such
that every source word of the record is minus the primitive in time of `g w`. Assume the data
of the two inverses: `K []` is Lipschitz, coercive with a constant `μ > 0` and bounded, `eS t`
is the isomorphism `z ↦ ℙ(K(t) z)` with inverse of norm at most `As`, `eM` is the compression of
the coefficient of the integrated equation on paths with inverse of norm at most `Am`, and
their budget `endpointPhysicalInverseBudget` is at most `Cap`. Let `ℓ > 0`. If `Cap` times the
weighted norm `endpointPhysicalCoefficientWordNorm` of every coefficient word of length between
`1` and `N` is at most `Kcost`, and `ℓ ^ w.length * ‖g w t‖ ≤ G` for all words of length at most
`N` and all times, then `ℓ ^ w.length * ‖words.curve w t‖ ≤ Cap * (1 + 2 ^ N * Kcost) ^ N * G`
for the same words and times. This is the bound (5.14) of the paper for the label velocity, in
terms of `g = (DₐX)ᵀ f`; it is the base of the induction on the time order in
`HierarchyTwistedProfile.selectedMean_timeJetSeminorm_le_of_holderCaps`. The proof bounds the
source words by `T` times the suprema of `g w` and applies the recurrence of the integrated
equation, `endpointPhysicalJetNormRecurrence` and `endpointWeightedPhysicalMeanEstimate`. -/
theorem EndpointPhysicalMeanRecovery.terminalInitialWordBounds {T D L : ℝ} {hT : 0 < T}
    {F M : ℝ × Labels → Vec3 →L[ℝ] Vec3} {force v : Velocity}
    (rec : EndpointPhysicalMeanRecovery hT D L F M force v) (hT₁ : T ≤ 1) (N : ℕ)
    (words : EndpointMeanRecoveredWords hT rec.jets.kineticMixed rec.jets.vorticityMixed
      rec.jets.sourceMixed rec.curve N)
    (g : List (Fin 3) → ℝ → W) (hg : ∀ w, ContinuousOn (g w) Time(T))
    (hgEq : ∀ w, EqOn (rec.jets.source.curve w) (fun r => -endpointPrimitive (g w) r) Time(T))
    {μ LK CK As Am Cap ℓ Kcost G : ℝ} (hμ : 0 < μ) (hLK : 0 ≤ LK)
    (hLip : ∀ t ∈ Time(T), ∀ a b,
      ‖HalfHolder.eval a (rec.jets.kinetic.curve [] t) -
        HalfHolder.eval b (rec.jets.kinetic.curve [] t)‖ ≤ LK * dist a b)
    (hPos : ∀ t ∈ Time(T), ∀ a z,
      μ * ‖z‖ ^ 2 ≤ ⟪HalfHolder.eval a (rec.jets.kinetic.curve [] t) z, z⟫_ℝ)
    (hSup : ∀ t ∈ Time(T), ‖(rec.jets.kinetic.curve [] t).val.1‖ ≤ CK)
    (eS : ℝ → S ≃L[ℝ] S)
    (heS : ∀ t ∈ Time(T), ∀ z : S,
      eS t z = P ((rec.jets.kinetic.curve [] t).coefficientMul z.val))
    (hAs : ∀ t ∈ Time(T), ‖((eS t).symm : S →L[ℝ] S)‖ ≤ As)
    (eM : MixedFixed(T) ≃L[ℝ] MixedFixed(T))
    (heM : (eM : MixedFixed(T) →L[ℝ] MixedFixed(T)) = freezingCompression (endpointStrongMixedLeray T)
      (endpointMixedPathCoefficient hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed [])).coefficientMul
        (endpointStrongMixedLeray_idempotent hT))
    (hAm : ‖(eM.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))‖ ≤ Am)
    (hCap : endpointPhysicalInverseBudget hT.le (rec.jets.kineticMixed []) (rec.jets.vorticityMixed []) As Am ≤ Cap)
    (hℓ : 0 < ℓ) (hKcost : 0 ≤ Kcost) (hG : 0 ≤ G)
    (hCoefficient : ∀ w, 1 ≤ w.length → w.length ≤ N →
      Cap * (ℓ ^ w.length * endpointPhysicalCoefficientWordNorm T rec.jets.kinetic.curve rec.jets.vorticity.curve w) ≤ Kcost)
    (hForce : ∀ w, w.length ≤ N → ∀ t ∈ Time(T), ℓ ^ w.length * ‖g w t‖ ≤ G) :
    ∀ w, w.length ≤ N → ∀ t ∈ Time(T),
      ℓ ^ w.length * ‖words.curve w t‖ ≤ Cap * (1 + (2 : ℝ) ^ N * Kcost) ^ N * G := by
  let K := rec.jets.kinetic.curve
  let Ω := rec.jets.vorticity.curve
  let src := rec.jets.source.curve
  let g₀ := words.curve
  let ΩK (w : List (Fin 3)) := endpointPhysicalCoefficientWordNorm T K Ω w
  have hK (w : List (Fin 3)) : ContinuousOn (K w) Time(T) := (rec.jets.kinetic.smooth w).continuousOn
  have hΩ (w : List (Fin 3)) : ContinuousOn (Ω w) Time(T) := (rec.jets.vorticity.smooth w).continuousOn
  have hs (w : List (Fin 3)) : ContinuousOn (src w) Time(T) := (rec.jets.source.smooth w).continuousOn
  have hv (w : List (Fin 3)) (hw : w.length ≤ N) : ContinuousOn (g₀ w) Time(T) :=
    (words.smooth w hw).continuousOn
  have hAs₀ : 0 ≤ As := (norm_nonneg ((eS 0).symm : S →L[ℝ] S)).trans (hAs 0 ⟨le_rfl, hT.le⟩)
  have hAm₀ : 0 ≤ Am := (norm_nonneg (eM.symm : MixedFixed(T) →L[ℝ] MixedFixed(T))).trans hAm
  have hCap₀ := (endpointPhysicalInverseBudget_nonneg hT.le (rec.jets.kineticMixed [])
    (rec.jets.vorticityMixed []) hAs₀ hAm₀).trans hCap
  -- the recurrence of the integrated equation: each word of the velocity is bounded by its
  -- source word and by the shorter words, with the budget of the two inverses
  have hRec := endpointPhysicalJetNormRecurrence hT rec.jets.kineticMixed rec.jets.vorticityMixed words.mixed
    rec.jets.sourceMixed K Ω src g₀ (fun w _ => hK w) (fun w _ => hΩ w) (fun w _ => hs w) hv
    (fun w _ => ae_of_all _ (rec.jets.source_action w)) words.represents
    (fun w _ => ae_of_all _ (rec.jets.kinetic_action w))
    (fun w _ => ae_of_all _ (rec.jets.vorticity_action w))
    words.fixed words.projected_equation hμ hLK hLip hPos hSup eS heS hAs eM heM hAm
  have hRecCap (w : List (Fin 3)) (hw : w.length ≤ N) : endpointClosedTimeNorm T (g₀ w) ≤ Cap *
      (endpointClosedTimeNorm T (src w) + ((endpointMixedCorrectionPairs w).map fun p =>
        ΩK p.1 * endpointClosedTimeNorm T (g₀ p.2)).sum) := by
    apply (hRec w hw).trans
    apply mul_le_mul_of_nonneg_right hCap
    apply add_nonneg (endpointClosedTimeNorm_nonneg hT.le _)
    apply List.sum_nonneg
    intro x hx
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    have hCoeff : 0 ≤ ΩK p.1 := by
      unfold ΩK endpointPhysicalCoefficientWordNorm
      exact mul_nonneg zero_le_two (add_nonneg (endpointClosedTimeNorm_nonneg hT.le _)
        (mul_nonneg hT.le (endpointClosedTimeNorm_nonneg hT.le _)))
    exact mul_nonneg hCoeff (endpointClosedTimeNorm_nonneg hT.le _)
  -- the source words are primitives in time of the `g w`, and `T ≤ 1`
  have hSource (w : List (Fin 3)) (hw : w.length ≤ N) :
      ℓ ^ w.length * endpointClosedTimeNorm T (src w) ≤ G := by
    have hW : 0 < ℓ ^ w.length := pow_pos hℓ _
    have hForce0 : endpointClosedTimeNorm T (g w) ≤ G / ℓ ^ w.length := by
      apply endpointClosedTimeNorm_le hT.le
      intro t ht
      exact (le_div_iff₀ hW).mpr (by simpa only [mul_comm] using hForce w hw t ht)
    have hSmall (t : ℝ) (ht : t ∈ Time(T)) : ‖src w t‖ ≤ G / ℓ ^ w.length := by
      change ‖rec.jets.source.curve w t‖ ≤ _
      rw [hgEq w ht, norm_neg]
      refine (norm_le_endpointClosedTimeNorm (contDiffOn_endpointPrimitive_succ hT
        (contDiffOn_zero.mpr (hg w))).continuousOn ht).trans ?_
      exact (endpointClosedTimeNorm_endpointPrimitive_le hT.le (hg w)).trans
        ((mul_le_mul_of_nonneg_right hT₁ (endpointClosedTimeNorm_nonneg hT.le _)).trans
          (by simpa only [one_mul] using hForce0))
    rw [mul_comm, ← le_div_iff₀ hW]
    exact endpointClosedTimeNorm_le hT.le hSmall
  -- the weighted recurrence sums to the bound of order zero times `(1 + 2 ^ N * Kcost) ^ |w|`
  have hBound := endpointWeightedPhysicalMeanEstimate hT.le hℓ.le hCap₀ hG hKcost K Ω src g₀
    hSource hCoefficient hRecCap
  intro w hw t ht
  have hbase : 1 ≤ 1 + (2 : ℝ) ^ N * Kcost := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ ℓ ^ w.length * endpointClosedTimeNorm T (g₀ w) :=
      mul_le_mul_of_nonneg_left (norm_le_endpointClosedTimeNorm (hv w hw) ht) (pow_nonneg hℓ.le _)
    _ ≤ Cap * G * (1 + (2 : ℝ) ^ N * Kcost) ^ w.length := hBound w hw
    _ ≤ Cap * G * (1 + (2 : ℝ) ^ N * Kcost) ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase hw) (mul_nonneg hCap₀ hG)
    _ = _ := by ring

end

end TorusEuler
