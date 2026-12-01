/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixAFreezingBounded.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Paper.AppendixAFreezingHolder
public import Euler.Torus.Paper.AppendixAFreezingWordBounds

/-!
# Lemma A.2: the operator and its inverse are bounded on the Hölder spaces of higher order

## Motivation

The last sentence of Lemma A.2 of the paper (Appendix A) says that, for a coefficient `B` of
class `C^{k,1/2}`, the operator `v ↦ ℛ(Bv)` is an isomorphism on the fields of class `C^{k,1/2}`
in the range of the projection `ℛ`. Theorem A.1 uses it to show that the solution of the
endpoint problem is smooth when the data are smooth, which is the regularity of the mean
corrections in Theorem 4.2. Does the library prove this sentence with the norms of the paper,
and not only as a bijection? This module proves that the operator and its inverse are bounded
in the `C^{k,1/2}` norm, in both cases of the lemma. Neither main theorem uses this module.

## The idea

For the operator itself the bound is the product rule: the product of a coefficient and a
field of class `C^{n,1/2}` is of that class, with a bound for its norm, and the projection
commutes with derivatives. For the inverse one differentiates the equation `ℛ(Bv) = f`. Each
coordinate derivative of `v` of order at most `N` solves the same equation, with a right side
made of the derivative of `f` and of products of derivatives of `B` with derivatives of `v` of
lower order. The estimate of order zero, applied to each derivative in turn, gives a
triangular system of inequalities, and an induction on the order bounds every derivative of
`v` by a constant times the norm of `f`. The constant depends on `N`, on the norm of the
inverse of order zero, on the norm of the projection and on the `C^{N,1/2}` norm of `B`.

## Main results

* **lemma** `TorusEuler.paperLemmaA2_spatial_holder_boundedInverse`: the case `H = ℝ³`. For a
  half-Hölder field `B` of linear maps of `ℝ³` on the torus that is of class `C^{n+1,1/2}` and
  satisfies `B(a)w·w ≥ μ|w|²`, `μ > 0`, the bijection `v ↦ ℙ(Bv)` of the divergence-free
  half-Hölder fields has an inverse that maps `C^{n+1,1/2}` to itself, with
  `‖v‖ ≤ C ‖ℙ(Bv)‖` in the `C^{n+1,1/2}` norm, for a constant `C` that depends on `B` and `n`.
* **lemma** `TorusEuler.paperLemmaA2_mixed_holder_boundedInverse`: the same for fields of
  paths in `L²((0, 1]; ℝ³)`, the projection `ℙ𝒬`, and coercivity on paths of zero time mean.
* **lemma** `TorusEuler.paperLemmaA2_spatial_holder_boundedForward`: for `B` of class
  `C^{n,1/2}`, `n ≥ 0`, the map `v ↦ ℙ(Bv)` sends `C^{n,1/2}` to itself with
  `‖ℙ(Bv)‖ ≤ C ‖v‖` in that norm. No coercivity is assumed.
* **lemma** `TorusEuler.paperLemmaA2_mixed_holder_boundedForward`: the same for fields of
  paths and the projection `ℙ𝒬`.

## Relations

The inverses of order zero are `TorusEuler.paperLemmaA2_spatial_holder` and
`TorusEuler.paperLemmaA2_mixed_holder` (`Euler.Torus.Paper.AppendixAFreezingHolder`). The
differentiated equations are `TorusEuler.endpointSpatialAllFiniteMixedDerivatives`, and each
of them is estimated by `TorusEuler.norm_endpointSpatialMixedDerivative_le_of_equation`
(`Euler.Torus.Endpoint.SpatialDerivativeHierarchy`). The induction on the order is
`TorusEuler.paperA2_wordNorm_le` (`Euler.Torus.Paper.AppendixAFreezingWordBounds`). The passage
between coordinate derivatives on the torus and the `C^{n,1/2}` norm of a periodic function on
`ℝ³` is `TorusEuler.exists_halfHolderWords_norm_le` and
`TorusEuler.exists_spatialHolderHalfNorm_le_of_word_bounds`. The forward bound uses
`TorusEuler.spatialHolderHalf_bilinear` and
`TorusEuler.spatialHolderHalf_halfHolderProjectionLift`. These four theorems strengthen
`TorusEuler.paperLemmaA2_spatial_holder_restriction` and
`TorusEuler.paperLemmaA2_mixed_holder_restriction`, which state the bijection without bounds.
No other module of the library imports this one.

## What stays open

The constants are not uniform in the coefficient: they depend on `B` through its `C^{k,1/2}`
norm and through the inverse of order zero. Only at order zero does the paper give, and the
library prove, a bound that is polynomial in the data, the estimate (A.5). The fields are
periodic functions on `ℝ³` that come from half-Hölder fields on the torus, and the time
interval of the paths is `(0, 1]`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped ContDiff InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "Paths" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) 1))
local notation "lift(" f ")" => (fun x : Vec3 => HalfHolder.eval (toUnitTorus x) f)

set_option maxHeartbeats 1500000 in
private theorem freezingHigherHolderBound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : HalfHolder A H →L[ℝ] HalfHolder A H) (hP : ∀ z, P (P z) = P z)
    (hWeak : ∀ z, ‖freezingHaarEmbedding (P z)‖ ≤ ‖freezingHaarEmbedding z‖)
    (hPair : ∀ z (w : freezingFixedSpace P),
      ⟪freezingHaarEmbedding (P z), freezingHaarEmbedding w.val⟫_ℝ =
        ⟪freezingHaarEmbedding z, freezingHaarEmbedding w.val⟫_ℝ)
    (hTrans : ∀ a z, P (HalfHolder.torusTranslate a z) = HalfHolder.torusTranslate a (P z))
    (B : HalfHolder A (H →L[ℝ] H)) (e : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P)
    (he : (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
      freezingCompression P B.coefficientMul hP)
    {μ : ℝ} (hμ : 0 < μ) (hCoercive : ∀ (z : freezingFixedSpace P) a,
      μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a B (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ)
    (N : ℕ) (hB : SpatialHolderHalf N lift(B)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : freezingFixedSpace P, SpatialHolderHalf N lift(f.val) →
      SpatialHolderHalf N lift((e.symm f).val) ∧
        spatialHolderHalfNorm N lift((e.symm f).val) ≤ C * spatialHolderHalfNorm N lift(f.val) := by
  let a := ‖(e.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P)‖
  let b := Real.sqrt 2 * spatialHolderHalfNorm N lift(B)
  let K := max 1 (a * (1 + ‖P‖ * ((2 : ℝ) ^ N * (2 * b)))) ^ (N + 1)
  have ha : 0 ≤ a := (e.symm : freezingFixedSpace P →L[ℝ] freezingFixedSpace P).opNorm_nonneg
  have hb : 0 ≤ b := mul_nonneg (Real.sqrt_nonneg _) (nonneg_spatialHolderHalfNorm _ _ hB)
  have hK : 0 ≤ K := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  -- the coordinate derivatives of `B` on the torus, bounded by its `C^{N,1/2}` norm
  obtain ⟨Bjet, hB₀, hBjet, hBnorm⟩ := exists_halfHolderWords_norm_le hB
  -- the constant that converts bounds for coordinate derivatives into the `C^{N,1/2}` norm
  obtain ⟨C, hC, hBound⟩ := exists_spatialHolderHalfNorm_le_of_word_bounds (E := H) N
  refine ⟨C * K * Real.sqrt 2, by positivity, ?_⟩
  intro f hf
  let F := Real.sqrt 2 * spatialHolderHalfNorm N lift(f.val)
  have hF : 0 ≤ F := mul_nonneg (Real.sqrt_nonneg _) (nonneg_spatialHolderHalfNorm _ _ hf)
  obtain ⟨Fjet, hF₀, hFjet, hFnorm⟩ := exists_halfHolderWords_norm_le hf
  let v := e.symm f
  have hV : P v.val = v.val := (mem_freezingFixedSpace _ _).mp v.property
  have hEq : P ((Bjet []).coefficientMul v.val) = Fjet [] := by
    rw [hB₀, hF₀, ← freezingCompression_val P B.coefficientMul hP v]
    have heval : e v = freezingCompression P B.coefficientMul hP v := DFunLike.congr_fun he v
    rw [← heval, e.apply_symm_apply]
  have heJet : (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
      freezingCompression P (Bjet []).coefficientMul hP := by rwa [hB₀]
  have hCoerciveJet (z : freezingFixedSpace P) (x : A) :
      μ * ‖HalfHolder.eval x z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval x (Bjet []) (HalfHolder.eval x z.val), HalfHolder.eval x z.val⟫_ℝ := by
    rw [hB₀]
    exact hCoercive z x
  -- the coordinate derivatives `w` of the solution, each with its differentiated equation
  obtain ⟨w, hw, hfix, hEqJet, hDer⟩ := endpointSpatialAllFiniteMixedDerivatives P hP 1 zero_le_one
    (fun z => by simpa only [one_mul] using hWeak z) hPair Bjet Fjet v.val coordinateDirection
    (fun i r z => hTrans (toUnitTorus (r • coordinateDirection i)) z) hV hEq e heJet
    hμ hCoerciveJet N hBjet hFjet
  -- the triangular recurrence bounds every derivative of the solution by `K F`
  have hNorm := paperA2_wordNorm_le N a ‖P‖ b F
    ha P.opNorm_nonneg hb hF (fun l => ‖Bjet l‖) (fun l => ‖Fjet l‖) (fun l => ‖w l‖)
    (fun l hl => ⟨norm_nonneg (Bjet l), hBnorm l hl⟩) hFnorm
    (fun l hl => norm_endpointSpatialMixedDerivative_le_of_equation
      P hP Bjet Fjet w l (hfix l hl) (hEqJet l hl) e heJet)
  have hReg := (hasSpatialHolderWords_iff_spatialHolderHalf N v.val).1 ⟨w, hw, hDer⟩
  have hv := hBound w (K * F) (mul_nonneg hK hF) hDer hNorm
  rw [hw] at hv
  refine ⟨hReg, hv.trans_eq ?_⟩
  dsimp only [F]
  ring

private theorem freezingHolderOne {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : Vec3 → H} {n : ℕ} (hf : SpatialHolderHalf (n + 1) f) : SpatialHolderHalf 1 f := by
  refine ⟨hf.1.of_le ?_, fun j hj => hf.2 j (hj.trans (Nat.succ_le_succ (Nat.zero_le n)))⟩
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

set_option maxHeartbeats 2000000 in
/-- The compressed spatial inverse is bounded in the genuine positive-order Hölder norm. Let
`B` be a half-Hölder field of linear maps of `ℝ³` on the torus whose lift to `ℝ³` is of class
`C^{n+1,1/2}`, with `B(a)w·w ≥ μ|w|²` for all `a` and `w`, `μ > 0`. Then `v ↦ ℙ(Bv)` is a
continuous linear bijection `e` of the half-Hölder fields fixed by the Leray projection `ℙ`,
and there is a constant `C ≥ 0` such that, for every `f` in that space of class `C^{n+1,1/2}`,
the solution `e⁻¹f` is of class `C^{n+1,1/2}` and its `C^{n+1,1/2}` norm is at most `C` times
that of `f`. This is the inverse half of the last sentence of Lemma A.2 for `H = ℝ³`. The
proof differentiates the equation along coordinate words, bounds each derivative by the
estimate of order zero, and closes the triangular recurrence with `paperA2_wordNorm_le`. The
constant depends on `B`, `μ` and `n`. -/
theorem paperLemmaA2_spatial_holder_boundedInverse {μ : ℝ} (hμ : 0 < μ)
    (B : HalfHolder A (Vec3 →L[ℝ] Vec3))
    (hCoercive : ∀ a w, μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ)
    (n : ℕ) (hB : SpatialHolderHalf (n + 1) lift(B)) :
    let P := endpointStrongSpatialLeray
    ∃ e : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P,
      (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
        freezingCompression P B.coefficientMul endpointStrongSpatialLeray_idempotent ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : freezingFixedSpace P, SpatialHolderHalf (n + 1) lift(f.val) →
        SpatialHolderHalf (n + 1) lift((e.symm f).val) ∧
          spatialHolderHalfNorm (n + 1) lift((e.symm f).val) ≤
            C * spatialHolderHalfNorm (n + 1) lift(f.val) := by
  dsimp only
  obtain ⟨_, _, hInverse⟩ := paperLemmaA2_spatial_holder
  obtain ⟨e, he, _⟩ := hInverse B hμ (freezingHolderOne hB) hCoercive
  exact ⟨e, he, freezingHigherHolderBound endpointStrongSpatialLeray endpointStrongSpatialLeray_idempotent
    endpointStrongSpatialLeray_haar_norm_le endpointStrongSpatialLeray_pairing
    endpointStrongSpatialLeray_torusTranslate B e he hμ (fun z a => hCoercive a _) (n + 1) hB⟩

set_option maxHeartbeats 12000000 in
/-- The time-path inverse on the mixed fixed space satisfies the same higher Hölder conclusion.
Let `B` be a half-Hölder field on the torus of bounded operators on the paths
`L²((0, 1]; ℝ³)` whose lift is of class `C^{n+1,1/2}`, with `⟨B(a)w, w⟩ ≥ μ‖w‖²` for all `a` and
all paths `w` of zero time integral, `μ > 0`. Then `v ↦ ℙ𝒬(Bv)` is a continuous linear bijection
`e` of the half-Hölder fields of paths fixed by `ℙ𝒬`, and there is `C ≥ 0` such that, for every
`f` in that space of class `C^{n+1,1/2}`, the solution `e⁻¹f` is of class `C^{n+1,1/2}` with
norm at most `C` times that of `f`. This is the inverse half of the last sentence of Lemma A.2
for paths; the proof is that of `paperLemmaA2_spatial_holder_boundedInverse`. -/
theorem paperLemmaA2_mixed_holder_boundedInverse {μ : ℝ} (hμ : 0 < μ)
    (B : HalfHolder A (Paths →L[ℝ] Paths))
    (hCoercive : ∀ a w, endpointIntegral 1 w = 0 → μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ)
    (n : ℕ) (hB : SpatialHolderHalf (n + 1) lift(B)) :
    let Q := endpointStrongMixedLeray 1
    ∃ e : freezingFixedSpace Q ≃L[ℝ] freezingFixedSpace Q,
      (e : freezingFixedSpace Q →L[ℝ] freezingFixedSpace Q) =
        freezingCompression Q B.coefficientMul (endpointStrongMixedLeray_idempotent zero_lt_one) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ f : freezingFixedSpace Q, SpatialHolderHalf (n + 1) lift(f.val) →
        SpatialHolderHalf (n + 1) lift((e.symm f).val) ∧
          spatialHolderHalfNorm (n + 1) lift((e.symm f).val) ≤
            C * spatialHolderHalfNorm (n + 1) lift(f.val) := by
  dsimp only
  obtain ⟨_, _, hInverse⟩ := paperLemmaA2_mixed_holder
  obtain ⟨e, he, _⟩ := hInverse B hμ (freezingHolderOne hB) hCoercive
  have hc (z : freezingFixedSpace (endpointStrongMixedLeray 1)) (x : A) :
      μ * ‖HalfHolder.eval x z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval x B (HalfHolder.eval x z.val), HalfHolder.eval x z.val⟫_ℝ := by
    apply hCoercive x
    have hz := (mem_freezingFixedSpace _ _).mp z.property
    rw [← hz]
    exact endpointStrongMixedLeray_timeIntegral_eq_zero zero_lt_one z.val x
  exact ⟨e, he, freezingHigherHolderBound (endpointStrongMixedLeray 1)
    (endpointStrongMixedLeray_idempotent zero_lt_one)
    (endpointStrongMixedLeray_haar_norm_le zero_lt_one) (endpointStrongMixedLeray_pairing zero_lt_one)
    (endpointStrongMixedLeray_torusTranslate 1) B e he hμ hc (n + 1) hB⟩

private theorem freezingHolderBoundedForward {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (P : HalfHolder A H →L[ℝ] HalfHolder A H) (hComm : CommutesTorusLineDerivatives P)
    (B : HalfHolder A (H →L[ℝ] H)) (n : ℕ) (hB : SpatialHolderHalf n lift(B)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : freezingFixedSpace P, SpatialHolderHalf n lift(v.val) →
      SpatialHolderHalf n lift(P (B.coefficientMul v.val)) ∧
        spatialHolderHalfNorm n lift(P (B.coefficientMul v.val)) ≤ C * spatialHolderHalfNorm n lift(v.val) := by
  let ev : (H →L[ℝ] H) →L[ℝ] H →L[ℝ] H := (ContinuousLinearMap.apply ℝ H).flip
  let Cprod := 3 * ((n : ℝ) + 1) * ‖ev‖ * (2 : ℝ) ^ n * spatialHolderHalfNorm n lift(B)
  let Cproj := 2 * Real.sqrt 2 * ‖P‖
  have hB₀ := nonneg_spatialHolderHalfNorm _ _ hB
  have hCproj : 0 ≤ Cproj := by positivity
  refine ⟨Cproj * Cprod, by positivity, ?_⟩
  intro v hv
  let M := B.coefficientMul v.val
  have heq : lift(M) = (fun x => ev (HalfHolder.eval (toUnitTorus x) B)
      (HalfHolder.eval (toUnitTorus x) v.val)) := by
    funext x
    exact HalfHolder.eval_coefficientMul B v.val (toUnitTorus x)
  have hMul := spatialHolderHalf_bilinear ev hB hv
  rw [← heq] at hMul
  have hM₀ := (spatialHolderHalf_zero_of_halfHolder M).1
  have hPer : SpatiallyPeriodic lift(M) := by
    intro k x
    exact congrArg (fun a => HalfHolder.eval a M) ((toUnitTorus_eq_iff _ _).mpr ⟨k, rfl⟩)
  have hOut := spatialHolderHalf_halfHolderProjectionLift n P hComm hPer hMul.1
  rw [halfHolderProjectionLift_eq_of_descent P hPer hM₀ M (fun _ => rfl)] at hOut
  refine ⟨hOut.1, hOut.2.trans ((mul_le_mul_of_nonneg_left hMul.2 hCproj).trans_eq ?_)⟩
  change Cproj * (Cprod * spatialHolderHalfNorm n lift(v.val)) = _
  exact (mul_assoc Cproj Cprod _).symm

/-- The compressed spatial multiplication operator is bounded on each higher Hölder space. Let
`B` be a half-Hölder field of linear maps of `ℝ³` on the torus whose lift is of class
`C^{n,1/2}`. Then there is `C ≥ 0` such that, for every half-Hölder field `v` fixed by the Leray
projection `ℙ` and of class `C^{n,1/2}`, the field `ℙ(Bv)` is of class `C^{n,1/2}` and its norm
is at most `C` times that of `v`. This is the forward half of the last sentence of Lemma A.2
for `H = ℝ³`. The proof is the product rule in `C^{n,1/2}` and the fact that `ℙ` commutes with
derivatives along lines. -/
theorem paperLemmaA2_spatial_holder_boundedForward (B : HalfHolder A (Vec3 →L[ℝ] Vec3))
    (n : ℕ) (hB : SpatialHolderHalf n lift(B)) :
    let P := endpointStrongSpatialLeray
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : freezingFixedSpace P, SpatialHolderHalf n lift(v.val) →
      SpatialHolderHalf n lift(P (B.coefficientMul v.val)) ∧
        spatialHolderHalfNorm n lift(P (B.coefficientMul v.val)) ≤ C * spatialHolderHalfNorm n lift(v.val) :=
  freezingHolderBoundedForward endpointStrongSpatialLeray
    endpointStrongSpatialLeray_preserves_torusDirectionalDerivative B n hB

/-- The compressed time-path multiplication operator is bounded on each higher Hölder space.
This is `paperLemmaA2_spatial_holder_boundedForward` for a field `B` of bounded operators on
the paths `L²((0, 1]; ℝ³)` and the projection `ℙ𝒬`: for `B` of class `C^{n,1/2}` the map
`v ↦ ℙ𝒬(Bv)` sends the fixed fields of class `C^{n,1/2}` to fields of that class, with a bound
for the norm. That `ℙ𝒬` commutes with derivatives along lines follows from its commutation
with translations and its bound in `L²`. -/
theorem paperLemmaA2_mixed_holder_boundedForward (B : HalfHolder A (Paths →L[ℝ] Paths))
    (n : ℕ) (hB : SpatialHolderHalf n lift(B)) :
    let Q := endpointStrongMixedLeray 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : freezingFixedSpace Q, SpatialHolderHalf n lift(v.val) →
      SpatialHolderHalf n lift(Q (B.coefficientMul v.val)) ∧
        spatialHolderHalfNorm n lift(Q (B.coefficientMul v.val)) ≤ C * spatialHolderHalfNorm n lift(v.val) := by
  apply freezingHolderBoundedForward (endpointStrongMixedLeray 1) _ B n hB
  intro u f df hf
  exact freezingProjection_preserves_torusDirectionalDerivative_of_haar_bound
    (endpointStrongMixedLeray 1) 1 zero_le_one
    (fun z => by simpa only [one_mul] using endpointStrongMixedLeray_haar_norm_le zero_lt_one z)
    u (fun h z => endpointStrongMixedLeray_torusTranslate 1 (toUnitTorus (h • u)) z) f df hf

end

end TorusEuler
