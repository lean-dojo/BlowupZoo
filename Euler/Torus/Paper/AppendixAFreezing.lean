/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/PaperAppendixAFreezing.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ConcreteInverses
public import Euler.Torus.Endpoint.ConcreteSpatialBootstrap
public import Euler.Torus.Hierarchy.PhaseJetBounds

/-!
# Lemma A.2 (spatial freezing): the two inverses on half-Hölder fields

## Motivation

Lemma A.2 of the paper (Appendix A, "Spatial freezing") inverts an operator `v ↦ ℛ(Bv)` on
Hölder fields on the torus, where `ℛ` is a projection and `B(a)` is a coercive field of bounded
operators. It has two cases: `H = ℝ³` with the Leray projection `ℛ = ℙ`, and
`H = L²((0, 1]; ℝ³)` with `ℛ = ℙ𝒬`, where `𝒬` subtracts the mean in time. Theorem A.1 uses both
to solve the endpoint problem of Theorem 4.2, which gives the mean corrections of every step of
the construction. Does the library prove the two cases, with the estimate (A.5) and with the
assertion on higher derivatives? This module states them for fields in the Banach space of
bounded half-Hölder functions on the torus. Neither main theorem uses this module.

## The idea

The paper freezes the coefficient at a point. The frozen operator is a Fourier multiplier with
a coercive symbol, so it is inverted mode by mode, and kernel bounds for the multiplier give
the Hölder estimate. A cutoff near the point makes the difference between `B` and its frozen
value small; the part away from the point is of lower order and is absorbed by interpolation
with the `L²` bound that coercivity gives. A continuity argument from the identity to `B` then
gives existence. All of this is done in the folder `Endpoint/`, which produces the inverse as
a bounded operator with a bound for its norm. Here that bound is turned into the estimate of
the paper, `‖v‖ ≤ C (2 + μ⁻¹ + sup‖B‖ + L)^145 ‖ℛ(Bv)‖`, with the fixed power `145`. For the
higher derivatives one differentiates the equation `ℛ(Bv) = f`: a derivative of `v` solves the
same equation with a right side that contains only lower derivatives of `v`, so the solution
has as many derivatives as `B` and `f` have.

## Main results

* **lemma** `TorusEuler.paperLemmaA2_spatial`: the case `H = ℝ³`. There is a constant `C` such
  that, for every half-Hölder field `B` of linear maps of `ℝ³` on the torus that is Lipschitz
  with constant `L` and satisfies `B(a)w·w ≥ μ|w|²` for all `a` and `w`, with `μ > 0`, the map
  `v ↦ ℙ(Bv)` is a continuous linear bijection of the divergence-free half-Hölder fields, and
  `‖v‖ ≤ C (2 + μ⁻¹ + sup‖B‖ + L)^145 ‖ℙ(Bv)‖`.
* **lemma** `TorusEuler.paperLemmaA2_mixed`: the case `H = L²((0, 1]; ℝ³)`. The same for a
  field `B` of bounded operators on paths, with coercivity asked only on paths of zero time
  mean, and the projection `ℙ𝒬`.
* **definition** `TorusEuler.HasSpatialHolderWords`: `HasSpatialHolderWords n f` says that the
  half-Hölder field `f` has half-Hölder coordinate derivatives of all orders up to `n`, given
  as a family indexed by words in the three coordinates.
* **lemma** `TorusEuler.paperLemmaA2_spatial_higher`: in the case `H = ℝ³`, if `B` and the right
  side `f` have derivatives up to order `n` in this sense, then exactly one solution `v` of
  `ℙ(Bv) = f` has them too.
* **lemma** `TorusEuler.paperLemmaA2_mixed_higher`: the same in the case of paths.

## Relations

The two inverses are `TorusEuler.exists_endpointSpatialLerayInverse` and
`TorusEuler.exists_endpointMixedLerayInverse` (`Euler.Torus.Endpoint.ConcreteInverses`), whose
bound is for the operator norm of the inverse, with the base `4 + μ⁻¹ + sup‖B‖ + L`. The
derivatives come from `TorusEuler.endpointStrongSpatialLeray_allSpatialDerivatives` and
`TorusEuler.endpointStrongMixedLeray_allSpatialDerivatives`
(`Euler.Torus.Endpoint.ConcreteSpatialBootstrap`). `Euler.Torus.Paper.AppendixAFreezingHolder`
restates all four theorems for functions on `ℝ³` with the Hölder norms of the paper, and
`Euler.Torus.Paper.AppendixAFreezingBounded` adds the bounds on the spaces of higher order.
The working proof of Theorem 4.2 calls the two inverses of `Endpoint/` directly.

## What stays open

The coefficient is half-Hölder and Lipschitz, and its size is measured by its supremum and its
Lipschitz constant; the paper asks for `B` in `C^{1,1/2}` and uses the `C¹` norm. The constant
`C` is not computed. The theorems on higher derivatives give existence and uniqueness of the
solution with its derivatives, and no bound for the derivatives; the bounds are in
`Euler.Torus.Paper.AppendixAFreezingBounded`. The time interval of the paths is `(0, 1]`.
-/

@[expose] public section

open MeasureTheory Set UnitAddTorus
open scoped InnerProductSpace

namespace TorusEuler

noncomputable section

local notation "A" => UnitAddTorus (Fin 3)
local notation "Paths" => Lp Vec3 2 (volume.restrict (Ioc (0 : ℝ) 1))
local notation "P" => endpointStrongSpatialLeray
local notation "Q" => endpointStrongMixedLeray 1

private theorem freezingScale_four_le_double {μ S L : ℝ} (hμ : 0 < μ)
    (hS : 0 ≤ S) (hL : 0 ≤ L) :
    4 + μ⁻¹ + S + L ≤ 2 * (2 + μ⁻¹ + S + L) := by
  linarith only [inv_nonneg.mpr hμ.le, hS, hL]

private theorem appendixInversePointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] E) {μ M S L : ℝ} (hμ : 0 < μ) (hM : 0 ≤ M) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hNorm : ‖(e.symm : E →L[ℝ] E)‖ ≤ M * (4 + μ⁻¹ + S + L) ^ (145 : ℕ)) (v : E) :
    ‖v‖ ≤ M * 2 ^ (145 : ℕ) * (2 + μ⁻¹ + S + L) ^ (145 : ℕ) * ‖e v‖ := by
  have hcomp : ‖v‖ ≤ ‖(e.symm : E →L[ℝ] E)‖ * ‖e v‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
      using (e.symm : E →L[ℝ] E).le_opNorm (e v)
  have hPow := pow_le_pow_left₀ (show 0 ≤ 4 + μ⁻¹ + S + L by positivity)
    (freezingScale_four_le_double hμ hS hL) 145
  apply hcomp.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine hNorm.trans ((mul_le_mul_of_nonneg_left hPow hM).trans_eq ?_)
  rw [mul_pow, mul_assoc]

private theorem appendixCompression_solve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (proj B : E →L[ℝ] E) (hP : ∀ f, proj (proj f) = proj f)
    (e : freezingFixedSpace proj ≃L[ℝ] freezingFixedSpace proj)
    (he : (e : freezingFixedSpace proj →L[ℝ] freezingFixedSpace proj) = freezingCompression proj B hP)
    (f : freezingFixedSpace proj) :
    proj (B (e.symm f).val) = f.val ∧
      ∀ u : freezingFixedSpace proj, proj (B u.val) = f.val → u = e.symm f := by
  have heval (v : freezingFixedSpace proj) : (e v).val = proj (B v.val) :=
    congrArg Subtype.val (DFunLike.congr_fun he v)
  have hsolve : proj (B (e.symm f).val) = f.val := by rw [← heval, e.apply_symm_apply]
  exact ⟨hsolve, fun u hu => e.injective (Subtype.ext ((heval u).trans (hu.trans (hsolve.symm.trans (heval _).symm))))⟩

/-- The spatial clause of Lemma A.2, with a fixed polynomial in the
coercivity, sup-norm and Lipschitz constants.

There is a constant `C ≥ 0` with the following property. Let `B` be a half-Hölder field of
linear maps of `ℝ³` on the torus, Lipschitz with constant `L ≥ 0`, with `B(a)w·w ≥ μ|w|²` for
all points `a` and vectors `w`, where `μ > 0`. Then `v ↦ ℙ(Bv)`, with `ℙ` the Leray projection,
is a continuous linear bijection `e` of the space of half-Hölder fields fixed by `ℙ` (the
divergence-free ones), and every such `v` satisfies
`‖v‖ ≤ C (2 + μ⁻¹ + sup‖B‖ + L)^145 ‖e v‖`. This is the first case of Lemma A.2 with the
estimate (A.5), for the power `p = 145`.

Theorem A.1 uses it at each fixed time, with `B = K(t)`, to recover a velocity that is
continuous in time. The proof takes the inverse and the bound for its operator norm from
`exists_endpointSpatialLerayInverse` and enlarges the constant by `2^145`, since
`4 + s ≤ 2 (2 + s)`. -/
theorem paperLemmaA2_spatial :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : HalfHolder A (Vec3 →L[ℝ] Vec3)) {μ L : ℝ},
      0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a w, μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ) →
      ∃ e : freezingFixedSpace P ≃L[ℝ] freezingFixedSpace P,
        (e : freezingFixedSpace P →L[ℝ] freezingFixedSpace P) =
          freezingCompression P B.coefficientMul endpointStrongSpatialLeray_idempotent ∧
        ∀ v : freezingFixedSpace P, ‖v‖ ≤
          C * (2 + μ⁻¹ + ‖B.val.1‖ + L) ^ (145 : ℕ) * ‖e v‖ := by
  obtain ⟨C, hC, hInv⟩ := exists_endpointSpatialLerayInverse
  refine ⟨C * 2 ^ (145 : ℕ), by positivity, ?_⟩
  intro B μ L hμ hL hLip hCoercive
  obtain ⟨e, he, hNorm⟩ := hInv B hμ hL hLip hCoercive
  exact ⟨e, he, appendixInversePointwise e hμ hC (norm_nonneg _) hL hNorm⟩

set_option maxHeartbeats 12000000 in
/-- The time-path clause of Lemma A.2, restricted to time-mean-zero fields
by the same mixed projection as Appendix A.

There is a constant `C ≥ 0` with the following property. Let `B` be a half-Hölder field on the
torus of bounded operators on the paths `L²((0, 1]; ℝ³)`, Lipschitz with constant `L ≥ 0`, with
`⟨B(a)w, w⟩ ≥ μ‖w‖²` for all points `a` and all paths `w` of zero time integral, where `μ > 0`.
Then `v ↦ ℙ𝒬(Bv)` is a continuous linear bijection `e` of the space of half-Hölder fields of
paths fixed by `ℙ𝒬` (divergence free, with zero mean in time), and every such `v` satisfies
`‖v‖ ≤ C (2 + μ⁻¹ + sup‖B‖ + L)^145 ‖e v‖`. This is the second case of Lemma A.2 with (A.5).

Theorem A.1 uses it with `B = K - JΩ` to solve the endpoint problem in space and time at once.
The proof takes the inverse from `exists_endpointMixedLerayInverse` on the interval of length
one and enlarges the constant by `2^145`. -/
theorem paperLemmaA2_mixed :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : HalfHolder A (Paths →L[ℝ] Paths)) {μ L : ℝ},
      0 < μ → 0 ≤ L →
      (∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b) →
      (∀ a w, endpointIntegral 1 w = 0 → μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ) →
      ∃ e : freezingFixedSpace Q ≃L[ℝ] freezingFixedSpace Q,
        (e : freezingFixedSpace Q →L[ℝ] freezingFixedSpace Q) =
          freezingCompression Q B.coefficientMul (endpointStrongMixedLeray_idempotent zero_lt_one) ∧
        ∀ v : freezingFixedSpace Q, ‖v‖ ≤
          C * (2 + μ⁻¹ + ‖B.val.1‖ + L) ^ (145 : ℕ) * ‖e v‖ := by
  obtain ⟨C, hC, hInv⟩ := exists_endpointMixedLerayInverse (T := 1) zero_lt_one
  refine ⟨C * 2 ^ (145 : ℕ), by positivity, ?_⟩
  intro B μ L hμ hL hLip hCoercive
  obtain ⟨e, he, hNorm⟩ := hInv B hμ hL hLip hCoercive
  exact ⟨e, he, appendixInversePointwise e hμ hC (norm_nonneg _) hL hNorm⟩

/-- The data of a finite family of actual spatial Hölder derivative
words, as in the higher-order assertion of Lemma A.2. `HasSpatialHolderWords n f` says that
there is a family `w` of half-Hölder fields on the torus, indexed by the words in the
coordinates `0, 1, 2`, with `w [] = f` and such that, for every word `t` of length less than `n`
and every coordinate `i`, the field `w (i :: t)` is the derivative of `w t` in the direction
`eᵢ` along every line. So `f` has half-Hölder derivatives of all orders up to `n`; this plays
the role of `f ∈ C^{n,1/2}`. -/
def HasSpatialHolderWords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : HalfHolder A E) : Prop :=
  ∃ w : List (Fin 3) → HalfHolder A E, w [] = f ∧
    ∀ (i : Fin 3) (t : List (Fin 3)), t.length < n →
      endpointTorusHasSpatialDerivative (coordinateDirection i) (w t) (w (i :: t))

/-- The spatial Hölder inverse preserves every finite number of
coordinate derivative words. Let `B` be as in `paperLemmaA2_spatial`, and let `B` and a
half-Hölder field `f` fixed by the Leray projection `ℙ` have derivatives up to order `n`
(`HasSpatialHolderWords`). Then there is exactly one half-Hölder field `v` fixed by `ℙ` that
solves `ℙ(Bv) = f` and has derivatives up to order `n`. This is the last assertion of Lemma A.2
for `H = ℝ³`, as a statement of existence and uniqueness; it gives the smoothness of the
solution of Theorem A.1 for smooth data. The proof takes `v` from the inverse of
`exists_endpointSpatialLerayInverse` and its derivatives from
`endpointStrongSpatialLeray_allSpatialDerivatives`, which differentiates the equation word by
word. -/
theorem paperLemmaA2_spatial_higher {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (B : HalfHolder A (Vec3 →L[ℝ] Vec3))
    (hLip : ∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b)
    (hCoercive : ∀ a w, μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ)
    (n : ℕ) (hB : HasSpatialHolderWords n B) (f : freezingFixedSpace P)
    (hf : HasSpatialHolderWords n f.val) :
    ∃! v : freezingFixedSpace P, P (B.coefficientMul v.val) = f.val ∧ HasSpatialHolderWords n v.val := by
  obtain ⟨_, _, hInv⟩ := exists_endpointSpatialLerayInverse
  obtain ⟨e, he, _⟩ := hInv B hμ hL hLip hCoercive
  let v := e.symm f
  have hV : P v.val = v.val := (mem_freezingFixedSpace _ _).mp v.property
  obtain ⟨heq, hSame⟩ := appendixCompression_solve P B.coefficientMul endpointStrongSpatialLeray_idempotent e he f
  obtain ⟨Bjet, hB₀, hBjet⟩ := hB
  obtain ⟨Fjet, hF₀, hFjet⟩ := hf
  have hc (z : freezingFixedSpace P) a :
      μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a (Bjet []) (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ :=
    hB₀.symm ▸ hCoercive a _
  obtain ⟨w, hw, _, _, hd, _⟩ := endpointStrongSpatialLeray_allSpatialDerivatives Bjet Fjet v.val
    coordinateDirection hV (by rw [hB₀, hF₀]; exact heq) e (by rwa [hB₀]) hμ hc n hBjet hFjet
  exact ⟨v, ⟨heq, w, hw, hd⟩, fun u hu => hSame u hu.1⟩

set_option maxHeartbeats 12000000 in
/-- The mixed Hölder inverse preserves every finite number of coordinate
derivative words, with the quotient equation on the same fixed space. Let `B` be as in
`paperLemmaA2_mixed`, and let `B` and a half-Hölder field `f` of paths fixed by `ℙ𝒬` have
derivatives up to order `n` (`HasSpatialHolderWords`). Then there is exactly one half-Hölder
field `v` of paths fixed by `ℙ𝒬` that solves `ℙ𝒬(Bv) = f` and has derivatives up to order `n`.
This is the last assertion of Lemma A.2 for paths. The proof is that of
`paperLemmaA2_spatial_higher`, with `exists_endpointMixedLerayInverse` and
`endpointStrongMixedLeray_allSpatialDerivatives`; coercivity is needed only on fields fixed by
`ℙ𝒬`, whose time integral vanishes at every point. -/
theorem paperLemmaA2_mixed_higher {μ L : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L)
    (B : HalfHolder A (Paths →L[ℝ] Paths))
    (hLip : ∀ a b, ‖HalfHolder.eval a B - HalfHolder.eval b B‖ ≤ L * dist a b)
    (hCoercive : ∀ a w, endpointIntegral 1 w = 0 → μ * ‖w‖ ^ 2 ≤ ⟪HalfHolder.eval a B w, w⟫_ℝ)
    (n : ℕ) (hB : HasSpatialHolderWords n B) (f : freezingFixedSpace Q)
    (hf : HasSpatialHolderWords n f.val) :
    ∃! v : freezingFixedSpace Q, Q (B.coefficientMul v.val) = f.val ∧ HasSpatialHolderWords n v.val := by
  obtain ⟨_, _, hInv⟩ := exists_endpointMixedLerayInverse (T := 1) zero_lt_one
  obtain ⟨e, he, _⟩ := hInv B hμ hL hLip hCoercive
  let v := e.symm f
  have hV : Q v.val = v.val := (mem_freezingFixedSpace _ _).mp v.property
  obtain ⟨heq, hSame⟩ := appendixCompression_solve Q B.coefficientMul (endpointStrongMixedLeray_idempotent zero_lt_one) e he f
  obtain ⟨Bjet, hB₀, hBjet⟩ := hB
  obtain ⟨Fjet, hF₀, hFjet⟩ := hf
  have hc (z : freezingFixedSpace Q) a :
      μ * ‖HalfHolder.eval a z.val‖ ^ 2 ≤
        ⟪HalfHolder.eval a (Bjet []) (HalfHolder.eval a z.val), HalfHolder.eval a z.val⟫_ℝ := by
    rw [hB₀]
    have hz := (mem_freezingFixedSpace _ _).mp z.property
    apply hCoercive a
    rw [← hz]
    exact endpointStrongMixedLeray_timeIntegral_eq_zero zero_lt_one z.val a
  obtain ⟨w, hw, _, _, hd, _⟩ := endpointStrongMixedLeray_allSpatialDerivatives (T := 1)
    zero_lt_one Bjet Fjet v.val coordinateDirection hV (by rw [hB₀, hF₀]; exact heq)
    e (by rwa [hB₀]) hμ hc n hBjet hFjet
  exact ⟨v, ⟨heq, w, hw, hd⟩, fun u hu => hSame u hu.1⟩

end

end TorusEuler
