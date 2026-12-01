/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Questions.NavierStokes

/-!
# Uniform Cauchy bounds for analytic maps and for families of smooth maps

## Motivation

Does a real-analytic map have bounds `M * k! * r⁻¹ ^ k` for its derivatives of every order `k`,
with one pair of constants on a compact set, and do sums, products and derivatives keep such
bounds when they are uniform over a family of maps? The results that use this module answer
question `analytic` (Hou's third question, "Could this blowup be built with a real-analytic
force?", thought experiment `analytic-force`). The folder answers it with companion flows whose
velocity, pressure and force are real-analytic in space at every time `0 < t < 1`. It states this
analyticity with bounds of this kind, uniform on each product of a compact time interval inside
`(0, 1)` and a compact set of space. This module supplies the bounds and the rules for them; it
is general analysis and has no fluid equations in it.

## The idea

A map `Φ` between real normed spaces has Cauchy bounds on a set `s` if there are constants `M` and
`r > 0` with `‖D^k Φ (x)‖ ≤ M * k! * r⁻¹ ^ k` for every point `x` of `s` and every order `k`,
where `D^k Φ (x)` is the derivative of order `k` at `x`. This file proves such bounds for analytic
maps on compact sets, and it proves that bounds of this kind, uniform over a family of maps, are
kept by the usual operations.

Near a point of analyticity the map has a power series at every nearby point: the series of the
first point, moved to the new origin. The derivative of order `k` at the nearby point is at most
`k!` times the norm of the coefficient of order `k` of the moved series, and the moved coefficients
are bounded together because the re-expansion is summable. A compact set is covered by finitely
many such neighbourhoods; one takes the largest `M` and the smallest `r`.

For a family of maps the same two constants serve all parameters of a set `J`. A sum adds the
constants `M`. A derivative or a product brings a factor `k + 1`, and `k + 1 ≤ 2 ^ k`, so the
factor is paid with half of the radius.

## Main results

* **definition** `NavierStokes.AnalyticForce.CauchyBounds g J s`: for a family
  `g : ι → E → F`, a set `J` of parameters and a set `s` of points, every `g t` with `t ∈ J`
  is smooth on `E`, and there are `M` and `r > 0` with
  `‖iteratedFDeriv ℝ k (g t) x‖ ≤ M * k! * r⁻¹ ^ k` for all `t ∈ J`, `x ∈ s` and
  `k`. The constants do not depend on `t`, on `x` or on `k`.
* **general lemma** `NavierStokes.AnalyticForce.eventually_norm_iteratedFDeriv_le`: a map into a
  Banach space that is analytic at a point has Cauchy bounds near the point.
* **general lemma** `NavierStokes.AnalyticForce.exists_norm_iteratedFDeriv_le_of_isCompact`: a map
  into a Banach space that is analytic at every point of a compact set has Cauchy bounds on this
  set.
* **general lemma** `NavierStokes.AnalyticForce.cauchyBounds_of_analyticOnNhd`: a map into a Banach
  space, analytic on the whole space, as a constant family, has `CauchyBounds` on every compact set.
* **general lemma** `NavierStokes.AnalyticForce.CauchyBounds.add`, `sum`, `smul`, `const_smul`,
  `clm_apply`, `clm_comp`, `fderiv`, `bilin`: the class `CauchyBounds · J s` is closed under sums,
  under multiplication by scalars that are bounded on `J`, under continuous linear maps whose norms
  are bounded on `J`, under the Fréchet derivative and under continuous bilinear maps.
* **general lemma** `NavierStokes.AnalyticForce.CauchyBounds.union`, `of_isCompact`: bounds on two
  sets of parameters give bounds on the union; bounds near every parameter of a compact set of
  parameters give bounds on this set.

## Relations

Apart from `Questions.NavierStokes` (the names of the questions, for the tag `answers`), the
module imports only Mathlib, and it does not mention the equations. From Mathlib,
`HasFPowerSeriesOnBall.changeOrigin` gives the power series at a nearby point;
`FormalMultilinearSeries.nnNorm_changeOrigin_le` and
`FormalMultilinearSeries.changeOriginSeries_summable_aux₁` bound its coefficients;
`HasFPowerSeriesOnBall.iteratedFDeriv_eq_sum_of_completeSpace` writes the derivative of order `k`
with the coefficient of order `k`; `IsCompact.induction_on` passes from neighbourhoods to compact
sets; `ContinuousLinearMap.norm_iteratedFDeriv_comp_left` and
`ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` (the Leibniz bound) carry the linear and
the bilinear case.

Later modules of this folder: `UniformAnalytic.lean` uses `CauchyBounds`,
`cauchyBounds_of_analyticOnNhd` and the lemmas `add`, `sum`, `smul`, `const_smul`, `clm_apply`,
`clm_comp`, `fderiv`, `bilin`, `mono`, `congr` and `of_isCompact` for the bounds of the companion
velocity, pressure and force (`cauchyBounds_velocity`, `cauchyBounds_pressure`,
`cauchyBounds_force`). It uses `eventually_norm_iteratedFDeriv_le` for
`gevreyAt_one_of_analyticAt`. `exists_norm_iteratedFDeriv_le_of_isCompact` is used inside this
module, by `cauchyBounds_of_analyticOnNhd`, and in `Relations.lean`, by
`analyticBounds_singleton_of_analyticOnNhd`. The relation to the Gevrey bounds
`NavierStokes.GevreyBound` of the older library is stated in the implementation notes; this module
does not import that file.

## What stays open

* The statements give the existence of the constants `M` and `r`. They do not compute them from the
  map. The docstrings of `CauchyBounds.fderiv` and `CauchyBounds.bilin` say how the proofs change
  the constants; the statements do not record this.
* No converse is proved here: the module does not show that a smooth map with Cauchy bounds is
  analytic.
* `CauchyBounds` bounds the derivatives in the variable `x`, for each parameter `t` of `J`. Nothing
  is asserted about the dependence on the parameter: no continuity, no derivative and no
  analyticity in `t`.
* The composition of two maps with Cauchy bounds is not treated. The closure lemmas are for sums,
  scalars, continuous linear maps, the Fréchet derivative and continuous bilinear maps.
* `cauchyBounds_of_analyticOnNhd` asks that the map is analytic on the whole space, because
  `CauchyBounds` asks that the maps are smooth on the whole space.

## Implementation notes

The bounds near a point of analyticity come from the power series at the nearby points
(`HasFPowerSeriesOnBall.changeOrigin`) and from the summability of the re-expansion
(`FormalMultilinearSeries.changeOriginSeries_summable_aux₁`); a compact set is covered by
finitely many such neighbourhoods. With `M` and `r⁻¹` as `C` and `R`, the bounds are the Gevrey
bounds of order one of `NavierStokes.GevreyBound`, which this file does not import.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology NNReal

namespace NavierStokes.AnalyticForce

/-! ## The right-hand side of the bounds -/

/-- The bound `M * k! * r⁻¹ ^ k` grows with the constant `M`, if the larger constant is not
negative, and when the radius `r` decreases. -/
private theorem bound_mono {M M' r r' : ℝ} (hM : M ≤ M') (hM' : 0 ≤ M') (hr' : 0 < r')
    (hr : r' ≤ r) (k : ℕ) : M * k.factorial * r⁻¹ ^ k ≤ M' * k.factorial * r'⁻¹ ^ k := by
  have h0 : 0 < r := hr'.trans_le hr
  have h1 : r⁻¹ ^ k ≤ r'⁻¹ ^ k := pow_le_pow_left₀ (inv_nonneg.2 h0.le) (inv_anti₀ hr' hr) k
  calc M * k.factorial * r⁻¹ ^ k ≤ M' * k.factorial * r⁻¹ ^ k :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (Nat.cast_nonneg _))
          (pow_nonneg (inv_nonneg.2 h0.le) k)
    _ ≤ M' * k.factorial * r'⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hM' (Nat.cast_nonneg _))

/-- `(k + 1) r⁻¹ ^ k ≤ (r / 2)⁻¹ ^ k` for `r > 0`: a factor `k + 1` costs half of the radius. -/
private theorem succ_mul_inv_pow_le {r : ℝ} (hr : 0 < r) (k : ℕ) :
    ((k : ℝ) + 1) * r⁻¹ ^ k ≤ (r / 2)⁻¹ ^ k := by
  have h1 : (k : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
  have h2 : (r / 2)⁻¹ ^ k = 2 ^ k * r⁻¹ ^ k := by rw [inv_div, div_eq_mul_inv, mul_pow]
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.2 hr.le) k)

/-! ## Analytic maps on compact sets -/

section Analytic

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The coefficients of a power series `p` moved to a point `y` with `‖y‖ ≤ δ`, where `2 δ` is
less than the radius of `p`, satisfy `‖p.changeOrigin y k‖ * δ ^ k ≤ S`, with a constant `S`
that does not depend on `y` or on `k`. -/
private theorem exists_nnnorm_changeOrigin_le (p : FormalMultilinearSeries ℝ E G) {δ : ℝ≥0}
    (hδ : ((δ : ENNReal) + δ) < p.radius) :
    ∃ S : ℝ≥0, ∀ y : E, ‖y‖₊ ≤ δ → ∀ k : ℕ, ‖p.changeOrigin y k‖₊ * δ ^ k ≤ S := by
  -- the double series of the re-expansion at radius `δ` is summable; its sum is the constant `S`
  have hsum := p.changeOriginSeries_summable_aux₁ hδ
  have hδrad : (δ : ENNReal) < p.radius := lt_of_le_of_lt le_self_add hδ
  refine ⟨∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
      ‖p (s.1 + s.2.1)‖₊ * δ ^ s.2.1 * δ ^ s.1, fun y hy k ↦ ?_⟩
  have hyrad : (‖y‖₊ : ENNReal) < p.radius :=
    lt_of_le_of_lt (by exact_mod_cast hy) hδrad
  -- the coefficient of order `k` at `y` is at most a series in `‖y‖`, and `‖y‖ ≤ δ`
  have hA : ‖p.changeOrigin y k‖₊ ≤
      ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }, ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1 :=
    p.nnNorm_changeOrigin_le k hyrad
  have hB : (∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
      ‖p (k + s.1)‖₊ * ‖y‖₊ ^ s.1) ≤
      ∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l }, ‖p (k + s.1)‖₊ * δ ^ s.1 :=
    (p.changeOriginSeries_summable_aux₂ hyrad k).tsum_le_tsum (fun s ↦ by gcongr)
      (p.changeOriginSeries_summable_aux₂ hδrad k)
  -- the series of the order `k`, times `δ ^ k`, is a part of the double series
  have hC : (∑' s : Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
      ‖p (k + s.1)‖₊ * δ ^ s.1) * δ ^ k ≤
      ∑' s : Σ k l : ℕ, { s : Finset (Fin (k + l)) // s.card = l },
        ‖p (s.1 + s.2.1)‖₊ * δ ^ s.2.1 * δ ^ s.1 := by
    have h := NNReal.tsum_comp_le_tsum_of_inj hsum
      (sigma_mk_injective (β := fun k : ℕ ↦ Σ l : ℕ, { s : Finset (Fin (k + l)) // s.card = l })
        (i := k))
    rw [← NNReal.tsum_mul_right]
    exact h
  exact (mul_le_mul_left (hA.trans hB) _).trans hC

variable [CompleteSpace G]

/-- The derivative of order `k` of a map with the power series `q` at `x` has norm at most
`k! ‖q k‖`. -/
theorem norm_iteratedFDeriv_le_factorial_mul {Φ : E → G}
    {q : FormalMultilinearSeries ℝ E G} {x : E} {ρ : ENNReal}
    (h : HasFPowerSeriesOnBall Φ q x ρ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k Φ x‖ ≤ k.factorial * ‖q k‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  -- the derivative of order `k` is the sum of the coefficient `q k` over the `k!` orders of the
  -- arguments
  rw [h.iteratedFDeriv_eq_sum_of_completeSpace v]
  calc ‖∑ σ : Equiv.Perm (Fin k), q k (fun i ↦ v (σ i))‖
      ≤ ∑ _σ : Equiv.Perm (Fin k), ‖q k‖ * ∏ i, ‖v i‖ :=
        norm_sum_le_of_le _ fun σ _ ↦ by
          refine ((q k).le_opNorm _).trans_eq ?_
          rw [Equiv.prod_comp σ fun i ↦ ‖v i‖]
    _ = k.factorial * ‖q k‖ * ∏ i, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        ring

/-- **Cauchy bounds near a point.** A map into a Banach space that is analytic at `x₀` has
Cauchy bounds on a neighbourhood of `x₀`: there are `M ≥ 0` and `r > 0` with
`‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k! * r⁻¹ ^ k` for all `x` near `x₀` and all `k`.

Why it matters: this is the local form of the bounds `M * k! * r⁻¹ ^ k`. The form on compact
sets follows from it, and `UniformAnalytic.lean` gets from it that an analytic map is of Gevrey
class one (`gevreyAt_one_of_analyticAt`).

Proof idea: at a point `x` of a small ball around `x₀` the map has the power series of `x₀`
moved to `x` (`HasFPowerSeriesOnBall.changeOrigin`). The derivative of order `k` at `x` is at most
`k!` times the norm of the moved coefficient of order `k`, and the moved coefficients times
`δ ^ k` are bounded by the sum of the re-expanded series, for all `x` of the ball and all `k`. -/
theorem eventually_norm_iteratedFDeriv_le {Φ : E → G} {x₀ : E} (h : AnalyticAt ℝ Φ x₀) :
    ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ᶠ x in 𝓝 x₀, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k.factorial * r⁻¹ ^ k := by
  obtain ⟨p, ρ₀, hp⟩ := h
  -- choose `δ > 0` with `2 δ` less than the radius of the power series at `x₀`
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ≥0, 0 < δ ∧ ((δ : ENNReal) + δ) < ρ₀ := by
    obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
    refine ⟨c / 2, half_pos (by exact_mod_cast hc0), ?_⟩
    have hcc : ((c / 2 : ℝ≥0) : ENNReal) + ((c / 2 : ℝ≥0) : ENNReal) = c := by
      rw [← ENNReal.coe_add, add_halves]
    rwa [hcc]
  obtain ⟨S, hS⟩ := exists_nnnorm_changeOrigin_le p (hδ.trans_le hp.r_le)
  refine ⟨S, δ, S.coe_nonneg, hδ0, ?_⟩
  -- for `x` in the ball of radius `δ` around `x₀`, move the power series to `x`
  filter_upwards [Metric.ball_mem_nhds x₀ (show (0 : ℝ) < δ from hδ0)] with x hx k
  have hy : ‖x - x₀‖₊ < δ := by
    rw [mem_ball_iff_norm] at hx
    exact_mod_cast hx
  have hyρ : (‖x - x₀‖₊ : ENNReal) < ρ₀ :=
    lt_of_lt_of_le (by exact_mod_cast hy) (le_self_add.trans hδ.le)
  have hq := hp.changeOrigin hyρ
  rw [add_sub_cancel] at hq
  -- the derivative at `x` is at most `k!` times the moved coefficient, which is at most
  -- `S δ⁻¹ ^ k`
  have h1 := norm_iteratedFDeriv_le_factorial_mul hq k
  have h3 : ‖p.changeOrigin (x - x₀) k‖ * (δ : ℝ) ^ k ≤ S := by
    exact_mod_cast hS (x - x₀) hy.le k
  have hδk : (0 : ℝ) < (δ : ℝ) ^ k := pow_pos hδ0 k
  have h4 : ‖p.changeOrigin (x - x₀) k‖ ≤ S * (δ : ℝ)⁻¹ ^ k := by
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hδk]
    exact h3
  calc ‖iteratedFDeriv ℝ k Φ x‖ ≤ k.factorial * ‖p.changeOrigin (x - x₀) k‖ := h1
    _ ≤ k.factorial * (S * (δ : ℝ)⁻¹ ^ k) := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)
    _ = S * k.factorial * (δ : ℝ)⁻¹ ^ k := by ring

/-- **Cauchy bounds on a compact set.** A map `Φ` from a real normed space into a real Banach
space that is analytic at every point of a compact set `s` has Cauchy bounds on `s`: there are
`M` and `r > 0` with `‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k! * r⁻¹ ^ k` for every `x ∈ s` and every
order `k`.

Why it matters: one pair of constants serves a whole compact set; `cauchyBounds_of_analyticOnNhd`
turns this into `CauchyBounds`.

Proof idea: every point of `s` has a neighbourhood with such bounds
(`eventually_norm_iteratedFDeriv_le`). Finitely many of them cover `s`, and for a union of two sets
one takes the larger `M` and the smaller `r`. -/
@[answers analytic : lemma]
theorem exists_norm_iteratedFDeriv_le_of_isCompact {Φ : E → G} {s : Set E} (hs : IsCompact s)
    (hΦ : AnalyticOnNhd ℝ Φ s) :
    ∃ M r : ℝ, 0 < r ∧ ∀ x ∈ s, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k.factorial * r⁻¹ ^ k := by
  have key : ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ x ∈ s, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k.factorial * r⁻¹ ^ k := by
    -- induction over the compact set: the empty set, subsets, unions of two sets, and a
    -- neighbourhood of each point
    refine hs.induction_on (p := fun u ↦ ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ ∀ x ∈ u, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k Φ x‖ ≤ M * k.factorial * r⁻¹ ^ k) ⟨0, 1, le_rfl, one_pos, by simp⟩
      ?_ ?_ ?_
    · rintro u v huv ⟨M, r, hM, hr, hb⟩
      exact ⟨M, r, hM, hr, fun x hx k ↦ hb x (huv hx) k⟩
    -- a union of two sets: the larger `M` and the smaller `r`
    · rintro u v ⟨M₁, r₁, hM₁, hr₁, hb₁⟩ ⟨M₂, r₂, hM₂, hr₂, hb₂⟩
      refine ⟨max M₁ M₂, min r₁ r₂, hM₁.trans (le_max_left _ _), lt_min hr₁ hr₂,
        fun x hx k ↦ ?_⟩
      rcases hx with hx | hx
      · exact (hb₁ x hx k).trans (bound_mono (le_max_left _ _) (hM₁.trans (le_max_left _ _))
          (lt_min hr₁ hr₂) (min_le_left _ _) k)
      · exact (hb₂ x hx k).trans (bound_mono (le_max_right _ _) (hM₁.trans (le_max_left _ _))
          (lt_min hr₁ hr₂) (min_le_right _ _) k)
    -- near a point of `s`: the local bounds
    · intro x hx
      obtain ⟨M, r, hM, hr, hev⟩ := eventually_norm_iteratedFDeriv_le (hΦ x hx)
      exact ⟨{y | ∀ k : ℕ, ‖iteratedFDeriv ℝ k Φ y‖ ≤ M * k.factorial * r⁻¹ ^ k},
        mem_nhdsWithin_of_mem_nhds hev, M, r, hM, hr, fun y hy ↦ hy⟩
  obtain ⟨M, r, -, hr, hb⟩ := key
  exact ⟨M, r, hr, hb⟩

end Analytic

/-! ## Families with uniform bounds -/

section Family

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Uniform Cauchy bounds for a family of maps.** For the parameters `t` of `J` the map `g t`
is smooth on `E`, and there are constants `M` and `r > 0` with
`‖iteratedFDeriv ℝ k (g t) x‖ ≤ M * k! * r⁻¹ ^ k` for all `t ∈ J`, all points `x ∈ s` and all
orders `k`. The constants do not depend on `t`, on `x` or on `k`. -/
structure CauchyBounds (g : ι → E → F) (J : Set ι) (s : Set E) : Prop where
  /-- Every member of the family with parameter in `J` is smooth on the whole space. -/
  contDiff : ∀ t ∈ J, ContDiff ℝ ∞ (g t)
  /-- One pair of constants bounds all derivatives at the points of `s`, for the parameters of
  `J`. -/
  bound : ∃ M r : ℝ, 0 < r ∧ ∀ t ∈ J, ∀ x ∈ s, ∀ k : ℕ,
    ‖iteratedFDeriv ℝ k (g t) x‖ ≤ M * k.factorial * r⁻¹ ^ k

variable {g : ι → E → F} {J : Set ι} {s : Set E}

/-- The constants of uniform Cauchy bounds can be taken with `0 ≤ M` and with `r ≤ r₀`, for
any given `r₀ > 0`. -/
theorem CauchyBounds.exists_le (h : CauchyBounds g J s) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ M r : ℝ, 0 ≤ M ∧ 0 < r ∧ r ≤ r₀ ∧ ∀ t ∈ J, ∀ x ∈ s, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (g t) x‖ ≤ M * k.factorial * r⁻¹ ^ k := by
  obtain ⟨M, r, hr, hb⟩ := h.bound
  exact ⟨max M 0, min r r₀, le_max_right _ _, lt_min hr hr₀, min_le_right _ _,
    fun t ht x hx k ↦ (hb t ht x hx k).trans
      (bound_mono (le_max_left _ _) (le_max_right _ _) (lt_min hr hr₀) (min_le_left _ _) k)⟩

/-- Uniform Cauchy bounds pass to smaller sets of parameters and of points. -/
theorem CauchyBounds.mono (h : CauchyBounds g J s) {J' : Set ι} {s' : Set E} (hJ : J' ⊆ J)
    (hs : s' ⊆ s) : CauchyBounds g J' s' := by
  obtain ⟨M, r, hr, hb⟩ := h.bound
  exact ⟨fun t ht ↦ h.contDiff t (hJ ht), M, r, hr, fun t ht x hx k ↦ hb t (hJ ht) x (hs hx) k⟩

/-- Uniform Cauchy bounds pass to a family that agrees with the given one for the parameters
of `J`. -/
theorem CauchyBounds.congr (h : CauchyBounds g J s) {g' : ι → E → F}
    (heq : ∀ t ∈ J, g' t = g t) : CauchyBounds g' J s := by
  obtain ⟨M, r, hr, hb⟩ := h.bound
  refine ⟨fun t ht ↦ ?_, M, r, hr, fun t ht x hx k ↦ ?_⟩
  · rw [heq t ht]
    exact h.contDiff t ht
  · rw [heq t ht]
    exact hb t ht x hx k

/-- Every family has uniform Cauchy bounds for the empty set of parameters. -/
theorem cauchyBounds_empty (g : ι → E → F) (s : Set E) : CauchyBounds g ∅ s :=
  ⟨fun _ ht ↦ absurd ht (notMem_empty _), 0, 1, one_pos, fun _ ht ↦ absurd ht (notMem_empty _)⟩

/-- Uniform Cauchy bounds for two sets of parameters give uniform Cauchy bounds for their
union.

Why it matters: it is the step for two sets of parameters in the compactness argument of
`CauchyBounds.of_isCompact`.

Proof idea: take the larger constant `M` and the smaller radius `r`; the bound grows with `M` and
when `r` decreases. -/
theorem CauchyBounds.union {J₁ J₂ : Set ι} (h₁ : CauchyBounds g J₁ s)
    (h₂ : CauchyBounds g J₂ s) : CauchyBounds g (J₁ ∪ J₂) s := by
  obtain ⟨M₁, r₁, hM₁, hr₁, -, hb₁⟩ := h₁.exists_le one_pos
  obtain ⟨M₂, r₂, -, hr₂, hr₂₁, hb₂⟩ := h₂.exists_le hr₁
  refine ⟨fun t ht ↦ ht.elim (h₁.contDiff t) (h₂.contDiff t), max M₁ M₂, r₂, hr₂,
    fun t ht x hx k ↦ ?_⟩
  rcases ht with ht | ht
  · exact (hb₁ t ht x hx k).trans
      (bound_mono (le_max_left _ _) (hM₁.trans (le_max_left _ _)) hr₂ hr₂₁ k)
  · exact (hb₂ t ht x hx k).trans
      (bound_mono (le_max_right _ _) (hM₁.trans (le_max_left _ _)) hr₂ le_rfl k)

/-- **From local to compact sets of parameters.** If every parameter of a compact set `J` has a
neighbourhood within `J` on which the family has uniform Cauchy bounds on `s`, the family has
uniform Cauchy bounds on `s` for the parameters of `J`.

Why it matters: bounds that are known near each parameter become bounds on a compact set of
parameters; `UniformAnalytic.lean` uses it with the time as parameter, where near each time a sum
over the partition of unity is finite.

Proof idea: induction over the compact set (`IsCompact.induction_on`), with `cauchyBounds_empty`,
`CauchyBounds.mono` and `CauchyBounds.union`. -/
theorem CauchyBounds.of_isCompact [TopologicalSpace ι] (hJ : IsCompact J)
    (h : ∀ t ∈ J, ∃ U ∈ 𝓝[J] t, CauchyBounds g U s) : CauchyBounds g J s :=
  hJ.induction_on (p := fun U ↦ CauchyBounds g U s) (cauchyBounds_empty g s)
    (fun _ _ hsub ht ↦ ht.mono hsub subset_rfl) (fun _ _ ↦ CauchyBounds.union) h

/-- The zero family has uniform Cauchy bounds. -/
theorem cauchyBounds_zero (J : Set ι) (s : Set E) :
    CauchyBounds (fun (_ : ι) (_ : E) ↦ (0 : F)) J s :=
  ⟨fun _ _ ↦ contDiff_const, 0, 1, one_pos, fun _ _ x _ k ↦ by
    simp [iteratedFDeriv_fun_zero]⟩

/-- The sum of two families with uniform Cauchy bounds has uniform Cauchy bounds.

Why it matters: a sum of terms, each with its own constants, has bounds again;
`UniformAnalytic.lean` adds the terms of `cauchyBounds_force` with it.

Proof idea: take the smaller of the two radii for both families; the constants `M` add. -/
theorem CauchyBounds.add {g₁ g₂ : ι → E → F} (h₁ : CauchyBounds g₁ J s)
    (h₂ : CauchyBounds g₂ J s) : CauchyBounds (fun t x ↦ g₁ t x + g₂ t x) J s := by
  obtain ⟨M₁, r₁, hM₁, hr₁, -, hb₁⟩ := h₁.exists_le one_pos
  obtain ⟨M₂, r₂, -, hr₂, hr₂₁, hb₂⟩ := h₂.exists_le hr₁
  refine ⟨fun t ht ↦ (h₁.contDiff t ht).add (h₂.contDiff t ht), M₁ + M₂, r₂, hr₂,
    fun t ht x hx k ↦ ?_⟩
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  -- the derivative of the sum is the sum of the derivatives; both bounds with the radius
  -- `r₂ ≤ r₁`
  have hadd : iteratedFDeriv ℝ k (fun x ↦ g₁ t x + g₂ t x) x =
      iteratedFDeriv ℝ k (g₁ t) x + iteratedFDeriv ℝ k (g₂ t) x :=
    iteratedFDeriv_add_apply (f := g₁ t) (g := g₂ t) ((h₁.contDiff t ht).of_le hk).contDiffAt
      ((h₂.contDiff t ht).of_le hk).contDiffAt
  rw [hadd]
  calc ‖iteratedFDeriv ℝ k (g₁ t) x + iteratedFDeriv ℝ k (g₂ t) x‖
      ≤ ‖iteratedFDeriv ℝ k (g₁ t) x‖ + ‖iteratedFDeriv ℝ k (g₂ t) x‖ := norm_add_le _ _
    _ ≤ M₁ * k.factorial * r₂⁻¹ ^ k + M₂ * k.factorial * r₂⁻¹ ^ k :=
        add_le_add ((hb₁ t ht x hx k).trans (bound_mono le_rfl hM₁ hr₂ hr₂₁ k))
          (hb₂ t ht x hx k)
    _ = (M₁ + M₂) * k.factorial * r₂⁻¹ ^ k := by ring

/-- A finite sum of families with uniform Cauchy bounds has uniform Cauchy bounds.

Why it matters: `UniformAnalytic.lean` uses it for finite sums of Gaussian averages and for sums
over the coordinates.

Proof idea: induction on the finite set, with `cauchyBounds_zero` and `CauchyBounds.add`. -/
theorem CauchyBounds.sum {κ : Type*} {g : κ → ι → E → F} {S : Finset κ}
    (h : ∀ n ∈ S, CauchyBounds (g n) J s) :
    CauchyBounds (fun t x ↦ ∑ n ∈ S, g n t x) J s := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using cauchyBounds_zero (F := F) J s
  | insert n S hn ih =>
    simp only [Finset.sum_insert hn]
    exact (h n (Finset.mem_insert_self n S)).add
      (ih fun m hm ↦ h m (Finset.mem_insert_of_mem hm))

/-- **Continuous linear maps with bounded norms.** If the family `g` has uniform Cauchy bounds
and the continuous linear maps `L t` have norm at most `C` for `t ∈ J`, the family
`x ↦ L t (g t x)` has uniform Cauchy bounds.

Why it matters: the linear map may depend on the parameter; `UniformAnalytic.lean` applies it to
the maps `smulIntegral K (hc t)` of `GaussianAnalytic.lean`, in `cauchyBounds_integral_exp_sub`.

Proof idea: a continuous linear map `L` multiplies the norm of each derivative by at most `‖L‖`
(`ContinuousLinearMap.norm_iteratedFDeriv_comp_left`), so `M` becomes `C * M` and `r` stays. -/
theorem CauchyBounds.clm_apply (h : CauchyBounds g J s) {L : ι → F →L[ℝ] G} {C : ℝ}
    (hL : ∀ t ∈ J, ‖L t‖ ≤ C) : CauchyBounds (fun t x ↦ L t (g t x)) J s := by
  obtain ⟨M, r, -, hr, -, hb⟩ := h.exists_le one_pos
  refine ⟨fun t ht ↦ (L t).contDiff.comp (h.contDiff t ht), C * M, r, hr,
    fun t ht x hx k ↦ ?_⟩
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have h1 : ‖iteratedFDeriv ℝ k (L t ∘ g t) x‖ ≤ ‖L t‖ * ‖iteratedFDeriv ℝ k (g t) x‖ :=
    (L t).norm_iteratedFDeriv_comp_left (h.contDiff t ht).contDiffAt hk
  calc ‖iteratedFDeriv ℝ k (fun x ↦ L t (g t x)) x‖
      ≤ ‖L t‖ * ‖iteratedFDeriv ℝ k (g t) x‖ := h1
    _ ≤ C * (M * k.factorial * r⁻¹ ^ k) :=
        mul_le_mul (hL t ht) (hb t ht x hx k) (norm_nonneg _) ((norm_nonneg _).trans (hL t ht))
    _ = C * M * k.factorial * r⁻¹ ^ k := by ring

/-- A continuous linear map applied to a family with uniform Cauchy bounds gives a family with
uniform Cauchy bounds.

Why it matters: with `CauchyBounds.fderiv` it gives bounds for the derivative in a fixed direction;
`UniformAnalytic.lean` uses it this way.

Proof idea: `CauchyBounds.clm_apply` with a family of maps that does not depend on the parameter. -/
theorem CauchyBounds.clm_comp (h : CauchyBounds g J s) (L : F →L[ℝ] G) :
    CauchyBounds (fun t x ↦ L (g t x)) J s :=
  h.clm_apply (L := fun _ ↦ L) fun _ _ ↦ le_rfl

/-- **Scalars that are bounded on the set of parameters.** If the family `g` has uniform Cauchy
bounds and `|c t| ≤ C` for `t ∈ J`, the family `x ↦ c t • g t x` has uniform Cauchy bounds.

Why it matters: a factor that depends on the parameter and is bounded on `J` keeps the bounds;
`UniformAnalytic.lean` uses it for the factors `bump n t` of the partition of unity in time.

Proof idea: `CauchyBounds.clm_apply` with the maps `c t • id`, whose norms are at most `|c t|`. -/
theorem CauchyBounds.smul (h : CauchyBounds g J s) {c : ι → ℝ} {C : ℝ}
    (hc : ∀ t ∈ J, |c t| ≤ C) : CauchyBounds (fun t x ↦ c t • g t x) J s := by
  refine h.clm_apply (L := fun t ↦ c t • ContinuousLinearMap.id ℝ F) (C := C) fun t ht ↦ ?_
  calc ‖c t • ContinuousLinearMap.id ℝ F‖ = |c t| * ‖ContinuousLinearMap.id ℝ F‖ := by
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |c t| * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hc t ht

/-- A constant multiple of a family with uniform Cauchy bounds has uniform Cauchy bounds.

Why it matters: a constant factor keeps the bounds; `UniformAnalytic.lean` uses it in
`cauchyBounds_force`.

Proof idea: `CauchyBounds.smul` with a scalar that does not depend on the parameter. -/
theorem CauchyBounds.const_smul (h : CauchyBounds g J s) (c : ℝ) :
    CauchyBounds (fun t x ↦ c • g t x) J s :=
  h.smul (c := fun _ ↦ c) fun _ _ ↦ le_rfl

/-- **The Fréchet derivative.** If the family `g` has uniform Cauchy bounds, the family of the
derivatives `fderiv ℝ (g t)` has uniform Cauchy bounds. The proof turns constants `M ≥ 0` and
`r` into `M / r` and `r / 2`.

Why it matters: bounds for a family give bounds for the family of the derivatives in the variable
`x`; `UniformAnalytic.lean` uses it for the terms with a derivative in space.

Proof idea: the derivative of order `k` of the derivative has the norm of the derivative of order
`k + 1` of the map. The factor `k + 1` of `(k + 1)!` is at most `2 ^ k`, so it costs half of the
radius. -/
theorem CauchyBounds.fderiv (h : CauchyBounds g J s) :
    CauchyBounds (fun t ↦ fderiv ℝ (g t)) J s := by
  obtain ⟨M, r, hM, hr, -, hb⟩ := h.exists_le one_pos
  refine ⟨fun t ht ↦ (h.contDiff t ht).fderiv_right le_rfl, M * r⁻¹, r / 2, half_pos hr,
    fun t ht x hx k ↦ ?_⟩
  rw [norm_iteratedFDeriv_fderiv]
  calc ‖iteratedFDeriv ℝ (k + 1) (g t) x‖
      ≤ M * (k + 1).factorial * r⁻¹ ^ (k + 1) := hb t ht x hx (k + 1)
    _ = M * r⁻¹ * k.factorial * (((k : ℝ) + 1) * r⁻¹ ^ k) := by
        rw [Nat.factorial_succ, pow_succ]
        push_cast
        ring
    _ ≤ M * r⁻¹ * k.factorial * (r / 2)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (succ_mul_inv_pow_le hr k)
          (mul_nonneg (mul_nonneg hM (inv_nonneg.2 hr.le)) (Nat.cast_nonneg _))

/-- **Bilinear maps.** If the families `f` and `g` have uniform Cauchy bounds, the family
`x ↦ B (f t x) (g t x)`, for a continuous bilinear map `B`, has uniform Cauchy bounds. The proof
turns constants `M₁ ≥ 0`, `M₂ ≥ 0` and a common radius `r` into `‖B‖ M₁ M₂` and `r / 2`.

Why it matters: products keep the bounds; `UniformAnalytic.lean` uses it for the product of the
derivative of a field with the field.

Proof idea: the Leibniz bound `ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear` has `k + 1`
terms. Each term is at most `M₁ * M₂ * k! * r⁻¹ ^ k`, because
`(k choose i) * i! * (k - i)! = k!`, and the factor `k + 1` costs half of the radius. -/
theorem CauchyBounds.bilin {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f : ι → E → F₁}
    {g : ι → E → F₂} (hf : CauchyBounds f J s) (hg : CauchyBounds g J s) :
    CauchyBounds (fun t x ↦ B (f t x) (g t x)) J s := by
  obtain ⟨M₁, r₁, hM₁, hr₁, -, hb₁⟩ := hf.exists_le one_pos
  obtain ⟨M₂, r, hM₂, hr, hrr₁, hb₂⟩ := hg.exists_le hr₁
  refine ⟨fun t ht ↦ B.isBoundedBilinearMap.contDiff.comp₂ (hf.contDiff t ht)
    (hg.contDiff t ht), ‖B‖ * (M₁ * M₂), r / 2, half_pos hr, fun t ht x hx k ↦ ?_⟩
  have hk : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  have hinv : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  -- each term of the Leibniz formula is at most `M₁ M₂ k! r⁻¹ ^ k`, since
  -- `(k choose i) i! (k - i)! = k!`
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (k - i) (g t) x‖ ≤
        M₁ * M₂ * k.factorial * r⁻¹ ^ k := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := (hb₁ t ht x hx i).trans (bound_mono le_rfl hM₁ hr hrr₁ i)
    have h2 := hb₂ t ht x hx (k - i)
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f t) x‖ * ‖iteratedFDeriv ℝ (k - i) (g t) x‖
        ≤ (k.choose i : ℝ) * (M₁ * i.factorial * r⁻¹ ^ i) *
            (M₂ * (k - i).factorial * r⁻¹ ^ (k - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _)
            (mul_nonneg (Nat.cast_nonneg _)
              (mul_nonneg (mul_nonneg hM₁ (Nat.cast_nonneg _)) (pow_nonneg hinv i)))
      _ = M₁ * M₂ * ((k.choose i * i.factorial * (k - i).factorial : ℕ) : ℝ) *
            (r⁻¹ ^ i * r⁻¹ ^ (k - i)) := by
          push_cast
          ring
      _ = M₁ * M₂ * k.factorial * r⁻¹ ^ k := by
          rw [Nat.choose_mul_factorial_mul_factorial hik, ← pow_add, Nat.add_sub_cancel' hik]
  -- the Leibniz formula has `k + 1` terms; the factor `k + 1` costs half of the radius
  calc ‖iteratedFDeriv ℝ k (fun y ↦ B (f t y) (g t y)) x‖
      ≤ ‖B‖ * ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f t) x‖ *
          ‖iteratedFDeriv ℝ (k - i) (g t) x‖ :=
        B.norm_iteratedFDeriv_le_of_bilinear (hf.contDiff t ht) (hg.contDiff t ht) x hk
    _ ≤ ‖B‖ * ∑ _i ∈ Finset.range (k + 1), M₁ * M₂ * k.factorial * r⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) B.opNorm_nonneg
    _ = ‖B‖ * (M₁ * M₂) * k.factorial * (((k : ℝ) + 1) * r⁻¹ ^ k) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ ‖B‖ * (M₁ * M₂) * k.factorial * (r / 2)⁻¹ ^ k :=
        mul_le_mul_of_nonneg_left (succ_mul_inv_pow_le hr k)
          (mul_nonneg (mul_nonneg B.opNorm_nonneg (mul_nonneg hM₁ hM₂)) (Nat.cast_nonneg _))

/-- **Analytic maps.** A map `Φ` into a real Banach space that is analytic on the whole space,
as a family that does not depend on the parameter, has uniform Cauchy bounds on every compact
set `s`, for every set of parameters.

Why it matters: it is the entry from analyticity into the class `CauchyBounds`;
`UniformAnalytic.lean` applies it to the map `x ↦ NormedSpace.exp (kernelExponent K c x)` in
`cauchyBounds_integral_exp_sub`.

Proof idea: `exists_norm_iteratedFDeriv_le_of_isCompact` on the compact set `s`; the constants
serve every parameter because the family does not depend on it. -/
theorem cauchyBounds_of_analyticOnNhd [CompleteSpace F] {Φ : E → F}
    (hΦ : AnalyticOnNhd ℝ Φ univ) (J : Set ι) (hs : IsCompact s) :
    CauchyBounds (fun _ : ι ↦ Φ) J s := by
  obtain ⟨M, r, hr, hb⟩ := exists_norm_iteratedFDeriv_le_of_isCompact hs
    (hΦ.mono (subset_univ s))
  exact ⟨fun _ _ ↦ hΦ.contDiff, M, r, hr, fun _ _ x hx k ↦ hb x hx k⟩

end Family

end NavierStokes.AnalyticForce
