/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.LinearModel
import Questions.NavierStokes

/-!
# From the linear model to nearby profiles: an explicit tolerance for the exit margin

## Motivation

Under the hypotheses of its exit bound
(`NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_amplitude`), the linear model of the
inner core has cone size above `3` at the exit radius `X = 4/Λ`. The nonlinear core of Lei and
Ren is not the model but a profile near it. How close to the model must a profile be at the
exit point to keep a cone size above `5/2`, the exit margin that they state for that core, or
above the threshold `2` of the cone? This belongs to Question `perturbation` (Hou's first
question: a small change of the force or of the start), thought experiment `perturb`: the
tolerance is the size of a change of the profile that the exit margin survives. It is no
statement about a perturbed flow.

## The idea

Lei and Ren pass from the model to the nonlinear core by a comparison in which the angular
profile, its radial derivative and, where the axial term supplies the margin, the radial
derivative of the axial profile are close to those of the model in the relative sense. This
module makes the tolerance explicit. The cone size is the sum of an angular term
`p₁ = -2X ∂_X f / f` and an axial term `p₂²/p₁ = (∂_X U)² / (-f ∂_X f)`. For a relative
tolerance `0 ≤ θ < 1` put `r = (1 - θ)/(1 + θ)`. If at one point of positive radius

* `|f - g| ≤ θ |g|` and `|∂_X f - ∂_X g| ≤ θ |∂_X g|`, with `g > 0` and `∂_X g < 0`, then
  `f > 0`, `∂_X f < 0` and `p₁(f) ≥ r p₁(g)` (`Near.pos`, `Near.slope_neg`, `Near.le_p1`; the
  last also holds at radius zero);
* moreover `|∂_X U - ∂_X V| ≤ θ |∂_X V|`, then `p₂²/p₁ (f, U) ≥ r² p₂²/p₁ (g, V)`
  (`Near.le_axial`).

At the exit point of the model one of the two terms exceeds `3`: the angular one where the
cutoff has `χ ≥ 99/100`, the axial one elsewhere. So a pair that is `θ`-close to the model has
cone size above `3 r²` there, and the closeness of the axial profile is needed only where
`χ < 99/100`.

## Main results

* **definition** `NavierStokes.LeiRen.ExitTransfer.Near`: `Near θ f g p` says that the angular
  profile `f` is `θ`-close to `g` at the point `p` in the relative sense, in value and in radial
  derivative.
* **family** `NavierStokes.LeiRen.ExitTransfer.coneSize_gt`: assume the hypotheses of the exit
  bound for the model at a point `|η| ≤ 1` (`0 < h ≤ 1/100`, `0 < j ≤ 1/20`, `Λ ≥ 500`,
  `j² Λ ≥ 1`, `0 < F₀(η)`, `F₀(η) Λ² ≤ 1`, and `P(η) ≤ -1`, `P'(η) ≤ 0` if `η` lies in
  `(-j/4, -j/5)`) and let `0 ≤ θ < 1`. Every pair `(f, U)` that is `θ`-close to the linear model
  at the exit point `(4/Λ, η)`, the axial condition being required only where
  `χ(η) < 99/100`, has `coneSize f U (4/Λ, η) > 3 ((1 - θ)/(1 + θ))²`. The closeness is a
  hypothesis.
* **family** `NavierStokes.LeiRen.ExitTransfer.five_halves_lt_coneSize`: under the same
  hypotheses with `θ = 1/25` the cone size at the exit exceeds `5/2`, the exit margin that Lei
  and Ren state for their nonlinear core.
* **family** `NavierStokes.LeiRen.ExitTransfer.two_lt_coneSize`: with `θ = 1/10` it exceeds
  `2`, the threshold of the cone.
* **general lemma** `NavierStokes.LeiRen.ExitTransfer.Near.le_p1`,
  `NavierStokes.LeiRen.ExitTransfer.Near.le_axial`: the two comparisons of the list above, for
  every pair of functions at one point.
* **general lemma** `NavierStokes.LeiRen.ExitTransfer.Near.of_nonneg`: the instance for the
  closeness hypothesis. For every tolerance `θ ≥ 0` every profile is `θ`-close to itself, so the
  model itself satisfies the hypothesis `Near` of `coneSize_gt`. `Near.refl` is the case `θ = 0`,
  and `Near.mono` passes to a larger tolerance.

## Relations

* The exit bounds of the model are `NavierStokes.LeiRen.LinearModel.three_lt_p1` (the angular
  term, where `χ ≥ 99/100`) and `NavierStokes.LeiRen.LinearModel.three_lt_axial` (the axial
  term, where `H∗ < j/50`). The signs of the model are
  `NavierStokes.LeiRen.LinearModel.swirl_mem`,
  `NavierStokes.LeiRen.LinearModel.neg_partialY_swirl_mem` and
  `NavierStokes.LeiRen.LinearModel.rate_mem`, and the axial term is rewritten with
  `NavierStokes.LeiRen.LinearModel.sq_p2_div_p1`. The region `χ < 99/100` is located by
  `NavierStokes.LeiRen.AxisData.abs_H_lt_of_chi_le` and
  `NavierStokes.LeiRen.AxisData.mem_Ioo_of_abs_H_lt`.
* `coneSize_gt` has the hypotheses of
  `NavierStokes.LeiRen.LinearModel.three_lt_coneSize_of_amplitude`. For `θ = 0` and the model
  itself its conclusion is the conclusion of that theorem. The proof does not use that theorem:
  it repeats the case distinction with the two regional bounds.
* `five_halves_lt_coneSize` and `two_lt_coneSize` are corollaries of `coneSize_gt`, for
  `θ = 1/25` and `θ = 1/10`.
* No later module uses this one.

## What stays open

The statements hold for every pair of functions with the stated closeness at the one exit
point, for all parameters in the stated ranges. This is a conditional transfer result, not an
existence or approximation theorem: Appendix A of Lei and Ren supplies comparison bounds with
constants that depend on the fixed analytic data, and this module neither bounds those constants
nor proves its closeness hypotheses for the nonlinear core. The hypothesis `Near` holds for
every tolerance `θ ≥ 0` for the model itself (`Near.of_nonneg`); this is the only instance in
this library. No pair other than the model is shown to satisfy them. Nothing is proved about a
perturbed flow.

## References

* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Appendix A, the nonlinear exit: where `χ_c ≥ 99/100` the angular
  contribution of the model exceeds `3`, where `χ_c ≤ 99/100` the axial one does, and on each
  region the ratio of the nonlinear to the model contribution exceeds `5/6`.
-/

noncomputable section

namespace NavierStokes.LeiRen.ExitTransfer

open Set NavierStokes.NaturalAxisData NavierStokes.NaturalAxisRange
open NavierStokes.NaturalAxisBridge NavierStokes.NaturalEntrance NavierStokes.LeiRen.LinearModel

/-- The angular profile `f` is `θ`-close to `g` at the point `p` in the relative sense, in value
and in radial derivative. -/
structure Near (θ : ℝ) (f g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Prop where
  /-- The values differ by at most `θ |g|`. -/
  value : |f p - g p| ≤ θ * |g p|
  /-- The radial derivatives differ by at most `θ |∂_X g|`. -/
  slope : |partialY f p - partialY g p| ≤ θ * |partialY g p|

namespace Near

variable {θ : ℝ} {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}

/-- Every profile is `0`-close to itself. -/
theorem refl (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : Near 0 g g p :=
  ⟨by simp, by simp⟩

/-- Closeness with tolerance `θ` implies closeness with every larger tolerance. -/
theorem mono {θ' : ℝ} (hn : Near θ f g p) (hθ : θ ≤ θ') : Near θ' f g p :=
  ⟨hn.value.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _)),
    hn.slope.trans (mul_le_mul_of_nonneg_right hθ (abs_nonneg _))⟩

/-- For every tolerance `θ ≥ 0`, every profile is `θ`-close to itself. -/
theorem of_nonneg (hθ : 0 ≤ θ) : Near θ g g p :=
  (Near.refl g p).mono hθ

/-- Closeness to a positive value: `(1 - θ) g ≤ f ≤ (1 + θ) g`. -/
theorem value_mem (hn : Near θ f g p) (hg : 0 < g p) :
    (1 - θ) * g p ≤ f p ∧ f p ≤ (1 + θ) * g p := by
  have h := hn.value
  rw [abs_of_pos hg] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

/-- Closeness to a negative radial derivative: `(1 - θ)(-∂_X g) ≤ -∂_X f ≤ (1 + θ)(-∂_X g)`. -/
theorem slope_mem (hn : Near θ f g p) (hg : partialY g p < 0) :
    (1 - θ) * -partialY g p ≤ -partialY f p ∧ -partialY f p ≤ (1 + θ) * -partialY g p := by
  have h := hn.slope
  rw [abs_of_neg hg] at h
  obtain ⟨h1, h2⟩ := abs_le.mp h
  constructor <;> linarith

/-- If `g(p) > 0`, `Near θ f g p` and `θ < 1`, then `f(p) > 0`. -/
theorem pos (hn : Near θ f g p) (hθ : θ < 1) (hg : 0 < g p) : 0 < f p :=
  lt_of_lt_of_le (mul_pos (by linarith) hg) (hn.value_mem hg).1

/-- If `∂_X g(p) < 0`, `Near θ f g p` and `θ < 1`, then `∂_X f(p) < 0`. -/
theorem slope_neg (hn : Near θ f g p) (hθ : θ < 1) (hg : partialY g p < 0) :
    partialY f p < 0 := by
  have h1 := (hn.slope_mem hg).1
  have h2 : 0 < (1 - θ) * -partialY g p := mul_pos (by linarith) (by linarith)
  linarith

/-- The first cone coordinate of a close profile: for `0 ≤ θ < 1` and `Near θ f g p`,
`p₁(f) ≥ ((1 - θ)/(1 + θ)) p₁(g)` at a point `p` of nonnegative radius where `g > 0` and
`∂_X g < 0`.

Why it matters: this is the angular half of the transfer. The first cone coordinate loses at
most the factor `(1 - θ)/(1 + θ)`.
Proof idea: `-∂_X f ≥ (1 - θ)(-∂_X g)` and `0 < f ≤ (1 + θ) g` (`slope_mem`, `value_mem`);
divide. -/
theorem le_p1 (hn : Near θ f g p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hX : 0 ≤ p.1) (hg : 0 < g p)
    (hg' : partialY g p < 0) : (1 - θ) / (1 + θ) * p1 g p ≤ p1 f p := by
  obtain ⟨-, hv1⟩ := hn.value_mem hg
  obtain ⟨hs0, -⟩ := hn.slope_mem hg'
  have hf := hn.pos hθ1 hg
  have hf' := hn.slope_neg hθ1 hg'
  have h1θ : 0 < 1 + θ := by linarith
  unfold p1
  rw [show (1 - θ) / (1 + θ) * (-2 * p.1 * partialY g p / g p) =
      (1 - θ) * (-2 * p.1 * partialY g p) / ((1 + θ) * g p) by field_simp]
  apply div_le_div₀
  · nlinarith
  · nlinarith [mul_nonneg hX (sub_nonneg.mpr hs0)]
  · exact hf
  · exact hv1

/-- The axial term of the cone size of a close pair: for `0 ≤ θ < 1` and `Near θ f g p`,
`p₂²/p₁ (f, U) ≥ ((1 - θ)/(1 + θ))² p₂²/p₁ (g, V)` at a point `p` of positive radius where
`g > 0`, `∂_X g < 0` and `|∂_X U - ∂_X V| ≤ θ |∂_X V|`.

Why it matters: this is the axial half of the transfer. The axial term of the cone size loses
at most the factor `((1 - θ)/(1 + θ))²`.
Proof idea: the axial term is `(∂_X U)² / (-f ∂_X f)` (`LinearModel.sq_p2_div_p1`). Its
numerator is at least `(1 - θ)²` times that of `(g, V)`, and its denominator at most `(1 + θ)²`
times. -/
theorem le_axial {U V : ℝ × ℝ → ℝ} (hn : Near θ f g p) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hX : 0 < p.1) (hg : 0 < g p) (hg' : partialY g p < 0)
    (hU : |partialY U p - partialY V p| ≤ θ * |partialY V p|) :
    ((1 - θ) / (1 + θ)) ^ 2 * (p2 g V p ^ 2 / p1 g p) ≤ p2 f U p ^ 2 / p1 f p := by
  obtain ⟨hv0, hv1⟩ := hn.value_mem hg
  obtain ⟨hs0, hs1⟩ := hn.slope_mem hg'
  have hf := hn.pos hθ1 hg
  have hf' := hn.slope_neg hθ1 hg'
  have h1θ : 0 < 1 + θ := by linarith
  rw [LinearModel.sq_p2_div_p1 hX hg.ne' hg'.ne, LinearModel.sq_p2_div_p1 hX hf.ne' hf'.ne]
  have hgg : 0 < -(g p * partialY g p) := by nlinarith
  have hff : 0 < -(f p * partialY f p) := by nlinarith
  -- the axial slopes
  have habs : (1 - θ) * |partialY V p| ≤ |partialY U p| := by
    have h1 := abs_sub_abs_le_abs_sub (partialY V p) (partialY U p)
    rw [abs_sub_comm] at h1
    linarith
  have hsq : (1 - θ) ^ 2 * partialY V p ^ 2 ≤ partialY U p ^ 2 := by
    have h2 : ((1 - θ) * |partialY V p|) ^ 2 ≤ |partialY U p| ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by linarith) (abs_nonneg _)) habs 2
    rw [mul_pow, sq_abs, sq_abs] at h2
    exact h2
  -- the denominators
  have hden : -(f p * partialY f p) ≤ (1 + θ) ^ 2 * -(g p * partialY g p) := by
    have h3 : f p * -partialY f p ≤ (1 + θ) * g p * ((1 + θ) * -partialY g p) :=
      mul_le_mul hv1 hs1 (by linarith) (by positivity)
    nlinarith
  rw [show ((1 - θ) / (1 + θ)) ^ 2 * (partialY V p ^ 2 / -(g p * partialY g p)) =
      (1 - θ) ^ 2 * partialY V p ^ 2 / ((1 + θ) ^ 2 * -(g p * partialY g p)) by field_simp]
  exact div_le_div₀ (sq_nonneg _) hsq hff hden

end Near

/-- **The exit margin of every pair close to the linear model.** Let `h, j, Λ, η, F₀, P` satisfy
the hypotheses of `LinearModel.three_lt_coneSize_of_amplitude`: `Parameters h j`, `Λ ≥ 500`,
`j² Λ ≥ 1`, `|η| ≤ 1`, `0 < F₀(η)`, `F₀(η) Λ² ≤ 1`, and `P(η) ≤ -1`, `deriv P η ≤ 0` if
`η ∈ (-j/4, -j/5)`. Let `0 ≤ θ < 1` and let `(f, U)` be `θ`-close to the model at the exit point
`(4/Λ, η)`: the angular profile in value and radial derivative, and, where `χ(η) < 99/100`, the
axial profile in radial derivative. Then `coneSize f U (4/Λ, η) > 3 ((1 - θ)/(1 + θ))²`.

Why it matters: it says how close a core must be to the linear model at the exit point to keep
a given part of the margin `3`. The closeness is a hypothesis: it is not proved here for a
nonlinear core, and the only pair known to satisfy it is the model itself (`Near.of_nonneg`).
Proof idea: put `r = (1 - θ)/(1 + θ)`. The angular term of the pair is at least `r` times that
of the model and the axial term at least `r²` times (`Near.le_p1`, `Near.le_axial`). Where
`χ(η) ≥ 99/100` the angular term of the model exceeds `3`; elsewhere the axial term does. -/
@[answers perturbation : family]
theorem coneSize_gt {F0 : ℝ → ℝ} {f U : ℝ × ℝ → ℝ} {h j Λ η θ : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1)
    (hP : η ∈ Ioo (-j / 4) (-j / 5) → P η ≤ -1 ∧ deriv P η ≤ 0)
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hn : Near θ f (swirl F0 h j Λ) (4 / Λ, η))
    (hU : chi h j (j / 500) η < 99 / 100 →
      |partialY U (4 / Λ, η) - partialY (axial h j P) (4 / Λ, η)| ≤
        θ * |partialY (axial h j P) (4 / Λ, η)|) :
    3 * ((1 - θ) / (1 + θ)) ^ 2 < coneSize f U (4 / Λ, η) := by
  have hΛpos : 0 < Λ := by linarith
  have hX0 : 0 < 4 / Λ := by positivity
  have hX : Λ * (4 / Λ) ≤ 41 / 10 := by
    rw [mul_div_cancel₀ _ hΛpos.ne']
    norm_num
  -- at the exit point the model has a positive value and a negative radial derivative
  obtain ⟨hg0, -⟩ := swirl_mem p hΛ hX0.le hX hη hF0
  obtain ⟨hd0, -⟩ := neg_partialY_swirl_mem p hΛ hX0.le hX hη hF0
  obtain ⟨hr0, -⟩ := rate_mem p (show (0 : ℝ) ≤ Λ by linarith) hη
  have hg : 0 < swirl F0 h j Λ (4 / Λ, η) := by
    linarith [div_pos hF0 (show (0 : ℝ) < 4 by norm_num)]
  have hg' : partialY (swirl F0 h j Λ) (4 / Λ, η) < 0 := by
    have h1 : 0 < F0 η * rate h j Λ η / 16 := div_pos (mul_pos hF0 (by linarith)) (by norm_num)
    linarith
  -- the ratio `r = (1 - θ)/(1 + θ)` lies in `(0, 1]`
  have hr : 0 < (1 - θ) / (1 + θ) := div_pos (by linarith) (by linarith)
  have hr1 : (1 - θ) / (1 + θ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hrsq : ((1 - θ) / (1 + θ)) ^ 2 ≤ (1 - θ) / (1 + θ) := by nlinarith
  -- so the close profile has the same signs, and its first cone coordinate is positive
  have hf := hn.pos hθ1 hg
  have hf' := hn.slope_neg hθ1 hg'
  have hp1f : 0 < p1 f (4 / Λ, η) := by
    unfold p1
    apply div_pos _ hf
    change 0 < -2 * (4 / Λ) * partialY f (4 / Λ, η)
    nlinarith
  unfold coneSize
  by_cases hchi : 99 / 100 ≤ chi h j (j / 500) η
  -- where `χ ≥ 99/100`: the angular term of the model exceeds `3`, and that of the pair is at
  -- least `r` times it
  · have h1 := three_lt_p1 p hΛ hη hF0.ne' hchi
    have h2 := hn.le_p1 hθ0 hθ1 hX0.le hg hg'
    have h3 : 0 ≤ p2 f U (4 / Λ, η) ^ 2 / p1 f (4 / Λ, η) := div_nonneg (sq_nonneg _) hp1f.le
    nlinarith
  -- where `χ < 99/100`: the point lies in `(-j/4, -j/5)`, the axial term of the model exceeds
  -- `3`, and that of the pair is at least `r²` times it
  · have hσ : 0 < j / 500 := by linarith [p.j_pos]
    have hlt : chi h j (j / 500) η < 99 / 100 := lt_of_not_ge hchi
    have hH : |H h j η| < j / 50 := by
      have h1 := AxisData.abs_H_lt_of_chi_le h j hσ hlt.le
      linarith
    have hmem := AxisData.mem_Ioo_of_abs_H_lt p hη hH
    obtain ⟨hPη, hP'η⟩ := hP hmem
    have h1 := three_lt_axial p hΛ hΛj hmem (lt_of_le_of_lt (le_abs_self _) hH) hPη hP'η
      hF0 hF1
    have h2 := hn.le_axial hθ0 hθ1 hX0 hg hg' (hU hlt)
    have h3 : 0 < ((1 - θ) / (1 + θ)) ^ 2 := by positivity
    nlinarith

/-- Under the parameter, amplitude, pressure and pointwise comparison hypotheses of
`coneSize_gt` with the relative tolerance `1/25` at the exit point, the cone size exceeds `5/2`,
the exit margin that Lei and Ren state for their nonlinear core.

Why it matters: a relative tolerance of four percent at the exit point is enough for the
margin `5/2`. As in `coneSize_gt`, the closeness is a hypothesis.
Proof idea: `coneSize_gt` with `θ = 1/25`, where `3 ((1 - θ)/(1 + θ))² = 432/169 > 5/2`. -/
@[answers perturbation : family]
theorem five_halves_lt_coneSize {F0 : ℝ → ℝ} {f U : ℝ × ℝ → ℝ} {h j Λ η : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1)
    (hP : η ∈ Ioo (-j / 4) (-j / 5) → P η ≤ -1 ∧ deriv P η ≤ 0)
    (hn : Near (1 / 25) f (swirl F0 h j Λ) (4 / Λ, η))
    (hU : chi h j (j / 500) η < 99 / 100 →
      |partialY U (4 / Λ, η) - partialY (axial h j P) (4 / Λ, η)| ≤
        1 / 25 * |partialY (axial h j P) (4 / Λ, η)|) :
    5 / 2 < coneSize f U (4 / Λ, η) := by
  have h := coneSize_gt p hΛ hΛj hη hF0 hF1 hP (by norm_num) (by norm_num) hn hU
  norm_num at h
  linarith

/-- Under the parameter, amplitude, pressure and pointwise comparison hypotheses of
`coneSize_gt` with the relative tolerance `1/10` at the exit point, the cone size still exceeds
the threshold `2` of the cone.

Why it matters: a relative tolerance of ten percent at the exit point still keeps the cone. As
in `coneSize_gt`, the closeness is a hypothesis.
Proof idea: `coneSize_gt` with `θ = 1/10`, where `3 ((1 - θ)/(1 + θ))² = 243/121 > 2`. -/
theorem two_lt_coneSize {F0 : ℝ → ℝ} {f U : ℝ × ℝ → ℝ} {h j Λ η : ℝ} {P : ℝ → ℝ}
    (p : Parameters h j) (hΛ : 500 ≤ Λ) (hΛj : 1 ≤ j ^ 2 * Λ) (hη : η ∈ Icc (-1 : ℝ) 1)
    (hF0 : 0 < F0 η) (hF1 : F0 η * Λ ^ 2 ≤ 1)
    (hP : η ∈ Ioo (-j / 4) (-j / 5) → P η ≤ -1 ∧ deriv P η ≤ 0)
    (hn : Near (1 / 10) f (swirl F0 h j Λ) (4 / Λ, η))
    (hU : chi h j (j / 500) η < 99 / 100 →
      |partialY U (4 / Λ, η) - partialY (axial h j P) (4 / Λ, η)| ≤
        1 / 10 * |partialY (axial h j P) (4 / Λ, η)|) :
    2 < coneSize f U (4 / Λ, η) := by
  have h := coneSize_gt p hΛ hΛj hη hF0 hF1 hP (by norm_num) (by norm_num) hn hU
  norm_num at h
  linarith

end NavierStokes.LeiRen.ExitTransfer

end
