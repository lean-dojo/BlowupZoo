/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Profiles.Axis.Natural.Series
import Questions.NavierStokes

/-!
# The comparison series `B(q) = ∑ (-q)ⁿ / (n! (n+1)!)` on `[0, 21/10]`

## Motivation

Near the axis the swirl of the vortex is compared with `F₀ B(q)`, where `B` is the series of
the title: `B = NavierStokes.AxisSeries.bessel 1` (classically, for `q > 0` this series is
written `J₁(2√q)/√q`; no Bessel function of another library is used here). The linear model of
the inner core in Lei and Ren, Part I, Section 6.1, is of this form. At the exit radius of the
core the argument `q` is close to `2` wherever the cutoff of the axis data is close to one. How
large and how steep is `B` there, in explicit numbers? The logarithmic slope
`-2 q B'(q) / B(q)` at the exit is the angular part of the exit margin of the core. This belongs
to Question `zoom` (Hou's fifth question: what a simulation that zooms into the blowup would
have to resolve), thought experiment `zoom`: a computation of the core needs these bounds with
explicit constants, on the interval `0 ≤ q ≤ 21/10` that the linear model reaches.

## The idea

The default library bounds the series of every order from above, for `0 ≤ q ≤ 4`, by each of
its partial sums with an odd number of terms. This module adds the lower bound by the partial
sums with an even number of terms. It follows from the upper bound of the next order: the
derivative of the series of order `k` is minus the series of order `k + 1`, so the series of
order `k` minus such a partial sum vanishes at `0` and is nondecreasing on `[0, 4]`. With these
polynomial bounds every estimate for `B` and `B'` becomes an inequality between polynomials on
an interval. For the slope, `3 B + 2 q B'` equals `B` plus twice the series of order zero; the
two partial sums with five terms bound it by a quartic polynomial that is below `-1/50` on
`[19/10, 21/10]`, and `B > 1/4` there, so `-2 q B' / B > 3`.

The intermediate bounds are `le_one` (`B(q) ≤ 1` for `0 ≤ q ≤ 4`), `half_sub_le_neg_deriv` and
`neg_deriv_le_half` (`1/2 - q/6 ≤ -B'(q) ≤ 1/2` for `0 ≤ q ≤ 4`), `eighth_lt_neg_deriv`
(`1/8 < -B'(q)` for `0 ≤ q ≤ 21/10`) and `slope_test_lt` (`3 B(q) + 2 q B'(q) < -1/50` for
`19/10 ≤ q ≤ 21/10`).

## Main results

* **general lemma** `NavierStokes.LeiRen.Bessel.three_lt_log_slope`: for every `q` with
  `19/10 ≤ q ≤ 21/10`, `3 < -2 q B'(q) / B(q)`. The default library has `236/100` on
  `[99/50, 2]`.
* **general lemma** `NavierStokes.LeiRen.Bessel.three_lt_profile_log_slope`: for `19/20 ≤ χ ≤ 21/20`
  the comparison profile `NavierStokes.AxisSeries.profile χ` of the default library, which is
  `Y ↦ B(χ Y / 2)`, has `-8 ∂_Y profile(χ, 4) / profile(χ, 4) > 3`. This quantity is
  `-2 Y ∂_Y log profile` at `Y = 4`. The default library has `236/100` for `99/100 ≤ χ ≤ 1`.
* **general lemma** `NavierStokes.LeiRen.Bessel.even_partial_sum_le`: for every order `k`, every odd
  `m` and `0 ≤ t ≤ 4`, the partial sum of `bessel k` with the even number `m + 1` of terms is a
  lower bound for `bessel k t`.
* **general lemma** `NavierStokes.LeiRen.Bessel.quarter_lt`: `1/4 < B(q)` for `0 ≤ q ≤ 21/10`. The
  default library has this bound on `[0, 41/20]`.
* **general lemma** `NavierStokes.LeiRen.Bessel.bessel_two_mem`: `1/8 < -B'(q) ≤ 1/2` for
  `0 ≤ q ≤ 21/10`, stated for `bessel 2 = -B'`.
* **general lemma** `NavierStokes.LeiRen.Bessel.sub_mem`: `0 ≤ B(a) - B(b) ≤ (b - a)/2` for
  `0 ≤ a ≤ b ≤ 21/10`.

## Relations

* The module uses the series `NavierStokes.AxisSeries.bessel` with its terms
  `NavierStokes.AxisSeries.term`, the upper bound
  `NavierStokes.AxisSeries.bessel_le_odd_partial_sum`, the contiguous relation
  `NavierStokes.AxisSeries.bessel_contiguous` and the derivative of the series. The last is the
  lemma `hasDerivAt_bessel` of the default library. `deriv_eq` and `bessel_one_eq` are
  specializations of statements of the default library, not new results: of
  `NavierStokes.AxisSeries.deriv_bessel` and of `NavierStokes.AxisSeries.bessel_contiguous` at
  the order one.
* `quarter_lt`, `three_lt_log_slope` and `three_lt_profile_log_slope` contain
  `NavierStokes.AxisSeries.bessel_one_gt_quarter`,
  `NavierStokes.AxisSeries.bessel_one_log_slope_gt` and
  `NavierStokes.AxisSeries.profile_log_slope_at_four` of the default library as special cases.
  They are kept here, as twins on longer intervals and with the sharper slope constant `3`,
  because this library leaves the default modules unchanged. The older theorems keep their own
  proofs.
* Inside the module, `three_lt_log_slope` follows from `slope_test_lt` and `quarter_lt`, and
  `three_lt_profile_log_slope` is `three_lt_log_slope` at `q = 2 χ`.
* Used later: `NavierStokes.LeiRen.LinearModel.three_lt_p1` uses `three_lt_log_slope`.
  `NavierStokes.LeiRen.LinearModel.swirl_mem` uses `quarter_lt` and `le_one`.
  `NavierStokes.LeiRen.LinearModel.neg_partialY_swirl_mem` uses `bessel_two_mem`.
  `NavierStokes.LeiRen.LinearModel.reference_sub_swirl_mem` uses `sub_mem`.
  `NavierStokes.LeiRen.CoreMargin.three_lt_reference_slope` uses `three_lt_profile_log_slope`.

## What stays open

The exit estimates concern the one function `bessel 1` and its derivative `-bessel 2`, and hold
for every `q` in the stated intervals. The differentiation and partial-sum lemmas are for every
natural order `k`. No bound is stated for `q > 4`. The constants `1/4`, `1/8` and `3` are not
claimed to be the best ones. The classical formula `J₁(2√q)/√q` for `B` is a remark; it is not
proved here. Nothing is proved about a simulation.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*, Section B.3: the comparison function `f₀` and
  the bounds (B.11).
* Z. Lei and X. Ren, *Finite-Time Blowup for Navier-Stokes with Smooth Forcing, Part I*,
  arXiv:2609.35406v3, Section 6.1: the series `B` of (6.15) and the bounds for `B`, `∂_q B` and
  `3 B + 2 q ∂_q B` in the proof of the exit bound for the linear model.
-/

noncomputable section

namespace NavierStokes.LeiRen.Bessel

open NavierStokes.AxisSeries Set

/-- The value at the argument zero: `bessel k 0 = 1 / k!`. -/
theorem bessel_apply_zero (k : ℕ) : bessel k 0 = 1 / (k.factorial : ℝ) := by
  have hzero : ∀ n : ℕ, n ≠ 0 → term k n 0 = 0 := fun n hn ↦ by simp [term, hn]
  have hb : bessel k 0 = term k 0 0 := tsum_eq_single 0 fun n hn ↦ hzero n hn
  rw [hb]
  simp [term]

/-- The contiguous relation of the default library at `k = 1`: `B = 2 bessel 2 - q bessel 3`.
Together with the derivative identities `B' = -bessel 2` and `(bessel 2)' = -bessel 3` it yields
the equation `q B'' + 2 B' + B = 0`, which is not stated separately. -/
theorem bessel_one_eq (t : ℝ) : bessel 1 t = 2 * bessel 2 t - t * bessel 3 t := by
  have h := bessel_contiguous 1 t
  norm_num at h
  exact h

/-- The derivative of the term of index `n + 1` of `bessel k` is minus the term of index `n` of
`bessel (k + 1)`. -/
theorem hasDerivAt_term_succ (k n : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ term k (n + 1) s) (-term (k + 1) n t) t := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hk : ((n + (k + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h := ((hasDerivAt_neg' t).fun_pow (n + 1)).div_const
    ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1 + k) : ℝ))
  have hfun : (fun s : ℝ ↦ term k (n + 1) s) = fun s : ℝ ↦ (-s) ^ (n + 1) /
      ((Nat.factorial (n + 1) : ℝ) * (Nat.factorial (n + 1 + k) : ℝ)) := rfl
  rw [hfun]
  convert h using 1
  simp only [term, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one]
  rw [show n + 1 + k = n + (k + 1) by omega]
  field_simp

/-- The partial sum of `bessel k` with `m + 1` terms has derivative minus the partial sum of
`bessel (k + 1)` with `m` terms. -/
theorem hasDerivAt_partial_sum (k m : ℕ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1), term k n s)
      (-∑ n ∈ Finset.range m, term (k + 1) n t) t := by
  have hsplit : (fun s : ℝ ↦ ∑ n ∈ Finset.range (m + 1), term k n s) =
      fun s : ℝ ↦ (∑ n ∈ Finset.range m, term k (n + 1) s) + term k 0 t := by
    funext s
    rw [Finset.sum_range_succ']
    simp [term]
  rw [hsplit, ← Finset.sum_neg_distrib]
  exact (HasDerivAt.fun_sum fun n _ ↦ hasDerivAt_term_succ k n t).add_const _

/-- For every `k`, every odd `m` and `0 ≤ t ≤ 4`, the partial sum of `bessel k` with the even
number `m + 1` of terms is a lower bound for `bessel k t`.

Why it matters: with the upper bound `AxisSeries.bessel_le_odd_partial_sum` of the default
library it encloses `bessel k` between two polynomials on `[0, 4]`; `quarter_lt` and
`half_sub_le_neg_deriv` are two of its cases.
Proof idea: the difference vanishes at `0`, and its derivative is nonnegative on `[0, 4]` by the
upper bound `AxisSeries.bessel_le_odd_partial_sum` for `bessel (k + 1)`. -/
theorem even_partial_sum_le (k m : ℕ) (hm : Odd m) (t : ℝ) (ht0 : 0 ≤ t) (ht : t ≤ 4) :
    ∑ n ∈ Finset.range (m + 1), term k n t ≤ bessel k t := by
  let g : ℝ → ℝ := fun s ↦ bessel k s - ∑ n ∈ Finset.range (m + 1), term k n s
  have hg : ∀ s : ℝ, HasDerivAt g
      (-bessel (k + 1) s - -∑ n ∈ Finset.range m, term (k + 1) n s) s := fun s ↦
    (hasDerivAt_bessel k s).sub (hasDerivAt_partial_sum k m s)
  have hmono : MonotoneOn g (Icc 0 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 4)
    · exact fun s _ ↦ (hg s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s).deriv]
      have h := bessel_le_odd_partial_sum (k + 1) m hm.pos hm s hs.1.le hs.2.le
      linarith
  have hzero : ∀ n : ℕ, n ≠ 0 → term k n 0 = 0 := by
    intro n hn
    simp [term, hn]
  have h0 : g 0 = 0 := by
    have hb : bessel k 0 = term k 0 0 := tsum_eq_single 0 fun n hn ↦ hzero n hn
    have hp : ∑ n ∈ Finset.range (m + 1), term k n 0 = term k 0 0 :=
      Finset.sum_eq_single 0 (fun n _ hn ↦ hzero n hn) (by simp)
    simp only [g, hb, hp, sub_self]
  have h := hmono (left_mem_Icc.mpr (by norm_num)) ⟨ht0, ht⟩ ht0
  rw [h0] at h
  simpa only [g, sub_nonneg] using h

/-- The lower bound of Lei and Ren for the comparison series: `1/4 < B(q)` for `0 ≤ q ≤ 21/10`.

Why it matters: on the core rectangle the swirl of the linear model is then more than a quarter
of its value on the axis (`LinearModel.swirl_mem`), and `B` is positive where the slope is
taken. The default library has the bound on `[0, 41/20]` (`AxisSeries.bessel_one_gt_quarter`).
Proof idea: the cubic partial sum `1 - q/2 + q²/12 - q³/144` is a lower bound and is at least
`4051/16000` for `q ≤ 21/10`, with equality at `q = 21/10`. -/
theorem quarter_lt (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 21 / 10) : 1 / 4 < bessel 1 q := by
  have h := even_partial_sum_le 1 3 (by decide) q h0 (by linarith)
  have hpoly : (∑ n ∈ Finset.range (3 + 1), term 1 n q) =
      1 - q / 2 + q ^ 2 / 12 - q ^ 3 / 144 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
    ring
  rw [hpoly] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg (q - 99 / 20))]

/-- The series `B` is at most `1` for `0 ≤ q ≤ 4`. -/
theorem le_one (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 4) : bessel 1 q ≤ 1 := by
  simpa [Finset.sum_range_succ, term] using
    bessel_le_odd_partial_sum 1 1 (by norm_num) (by norm_num) q h0 h1

/-- The derivative of `B` is `-bessel 2`. -/
theorem deriv_eq (q : ℝ) : deriv (bessel 1) q = -bessel 2 q := by
  rw [deriv_bessel]

/-- The linear lower bound `1/2 - q/6 ≤ -B'(q)` for `0 ≤ q ≤ 4`. -/
theorem half_sub_le_neg_deriv (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 4) :
    1 / 2 - q / 6 ≤ -deriv (bessel 1) q := by
  have h := even_partial_sum_le 2 1 (by decide) q h0 h1
  have hpoly : (∑ n ∈ Finset.range (1 + 1), term 2 n q) = 1 / 2 - q / 6 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
    ring
  rw [hpoly] at h
  rw [deriv_eq]
  linarith

/-- The lower bound `1/8 < -B'(q)` for `0 ≤ q ≤ 21/10`. -/
theorem eighth_lt_neg_deriv (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 21 / 10) :
    1 / 8 < -deriv (bessel 1) q := by
  have h := half_sub_le_neg_deriv q h0 (by linarith)
  linarith

/-- The upper bound `-B'(q) ≤ 1/2` for `0 ≤ q ≤ 4`. -/
theorem neg_deriv_le_half (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 4) :
    -deriv (bessel 1) q ≤ 1 / 2 := by
  have h := bessel_le_odd_partial_sum 2 1 (by norm_num) (by norm_num) q h0 h1
  rw [deriv_eq]
  simpa [Finset.sum_range_succ, term] using h

/-- The sign test of the exit bound: `3 B(q) + 2 q B'(q) < -1/50` for `19/10 ≤ q ≤ 21/10`.
Proof idea: the left side is `bessel 1 q + 2 bessel 0 q`, and the two partial sums with five
terms bound it by the quartic `3 - 5q/2 + 7q²/12 - q³/16 + 11q⁴/2880`, which is at most
`-664669/28800000` on the interval. -/
theorem slope_test_lt (q : ℝ) (h0 : 19 / 10 ≤ q) (h1 : q ≤ 21 / 10) :
    3 * bessel 1 q + 2 * q * deriv (bessel 1) q < -(1 / 50) := by
  have hcomb : 3 * bessel 1 q + 2 * q * deriv (bessel 1) q = bessel 1 q + 2 * bessel 0 q := by
    rw [deriv_eq, bessel_contiguous 0 q]
    norm_num
    ring
  have hone := bessel_le_odd_partial_sum 1 5 (by norm_num) (by decide) q (by linarith)
    (by linarith)
  have hzero := bessel_le_odd_partial_sum 0 5 (by norm_num) (by decide) q (by linarith)
    (by linarith)
  have hpone : (∑ n ∈ Finset.range 5, term 1 n q) =
      1 - q / 2 + q ^ 2 / 12 - q ^ 3 / 144 + q ^ 4 / 2880 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
    ring
  have hpzero : (∑ n ∈ Finset.range 5, term 0 n q) =
      1 - q + q ^ 2 / 4 - q ^ 3 / 36 + q ^ 4 / 576 := by
    norm_num [Finset.sum_range_succ, term, Nat.factorial_succ]
    ring
  rw [hpone] at hone
  rw [hpzero] at hzero
  -- With `s = q - 2`, `|s| ≤ 1/10`, the quartic is
  -- `-19/180 - (143/180) s + (3/10) s² - (23/720) s³ + (11/2880) s⁴`.
  have hs0 : -(1 / 10) ≤ q - 2 := by linarith
  have hs1 : q - 2 ≤ 1 / 10 := by linarith
  have hsq : (q - 2) ^ 2 ≤ 1 / 100 := by nlinarith
  have hcube : -(1 / 1000) ≤ (q - 2) ^ 3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hs0) (sq_nonneg (q - 2 - 1 / 10)), sq_nonneg (q - 2)]
  have hfour : (q - 2) ^ 4 ≤ 1 / 10000 := by
    nlinarith [sq_nonneg ((q - 2) ^ 2), sq_nonneg (q - 2)]
  have hquartic : 3 - 5 * q / 2 + 7 * q ^ 2 / 12 - q ^ 3 / 16 + 11 * q ^ 4 / 2880 =
      -(19 / 180) - 143 / 180 * (q - 2) + 3 / 10 * (q - 2) ^ 2 - 23 / 720 * (q - 2) ^ 3 +
        11 / 2880 * (q - 2) ^ 4 := by ring
  rw [hcomb]
  linarith

/-- **The exit slope of Lei and Ren.** For every `q` with `19/10 ≤ q ≤ 21/10`,
`3 < -2 q B'(q) / B(q)`, where `B = bessel 1` is the series `∑ (-q)ⁿ / (n! (n+1)!)`. The default
library has `236/100` on `[99/50, 2]` (`AxisSeries.bessel_one_log_slope_gt`).

Why it matters: this slope is the first cone coordinate of the linear model at its exit radius,
so where the cutoff is at least `99/100` that coordinate exceeds `3`
(`LinearModel.three_lt_p1`). It is also the source of the margin `29/10` of
`CoreMargin.coneSize_gt`.
Proof idea: `B > 1/4` by `quarter_lt` and `3 B + 2 q B' < 0` by `slope_test_lt`; divide by
`B`. -/
@[answers zoom : lemma]
theorem three_lt_log_slope (q : ℝ) (h0 : 19 / 10 ≤ q) (h1 : q ≤ 21 / 10) :
    3 < -2 * q * deriv (bessel 1) q / bessel 1 q := by
  have hpos : 0 < bessel 1 q := by
    have h := quarter_lt q (by linarith) h1
    linarith
  have h := slope_test_lt q h0 h1
  apply (lt_div_iff₀ hpos).mpr
  linarith

/-- The bounds for the derivative, stated for `bessel 2 = -B'`: `1/8 < bessel 2 q ≤ 1/2` for
`0 ≤ q ≤ 21/10`.

Why it matters: they bound the radial derivative of the swirl of the linear model from both
sides on the core rectangle (`LinearModel.neg_partialY_swirl_mem`).
Proof idea: `eighth_lt_neg_deriv` and `neg_deriv_le_half`, rewritten with `deriv_eq`. -/
theorem bessel_two_mem (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 21 / 10) :
    1 / 8 < bessel 2 q ∧ bessel 2 q ≤ 1 / 2 := by
  have hlow := eighth_lt_neg_deriv q h0 h1
  have hup := neg_deriv_le_half q h0 (by linarith)
  rw [deriv_eq, neg_neg] at hlow hup
  exact ⟨hlow, hup⟩

/-- On `[0, 21/10]` the series `B` is nonincreasing with slope at least `-1/2`: for
`0 ≤ a ≤ b ≤ 21/10`, `0 ≤ B(a) - B(b) ≤ (b - a)/2`.

Why it matters: the linear model and the comparison profile of the default library are values
of `B` at two different arguments, and this bounds their difference
(`LinearModel.reference_sub_swirl_mem`).
Proof idea: by `bessel_two_mem` the derivative of `B` lies in `[-1/2, 0)` on the interval, so
`B` is nonincreasing and `B(t) + t/2` is nondecreasing there. -/
theorem sub_mem {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 21 / 10) :
    0 ≤ bessel 1 a - bessel 1 b ∧ bessel 1 a - bessel 1 b ≤ (b - a) / 2 := by
  have hamem : a ∈ Icc (0 : ℝ) (21 / 10) := ⟨ha, hab.trans hb⟩
  have hbmem : b ∈ Icc (0 : ℝ) (21 / 10) := ⟨ha.trans hab, hb⟩
  have hanti : AntitoneOn (bessel 1) (Icc 0 (21 / 10)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (21 / 10))
    · exact fun s _ ↦ (hasDerivAt_bessel 1 s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (hasDerivAt_bessel 1 s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [deriv_eq]
      linarith [(bessel_two_mem s hs.1.le hs.2.le).1]
  have hg : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ bessel 1 t + t / 2) (-bessel 2 s + 1 / 2) s :=
    fun s ↦ (hasDerivAt_bessel 1 s).add ((hasDerivAt_id' s).div_const 2)
  have hmono : MonotoneOn (fun t : ℝ ↦ bessel 1 t + t / 2) (Icc 0 (21 / 10)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (21 / 10))
    · exact fun s _ ↦ (hg s).continuousAt.continuousWithinAt
    · exact fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg s).deriv]
      linarith [(bessel_two_mem s hs.1.le hs.2.le).2]
  have h1 := hanti hamem hbmem hab
  have h2 := hmono hamem hbmem hab
  constructor <;> linarith

/-- The comparison profile of the default library, `AxisSeries.profile χ Y = B(χ Y / 2)`,
satisfies `-8 ∂_Y profile(χ, 4) / profile(χ, 4) > 3` for `19/20 ≤ χ ≤ 21/20`. This quantity is
`-2 Y ∂_Y log profile` at `Y = 4`. The default library has the bound `236/100` for
`99/100 ≤ χ ≤ 1` (`AxisSeries.profile_log_slope_at_four`).

Why it matters: the entrance profiles of the default library are compared with this profile,
so this is the form of the slope bound that gives their margin `29/10`
(`CoreMargin.three_lt_reference_slope`).
Proof idea: `three_lt_log_slope` at `q = 2 χ`, with the chain rule for `Y ↦ B(χ Y / 2)`. -/
theorem three_lt_profile_log_slope (χ : ℝ) (hχ0 : 19 / 20 ≤ χ) (hχ1 : χ ≤ 21 / 20) :
    3 < -8 * deriv (profile χ) 4 / profile χ 4 := by
  have h := three_lt_log_slope ((χ / 2) * 4) (by linarith) (by linarith)
  have he : -8 * deriv (profile χ) 4 / profile χ 4 =
      -2 * ((χ / 2) * 4) * deriv (bessel 1) ((χ / 2) * 4) / bessel 1 ((χ / 2) * 4) := by
    rw [deriv_profile, deriv_eq]
    simp only [profile]
    ring
  rw [he]
  exact h

end NavierStokes.LeiRen.Bessel

end
