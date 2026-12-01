/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Quantitative.BandScales
import FloatLib.Tactic.Interval
import Questions.NavierStokes

/-!
# Band thresholds of five explicit smallness conditions

## Motivation

From which band of scales on do the smallness conditions of the construction hold, and how deep
is therefore the first band of waves? This is a part of question `zoom` (Hou's fifth question;
thought experiment `depth`). The thought experiment "depth" lists, for four values of the
exponent `h`, the band index from which four smallness conditions of the forced Navier–Stokes
blowup hold when every unnamed constant is set to one. This module proves these numbers, and
the general statements behind them with `h` and the band index `n` as variables.

## The idea

Each condition says that a product of powers of the small parameter of a band and of its slow
scale is at most one. The small parameter decays geometrically along the bands, and the slow
scale is the square of the band index. So in logarithms a condition compares a multiple of the
band index with a multiple of its logarithm. The difference of the two is a convex function of
the band index, and it is monotone from an explicit point on. So a condition that holds at a
band `N` and fails at the band `N - 1` holds at every band from `N` on, and two numerical checks
certify a threshold. For a rational exponent the two checks are inequalities between natural
numbers, which the kernel evaluates. In the other cases they are closed inequalities in `exp`,
`log` and `√`, which interval arithmetic proves.

The scales of the band `n` are `Q = 2⁻ⁿ`, the small parameter `ε = Q^h = 2^(-h n)`, the slow
scale `S = n²` and the carrier frequency `k = ⌈ε^(-1/2)⌉` (`NavierStokes.ChartScales`). The
conditions are the four of the experiment, (T1), (T3), (CAR), (T6), and a fifth one, (EPS):

* (T1) `ε ≤ 1/2`;
* (T3) `ε S ≤ 1`, equivalent to the field `epsilon_square` (`S² ε² ≤ 1`) of
  `BasePhaseGeometry.LargeBand` (`slot_iff_sq`);
* (EPS) `ε S² ≤ 1`, the field `epsilon` of `LargeBand`;
* (CAR) `S² / k ≤ 1`, the field `carrier` of `LargeBand`;
* (T6) `Λ_g ε^κ S^ρ ≤ 1` with `Λ_g = 4 - √2`, `κ = 10⁻⁵`, `ρ = log Λ_g / log T_g` and
  `T_g = 4 + √2`. For `h ≥ 0` and `n ≥ 4` it implies that the radial coefficient `M_i` of the
  band is at least one (`one_le_radialCoefficient`).

(T3) and (EPS) are different conditions: (T3) has the first power of `S`, (EPS) the second.

The first part has `h` and `n` as variables. Each condition is rewritten as an inequality
between a multiple of `h n log 2` and a multiple of `log n` (for (CAR): as
`n⁴ - 1 < 2^(h n / 2)`). The function `x ↦ a x - d log x` is monotone on `[d / a, ∞)` and
convex on `(0, ∞)`. So a condition `C ε^k S^r ≤ 1` that holds at a band `N` and fails at
`N - 1` holds at every band from `N` on; (CAR) is reached through the stronger condition
`ε S⁴ ≤ 1`. The second part certifies the thresholds of the five conditions for the four
exponents `h = 1/1000`, `1/100`, `1/400` and `e⁻¹¹`.

## Main results

All in the namespace `NavierStokes.Experiments.Thresholds`. The general statements are for every
real `h` and every band `n`.

* **definition** `NavierStokes.Experiments.Thresholds.IsThreshold`: `IsThreshold P N` says that
  the condition `P` holds at every band `n ≥ N` and fails at the band `N - 1`. Then `N` is the
  least number from which `P` holds (`IsThreshold.isLeast`).
* **general lemma** `NavierStokes.Experiments.Thresholds.weighted_threshold`: the weighted family
  `C ε^k S^r ≤ 1` with real `C > 0`, `k` and `r ≥ 0`; (T6) is the case `C = Λ_g`, `k = κ`,
  `r = ρ`. A band `N ≥ 2` at which the condition holds while it fails at `N - 1` is its
  threshold.
* **one example** `NavierStokes.Experiments.Thresholds.iff_1000`: at the exponent `h = 1/1000`
  and every band `n ≥ 2`, (T1) holds iff `n ≥ 1,000`, (T3) iff `n ≥ 29,719`, (EPS) iff
  `n ≥ 63,850`, and (T6) iff `n ≥ 3,713,257,603`. `iff_100`, `iff_400`, `iff_exp` are the same
  statements at the exponents `1/100`, `1/400` and `e⁻¹¹`: at every band `n ≥ 2`, each of (T1),
  (T3), (EPS) and (T6) holds exactly when `n` is at least its threshold of the table below.
* **general lemma** `NavierStokes.Experiments.Thresholds.le_of_largeBand`: for `h ≤ h' < 2` a
  threshold of (EPS) at `h'` is at most every band with `BasePhaseGeometry.LargeBand h M u n`, for
  all real `M` and `u`.
* **general lemma** `NavierStokes.Experiments.Thresholds.eight_le_of_largeBand`: every band with
  `BasePhaseGeometry.LargeBand h M u n` has `4 log n ≤ h n log 2` and therefore `8 ≤ h n`.
* **general lemma** `NavierStokes.Experiments.Thresholds.of_largeBand`: (T1), (T3), (EPS) and (CAR)
  hold at every band with `BasePhaseGeometry.LargeBand h M u n`.
* **general lemma** `NavierStokes.Experiments.Thresholds.one_le_radialCoefficient`: what (T6) gives.
  For `h ≥ 0` and a band `n ≥ 4`, if (T6) holds, the radial coefficient `M_i` of the band is at
  least one.
* **general lemma** Monotonicity in `h`: `half_of_exponent_le`, `weighted_of_exponent_le`,
  `power_of_exponent_le`, `carrier_of_exponent_le`: each condition at `h` implies the condition
  at every `h' ≥ h`. So the thresholds decrease when `h` grows (`IsThreshold.le_of_imp`,
  `weighted_threshold_antitone`, `power_threshold_antitone`, `carrier_threshold_antitone`). For
  (CAR) the carrier frequency is monotone in `h` (`carrier_le_carrier`).
* **general lemma** `NavierStokes.Experiments.Thresholds.weighted_of_le`,
  `NavierStokes.Experiments.Thresholds.carrier_of_le`: a second route from one band to all larger
  bands, by monotonicity. For `k > 0` and `h > 0` the weighted condition passes from a band
  `n₀ ≥ max 1 (2 r / (k h log 2))` to every larger band. For `h > 0`, (CAR) itself passes from a
  band `n₀ ≥ 1 + 8 / (h log 2)` to every larger band. The two `example`s at the end of the file
  are their instances at `h = 1/100`: (T6) from the band `332,146,316` and (CAR) from the band
  `10,710`. They rest on `monotoneOn_sub_log` and `le_sub_log_of_le` (for `a > 0` and `d ≥ 0`
  the function `x ↦ a x - d log x` is monotone on `[d / a, ∞)`), on
  `monotoneOn_sub_log_quartic` (for `a > 0` the function `x ↦ a x - log (x⁴ - 1)` is monotone on
  `[1 + 4 / a, ∞)`) and on the private inequality `quartic_shift`.
* **one example** for each condition and each exponent: the thresholds of the following table,
  each an `IsThreshold` statement (`half_1000`, `slot_1000`, `square_1000`, `carrier_1000`,
  `radial_1000`, and the same names with `100`, `400` and `exp`).

| `h`      | (T1)   | (T3)      | (EPS)     | (CAR)      | (T6)            |
|----------|--------|-----------|-----------|------------|-----------------|
| `1/1000` | 1,000  | 29,719    | 63,850    | 136,466    | 3,713,257,603   |
| `1/100`  | 100    | 2,224     | 4,904     | 10,710     | 332,146,316     |
| `1/400`  | 400    | 10,710    | 23,204    | 49,946     | 1,423,039,263   |
| `e⁻¹¹`   | 59,875 | 2,548,382 | 5,353,222 | 11,217,670 | 263,753,870,758 |

The twelve thresholds that the experiment quotes for (T1), (T3) and (CAR) are confirmed. For
(T6) it quotes three digits (`3.71 × 10⁹`, `3.32 × 10⁸`, `1.42 × 10⁹`, `2.64 × 10¹¹`), which
agree with the thresholds above.

For the rational exponents the thresholds of (T3), (EPS) and (CAR) reduce to inequalities
between natural numbers, checked by kernel evaluation. The thresholds of (T6), and all
thresholds for `h = e⁻¹¹`, reduce to closed inequalities in `exp`, `log` and `√`, checked by
FloatLib's `interval` tactic with 128 fractional bits: at the band below the threshold of (T6)
for `h = e⁻¹¹` the two sides are about `30` and differ by about `10⁻¹¹`.

* **one example** `pow18_ge`, `pow18_bounds`, `pow4_bounds`: the decimal sizes of eighteenth and
  fourth powers of band indices that the same experiment quotes, for example `10¹²⁵⁵ ≤ n¹⁸` for
  every `n ≥ 57 · 10⁶⁸`.

## Relations

* Used from the earlier folders: the scales `epsilon`, `S`, `carrier` and the radial constants
  `Lambda`, `kappa`, `rho` of `NavierStokes.ChartScales`; the band conditions
  `NavierStokes.BasePhaseGeometry.LargeBand`; the tactic `interval` of FloatLib.
* Inside the module, the function `x ↦ a x - d log x`: `monotoneOn_sub_log` (for `a > 0` and
  `d ≥ 0` it is monotone on `[d / a, ∞)`), `convexOn_sub_log` (for `d ≥ 0` and every real `a`
  it is convex on `(0, ∞)`) and `sub_log_le_of_le`: so for `0 < x < y ≤ z`, if its value at `x`
  is at most its value at `y`, then its value at `y` is at most its value at `z`.
* Inside the module, the weighted family: `weighted_iff_log` (for `n ≥ 1` the condition is
  `log C + 2 r log n ≤ k h n log 2`; `weighted_iff_log_real` is the same for a real band
  variable). `weighted_threshold` follows from it and `sub_log_le_of_le`. `weighted_iff_le`: if
  the condition also fails at a band `n₁ ≥ 1`, it holds at a band `n ≥ n₁` exactly when
  `n ≥ N`.
* Inside the module, the power family `ε S^j ≤ 1` with natural `j`; (T3) is `j = 1` and (EPS)
  is `j = 2`. It is the weighted family with `C = 1`, `k = 1`, `r = j` (`power_eq_weighted`).
  `power_iff_rpow`: the condition is `n^(2j) ≤ 2^(h n)`. `power_iff_log`: it is
  `2 j log n ≤ h n log 2`. `power_iff_nat`: for `h = p / q` it is `n^(2 j q) ≤ 2^(p n)`, an
  inequality between natural numbers. `power_threshold`, `power_iff_le`: corollaries of
  `weighted_threshold` and `weighted_iff_le`, with the bands `n ≥ 2` when `h < j`.
* Inside the module, (T1): `half_iff`: the condition is `1 ≤ h n`. `half_iff_le`: for `h ≥ 0` it
  holds exactly from its threshold on.
* Inside the module, (CAR): `carrier_iff`: the condition is `n⁴ ≤ k`. `carrier_iff_lt`: it is
  `n⁴ - 1 < 2^(h n / 2)`. `carrier_iff_nat`: for `h = p / q` it is `(n⁴ - 1)^(2q) < 2^(p n)`.
  `carrier_of_power`: it follows from `ε S⁴ ≤ 1`, that is from `n⁴ ≤ 2^(h n / 2)`.
  `carrier_threshold`: a band `N ≥ 2` with `ε S⁴ ≤ 1` such that (CAR) fails at `N - 1` is the
  threshold of (CAR). `carrier_of_le` uses `monotoneOn_sub_log_quartic`.
* Inside the module, the numbers: each threshold of the table is one of `half_threshold`,
  `slot_threshold_of_nat`, `slot_threshold_of_log`, `power_threshold_of_nat`,
  `power_threshold_of_log`, `carrier_threshold_of_nat`, `carrier_threshold_of_log` and
  `radial_threshold_of_log`, with two numerical checks. `iff_1000`, `iff_100`, `iff_400` and
  `iff_exp` are `half_iff_le`, `slot_iff_le`, `power_iff_le` and `radial_iff_le` at these
  thresholds.
* Inside the module, the bands with `LargeBand`: `le_of_largeBand` is `power_iff_le` with
  `power_of_exponent_le`, and `eight_le_of_largeBand` is `power_iff_log` for the field `epsilon`.
  `NavierStokes.Experiments.Relations.le_of_largeBand_1000` is `le_of_largeBand` with
  `square_1000`: `63,850 ≤ n` if `h ≤ 1/1000`.
* Used later: `NavierStokes.Experiments.Orders` uses `epsilon_eq`, and its theorem
  `NavierStokes.Experiments.Orders.band_ge` is another lower bound for the bands with
  `LargeBand`. The module docstring of `NavierStokes.Precision.Depth` cites
  `eight_le_of_largeBand`.

## What stays open

These are statements about the five displayed inequalities. In the experiment they stand for
smallness conditions in which every constant that the paper leaves unnamed is set to one. The
numerical thresholds are for these inequalities. The general lemmas (`weighted_threshold`,
`weighted_iff_le`) allow an arbitrary positive constant, but nothing here identifies or
evaluates the unnamed constants of the paper. The theorems say from which band each inequality
holds for a given `h`.

They do not locate the first pulse band of the construction. That band is the threshold of
prepared data that are chosen from an existence statement, and its bands satisfy
`BasePhaseGeometry.LargeBand h M u n` with the exponent `h` of the construction, which is not
evaluated. Four of the five conditions hold at every band with `LargeBand` (`of_largeBand`;
(T6) is not among its fields). So these bands are at least `8 / h` (`eight_le_of_largeBand`)
and at least the threshold of (EPS) at every exponent `h'` with `h ≤ h' < 2`
(`le_of_largeBand`: `63,850 ≤ n` if `h ≤ 1/1000`). For the four exponents of this file these
bounds are far below the bound `5 × 10⁶⁹` that `NavierStokes.FirstBand` proves for the selected
construction from the field `small`, whatever `h` is (the resulting scales are in
`NavierStokes.BandScales`). No statement of this file says which of the two bounds is larger
for the exponent of the construction.

The four values of `h` are examples. In the experiment the value `e⁻¹¹` stands for the
smallness of `h` in Lemma 4.8 of the paper; nothing about that lemma is proved here. By the
monotonicity in `h`, a threshold at an exponent `h ≤ e⁻¹¹` is at least the threshold at
`e⁻¹¹`.

For (CAR) the four thresholds are proved from the inequality `N⁴ ≤ 2^(h N / 2)` at the band `N`,
which is slightly stronger than (CAR) at `N` and holds in the four cases. That (CAR) fails at
every band between `2` and `N - 1` is not proved; for the other four conditions the
corresponding statements are `half_iff_le`, `slot_iff_le`, `power_iff_le` and `radial_iff_le`,
with the instances `iff_1000`, `iff_100`, `iff_400` and `iff_exp`.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales (6.1), the exponents (6.2) and the comparison (6.6); Section 7.1:
  the carrier frequency (7.2).
-/

namespace NavierStokes.Experiments.Thresholds

open ChartScales

/-! ### The function `x ↦ a x - d log x` -/

/-- **Monotonicity.** For `a > 0` and `d ≥ 0` the function `x ↦ a x - d log x` is monotone on
`[d / a, ∞)`.

Why it matters: a condition of the weighted family that holds at a band `n₀ ≥ d / a` then holds
at every larger band (`le_sub_log_of_le`, `weighted_of_le`).
Proof idea: for `0 < x ≤ y`, `log y - log x ≤ (y - x) / x`, and `d / x ≤ a` on `[d / a, ∞)`. -/
theorem monotoneOn_sub_log {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    MonotoneOn (fun x : ℝ ↦ a * x - d * Real.log x) (Set.Ici (d / a)) := by
  intro x hx y _ hxy
  have hdx : d ≤ a * x := by
    have h1 := (div_le_iff₀ ha).1 (Set.mem_Ici.1 hx)
    linarith
  have hx0 : 0 ≤ x := (div_nonneg hd ha.le).trans (Set.mem_Ici.1 hx)
  change a * x - d * Real.log x ≤ a * y - d * Real.log y
  rcases hx0.eq_or_lt with rfl | hxpos
  · have hd0 : d = 0 := le_antisymm (by simpa using hdx) hd
    rw [hd0]
    linarith [mul_nonneg ha.le hxy]
  · have hy : 0 < y := hxpos.trans_le hxy
    have hlog : Real.log y - Real.log x ≤ (y - x) / x := by
      rw [← Real.log_div hy.ne' hxpos.ne', sub_div, div_self hxpos.ne']
      exact Real.log_le_sub_one_of_pos (div_pos hy hxpos)
    have h1 : d * (Real.log y - Real.log x) ≤ d * ((y - x) / x) :=
      mul_le_mul_of_nonneg_left hlog hd
    have h2 : d * ((y - x) / x) = d / x * (y - x) := by ring
    have h3 : d / x * (y - x) ≤ a * (y - x) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hxpos).2 hdx) (sub_nonneg.2 hxy)
    linarith

/-- For `a > 0`, `d ≥ 0` and `d / a ≤ x ≤ y`: if `c ≤ a x - d log x` then `c ≤ a y - d log y`.

Why it matters: this is the form in which `weighted_of_le` uses the monotonicity.
Proof idea: `monotoneOn_sub_log`. -/
theorem le_sub_log_of_le {a d c x y : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hx : d / a ≤ x)
    (hxy : x ≤ y) (h : c ≤ a * x - d * Real.log x) : c ≤ a * y - d * Real.log y :=
  h.trans (monotoneOn_sub_log ha hd hx (hx.trans hxy) hxy)

/-- **Convexity.** For `d ≥ 0` and every real `a` the function `x ↦ a x - d log x` is convex on
`(0, ∞)`. -/
theorem convexOn_sub_log (a : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ConvexOn ℝ (Set.Ioi 0) (fun x : ℝ ↦ a * x - d * Real.log x) := by
  have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ a * x) :=
    ⟨convex_Ioi 0, fun x _ y _ p q _ _ _ ↦ le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have h2 : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) (fun x : ℝ ↦ d * Real.log x) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.smul hd
  exact h1.sub h2

/-- **Two points decide.** For `d ≥ 0`, every real `a` and `0 < x < y ≤ z`: if the value of
`t ↦ a t - d log t` at `x` is at most its value at `y`, then its value at `y` is at most its
value at `z`. -/
theorem sub_log_le_of_le {a d x y z : ℝ} (hd : 0 ≤ d) (hx : 0 < x) (hxy : x < y) (hyz : y ≤ z)
    (h : a * x - d * Real.log x ≤ a * y - d * Real.log y) :
    a * y - d * Real.log y ≤ a * z - d * Real.log z :=
  (convexOn_sub_log a hd).le_right_of_left_le'' (Set.mem_Ioi.2 hx)
    (Set.mem_Ioi.2 (hx.trans (hxy.trans_le hyz))) hxy hyz h

/-- For `1 < x ≤ y`: `(y⁴ - 1) (x - 1)⁴ ≤ (x⁴ - 1) (y - 1)⁴`. In `monotoneOn_sub_log_quartic` it
compares the increase of `log (x⁴ - 1)` with that of `4 log (x - 1)`. -/
private theorem quartic_shift {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    (y ^ 4 - 1) * (x - 1) ^ 4 ≤ (x ^ 4 - 1) * (y - 1) ^ 4 := by
  have hs : 0 < x - 1 := sub_pos.2 hx
  have ht : 0 < y - 1 := by linarith
  have hd : 0 ≤ y - x := sub_nonneg.2 hxy
  have key : (x ^ 4 - 1) * (y - 1) ^ 4 - (y ^ 4 - 1) * (x - 1) ^ 4 =
      (x - 1) * (y - 1) * (y - x) * (4 * (x - 1) ^ 2 * (y - 1) ^ 2 +
        6 * (x - 1) * (y - 1) * ((y - 1) + (x - 1)) +
        4 * ((y - 1) ^ 2 + (y - 1) * (x - 1) + (x - 1) ^ 2)) := by ring
  have hpos : 0 ≤ (x - 1) * (y - 1) * (y - x) * (4 * (x - 1) ^ 2 * (y - 1) ^ 2 +
      6 * (x - 1) * (y - 1) * ((y - 1) + (x - 1)) +
      4 * ((y - 1) ^ 2 + (y - 1) * (x - 1) + (x - 1) ^ 2)) := by positivity
  linarith

/-- **Monotonicity with a shifted quartic.** For `a > 0` the function `x ↦ a x - log (x⁴ - 1)`
is monotone on `[1 + 4 / a, ∞)`.

Why it matters: (CAR) in logarithms is `log (n⁴ - 1) < (h n / 2) log 2`, so (CAR) at a band
`n₀ ≥ 1 + 8 / (h log 2)` holds at every larger band (`carrier_of_le`).
Proof idea: `quartic_shift` bounds the increase of `log (x⁴ - 1)` by that of `4 log (x - 1)`, and
`x ↦ a (x - 1) - 4 log (x - 1)` is monotone for `x - 1 ≥ 4 / a` (`monotoneOn_sub_log`). -/
theorem monotoneOn_sub_log_quartic {a : ℝ} (ha : 0 < a) :
    MonotoneOn (fun x : ℝ ↦ a * x - Real.log (x ^ 4 - 1)) (Set.Ici (1 + 4 / a)) := by
  intro x hx y hy hxy
  have h4 : 0 < 4 / a := div_pos (by norm_num) ha
  have hx' : 1 + 4 / a ≤ x := Set.mem_Ici.1 hx
  have hy' : 1 + 4 / a ≤ y := Set.mem_Ici.1 hy
  have hx1 : 0 < x - 1 := by linarith
  have hy1 : 0 < y - 1 := by linarith
  have hx4 : 0 < x ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ (by linarith) (by norm_num))
  have hy4 : 0 < y ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ (by linarith) (by norm_num))
  have hlog := Real.log_le_log (mul_pos hy4 (pow_pos hx1 4))
    (quartic_shift (by linarith) hxy)
  rw [Real.log_mul hy4.ne' (pow_pos hx1 4).ne', Real.log_mul hx4.ne' (pow_pos hy1 4).ne',
    Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hmono : a * (x - 1) - 4 * Real.log (x - 1) ≤ a * (y - 1) - 4 * Real.log (y - 1) :=
    monotoneOn_sub_log ha (by norm_num) (show 4 / a ≤ x - 1 by linarith)
      (show 4 / a ≤ y - 1 by linarith) (by linarith)
  change a * x - Real.log (x ^ 4 - 1) ≤ a * y - Real.log (y ^ 4 - 1)
  linarith

/-! ### Thresholds -/

/-- `IsThreshold P N`: the condition `P` holds at every band `n ≥ N` and fails at the band
`N - 1`. So `N` is the least band from which `P` holds without interruption
(`IsThreshold.isLeast`); `P` may hold at some earlier bands, and here (T3), (EPS) and (CAR) do
hold at the bands `0` and `1`. No condition has the threshold `0`. -/
structure IsThreshold (P : ℕ → Prop) (N : ℕ) : Prop where
  /-- The condition holds at every band from `N` on. -/
  forall_ge : ∀ n, N ≤ n → P n
  /-- The condition fails at the band `N - 1`. -/
  not_pred : ¬ P (N - 1)

/-- A threshold is the least number from which the condition holds.

Why it matters: a condition has at most one threshold, so the numbers of the table are
determined by the conditions.
Proof idea: a smaller number with this property would give the condition at the band `N - 1`. -/
theorem IsThreshold.isLeast {P : ℕ → Prop} {N : ℕ} (h : IsThreshold P N) :
    IsLeast {M : ℕ | ∀ n, M ≤ n → P n} N := by
  refine ⟨h.forall_ge, fun M hM ↦ ?_⟩
  by_contra hlt
  exact h.not_pred (hM (N - 1) (by omega))

/-- Two equivalent conditions have the same thresholds. -/
theorem IsThreshold.congr {P P' : ℕ → Prop} {N : ℕ} (hP : IsThreshold P N)
    (h : ∀ n, P n ↔ P' n) : IsThreshold P' N :=
  ⟨fun n hn ↦ (h n).1 (hP.forall_ge n hn), fun hn ↦ hP.not_pred ((h _).2 hn)⟩

/-- If `P` implies `P'` at every band, the threshold of `P'` is at most the threshold of `P`.

Why it matters: with the monotonicity of a condition in `h` it shows that the thresholds
decrease when `h` grows (`weighted_threshold_antitone`, `power_threshold_antitone`).
Proof idea: `P'` holds from the threshold of `P` on, and the threshold of `P'` is the least
number with this property (`IsThreshold.isLeast`). -/
theorem IsThreshold.le_of_imp {P P' : ℕ → Prop} {N N' : ℕ} (hP : IsThreshold P N)
    (hP' : IsThreshold P' N') (h : ∀ n, P n → P' n) : N' ≤ N :=
  hP'.isLeast.2 fun n hn ↦ h n (hP.forall_ge n hn)

/-! ### The small parameter -/

/-- `ε = 2^(-h n)`, for every real `h` and every band `n`. -/
theorem epsilon_eq (h : ℝ) (n : ℕ) : epsilon h n = (2 : ℝ) ^ (-(h * n)) := by
  unfold epsilon Q SlotColoring.dyadicQ
  rw [← Real.rpow_mul zero_le_two]
  congr 1
  ring

/-- A larger exponent gives a smaller `ε`: `ε(h', n) ≤ ε(h, n)` for `h ≤ h'`. -/
theorem epsilon_anti {h h' : ℝ} (hh : h ≤ h') (n : ℕ) : epsilon h' n ≤ epsilon h n :=
  Real.rpow_le_rpow_of_exponent_ge (Q_pos n) (Q_le_one n) hh

/-- For `h ≥ 0` the small parameter decreases along the bands: `ε(h, n) ≤ ε(h, m)` for
`m ≤ n`. -/
theorem epsilon_antitone {h : ℝ} (hh : 0 ≤ h) {m n : ℕ} (hmn : m ≤ n) :
    epsilon h n ≤ epsilon h m := by
  rw [epsilon_eq, epsilon_eq, Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.2 hmn) hh

/-! ### (T1): `ε ≤ 1/2` -/

/-- (T1) in closed form: `ε ≤ 1/2` iff `1 ≤ h n`, for every real `h` and every band `n`. -/
theorem half_iff (h : ℝ) (n : ℕ) : epsilon h n ≤ 1 / 2 ↔ 1 ≤ h * n := by
  have e : (1 / 2 : ℝ) = (2 : ℝ) ^ (-(1 : ℝ)) := by
    rw [Real.rpow_neg_one, one_div]
  rw [epsilon_eq, e, Real.rpow_le_rpow_left_iff one_lt_two, neg_le_neg_iff]

/-- (T1) is monotone in `h`: if `ε(h, n) ≤ 1/2` and `h ≤ h'` then `ε(h', n) ≤ 1/2`. -/
theorem half_of_exponent_le {h h' : ℝ} (hh : h ≤ h') {n : ℕ} (hc : epsilon h n ≤ 1 / 2) :
    epsilon h' n ≤ 1 / 2 :=
  (epsilon_anti hh n).trans hc

/-- **Threshold of (T1).** If `1 ≤ h N` and `h (N - 1) < 1` then `N` is the threshold of
`ε ≤ 1/2`. -/
theorem half_threshold {h : ℝ} {N : ℕ} (hat : 1 ≤ h * N) (hpred : h * (N - 1) < 1) :
    IsThreshold (fun n ↦ epsilon h n ≤ 1 / 2) N := by
  have hh : 0 < h := by linarith
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · norm_num at hat
    · exact hN
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [half_iff]
    exact hat.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hn) hh.le)
  · rw [half_iff, Nat.cast_pred hN]
    exact not_le.2 hpred

/-- **(T1) holds exactly from its threshold on.** For `h ≥ 0`: if `N` is the threshold of
`ε ≤ 1/2`, then at every band `n` the condition holds iff `N ≤ n`. -/
theorem half_iff_le {h : ℝ} (hh : 0 ≤ h) {N : ℕ}
    (hN : IsThreshold (fun n ↦ epsilon h n ≤ 1 / 2) N) (n : ℕ) :
    epsilon h n ≤ 1 / 2 ↔ N ≤ n := by
  refine ⟨fun hc ↦ ?_, hN.forall_ge n⟩
  by_contra hlt
  exact hN.not_pred ((epsilon_antitone hh (by omega : n ≤ N - 1)).trans hc)

/-! ### The weighted family `C ε^k S^r ≤ 1` -/

/-- **The weighted condition in logarithms, real band variable.** For `C > 0`, real `k`, `r`,
`h` and real `x > 0`: `C (2^(-h x))^k (x²)^r ≤ 1` iff `log C + 2 r log x ≤ k h x log 2`. -/
theorem weighted_iff_log_real {C : ℝ} (hC : 0 < C) (k r h : ℝ) {x : ℝ} (hx : 0 < x) :
    C * ((2 : ℝ) ^ (-(h * x))) ^ k * (x ^ 2) ^ r ≤ 1 ↔
      Real.log C + 2 * r * Real.log x ≤ k * h * x * Real.log 2 := by
  have hε : (0 : ℝ) < (2 : ℝ) ^ (-(h * x)) := Real.rpow_pos_of_pos two_pos _
  have hS : (0 : ℝ) < x ^ 2 := pow_pos hx 2
  have hεk := Real.rpow_pos_of_pos hε k
  have hSr := Real.rpow_pos_of_pos hS r
  have hlog : Real.log (C * ((2 : ℝ) ^ (-(h * x))) ^ k * (x ^ 2) ^ r) =
      Real.log C + 2 * r * Real.log x - k * h * x * Real.log 2 := by
    rw [Real.log_mul (mul_pos hC hεk).ne' hSr.ne', Real.log_mul hC.ne' hεk.ne',
      Real.log_rpow hε, Real.log_rpow hS, Real.log_rpow two_pos, Real.log_pow]
    push_cast
    ring
  rw [← Real.log_nonpos_iff (mul_pos (mul_pos hC hεk) hSr).le, hlog, sub_nonpos]

/-- **The weighted condition in logarithms.** For `C > 0`, real `k`, `r`, `h` and a band
`n ≥ 1`: `C ε^k S^r ≤ 1` iff `log C + 2 r log n ≤ k h n log 2`. -/
theorem weighted_iff_log {C : ℝ} (hC : 0 < C) (k r h : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    C * epsilon h n ^ k * S n ^ r ≤ 1 ↔
      Real.log C + 2 * r * Real.log n ≤ k * h * n * Real.log 2 := by
  rw [epsilon_eq]
  exact weighted_iff_log_real hC k r h (Nat.cast_pos.2 hn)

/-- The weighted condition is monotone in `h`: for `C ≥ 0`, `k ≥ 0` and `h ≤ h'`, if
`C ε(h, n)^k S^r ≤ 1` then `C ε(h', n)^k S^r ≤ 1`.

Why it matters: a condition that holds at an exponent holds at every larger exponent, so its
threshold decreases when `h` grows (`weighted_threshold_antitone`).
Proof idea: `ε(h', n) ≤ ε(h, n)` for `h ≤ h'` (`epsilon_anti`). -/
theorem weighted_of_exponent_le {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (r : ℝ) {h h' : ℝ}
    (hh : h ≤ h') {n : ℕ} (hc : C * epsilon h n ^ k * S n ^ r ≤ 1) :
    C * epsilon h' n ^ k * S n ^ r ≤ 1 := by
  have h1 : epsilon h' n ^ k ≤ epsilon h n ^ k :=
    Real.rpow_le_rpow (epsilon_pos h' n).le (epsilon_anti hh n) hk
  have hS : 0 ≤ S n ^ r := Real.rpow_nonneg (sq_nonneg (n : ℝ)) r
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC) hS).trans hc

/-- **Upward closure from `d / a`.** For `C > 0`, `k > 0`, `r ≥ 0`, `h > 0` and bands
`1 ≤ n₀ ≤ n` with `2 r / (k h log 2) ≤ n₀`: if `C ε^k S^r ≤ 1` at `n₀` then also at `n`.

Why it matters: a second route from one band to all larger bands, which does not use the band
`N - 1`. The first `example` at the end of the file is its instance for (T6) at `h = 1/100`.
Proof idea: in logarithms the condition is `log C ≤ a n - d log n` with `a = k h log 2` and
`d = 2 r` (`weighted_iff_log`), and this function of `n` is monotone on `[d / a, ∞)`
(`le_sub_log_of_le`). -/
theorem weighted_of_le {C : ℝ} (hC : 0 < C) {k r h : ℝ} (hk : 0 < k) (hr : 0 ≤ r) (hh : 0 < h)
    {n₀ n : ℕ} (h1 : 1 ≤ n₀) (hd : 2 * r / (k * h * Real.log 2) ≤ n₀) (hn : n₀ ≤ n)
    (hat : C * epsilon h n₀ ^ k * S n₀ ^ r ≤ 1) : C * epsilon h n ^ k * S n ^ r ≤ 1 := by
  rw [weighted_iff_log hC k r h h1] at hat
  rw [weighted_iff_log hC k r h (h1.trans hn)]
  have ha : 0 < k * h * Real.log 2 := mul_pos (mul_pos hk hh) (Real.log_pos one_lt_two)
  have key := le_sub_log_of_le (c := Real.log C) ha (mul_nonneg zero_le_two hr) hd
    (Nat.cast_le.2 hn) (by linarith)
  linarith

/-- **Threshold of the weighted condition.** For `C > 0`, `r ≥ 0`, real `k`, `h` and `N ≥ 2`:
if `C ε^k S^r ≤ 1` holds at the band `N` and fails at the band `N - 1`, then `N` is its
threshold.

Why it matters: two numerical checks, at the bands `N` and `N - 1`, certify from which band on
a smallness condition of this form holds. The thresholds of (T3), (EPS) and (T6), and through
the condition `ε S⁴ ≤ 1` those of (CAR), are proved in this way.
Proof idea: in logarithms the condition compares `k h n log 2` with `log C + 2 r log n`
(`weighted_iff_log`). The function `x ↦ a x - d log x` is convex, so an increase from `N - 1` to
`N` continues from `N` on (`sub_log_le_of_le`). -/
@[answers zoom : lemma]
theorem weighted_threshold {C : ℝ} (hC : 0 < C) {r : ℝ} (hr : 0 ≤ r) (k h : ℝ) {N : ℕ}
    (hN : 2 ≤ N) (hat : C * epsilon h N ^ k * S N ^ r ≤ 1)
    (hpred : ¬ C * epsilon h (N - 1) ^ k * S (N - 1) ^ r ≤ 1) :
    IsThreshold (fun n ↦ C * epsilon h n ^ k * S n ^ r ≤ 1) N := by
  refine ⟨fun n hn ↦ ?_, hpred⟩
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ N)] at hat
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ N - 1), not_le] at hpred
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ n)]
  have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
  have hlt : ((N - 1 : ℕ) : ℝ) < (N : ℝ) := Nat.cast_lt.2 (by omega)
  have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  have key := sub_log_le_of_le (a := k * h * Real.log 2) (mul_nonneg zero_le_two hr) hpos hlt
    hle (by linarith)
  linarith

/-- **Threshold of the weighted condition from two logarithmic inequalities.** For `C > 0`,
`r ≥ 0`, real `k`, `h` and `N ≥ 2`: if `log C + 2 r log N ≤ k h N log 2` and
`k h (N - 1) log 2 < log C + 2 r log (N - 1)`, then `N` is the threshold of `C ε^k S^r ≤ 1`. -/
theorem weighted_threshold_of_log {C : ℝ} (hC : 0 < C) {r : ℝ} (hr : 0 ≤ r) (k h : ℝ) {N : ℕ}
    (hN : 2 ≤ N) (hat : Real.log C + 2 * r * Real.log N ≤ k * h * N * Real.log 2)
    (hpred : k * h * (N - 1) * Real.log 2 < Real.log C + 2 * r * Real.log (N - 1)) :
    IsThreshold (fun n ↦ C * epsilon h n ^ k * S n ^ r ≤ 1) N := by
  refine weighted_threshold hC hr k h hN ((weighted_iff_log hC k r h (by omega)).2 hat) ?_
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ N - 1), not_le, Nat.cast_pred (by omega)]
  exact hpred

/-- **Failure between two failures.** For `C > 0`, `r ≥ 0`, real `k`, `h` and bands
`1 ≤ n₁ ≤ n ≤ n₂`: if `C ε^k S^r ≤ 1` fails at `n₁` and at `n₂`, it fails at `n`. -/
theorem weighted_not_of_between {C : ℝ} (hC : 0 < C) {r : ℝ} (hr : 0 ≤ r) (k h : ℝ)
    {n₁ n n₂ : ℕ} (h1 : 1 ≤ n₁) (hn₁ : n₁ ≤ n) (hn₂ : n ≤ n₂)
    (hf₁ : ¬ C * epsilon h n₁ ^ k * S n₁ ^ r ≤ 1)
    (hf₂ : ¬ C * epsilon h n₂ ^ k * S n₂ ^ r ≤ 1) : ¬ C * epsilon h n ^ k * S n ^ r ≤ 1 := by
  rw [weighted_iff_log hC k r h h1, not_le] at hf₁
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ n₂), not_le] at hf₂
  rw [weighted_iff_log hC k r h (by omega : 1 ≤ n), not_le]
  have hx : (0 : ℝ) < (n₁ : ℝ) := Nat.cast_pos.2 (by omega)
  have hy : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.2 (by omega)
  have hmem : (n : ℝ) ∈ segment ℝ (n₁ : ℝ) (n₂ : ℝ) := by
    rw [segment_eq_Icc (Nat.cast_le.2 (hn₁.trans hn₂))]
    exact ⟨Nat.cast_le.2 hn₁, Nat.cast_le.2 hn₂⟩
  have key : k * h * Real.log 2 * n - 2 * r * Real.log n ≤
      max (k * h * Real.log 2 * n₁ - 2 * r * Real.log n₁)
        (k * h * Real.log 2 * n₂ - 2 * r * Real.log n₂) :=
    (convexOn_sub_log (k * h * Real.log 2) (mul_nonneg zero_le_two hr)).le_on_segment
      (Set.mem_Ioi.2 hx) (Set.mem_Ioi.2 hy) hmem
  have hmax := key.trans_lt (max_lt (by linarith) (by linarith : _ < Real.log C))
  linarith

/-- **The weighted condition holds exactly from its threshold on.** For `C > 0`, `r ≥ 0` and
real `k`, `h`: if `N` is the threshold of `C ε^k S^r ≤ 1` and the condition fails at a band
`n₁ ≥ 1`, then at every band `n ≥ n₁` it holds iff `N ≤ n`. -/
theorem weighted_iff_le {C : ℝ} (hC : 0 < C) {r : ℝ} (hr : 0 ≤ r) (k h : ℝ) {N n₁ n : ℕ}
    (hN : IsThreshold (fun n ↦ C * epsilon h n ^ k * S n ^ r ≤ 1) N) (h1 : 1 ≤ n₁)
    (hf : ¬ C * epsilon h n₁ ^ k * S n₁ ^ r ≤ 1) (hn : n₁ ≤ n) :
    C * epsilon h n ^ k * S n ^ r ≤ 1 ↔ N ≤ n := by
  refine ⟨fun hc ↦ ?_, hN.forall_ge n⟩
  by_contra hlt
  exact weighted_not_of_between hC hr k h h1 hn (by omega : n ≤ N - 1) hf hN.not_pred hc

/-- The thresholds of the weighted condition decrease when `h` grows: for `C ≥ 0`, `k ≥ 0` and
`h ≤ h'`, the threshold at `h'` is at most the threshold at `h`.

Why it matters: a threshold at one exponent is a lower bound for the thresholds at all smaller
exponents.
Proof idea: `IsThreshold.le_of_imp` with `weighted_of_exponent_le`. -/
theorem weighted_threshold_antitone {C k : ℝ} (hC : 0 ≤ C) (hk : 0 ≤ k) (r : ℝ) {h h' : ℝ}
    (hh : h ≤ h') {N N' : ℕ} (hN : IsThreshold (fun n ↦ C * epsilon h n ^ k * S n ^ r ≤ 1) N)
    (hN' : IsThreshold (fun n ↦ C * epsilon h' n ^ k * S n ^ r ≤ 1) N') : N' ≤ N :=
  hN.le_of_imp hN' fun _ ↦ weighted_of_exponent_le hC hk r hh

/-! ### The power family `ε S^j ≤ 1`: (T3) is `j = 1`, (EPS) is `j = 2` -/

/-- The power family is the weighted family with `C = 1`, `k = 1`, `r = j`. -/
theorem power_eq_weighted (j : ℕ) (h : ℝ) (n : ℕ) :
    (1 : ℝ) * epsilon h n ^ (1 : ℝ) * S n ^ (j : ℝ) = epsilon h n * S n ^ j := by
  rw [one_mul, Real.rpow_one, Real.rpow_natCast]

/-- **The power condition without `ε`.** For every natural `j`, real `h` and band `n`:
`ε S^j ≤ 1` iff `n^(2j) ≤ 2^(h n)`. -/
theorem power_iff_rpow (j : ℕ) (h : ℝ) (n : ℕ) :
    epsilon h n * S n ^ j ≤ 1 ↔ (n : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (h * n) := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (h * n) := Real.rpow_pos_of_pos two_pos _
  rw [epsilon_eq, Real.rpow_neg zero_le_two, inv_mul_le_iff₀ hpos, mul_one, S, ← pow_mul]

/-- **The power condition in logarithms.** For every natural `j`, real `h` and band `n`:
`ε S^j ≤ 1` iff `2 j log n ≤ h n log 2`. -/
theorem power_iff_log (j : ℕ) (h : ℝ) (n : ℕ) :
    epsilon h n * S n ^ j ≤ 1 ↔ 2 * j * Real.log n ≤ h * n * Real.log 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have he : epsilon h 0 = 1 := by simp [epsilon_eq]
    have hS : S 0 = 0 := by simp [S]
    refine iff_of_true ?_ (by simp)
    rw [he, hS, one_mul]
    exact pow_le_one₀ le_rfl zero_le_one
  · rw [← power_eq_weighted, weighted_iff_log one_pos 1 j h hn, Real.log_one]
    constructor <;> intro hx <;> linarith

/-- **The power condition for a rational exponent, in natural numbers.** If `h q = p` with
natural `p` and `q > 0`, then for every natural `j` and band `n`: `ε S^j ≤ 1` iff
`n^(2 j q) ≤ 2^(p n)`. -/
theorem power_iff_nat {h : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : h * q = p) (j n : ℕ) :
    epsilon h n * S n ^ j ≤ 1 ↔ n ^ (2 * j * q) ≤ 2 ^ (p * n) := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (h * n) := Real.rpow_nonneg zero_le_two _
  have hn : (0 : ℝ) ≤ (n : ℝ) ^ (2 * j) := pow_nonneg (Nat.cast_nonneg n) _
  have e : ((2 : ℝ) ^ (h * n)) ^ q = ((2 ^ (p * n) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show h * (n : ℝ) * (q : ℝ) = ((p * n : ℕ) : ℝ) by push_cast; rw [← hpq]; ring,
      Real.rpow_natCast]
    norm_cast
  rw [power_iff_rpow, ← pow_le_pow_iff_left₀ hn h2 hq.ne', e, ← pow_mul, ← Nat.cast_pow,
    Nat.cast_le]

/-- The power condition is monotone in `h`: if `ε(h, n) S^j ≤ 1` and `h ≤ h'` then
`ε(h', n) S^j ≤ 1`.

Why it matters: `le_of_largeBand` uses it to pass (EPS) from the exponent of a band with
`LargeBand` to a larger exponent at which a threshold is certified.
Proof idea: `ε(h', n) ≤ ε(h, n)` for `h ≤ h'` (`epsilon_anti`). -/
theorem power_of_exponent_le (j : ℕ) {h h' : ℝ} (hh : h ≤ h') {n : ℕ}
    (hc : epsilon h n * S n ^ j ≤ 1) : epsilon h' n * S n ^ j ≤ 1 :=
  (mul_le_mul_of_nonneg_right (epsilon_anti hh n) (pow_nonneg (sq_nonneg (n : ℝ)) j)).trans hc

/-- **Threshold of the power condition.** For every natural `j`, real `h` and `N ≥ 2`: if
`ε S^j ≤ 1` holds at the band `N` and fails at the band `N - 1`, then `N` is its threshold. -/
theorem power_threshold {j : ℕ} {h : ℝ} {N : ℕ} (hN : 2 ≤ N) (hat : epsilon h N * S N ^ j ≤ 1)
    (hpred : ¬ epsilon h (N - 1) * S (N - 1) ^ j ≤ 1) :
    IsThreshold (fun n ↦ epsilon h n * S n ^ j ≤ 1) N :=
  (weighted_threshold (C := 1) one_pos (r := j) (Nat.cast_nonneg j) 1 h hN
    (by rwa [power_eq_weighted]) (by rwa [power_eq_weighted])).congr
    fun n ↦ by rw [power_eq_weighted]

/-- **Threshold of the power condition from two logarithmic inequalities.** For `N ≥ 2`: if
`2 j log N ≤ h N log 2` and `h (N - 1) log 2 < 2 j log (N - 1)`, then `N` is the threshold of
`ε S^j ≤ 1`. -/
theorem power_threshold_of_log {j : ℕ} {h : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hat : 2 * j * Real.log N ≤ h * N * Real.log 2)
    (hpred : h * (N - 1) * Real.log 2 < 2 * j * Real.log (N - 1)) :
    IsThreshold (fun n ↦ epsilon h n * S n ^ j ≤ 1) N := by
  refine power_threshold hN ((power_iff_log j h N).2 hat) ?_
  rw [power_iff_log, not_le, Nat.cast_pred (by omega)]
  exact hpred

/-- **Threshold of the power condition for a rational exponent.** If `h q = p` with natural `p`
and `q > 0`, and `N ≥ 2`: if `N^(2 j q) ≤ 2^(p N)` and `2^(p (N - 1)) < (N - 1)^(2 j q)`, then
`N` is the threshold of `ε S^j ≤ 1`. -/
theorem power_threshold_of_nat {j : ℕ} {h : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : h * q = p) {N : ℕ}
    (hN : 2 ≤ N) (hat : N ^ (2 * j * q) ≤ 2 ^ (p * N))
    (hpred : 2 ^ (p * (N - 1)) < (N - 1) ^ (2 * j * q)) :
    IsThreshold (fun n ↦ epsilon h n * S n ^ j ≤ 1) N :=
  power_threshold hN ((power_iff_nat hq hpq j N).2 hat)
    fun hc ↦ absurd ((power_iff_nat hq hpq j (N - 1)).1 hc) (not_le.2 hpred)

/-- For a natural `j` and a real `h < j` the power condition `ε S^j ≤ 1` fails at the band
`n = 2`. -/
theorem power_not_two {j : ℕ} {h : ℝ} (hj : h < j) : ¬ epsilon h 2 * S 2 ^ j ≤ 1 := by
  rw [power_iff_rpow, not_le, Nat.cast_ofNat, ← Real.rpow_natCast,
    Real.rpow_lt_rpow_left_iff one_lt_two]
  push_cast
  linarith

/-- **The power condition holds exactly from its threshold on.** For a natural `j` and a real
`h < j`: if `N` is the threshold of `ε S^j ≤ 1`, then at every band `n ≥ 2` the condition holds
iff `N ≤ n`. -/
theorem power_iff_le {j : ℕ} {h : ℝ} (hj : h < j) {N : ℕ}
    (hN : IsThreshold (fun n ↦ epsilon h n * S n ^ j ≤ 1) N) {n : ℕ} (hn : 2 ≤ n) :
    epsilon h n * S n ^ j ≤ 1 ↔ N ≤ n := by
  have hW := weighted_iff_le (C := 1) one_pos (r := j) (Nat.cast_nonneg j) 1 h
    (hN.congr fun m ↦ by rw [power_eq_weighted]) (by norm_num : 1 ≤ 2)
    (by rw [power_eq_weighted]; exact power_not_two hj) hn
  rwa [power_eq_weighted] at hW

/-- The thresholds of the power condition decrease when `h` grows. For `h ≤ h'` the threshold of
`ε S^j ≤ 1` at `h'` is at most its threshold at `h`.

Why it matters: a threshold of (T3) or (EPS) at one exponent is a lower bound for the
thresholds at all smaller exponents.
Proof idea: `IsThreshold.le_of_imp` with `power_of_exponent_le`. -/
theorem power_threshold_antitone (j : ℕ) {h h' : ℝ} (hh : h ≤ h') {N N' : ℕ}
    (hN : IsThreshold (fun n ↦ epsilon h n * S n ^ j ≤ 1) N)
    (hN' : IsThreshold (fun n ↦ epsilon h' n * S n ^ j ≤ 1) N') : N' ≤ N :=
  hN.le_of_imp hN' fun _ ↦ power_of_exponent_le j hh

/-- **Threshold of (T3) for a rational exponent.** If `h q = p` with natural `p` and `q > 0`,
and `N ≥ 2`: if `N^(2 q) ≤ 2^(p N)` and `2^(p (N - 1)) < (N - 1)^(2 q)`, then `N` is the
threshold of `ε S ≤ 1`. -/
theorem slot_threshold_of_nat {h : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : h * q = p) {N : ℕ}
    (hN : 2 ≤ N) (hat : N ^ (2 * q) ≤ 2 ^ (p * N))
    (hpred : 2 ^ (p * (N - 1)) < (N - 1) ^ (2 * q)) :
    IsThreshold (fun n ↦ epsilon h n * S n ≤ 1) N :=
  (power_threshold_of_nat (j := 1) hq hpq hN (by rwa [mul_one]) (by rwa [mul_one])).congr
    fun n ↦ by rw [pow_one]

/-- **Threshold of (T3) from two logarithmic inequalities.** For `N ≥ 2`: if
`2 log N ≤ h N log 2` and `h (N - 1) log 2 < 2 log (N - 1)`, then `N` is the threshold of
`ε S ≤ 1`. -/
theorem slot_threshold_of_log {h : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hat : 2 * Real.log N ≤ h * N * Real.log 2)
    (hpred : h * (N - 1) * Real.log 2 < 2 * Real.log (N - 1)) :
    IsThreshold (fun n ↦ epsilon h n * S n ≤ 1) N :=
  (power_threshold_of_log (j := 1) hN (by rwa [Nat.cast_one, mul_one])
    (by rwa [Nat.cast_one, mul_one])).congr fun n ↦ by rw [pow_one]

/-- **(T3) holds exactly from its threshold on.** For a real `h < 1`: if `N` is the threshold
of `ε S ≤ 1`, then at every band `n ≥ 2` the condition holds iff `N ≤ n`. -/
theorem slot_iff_le {h : ℝ} (hh : h < 1) {N : ℕ}
    (hN : IsThreshold (fun n ↦ epsilon h n * S n ≤ 1) N) {n : ℕ} (hn : 2 ≤ n) :
    epsilon h n * S n ≤ 1 ↔ N ≤ n := by
  have hP := power_iff_le (j := 1) (by rwa [Nat.cast_one])
    (hN.congr fun m ↦ by rw [pow_one]) hn
  rwa [pow_one] at hP

/-- (T3) is equivalent to the field `epsilon_square` of `BasePhaseGeometry.LargeBand`: for every
real `h` and band `n`, `ε S ≤ 1` iff `S² ε² ≤ 1`. -/
theorem slot_iff_sq (h : ℝ) (n : ℕ) :
    epsilon h n * S n ≤ 1 ↔ S n ^ 2 * epsilon h n ^ 2 ≤ 1 := by
  have h0 : 0 ≤ epsilon h n * S n := mul_nonneg (epsilon_pos h n).le (sq_nonneg (n : ℝ))
  rw [show S n ^ 2 * epsilon h n ^ 2 = (epsilon h n * S n) ^ 2 by ring, sq_le_one_iff₀ h0]

/-! ### (CAR): `S² / k ≤ 1` -/

/-- `k = ⌈2^(h n / 2)⌉`, for every real `h` and every band `n`. -/
theorem carrier_eq (h : ℝ) (n : ℕ) : carrier h n = ⌈(2 : ℝ) ^ (h * n / 2)⌉₊ := by
  unfold carrier Scaling.carrierFrequency
  rw [epsilon_eq, ← Real.rpow_mul zero_le_two,
    show -(h * (n : ℝ)) * -(1 / 2 : ℝ) = h * n / 2 by ring]

/-- The carrier frequency is monotone in `h`. -/
theorem carrier_le_carrier {h h' : ℝ} (hh : h ≤ h') (n : ℕ) : carrier h n ≤ carrier h' n := by
  rw [carrier_eq, carrier_eq]
  refine Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
  have := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  linarith

/-- (CAR) in natural numbers: `S² / k ≤ 1` iff `n⁴ ≤ k`, for every real `h` and band `n`. -/
theorem carrier_iff (h : ℝ) (n : ℕ) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 ↔ n ^ 4 ≤ carrier h n := by
  have hk : 0 < (carrier h n : ℝ) := Scaling.carrier_frequency_pos (epsilon_pos h n)
  have e : S n ^ 2 = ((n ^ 4 : ℕ) : ℝ) := by
    unfold S
    push_cast
    ring
  rw [div_le_one hk, e, Nat.cast_le]

/-- (CAR) with the predecessor of `n⁴`: `S² / k ≤ 1` iff `n⁴ - 1 < 2^(h n / 2)`, where `n⁴ - 1`
is the natural number (zero for `n = 0`). -/
theorem carrier_iff_pred (h : ℝ) (n : ℕ) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 ↔ ((n ^ 4 - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (h * n / 2) := by
  have hpos : 0 < ⌈(2 : ℝ) ^ (h * n / 2)⌉₊ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos two_pos _)
  rw [carrier_iff, carrier_eq, ← Nat.lt_ceil]
  omega

/-- **(CAR) without the ceiling.** For every real `h` and band `n`: `S² / k ≤ 1` iff
`n⁴ - 1 < 2^(h n / 2)`, a strict inequality between real numbers. -/
theorem carrier_iff_lt (h : ℝ) (n : ℕ) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 ↔ (n : ℝ) ^ 4 - 1 < (2 : ℝ) ^ (h * n / 2) := by
  rw [carrier_iff_pred]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact iff_of_true (by norm_num) (by norm_num)
  · rw [Nat.cast_pred (pow_pos hn 4), Nat.cast_pow]

/-- **(CAR) in logarithms.** For every real `h` and band `n ≥ 2`: `S² / k ≤ 1` iff
`log (n⁴ - 1) < (h n / 2) log 2`. -/
theorem carrier_iff_log (h : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 ↔
      Real.log ((n : ℝ) ^ 4 - 1) < h * n / 2 * Real.log 2 := by
  have h16 : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hn) 4
  have h1 : (0 : ℝ) < (n : ℝ) ^ 4 - 1 := by
    norm_num at h16
    linarith
  rw [carrier_iff_lt, Real.log_lt_iff_lt_exp h1, Real.rpow_def_of_pos two_pos,
    mul_comm (Real.log 2)]

/-- **(CAR) for a rational exponent, in natural numbers.** If `h q = p` with natural `p` and
`q > 0`, then for every band `n`: `S² / k ≤ 1` iff `(n⁴ - 1)^(2 q) < 2^(p n)`, with the
subtraction of natural numbers (`n⁴ - 1 = 0` at `n = 0`). -/
theorem carrier_iff_nat {h : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : h * q = p) (n : ℕ) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 ↔ (n ^ 4 - 1) ^ (2 * q) < 2 ^ (p * n) := by
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (h * n / 2) := Real.rpow_nonneg zero_le_two _
  have e : ((2 : ℝ) ^ (h * n / 2)) ^ (2 * q) = ((2 ^ (p * n) : ℕ) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show h * (n : ℝ) / 2 * ((2 * q : ℕ) : ℝ) = ((p * n : ℕ) : ℝ) by
        push_cast; rw [← hpq]; ring,
      Real.rpow_natCast]
    norm_cast
  rw [carrier_iff_pred, ← pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) h2 (by omega : 2 * q ≠ 0), e,
    ← Nat.cast_pow, Nat.cast_lt]

/-- **(CAR) follows from `ε S⁴ ≤ 1`.** For every real `h` and band `n`: if `ε S⁴ ≤ 1`, that is
`n⁴ ≤ 2^(h n / 2)`, then `S² / k ≤ 1`. -/
theorem carrier_of_power {h : ℝ} {n : ℕ} (hc : epsilon h n * S n ^ 4 ≤ 1) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 := by
  rw [power_iff_rpow] at hc
  rw [carrier_iff_lt]
  have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (h * n / 2) := Real.rpow_nonneg zero_le_two _
  have e : ((2 : ℝ) ^ (h * n / 2)) ^ 2 = (2 : ℝ) ^ (h * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      show h * (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = h * n by push_cast; ring]
  have h4 : ((n : ℝ) ^ 4) ^ 2 ≤ ((2 : ℝ) ^ (h * n / 2)) ^ 2 := by
    rw [e, ← pow_mul]
    exact hc
  have h5 := (pow_le_pow_iff_left₀ (by positivity) h2 two_ne_zero).1 h4
  linarith

/-- (CAR) is monotone in `h`: if `S² / k(h, n) ≤ 1` and `h ≤ h'` then `S² / k(h', n) ≤ 1`. -/
theorem carrier_of_exponent_le {h h' : ℝ} (hh : h ≤ h') {n : ℕ}
    (hc : S n ^ 2 / (carrier h n : ℝ) ≤ 1) : S n ^ 2 / (carrier h' n : ℝ) ≤ 1 :=
  (carrier_iff h' n).2 (((carrier_iff h n).1 hc).trans (carrier_le_carrier hh n))

/-- **Threshold of (CAR).** For every real `h` and `N ≥ 2`: if `ε S⁴ ≤ 1` holds at the band `N`
and `S² / k ≤ 1` fails at the band `N - 1`, then `N` is the threshold of `S² / k ≤ 1`. -/
theorem carrier_threshold {h : ℝ} {N : ℕ} (hN : 2 ≤ N) (hat : epsilon h N * S N ^ 4 ≤ 1)
    (hpred : ¬ S (N - 1) ^ 2 / (carrier h (N - 1) : ℝ) ≤ 1) :
    IsThreshold (fun n ↦ S n ^ 2 / (carrier h n : ℝ) ≤ 1) N :=
  ⟨fun n hn ↦ carrier_of_power
    ((power_threshold hN hat fun hc ↦ hpred (carrier_of_power hc)).forall_ge n hn), hpred⟩

/-- **Threshold of (CAR) from two logarithmic inequalities.** For `N ≥ 3`: if
`8 log N ≤ h N log 2` and `(h (N - 1) / 2) log 2 ≤ log ((N - 1)⁴ - 1)`, then `N` is the
threshold of `S² / k ≤ 1`. -/
theorem carrier_threshold_of_log {h : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hat : 8 * Real.log N ≤ h * N * Real.log 2)
    (hpred : h * (N - 1) / 2 * Real.log 2 ≤ Real.log ((N - 1) ^ 4 - 1)) :
    IsThreshold (fun n ↦ S n ^ 2 / (carrier h n : ℝ) ≤ 1) N := by
  refine carrier_threshold (by omega) ((power_iff_log 4 h N).2 (by push_cast; linarith)) ?_
  rw [carrier_iff_log h (by omega : 2 ≤ N - 1), not_lt, Nat.cast_pred (by omega)]
  exact hpred

/-- **Threshold of (CAR) for a rational exponent.** If `h q = p` with natural `p` and `q > 0`,
and `N ≥ 2`: if `N^(8 q) ≤ 2^(p N)` and `2^(p (N - 1)) ≤ ((N - 1)⁴ - 1)^(2 q)`, then `N` is the
threshold of `S² / k ≤ 1`. -/
theorem carrier_threshold_of_nat {h : ℝ} {p q : ℕ} (hq : 0 < q) (hpq : h * q = p) {N : ℕ}
    (hN : 2 ≤ N) (hat : N ^ (8 * q) ≤ 2 ^ (p * N))
    (hpred : 2 ^ (p * (N - 1)) ≤ ((N - 1) ^ 4 - 1) ^ (2 * q)) :
    IsThreshold (fun n ↦ S n ^ 2 / (carrier h n : ℝ) ≤ 1) N :=
  carrier_threshold hN ((power_iff_nat hq hpq 4 N).2 hat)
    fun hc ↦ absurd ((carrier_iff_nat hq hpq (N - 1)).1 hc) (not_lt.2 hpred)

/-- **Upward closure of (CAR).** For `h > 0` and bands `n₀ ≤ n` with
`1 + 8 / (h log 2) ≤ n₀`: if `S² / k ≤ 1` at `n₀` then also at `n`.

Why it matters: (CAR) itself, and not only the stronger condition `ε S⁴ ≤ 1`, passes from one
band to all larger bands. The second `example` at the end of the file is its instance at
`h = 1/100`.
Proof idea: (CAR) in logarithms is `log (n⁴ - 1) < (h n / 2) log 2` (`carrier_iff_log`), and
`monotoneOn_sub_log_quartic` with `a = h log 2 / 2` compares the two bands. -/
theorem carrier_of_le {h : ℝ} (hh : 0 < h) {n₀ n : ℕ} (hd : 1 + 8 / (h * Real.log 2) ≤ n₀)
    (hn : n₀ ≤ n) (hat : S n₀ ^ 2 / (carrier h n₀ : ℝ) ≤ 1) :
    S n ^ 2 / (carrier h n : ℝ) ≤ 1 := by
  have hl : 0 < h * Real.log 2 := mul_pos hh (Real.log_pos one_lt_two)
  have ha : 0 < h * Real.log 2 / 2 := by positivity
  have h8 : 0 < 8 / (h * Real.log 2) := div_pos (by norm_num) hl
  have h2 : 2 ≤ n₀ := by
    have h1 : (1 : ℝ) < n₀ := by linarith
    exact_mod_cast h1
  have he : 1 + 4 / (h * Real.log 2 / 2) = 1 + 8 / (h * Real.log 2) := by
    rw [div_div_eq_mul_div]
    norm_num
  rw [carrier_iff_log h h2] at hat
  rw [carrier_iff_log h (h2.trans hn)]
  have hmono : h * Real.log 2 / 2 * n₀ - Real.log ((n₀ : ℝ) ^ 4 - 1) ≤
      h * Real.log 2 / 2 * n - Real.log ((n : ℝ) ^ 4 - 1) :=
    monotoneOn_sub_log_quartic ha (show 1 + 4 / (h * Real.log 2 / 2) ≤ n₀ by rw [he]; exact hd)
      (show 1 + 4 / (h * Real.log 2 / 2) ≤ n by
        rw [he]; exact hd.trans (Nat.cast_le.2 hn)) (Nat.cast_le.2 hn)
  linarith

/-- The thresholds of (CAR) decrease when `h` grows. -/
theorem carrier_threshold_antitone {h h' : ℝ} (hh : h ≤ h') {N N' : ℕ}
    (hN : IsThreshold (fun n ↦ S n ^ 2 / (carrier h n : ℝ) ≤ 1) N)
    (hN' : IsThreshold (fun n ↦ S n ^ 2 / (carrier h' n : ℝ) ≤ 1) N') : N' ≤ N :=
  hN.le_of_imp hN' fun _ ↦ carrier_of_exponent_le hh

/-! ### (T6): `Λ ε^κ S^ρ ≤ 1` -/

/-- **Threshold of (T6) from two closed inequalities.** With `Λ = 4 - √2`, `κ = 10⁻⁵` and
`ρ = log (4 - √2) / log (4 + √2)` written out, and `N ≥ 2`: if
`log Λ + 2 ρ log N ≤ κ h N log 2` and `κ h (N - 1) log 2 < log Λ + 2 ρ log (N - 1)`, then `N` is
the threshold of `Λ ε^κ S^ρ ≤ 1`. -/
theorem radial_threshold_of_log {h : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hat : Real.log (4 - Real.sqrt 2) +
        2 * (Real.log (4 - Real.sqrt 2) / Real.log (4 + Real.sqrt 2)) * Real.log N ≤
      1 / 100000 * h * N * Real.log 2)
    (hpred : 1 / 100000 * h * (N - 1) * Real.log 2 <
      Real.log (4 - Real.sqrt 2) +
        2 * (Real.log (4 - Real.sqrt 2) / Real.log (4 + Real.sqrt 2)) * Real.log (N - 1)) :
    IsThreshold (fun n ↦ Lambda * epsilon h n ^ kappa * S n ^ rho ≤ 1) N :=
  weighted_threshold_of_log Lambda_pos rho_pos.le kappa h hN hat hpred

/-- For `h κ ≤ 1` the condition `Λ ε^κ S^ρ ≤ 1` fails at the band `n = 1`. -/
theorem radial_not_one {h : ℝ} (hh : h * kappa ≤ 1) :
    ¬ Lambda * epsilon h 1 ^ kappa * S 1 ^ rho ≤ 1 := by
  rw [weighted_iff_log Lambda_pos kappa rho h le_rfl, not_le, Nat.cast_one, Real.log_one]
  have h2 : Real.log 2 < Real.log Lambda := Real.log_lt_log two_pos Lambda_two_lt
  have h3 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4 := mul_le_mul_of_nonneg_right hh h3.le
  linarith

/-- **(T6) holds exactly from its threshold on.** For a real `h` with `h κ ≤ 1`: if `N` is the
threshold of `Λ ε^κ S^ρ ≤ 1`, then at every band `n ≥ 1` the condition holds iff `N ≤ n`. -/
theorem radial_iff_le {h : ℝ} (hh : h * kappa ≤ 1) {N : ℕ}
    (hN : IsThreshold (fun n ↦ Lambda * epsilon h n ^ kappa * S n ^ rho ≤ 1) N) {n : ℕ}
    (hn : 1 ≤ n) : Lambda * epsilon h n ^ kappa * S n ^ rho ≤ 1 ↔ N ≤ n :=
  weighted_iff_le Lambda_pos rho_pos.le kappa h hN le_rfl (radial_not_one hh) hn

/-- **What (T6) gives.** For `h ≥ 0` and a band `n ≥ 4`: if `Λ ε^κ S^ρ ≤ 1` then the radial
coefficient `M_i` of the band is at least one.

Why it matters: it says what the condition (T6) is for.
Proof idea: `ChartScales.radialCoefficient_inv_upper` bounds the inverse of `M_i` by the left side
of (T6). -/
theorem one_le_radialCoefficient {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 4 ≤ n)
    (hc : Lambda * epsilon h n ^ kappa * S n ^ rho ≤ 1) : 1 ≤ radialCoefficient h n :=
  (inv_le_one₀ (radialCoefficient_pos h n)).1 ((radialCoefficient_inv_upper h hh hn).trans hc)

/-! ### The conditions at a band with `LargeBand` -/

/-- **Four of the conditions hold at every band with `LargeBand`.** If
`BasePhaseGeometry.LargeBand h M u n` then (T1) `ε ≤ 1/2`, (T3) `ε S ≤ 1`, (EPS) `ε S² ≤ 1` and
(CAR) `S² / k ≤ 1`. (EPS) and (CAR) are the fields `epsilon` and `carrier`, (T3) is equivalent to
the field `epsilon_square`, and (T1) follows from `epsilon` and `two_le_scale`.

Why it matters: the pulse bands of the construction satisfy `LargeBand`, so this connects the
explicit conditions with the bands of the construction. The lower bounds for these bands that
follow are `eight_le_of_largeBand` and `le_of_largeBand`.
Proof idea: the four facts above; for (T1), `ε S² ≤ 1` and `S ≥ 2` give `ε ≤ 1/4`. -/
theorem of_largeBand {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) :
    epsilon h n ≤ 1 / 2 ∧ epsilon h n * S n ≤ 1 ∧ epsilon h n * S n ^ 2 ≤ 1 ∧
      S n ^ 2 / (carrier h n : ℝ) ≤ 1 := by
  refine ⟨?_, (slot_iff_sq h n).2 hn.epsilon_square, hn.epsilon, hn.carrier⟩
  have hS : (4 : ℝ) ≤ S n ^ 2 := by nlinarith [hn.two_le_scale]
  have h4 := mul_le_mul_of_nonneg_left hS (epsilon_pos h n).le
  linarith [hn.epsilon]

/-- **The bands with `LargeBand` in terms of `h`.** At every band `n` with
`BasePhaseGeometry.LargeBand h M u n`: `4 log n ≤ h n log 2`, and therefore `8 ≤ h n`. So such a
band is at least `8 / h`.

Why it matters: it bounds the pulse bands from below in terms of the exponent `h` alone: the
smaller `h`, the deeper the first band.
Proof idea: (EPS), the field `epsilon` of `LargeBand`, is `4 log n ≤ h n log 2` in logarithms
(`power_iff_log`), and `n ≥ 4` gives `log n ≥ 2 log 2`. -/
@[answers zoom : lemma]
theorem eight_le_of_largeBand {h M u : ℝ} {n : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n) :
    4 * Real.log n ≤ h * n * Real.log 2 ∧ 8 ≤ h * n := by
  have h1 := (power_iff_log 2 h n).1 hn.epsilon
  push_cast at h1
  have hlog : Real.log 4 ≤ Real.log n :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn.four_le)
  have h22 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  exact ⟨by linarith, le_of_mul_le_mul_right (by linarith) (Real.log_pos one_lt_two)⟩

/-- **A threshold of (EPS) is a lower bound for the bands with `LargeBand`.** If `h ≤ h' < 2` and
`N` is the threshold of `ε S² ≤ 1` at the exponent `h'`, then `N ≤ n` at every band `n` with
`BasePhaseGeometry.LargeBand h M u n`. With `square_1000`: `63,850 ≤ n` if `h ≤ 1/1000`.

Why it matters: the pulse bands of the construction satisfy `LargeBand` with the exponent `h`
of the construction, so a certified threshold of (EPS) at a larger exponent is a lower bound
for the first pulse band. With the number `63,850` this is
`NavierStokes.Experiments.Relations.le_of_largeBand_1000`.
Proof idea: (EPS) is the field `epsilon` of `LargeBand`. It passes from `h` to `h'`
(`power_of_exponent_le`), and at `h'` it holds at a band `n ≥ 2` only from the threshold on
(`power_iff_le`). -/
@[answers zoom : lemma]
theorem le_of_largeBand {h h' M u : ℝ} {n N : ℕ} (hn : BasePhaseGeometry.LargeBand h M u n)
    (hh : h ≤ h') (h2 : h' < 2) (hN : IsThreshold (fun n ↦ epsilon h' n * S n ^ 2 ≤ 1) N) :
    N ≤ n :=
  (power_iff_le (by exact_mod_cast h2) hN (by have := hn.four_le; omega)).1
    (power_of_exponent_le 2 hh hn.epsilon)

/-! ### The numbers -/

/-- Closes a closed real inequality in `exp`, `log`, `√` and rational numbers by interval
arithmetic with 128 fractional bits and Taylor degree 64, after moving casts to the leaves. -/
local macro "certify" : tactic =>
  `(tactic| (push_cast; interval (precision := 128) (degree := 64)))

/-- (T1) at `h = 1/1000`: threshold `1000`. So `ε ≤ 1/2` holds at every band from `1000` on and
fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `half_threshold`, with `1 ≤ h N` and `h (N - 1) < 1` checked by arithmetic. -/
theorem half_1000 : IsThreshold (fun n ↦ epsilon (1 / 1000) n ≤ 1 / 2) 1000 :=
  half_threshold (by norm_num) (by norm_num)

/-- (T1) at `h = 1/100`: threshold `100`. So `ε ≤ 1/2` holds at every band from `100` on and
fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `half_threshold`, with `1 ≤ h N` and `h (N - 1) < 1` checked by arithmetic. -/
theorem half_100 : IsThreshold (fun n ↦ epsilon (1 / 100) n ≤ 1 / 2) 100 :=
  half_threshold (by norm_num) (by norm_num)

/-- (T1) at `h = 1/400`: threshold `400`. So `ε ≤ 1/2` holds at every band from `400` on and
fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `half_threshold`, with `1 ≤ h N` and `h (N - 1) < 1` checked by arithmetic. -/
theorem half_400 : IsThreshold (fun n ↦ epsilon (1 / 400) n ≤ 1 / 2) 400 :=
  half_threshold (by norm_num) (by norm_num)

/-- (T1) at `h = e⁻¹¹`: threshold `59,875`. So `ε ≤ 1/2` holds at every band from `59,875` on and
fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `half_threshold`, with `1 ≤ h N` and `h (N - 1) < 1` proved by interval arithmetic
with 128 fractional bits. -/
theorem half_exp : IsThreshold (fun n ↦ epsilon (Real.exp (-11)) n ≤ 1 / 2) 59875 :=
  half_threshold (by certify) (by certify)

/-- (T3) at `h = 1/1000`: threshold `29,719`. So `ε S ≤ 1` holds at every band from `29,719` on
and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `slot_threshold_of_nat` with `p / q = 1/1000`: two inequalities between natural
numbers, which the kernel evaluates. -/
theorem slot_1000 : IsThreshold (fun n ↦ epsilon (1 / 1000) n * S n ≤ 1) 29719 :=
  slot_threshold_of_nat (p := 1) (q := 1000) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (T3) at `h = 1/100`: threshold `2,224`. So `ε S ≤ 1` holds at every band from `2,224` on and
fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `slot_threshold_of_nat` with `p / q = 1/100`: two inequalities between natural
numbers, which the kernel evaluates. -/
theorem slot_100 : IsThreshold (fun n ↦ epsilon (1 / 100) n * S n ≤ 1) 2224 :=
  slot_threshold_of_nat (p := 1) (q := 100) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (T3) at `h = 1/400`: threshold `10,710`. So `ε S ≤ 1` holds at every band from `10,710` on
and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `slot_threshold_of_nat` with `p / q = 1/400`: two inequalities between natural
numbers, which the kernel evaluates. -/
theorem slot_400 : IsThreshold (fun n ↦ epsilon (1 / 400) n * S n ≤ 1) 10710 :=
  slot_threshold_of_nat (p := 1) (q := 400) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (T3) at `h = e⁻¹¹`: threshold `2,548,382`. So `ε S ≤ 1` holds at every band from `2,548,382`
on and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `slot_threshold_of_log`: two closed inequalities in `exp` and `log`, proved by
interval arithmetic with 128 fractional bits. -/
theorem slot_exp : IsThreshold (fun n ↦ epsilon (Real.exp (-11)) n * S n ≤ 1) 2548382 :=
  slot_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (EPS) at `h = 1/1000`: threshold `63,850`. So `ε S² ≤ 1` holds at every band from `63,850` on
and fails at the band just before.

Why it matters: (EPS) is a field of `BasePhaseGeometry.LargeBand`, so by `le_of_largeBand` this
number is a lower bound for every band with `LargeBand` at an exponent `h ≤ 1/1000`.
Proof idea: `power_threshold_of_nat` with `j = 2` and `p / q = 1/1000`: two inequalities between
natural numbers, which the kernel evaluates. -/
theorem square_1000 : IsThreshold (fun n ↦ epsilon (1 / 1000) n * S n ^ 2 ≤ 1) 63850 :=
  power_threshold_of_nat (p := 1) (q := 1000) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (EPS) at `h = 1/100`: threshold `4,904`. So `ε S² ≤ 1` holds at every band from `4,904` on
and fails at the band just before.

Why it matters: (EPS) is a field of `BasePhaseGeometry.LargeBand`, so by `le_of_largeBand` this
number is a lower bound for every band with `LargeBand` at an exponent `h ≤ 1/100`.
Proof idea: `power_threshold_of_nat` with `j = 2` and `p / q = 1/100`: two inequalities between
natural numbers, which the kernel evaluates. -/
theorem square_100 : IsThreshold (fun n ↦ epsilon (1 / 100) n * S n ^ 2 ≤ 1) 4904 :=
  power_threshold_of_nat (p := 1) (q := 100) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (EPS) at `h = 1/400`: threshold `23,204`. So `ε S² ≤ 1` holds at every band from `23,204` on
and fails at the band just before.

Why it matters: (EPS) is a field of `BasePhaseGeometry.LargeBand`, so by `le_of_largeBand` this
number is a lower bound for every band with `LargeBand` at an exponent `h ≤ 1/400`.
Proof idea: `power_threshold_of_nat` with `j = 2` and `p / q = 1/400`: two inequalities between
natural numbers, which the kernel evaluates. -/
theorem square_400 : IsThreshold (fun n ↦ epsilon (1 / 400) n * S n ^ 2 ≤ 1) 23204 :=
  power_threshold_of_nat (p := 1) (q := 400) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (EPS) at `h = e⁻¹¹`: threshold `5,353,222`. So `ε S² ≤ 1` holds at every band from
`5,353,222` on and fails at the band just before.

Why it matters: (EPS) is a field of `BasePhaseGeometry.LargeBand`, so by `le_of_largeBand` this
number is a lower bound for every band with `LargeBand` at an exponent `h ≤ e⁻¹¹`.
Proof idea: `power_threshold_of_log` with `j = 2`: two closed inequalities in `exp` and `log`,
proved by interval arithmetic with 128 fractional bits. -/
theorem square_exp : IsThreshold (fun n ↦ epsilon (Real.exp (-11)) n * S n ^ 2 ≤ 1) 5353222 :=
  power_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (CAR) at `h = 1/1000`: threshold `136,466`. So `S² / k ≤ 1` holds at every band from
`136,466` on and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `carrier_threshold_of_nat` with `p / q = 1/1000`: the stronger condition `ε S⁴ ≤ 1`
at the band `N` and the failure of (CAR) at the band `N - 1` are inequalities between natural
numbers, which the kernel evaluates. -/
theorem carrier_1000 :
    IsThreshold (fun n ↦ S n ^ 2 / (carrier (1 / 1000) n : ℝ) ≤ 1) 136466 :=
  carrier_threshold_of_nat (p := 1) (q := 1000) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (CAR) at `h = 1/100`: threshold `10,710`. So `S² / k ≤ 1` holds at every band from `10,710`
on and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `carrier_threshold_of_nat` with `p / q = 1/100`: the stronger condition `ε S⁴ ≤ 1`
at the band `N` and the failure of (CAR) at the band `N - 1` are inequalities between natural
numbers, which the kernel evaluates. -/
theorem carrier_100 : IsThreshold (fun n ↦ S n ^ 2 / (carrier (1 / 100) n : ℝ) ≤ 1) 10710 :=
  carrier_threshold_of_nat (p := 1) (q := 100) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (CAR) at `h = 1/400`: threshold `49,946`. So `S² / k ≤ 1` holds at every band from `49,946`
on and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `carrier_threshold_of_nat` with `p / q = 1/400`: the stronger condition `ε S⁴ ≤ 1`
at the band `N` and the failure of (CAR) at the band `N - 1` are inequalities between natural
numbers, which the kernel evaluates. -/
theorem carrier_400 : IsThreshold (fun n ↦ S n ^ 2 / (carrier (1 / 400) n : ℝ) ≤ 1) 49946 :=
  carrier_threshold_of_nat (p := 1) (q := 400) (by norm_num) (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)

/-- (CAR) at `h = e⁻¹¹`: threshold `11,217,670`. So `S² / k ≤ 1` holds at every band from
`11,217,670` on and fails at the band just before.

Why it matters: one of the twelve thresholds that the thought experiment `depth` quotes.
Proof idea: `carrier_threshold_of_log`: the stronger condition `ε S⁴ ≤ 1` at the band `N` and
the failure of (CAR) at the band `N - 1` are closed inequalities in `exp` and `log`, proved by
interval arithmetic with 128 fractional bits. -/
theorem carrier_exp :
    IsThreshold (fun n ↦ S n ^ 2 / (carrier (Real.exp (-11)) n : ℝ) ≤ 1) 11217670 :=
  carrier_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (T6) at `h = 1/1000`: threshold `3,713,257,603`. So `Λ ε^κ S^ρ ≤ 1` holds at every band from
`3,713,257,603` on and fails at the band just before.

Why it matters: the thought experiment `depth` quotes this threshold with three digits,
`3.71 × 10⁹`.
Proof idea: `radial_threshold_of_log`: two closed inequalities in `log` and `√`, proved by
interval arithmetic with 128 fractional bits. -/
theorem radial_1000 :
    IsThreshold (fun n ↦ Lambda * epsilon (1 / 1000) n ^ kappa * S n ^ rho ≤ 1) 3713257603 :=
  radial_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (T6) at `h = 1/100`: threshold `332,146,316`. So `Λ ε^κ S^ρ ≤ 1` holds at every band from
`332,146,316` on and fails at the band just before.

Why it matters: the thought experiment `depth` quotes this threshold with three digits,
`3.32 × 10⁸`.
Proof idea: `radial_threshold_of_log`: two closed inequalities in `log` and `√`, proved by
interval arithmetic with 128 fractional bits. -/
theorem radial_100 :
    IsThreshold (fun n ↦ Lambda * epsilon (1 / 100) n ^ kappa * S n ^ rho ≤ 1) 332146316 :=
  radial_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (T6) at `h = 1/400`: threshold `1,423,039,263`. So `Λ ε^κ S^ρ ≤ 1` holds at every band from
`1,423,039,263` on and fails at the band just before.

Why it matters: the thought experiment `depth` quotes this threshold with three digits,
`1.42 × 10⁹`.
Proof idea: `radial_threshold_of_log`: two closed inequalities in `log` and `√`, proved by
interval arithmetic with 128 fractional bits. -/
theorem radial_400 :
    IsThreshold (fun n ↦ Lambda * epsilon (1 / 400) n ^ kappa * S n ^ rho ≤ 1) 1423039263 :=
  radial_threshold_of_log (by norm_num) (by certify) (by certify)

/-- (T6) at `h = e⁻¹¹`: threshold `263,753,870,758`. So `Λ ε^κ S^ρ ≤ 1` holds at every band from
`263,753,870,758` on and fails at the band just before.

Why it matters: the thought experiment `depth` quotes this threshold with three digits,
`2.64 × 10¹¹`.
Proof idea: `radial_threshold_of_log`: two closed inequalities in `exp`, `log` and `√`, proved
by interval arithmetic with 128 fractional bits. At the band before the threshold the two sides
are about `30` and differ by about `10⁻¹¹`. -/
theorem radial_exp :
    IsThreshold (fun n ↦ Lambda * epsilon (Real.exp (-11)) n ^ kappa * S n ^ rho ≤ 1)
      263753870758 :=
  radial_threshold_of_log (by norm_num) (by certify) (by certify)

/-- At `h = 1/1000` and every band `n ≥ 2`, with `ε = 2^(-h n)`, `S = n²` and the radial constants
`Λ`, `κ`, `ρ` of `ChartScales`: (T1) `ε ≤ 1/2` holds iff `n ≥ 1,000`, (T3) `ε S ≤ 1` iff
`n ≥ 29,719`, (EPS) `ε S² ≤ 1` iff `n ≥ 63,850`, and (T6) `Λ ε^κ S^ρ ≤ 1` iff
`n ≥ 3,713,257,603`. These are the displayed inequalities with every unnamed constant of the
paper set to one.

Why it matters: for (T1), (T3) and (T6) these are the numbers of the thought experiment `depth`
at the exponent `1/1000`, the bound for `h` in the Lean proof; (EPS) is added. Among the bands
`n ≥ 2` each of the four conditions holds exactly from its threshold on. (CAR) is not included:
it is not proved that (CAR) fails at every band below its threshold.
Proof idea: the thresholds `half_1000`, `slot_1000`, `square_1000` and `radial_1000`, and for
each condition the statement that it holds exactly from its threshold on (`half_iff_le`,
`slot_iff_le`, `power_iff_le`, `radial_iff_le`). -/
@[answers zoom : example]
theorem iff_1000 {n : ℕ} (hn : 2 ≤ n) :
    (epsilon (1 / 1000) n ≤ 1 / 2 ↔ 1000 ≤ n) ∧
      (epsilon (1 / 1000) n * S n ≤ 1 ↔ 29719 ≤ n) ∧
      (epsilon (1 / 1000) n * S n ^ 2 ≤ 1 ↔ 63850 ≤ n) ∧
      (Lambda * epsilon (1 / 1000) n ^ kappa * S n ^ rho ≤ 1 ↔ 3713257603 ≤ n) :=
  ⟨half_iff_le (by norm_num) half_1000 n, slot_iff_le (by norm_num) slot_1000 hn,
    power_iff_le (by norm_num) square_1000 hn,
    radial_iff_le (by norm_num [kappa]) radial_1000 (by omega)⟩

/-- At `h = 1/100` and every band `n ≥ 2`: (T1) holds iff `n ≥ 100`, (T3) iff
`n ≥ 2,224`, (EPS) iff `n ≥ 4,904`, and (T6) iff `n ≥ 332,146,316`.

Why it matters: for (T1), (T3) and (T6) these are the numbers of the thought experiment `depth`
at the exponent `1/100`; (EPS) is added.
Proof idea: as for `iff_1000`, with the thresholds `half_100`, `slot_100`, `square_100` and
`radial_100`. -/
theorem iff_100 {n : ℕ} (hn : 2 ≤ n) :
    (epsilon (1 / 100) n ≤ 1 / 2 ↔ 100 ≤ n) ∧
      (epsilon (1 / 100) n * S n ≤ 1 ↔ 2224 ≤ n) ∧
      (epsilon (1 / 100) n * S n ^ 2 ≤ 1 ↔ 4904 ≤ n) ∧
      (Lambda * epsilon (1 / 100) n ^ kappa * S n ^ rho ≤ 1 ↔ 332146316 ≤ n) :=
  ⟨half_iff_le (by norm_num) half_100 n, slot_iff_le (by norm_num) slot_100 hn,
    power_iff_le (by norm_num) square_100 hn,
    radial_iff_le (by norm_num [kappa]) radial_100 (by omega)⟩

/-- At `h = 1/400` and every band `n ≥ 2`: (T1) holds iff `n ≥ 400`, (T3) iff
`n ≥ 10,710`, (EPS) iff `n ≥ 23,204`, and (T6) iff `n ≥ 1,423,039,263`.

Why it matters: for (T1), (T3) and (T6) these are the numbers of the thought experiment `depth`
at the exponent `1/400`; (EPS) is added.
Proof idea: as for `iff_1000`, with the thresholds `half_400`, `slot_400`, `square_400` and
`radial_400`. -/
theorem iff_400 {n : ℕ} (hn : 2 ≤ n) :
    (epsilon (1 / 400) n ≤ 1 / 2 ↔ 400 ≤ n) ∧
      (epsilon (1 / 400) n * S n ≤ 1 ↔ 10710 ≤ n) ∧
      (epsilon (1 / 400) n * S n ^ 2 ≤ 1 ↔ 23204 ≤ n) ∧
      (Lambda * epsilon (1 / 400) n ^ kappa * S n ^ rho ≤ 1 ↔ 1423039263 ≤ n) :=
  ⟨half_iff_le (by norm_num) half_400 n, slot_iff_le (by norm_num) slot_400 hn,
    power_iff_le (by norm_num) square_400 hn,
    radial_iff_le (by norm_num [kappa]) radial_400 (by omega)⟩

/-- At `h = e⁻¹¹` and every band `n ≥ 2`: (T1) holds iff `n ≥ 59,875`, (T3) iff
`n ≥ 2,548,382`, (EPS) iff `n ≥ 5,353,222`, and (T6) iff `n ≥ 263,753,870,758`.

Why it matters: for (T1), (T3) and (T6) these are the numbers of the thought experiment `depth`
at the exponent `e⁻¹¹`; (EPS) is added. In the experiment this value stands for the smallness
of `h` in Lemma 4.8 of the paper.
Proof idea: as for `iff_1000`, with the thresholds `half_exp`, `slot_exp`, `square_exp` and
`radial_exp`. -/
theorem iff_exp {n : ℕ} (hn : 2 ≤ n) :
    (epsilon (Real.exp (-11)) n ≤ 1 / 2 ↔ 59875 ≤ n) ∧
      (epsilon (Real.exp (-11)) n * S n ≤ 1 ↔ 2548382 ≤ n) ∧
      (epsilon (Real.exp (-11)) n * S n ^ 2 ≤ 1 ↔ 5353222 ≤ n) ∧
      (Lambda * epsilon (Real.exp (-11)) n ^ kappa * S n ^ rho ≤ 1 ↔ 263753870758 ≤ n) :=
  ⟨half_iff_le (Real.exp_pos _).le half_exp n,
    slot_iff_le (Real.exp_lt_one_iff.2 (by norm_num)) slot_exp hn,
    power_iff_le (by certify) square_exp hn,
    radial_iff_le (by unfold kappa; interval) radial_exp (by omega)⟩

/-! ### The route through `d / a` -/

-- (T6) at `h = 1/100` passes from the band `332146316` to every larger band by
-- `weighted_of_le`: `2 ρ / (κ h log 2) < 1.63 · 10⁷`.
example {n : ℕ} (hn : 332146316 ≤ n) : Lambda * epsilon (1 / 100) n ^ kappa * S n ^ rho ≤ 1 :=
  weighted_of_le Lambda_pos (by norm_num [kappa]) rho_pos.le (by norm_num) (by norm_num)
    (by simp only [rho, Lambda, Tg, SlotColoring.coverGrowth, kappa]; certify) hn
    (radial_100.forall_ge _ le_rfl)

-- (CAR) at `h = 1/100` passes from the band `10710` to every larger band by `carrier_of_le`:
-- `1 + 8 / (h log 2) < 1156`.
example {n : ℕ} (hn : 10710 ≤ n) : S n ^ 2 / (carrier (1 / 100) n : ℝ) ≤ 1 :=
  carrier_of_le (by norm_num) (by certify) hn (carrier_100.forall_ge _ le_rfl)

/-! ### Powers of band indices in decimal -/

/-- If `L ≤ a ^ k` and `a ≤ n` then `L ≤ n ^ k`, for natural numbers. -/
theorem le_pow_of_le {L a k n : ℕ} (hL : L ≤ a ^ k) (ha : a ≤ n) : L ≤ n ^ k :=
  hL.trans (Nat.pow_le_pow_left ha k)

/-- `10¹²⁵⁵ ≤ n¹⁸` for every natural `n ≥ 57 · 10⁶⁸`.

Why it matters: the thought experiment `depth` quotes the decimal size of the eighteenth power
of a band index of this size.
Proof idea: `10¹²⁵⁵ ≤ (57 · 10⁶⁸)¹⁸`, which the kernel evaluates, and the monotonicity of the
power (`le_pow_of_le`). -/
theorem pow18_ge {n : ℕ} (hn : 57 * 10 ^ 68 ≤ n) : 10 ^ 1255 ≤ n ^ 18 :=
  le_pow_of_le (by decide +kernel) hn

/-- Eighteenth powers: `10¹²⁵⁵ ≤ n¹⁸ < 10¹²⁵⁶` at `n = 571 · 10⁶⁷`, `10⁷² ≤ 10710¹⁸ < 10⁷³`,
`10¹²⁶ ≤ 11217670¹⁸ < 10¹²⁷` and `10⁸⁴ ≤ 49946¹⁸ < 10⁸⁵`.

Why it matters: these are decimal sizes of eighteenth powers of band indices that the thought
experiment `depth` quotes; three of the indices are thresholds of (CAR) of this file.
Proof idea: inequalities between natural numbers, which the kernel evaluates. -/
theorem pow18_bounds :
    (10 ^ 1255 ≤ (571 * 10 ^ 67) ^ 18 ∧ (571 * 10 ^ 67) ^ 18 < 10 ^ 1256) ∧
      (10 ^ 72 ≤ 10710 ^ 18 ∧ 10710 ^ 18 < 10 ^ 73) ∧
      (10 ^ 126 ≤ 11217670 ^ 18 ∧ 11217670 ^ 18 < 10 ^ 127) ∧
      (10 ^ 84 ≤ 49946 ^ 18 ∧ 49946 ^ 18 < 10 ^ 85) := by
  decide +kernel

/-- Fourth powers: `10¹⁶ ≤ 10710⁴ < 10¹⁷`, `10²⁸ ≤ 11217670⁴ < 10²⁹` and
`10¹⁸ ≤ 49946⁴ < 10¹⁹`.

Why it matters: these are decimal sizes of fourth powers of band indices that the thought
experiment `depth` quotes; the three indices are thresholds of (CAR) of this file.
Proof idea: inequalities between natural numbers, which the kernel evaluates. -/
theorem pow4_bounds :
    (10 ^ 16 ≤ 10710 ^ 4 ∧ 10710 ^ 4 < 10 ^ 17) ∧
      (10 ^ 28 ≤ 11217670 ^ 4 ∧ 11217670 ^ 4 < 10 ^ 29) ∧
      (10 ^ 18 ≤ 49946 ^ 4 ∧ 49946 ^ 4 < 10 ^ 19) := by
  decide +kernel

end NavierStokes.Experiments.Thresholds
