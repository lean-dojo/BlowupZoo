/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Precision.Lower
import Questions.NavierStokes

/-!
# The slope of the precision law for the stage-zero waves

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? Read the other way: how fast does
the last band `k(p)` whose waves reach the threshold of precision `p` grow with `p`? The module
`Law` bounds
`k(p)` from above by an affine function of `p` with slope `4 log β / (h log 2)`. The module
`Lower` bounds it from below, for the stage-zero waves and all large `p`, by an affine function
with slope `2 log β / (h log 2)`. This file closes the factor two between the two slopes: the
upper bound holds with slope `2 log β / ((1 - η) h log 2)` for every `η` in `(0, 1)`, and so
`k(p) / p → 2 log β / (h log 2)` for the stage-zero waves.

## The idea

The waves of band `n ≥ 1` are at most `R(n) = K ε_n^(1/2) n^(2d)` times the base flow, with
`ε_n^(1/2) = e^(-a n)` and `a = h log 2 / 2`. The power `n^(2d)` is paid with a part of the
exponential decay: for every `c > 0`, `n^(2d) ≤ (2d)! c^(-2d) e^(c n)`. The module `Law` takes
`c = a / 2` and keeps the rate `a / 2`, which is where the slope `4 log β / (h log 2)` comes
from. Here `c = η a` with a free parameter `η > 0`, so the rate `(1 - η) a` is kept:
`R(n) ≤ K (2d)! (2 / (η h log 2))^(2d) e^(-(1 - η) a n)`.

For the upper bounds on reaching bands, now assume `0 < η < 1`. A band `n` whose waves reach
`β^(-p) / 2` times the base flow has `β^(-p) / 2 ≤ R(n)`, hence
`(1 - η) a n ≤ log (2 β^p K (2d)! (2 / (η h log 2))^(2d))`. For `K > 0` the right side is
`p log β` plus a number that depends on `η`, `K`, `d` and `h` but not on `p`. So
`k(p) ≤ (2 log β / ((1 - η) h log 2)) p + C(η)` for every natural `p`. The number `C(η)` is not
bounded as `η → 0` when `K > 0` and `d ≥ 1`, but for the limit of `k(p) / p` only the slope
counts: for every `η` and every `p ≥ 1` the quotient is at most `2 log β / ((1 - η) h log 2)`
plus `C(η) / p`, the lower bound of the module `Lower` gives `2 log β / (h log 2)` minus a
constant over `p` for all large `p`, and `η` is arbitrary.

## Main results

The scope word "family" below means: every chart field `w` with a wave bound `(K, d)`
(`WaveSize.IsWaveBound B w K d`); the pair is a parameter.

* **general lemma** `waveRatio_lt_of_rate`: for every `η > 0`, `h > 0`, `K ≥ 0`, natural `d`, band
  `n ≥ 1`, radix `β` and integer `p`: if
  `2 β^p K (2d)! (2 / (η h log 2))^(2d) < exp ((1 - η) (h log 2 / 2) n)`, then
  `waveRatio h K d n < β^(-p) / 2`.
* **family** `le_of_reaches`: for every radix, every integer `p` and every `η` in `(0, 1)`, a
  band `n` in which `w` reaches the threshold has
  `n ≤ (2 / ((1 - η) h log 2)) log (2 β^p K (2d)! (2 / (η h log 2))^(2d))`.
* **family** `lastReach_le_rate`: for the same radices, `p` and `η`,
  `k(p) = lastReach B w β p` is at most the maximum of zero and that number.
* **family** `lastReach_le_affine`: for the same radices and `η` and every natural `p`,
  `k(p) ≤ (2 log β / ((1 - η) h log 2)) p + max 0 ((2 / ((1 - η) h log 2)) log (2 K (2d)!
  (2 / (η h log 2))^(2d)))`. The second term does not depend on `p` or on `β`.
* **construction** `tendsto_lastReach_div`: for the stage-zero seed oscillation of the selected
  construction, with every budget `B`, every threshold `N0` and every radix `β`,
  `k(p) / p → 2 log β / (h log 2)` as the natural number `p → ∞`.

Two unnamed `example`s give the statements of `WaveSize.waveRatio_lt_of_exp` and of
`WaveSize.lastReach_le`, word for word, from `waveRatio_lt_of_rate` and `lastReach_le_rate` at
`η = 1/2`.

## Relations

* `waveRatio_lt_of_rate` generalizes `WaveSize.waveRatio_lt_of_exp`, which is the case `η = 1/2`
  (first `example`). It uses the identities `slowScale_eq` and `epsilon_rpow_half` of
  `NavierStokes.Precision.Law` and Mathlib's `Real.pow_div_factorial_le_exp`.
* `lastReach_le_rate` generalizes `WaveSize.lastReach_le`, which is the case `η = 1/2` (second
  `example`). `le_of_reaches` is the corresponding form of `WaveSize.Reaches.le_log`; it uses
  `WaveSize.Reaches.le_waveRatio`.
* `tendsto_lastReach_div` uses `Lower.exists_eventually_le_lastReach` for the lower side, and
  `lastReach_le_affine` with a wave bound of `WaveSize.exists_isWaveBound` for the upper side.
  The limit implies the conclusions of `Lower.eventually_le_lastReach` and of
  `Lower.tendsto_lastReach` (this file does not derive them again), and it settles the slope
  that the module `Lower` leaves open.

## What stays open

The constants are not computed. `K` and `d` of the wave bound exist by
`WaveSize.exists_isWaveBound`, the constants of the lower bound exist by
`Lower.exists_eventually_le_lastReach`, and the
precision from which the lower bound holds comes from a limit. So the limit statement gives no
band and no number of digits for a named format, and no rate of convergence. It is not proved
that `k(p) - (2 log β / (h log 2)) p` is bounded from above: for each fixed `η` the upper bound
of this file has a larger slope than the lower bound.

The limit concerns only the stage-zero seed oscillation on the lifted band charts, with the
auxiliary torus coordinate of the strip point and the angle chosen freely (the lower bound of the
module `Lower` is for that field); it establishes no corresponding limit at the chart points of
space-time points, at later stages, or for the solution of Theorem 1.1. `lastReach_le_rate` and
`lastReach_le_affine` hold for every chart field with a wave bound. `Reaches` is a test of size: it
compares a wave component with `β^(-p) / 2` times the absolute azimuthal component of the base flow
at a point, and it is not a statement about what a rounding returns. There is no statement for the
cutoff-summed solution, and none about a simulation or a discretization.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the scales (6.1); Proposition 7.5: the primary waves.
-/

open NavierStokes.LocalSignedRequest (Point)

noncomputable section

namespace NavierStokes.Precision.Sharp

open Filter CorrectionInitialization
open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open WaveSize (waveRatio IsWaveBound Reaches lastReach)

open NavierStokes.Precision.WaveSize (slowScale_eq epsilon_rpow_half)

variable {B N0 : ℕ} {β : Numerics.Radix}

/-! ### The explicit test with a rate parameter -/

/-- For `c, c' ≥ 0` with `c' c = 1` and natural `m`, `n`: `n^m ≤ m! c'^m e^(c n)`. -/
private theorem pow_le_exp {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (h : c' * c = 1) (m n : ℕ) :
    (n : ℝ) ^ m ≤ (m.factorial : ℝ) * c' ^ m * Real.exp (c * n) := by
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h1 := Real.pow_div_factorial_le_exp (x := c * n) (mul_nonneg hc (Nat.cast_nonneg n)) m
  rw [div_le_iff₀ hfac, mul_pow] at h1
  calc
    (n : ℝ) ^ m = (c' * c) ^ m * (n : ℝ) ^ m := by rw [h, one_pow, one_mul]
    _ = c' ^ m * (c ^ m * (n : ℝ) ^ m) := by rw [mul_pow, mul_assoc]
    _ ≤ c' ^ m * (Real.exp (c * n) * (m.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 (pow_nonneg hc' m)
    _ = (m.factorial : ℝ) * c' ^ m * Real.exp (c * n) := by ring

/-- For positive `E` and `b`: `2 b X < E` gives `X E⁻¹ < b⁻¹ / 2`. -/
private theorem mul_inv_lt {X E b : ℝ} (hE : 0 < E) (hb : 0 < b) (h : 2 * b * X < E) :
    X * E⁻¹ < b⁻¹ / 2 := by
  rw [← div_eq_mul_inv, div_lt_iff₀ hE, div_mul_eq_mul_div, lt_div_iff₀ two_pos,
    inv_mul_eq_div, lt_div_iff₀ hb]
  linarith

/-- **The explicit test with a rate parameter.** For `η > 0`, `K ≥ 0`, `h > 0`, every natural
`d`, every band `n ≥ 1`, every radix `β` and every integer `p`: if
`2 β^p K (2d)! (2 / (η h log 2))^(2d) < exp ((1 - η) (h log 2 / 2) n) = 2^((1 - η) h n / 2)`,
then `waveRatio h K d n < β^(-p) / 2`. The proof does not need `η < 1`; for `η ≥ 1` the right
side of the test is at most one.

Why it matters: the test of `WaveSize.waveRatio_lt_of_exp` is the case `η = 1/2` and keeps half
of the exponential rate `h log 2 / 2` of `ε_n^(1/2)`. With a small `η` almost the whole rate is
kept, at the price of the factor `(2 / (η h log 2))^(2d)`, which is not bounded as `η → 0` when
`d ≥ 1`. This is what gives the upper slope `2 log β / ((1 - η) h log 2)` of the precision law
(`lastReach_le_affine`). Proof idea:
`n^(2d) ≤ (2d)! c^(-2d) e^(c n)` with `c = η h log 2 / 2`, and
`ε_n^(1/2) = e^(-(h log 2 / 2) n)`. -/
@[answers precision : lemma]
theorem waveRatio_lt_of_rate {η h K : ℝ} (hη : 0 < η) (hK : 0 ≤ K) (hh : 0 < h) (d : ℕ) {n : ℕ}
    (hn : 1 ≤ n) (p : ℤ)
    (hbig : 2 * bpow β p * K * ((2 * d).factorial : ℝ) * (2 / (η * h * Real.log 2)) ^ (2 * d) <
      Real.exp ((1 - η) * (h * Real.log 2 / 2) * n)) :
    waveRatio h K d n < bpow β (-p) / 2 := by
  have hX : 0 < η * h * Real.log 2 := mul_pos (mul_pos hη hh) (Real.log_pos one_lt_two)
  have hone : 2 / (η * h * Real.log 2) * (η * h * Real.log 2 / 2) = 1 := by
    rw [div_mul_div_comm, mul_comm (2 : ℝ), div_self (mul_pos hX two_pos).ne']
  -- `n^(2d) ≤ (2d)! (2 / (η h log 2))^(2d) exp ((η h log 2 / 2) n)`
  have hpow := pow_le_exp (div_pos hX two_pos).le (div_pos two_pos hX).le hone (2 * d) n
  have hS : BaseContextAssembly.slowScale n ^ d = (n : ℝ) ^ (2 * d) := by
    rw [slowScale_eq hn, ← pow_mul]
  have hexp : Real.exp (-(h * Real.log 2 / 2) * n) * Real.exp (η * h * Real.log 2 / 2 * n) =
      (Real.exp ((1 - η) * (h * Real.log 2 / 2) * n))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_neg]
    congr 1
    ring
  -- the envelope is at most `K (2d)! (2 / (η h log 2))^(2d) exp (-(1 - η) (h log 2 / 2) n)`
  have hle : waveRatio h K d n ≤
      K * ((2 * d).factorial : ℝ) * (2 / (η * h * Real.log 2)) ^ (2 * d) *
        (Real.exp ((1 - η) * (h * Real.log 2 / 2) * n))⁻¹ := by
    unfold waveRatio
    rw [hS, epsilon_rpow_half]
    calc
      K * Real.exp (-(h * Real.log 2 / 2) * n) * (n : ℝ) ^ (2 * d) ≤
          K * Real.exp (-(h * Real.log 2 / 2) * n) *
            (((2 * d).factorial : ℝ) * (2 / (η * h * Real.log 2)) ^ (2 * d) *
              Real.exp (η * h * Real.log 2 / 2 * n)) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hK (Real.exp_pos _).le)
      _ = K * ((2 * d).factorial : ℝ) * (2 / (η * h * Real.log 2)) ^ (2 * d) *
            (Real.exp (-(h * Real.log 2 / 2) * n) * Real.exp (η * h * Real.log 2 / 2 * n)) := by
        ring
      _ = _ := by rw [hexp]
  refine hle.trans_lt ?_
  rw [bpow.neg_exp]
  exact mul_inv_lt (Real.exp_pos _) (bpow.pos β p) (lt_of_eq_of_lt (by ring) hbig)

/-! ### The old test is the case `η = 1/2`

The statement of `WaveSize.waveRatio_lt_of_exp`, word for word, from `waveRatio_lt_of_rate` at
`η = 1/2`: there `2 / (η h log 2) = 4 / (h log 2)` and `(1 - η) (h log 2 / 2) = h log 2 / 4`. -/

example {h K : ℝ} (hK : 0 ≤ K) (hh : 0 < h) (d : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : ℤ)
    (hbig : 2 * bpow β p * K * ((2 * d).factorial : ℝ) * (4 / (h * Real.log 2)) ^ (2 * d) <
      Real.exp (h * Real.log 2 / 4 * n)) :
    waveRatio h K d n < bpow β (-p) / 2 := by
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine waveRatio_lt_of_rate (η := 1 / 2) one_half_pos hK hh d hn p ?_
  have e1 : (2 : ℝ) / (1 / 2 * h * Real.log 2) = 4 / (h * Real.log 2) := by
    rw [div_eq_div_iff (mul_pos (mul_pos one_half_pos hh) hlog).ne' (mul_pos hh hlog).ne']
    ring
  have e2 : (1 - 1 / 2 : ℝ) * (h * Real.log 2 / 2) * n = h * Real.log 2 / 4 * n := by ring
  rw [e1, e2]
  exact hbig

/-! ### The upper bound of the precision law with a rate parameter -/

variable {w : CorrectionState.Oscillation Point} {K : ℝ} {d : ℕ} {p : ℤ} {n : ℕ}

/-- **A band that reaches the threshold, with a rate parameter.** For every wave bound `(K, d)`
of the chart field `w`, every radix `β`, every integer `p` and every `η` in `(0, 1)`: a band `n`
in which `w` reaches the threshold of precision `p` satisfies
`n ≤ (2 / ((1 - η) h log 2)) log (2 β^p K (2d)! (2 / (η h log 2))^(2d))`, with `h` the exponent
of the construction. `WaveSize.Reaches.le_log` is the case `η = 1/2`.

Why it matters: it bounds every band that reaches the threshold, and so `lastReach`
(`lastReach_le_rate`), with the rate parameter. Proof idea: such a band fails the test of
`waveRatio_lt_of_rate`, because `WaveSize.Reaches.le_waveRatio` gives
`β^(-p) / 2 ≤ waveRatio h K d n`; take logarithms. -/
theorem le_of_reaches (hr : Reaches B w β p n) (hW : IsWaveBound B w K d) {η : ℝ} (hη : 0 < η)
    (hη1 : η < 1) :
    (n : ℝ) ≤ 2 / ((1 - η) * (SelectedPrimary.h * Real.log 2)) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d)) := by
  have hc : 0 < (1 - η) * (SelectedPrimary.h * Real.log 2) :=
    mul_pos (sub_pos.2 hη1)
      (mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two))
  have h1 : Real.exp ((1 - η) * (SelectedPrimary.h * Real.log 2 / 2) * n) ≤
      2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d) := by
    by_contra hcon
    exact absurd (waveRatio_lt_of_rate hη hW.1 SelectedPrimary.outgoing.data.h_pos d hr.1 p
      (lt_of_not_ge hcon)) (not_lt.2 (hr.le_waveRatio hW))
  have h2 := Real.log_le_log (Real.exp_pos _) h1
  rw [Real.log_exp] at h2
  have e : (n : ℝ) * ((1 - η) * (SelectedPrimary.h * Real.log 2)) =
      2 * ((1 - η) * (SelectedPrimary.h * Real.log 2 / 2) * n) := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hc, e]
  exact mul_le_mul_of_nonneg_left h2 zero_le_two

/-- **The upper bound of the precision law with a rate parameter.** For every wave bound
`(K, d)` of the chart field `w`, every radix `β`, every integer `p` and every `η` in `(0, 1)`:
`k(p) ≤ max 0 ((2 / ((1 - η) h log 2)) log (2 β^p K (2d)! (2 / (η h log 2))^(2d)))`, with
`k(p) = lastReach B w β p` the last band in which `w` reaches the threshold of precision `p` and
`h` the exponent of the construction. `WaveSize.lastReach_le` is the case `η = 1/2`.

Why it matters: for fixed `K > 0` the second argument of the maximum is an affine function of
`p` with slope `2 log β / ((1 - η) h log 2)` (see `lastReach_le_affine`), and this slope is as
close to the slope `2 log β / (h log 2)` of the lower bound of the module `Lower` as one wants.
Proof idea: a band with `Reaches` fails the test of `waveRatio_lt_of_rate`; take logarithms
(`le_of_reaches`). -/
@[answers precision : family]
theorem lastReach_le_rate (hW : IsWaveBound B w K d) (β : Numerics.Radix) (p : ℤ) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) :
    (lastReach B w β p : ℝ) ≤ max 0 (2 / ((1 - η) * (SelectedPrimary.h * Real.log 2)) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d))) := by
  refine (Nat.cast_le.2 (csSup_le' fun _ hn ↦
    Nat.le_floor (le_of_reaches hn hW hη hη1))).trans ?_
  rcases le_total 0 (2 / ((1 - η) * (SelectedPrimary.h * Real.log 2)) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d))) with h0 | h0
  · exact (Nat.floor_le h0).trans (le_max_right _ _)
  · rw [Nat.floor_of_nonpos h0, Nat.cast_zero]
    exact le_max_left _ _

/-! ### The old upper bound is the case `η = 1/2`

The statement of `WaveSize.lastReach_le`, word for word, from `lastReach_le_rate` at `η = 1/2`. -/

example (hW : IsWaveBound B w K d) (β : Numerics.Radix) (p : ℤ) :
    (lastReach B w β p : ℝ) ≤ max 0 (4 / (SelectedPrimary.h * Real.log 2) *
      Real.log (2 * bpow β p * K * ((2 * d).factorial : ℝ) *
        (4 / (SelectedPrimary.h * Real.log 2)) ^ (2 * d))) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := lastReach_le_rate hW β p (η := 1 / 2) one_half_pos (by norm_num)
  have e1 : (2 : ℝ) / (1 / 2 * SelectedPrimary.h * Real.log 2) =
      4 / (SelectedPrimary.h * Real.log 2) := by
    rw [div_eq_div_iff (mul_pos (mul_pos one_half_pos hh) hlog).ne' (mul_pos hh hlog).ne']
    ring
  have e2 : (2 : ℝ) / ((1 - 1 / 2) * (SelectedPrimary.h * Real.log 2)) =
      4 / (SelectedPrimary.h * Real.log 2) := by
    rw [div_eq_div_iff (mul_pos (by norm_num) (mul_pos hh hlog)).ne' (mul_pos hh hlog).ne']
    ring
  rw [e1, e2] at h
  exact h

/-! ### The affine form of the upper bound -/

/-- **The upper bound of the precision law as an affine function of the precision.** For every
wave bound `(K, d)` of the chart field `w`, every radix `β`, every natural number `p` and every
`η` in `(0, 1)`:
`k(p) ≤ (2 log β / ((1 - η) h log 2)) p + max 0 ((2 / ((1 - η) h log 2)) log (2 K (2d)!
(2 / (η h log 2))^(2d)))`, with `k(p) = lastReach B w β p` and `h` the exponent of the
construction. The second term does not depend on `p` or on `β`. It is zero when `K = 0`, since
the logarithm of zero is zero in Mathlib; in that case `lastReach_le_rate` gives `k(p) = 0`.

Why it matters: it shows the slope `2 log β / ((1 - η) h log 2)` of the upper bound, for every
`p ≥ 0` and with an explicit constant in terms of `K`, `d`, `h` and `η`. Proof idea:
`lastReach_le_rate` and `log (β^p X) = p log β + log X` for `X > 0`; for `p ≥ 0` the term
`p log β` is nonnegative, so the maximum with zero can be taken on the constant alone. -/
@[answers precision : family]
theorem lastReach_le_affine (hW : IsWaveBound B w K d) (β : Numerics.Radix) (p : ℕ) {η : ℝ}
    (hη : 0 < η) (hη1 : η < 1) :
    (lastReach B w β (p : ℤ) : ℝ) ≤
      2 * Real.log β.toReal / ((1 - η) * (SelectedPrimary.h * Real.log 2)) * p +
        max 0 (2 / ((1 - η) * (SelectedPrimary.h * Real.log 2)) *
          Real.log (2 * K * ((2 * d).factorial : ℝ) *
            (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d))) := by
  have hh := SelectedPrimary.outgoing.data.h_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc : 0 < (1 - η) * (SelectedPrimary.h * Real.log 2) :=
    mul_pos (sub_pos.2 hη1) (mul_pos hh hlog)
  have hslope :
      0 ≤ 2 * Real.log β.toReal / ((1 - η) * (SelectedPrimary.h * Real.log 2)) * p :=
    mul_nonneg (div_pos (mul_pos two_pos (Real.log_pos (Numerics.Radix.gt_one β))) hc).le
      (Nat.cast_nonneg p)
  -- the bound of `lastReach_le_rate` is a maximum with zero, and zero is below the affine bound
  refine (lastReach_le_rate hW β (p : ℤ) hη hη1).trans
    (max_le (add_nonneg hslope (le_max_left _ _)) ?_)
  rcases hW.1.eq_or_lt with hK | hK
  -- `K = 0`: the argument of the logarithm is zero, and its logarithm is zero
  · have hz : 2 * bpow β (p : ℤ) * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d) = 0 := by
      rw [← hK]
      ring
    rw [hz, Real.log_zero, mul_zero]
    exact add_nonneg hslope (le_max_left _ _)
  -- `K > 0`: `log (β^p X) = p log β + log X` for the positive constant `X`
  · have hG : 0 < 2 * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d) :=
      mul_pos (mul_pos (mul_pos two_pos hK) (by exact_mod_cast Nat.factorial_pos _))
        (pow_pos (div_pos two_pos (mul_pos (mul_pos hη hh) hlog)) _)
    have hb : Real.log (bpow β (p : ℤ)) = p * Real.log β.toReal := by
      change Real.log (β.toReal ^ (p : ℤ)) = p * Real.log β.toReal
      rw [Real.log_zpow, Int.cast_natCast]
    have hT : Real.log (2 * bpow β (p : ℤ) * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d)) =
        p * Real.log β.toReal + Real.log (2 * K * ((2 * d).factorial : ℝ) *
          (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d)) := by
      rw [← hb, ← Real.log_mul (bpow.pos β (p : ℤ)).ne' hG.ne']
      congr 1
      ring
    rw [hT, mul_add]
    refine add_le_add (le_of_eq ?_) (le_max_right _ _)
    ring

/-! ### The slope of the precision law for the stage-zero waves -/

/-- A real sequence `k` with `L p - X ≤ k p` for all large `p` and, for every `η` in `(0, 1)`,
`k p ≤ (L / (1 - η)) p + C` for all `p` with some `C`, satisfies `k p / p → L`, for `L > 0`. -/
private theorem tendsto_div_of_affine {k : ℕ → ℝ} {L X : ℝ} (hL : 0 < L)
    (hlow : ∀ᶠ p : ℕ in atTop, L * p - X ≤ k p)
    (hup : ∀ η : ℝ, 0 < η → η < 1 → ∃ C : ℝ, ∀ p : ℕ, k p ≤ L / (1 - η) * p + C) :
    Tendsto (fun p : ℕ ↦ k p / p) atTop (nhds L) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  -- below the limit: for `a < L` the lower bound gives `a p < L p - X ≤ k p` for large `p`
  · have hlin : Tendsto (fun p : ℕ ↦ (L - a) * (p : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 ha)
    filter_upwards [hlow, hlin.eventually_gt_atTop X, eventually_gt_atTop 0] with p h1 h2 h3
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 h3
    have h4 : X < L * p - a * p := by
      rw [← sub_mul]
      exact h2
    rw [lt_div_iff₀ hp]
    linarith
  -- above the limit: for `a > L` choose `η` with upper slope `L / (1 - η) < a`
  · have ha0 : 0 < a := hL.trans ha
    have h2a : 0 < 2 * a := mul_pos two_pos ha0
    -- with `η = (a - L) / (2 a)`: `L / (1 - η) = 2 a L / (a + L) < a`
    obtain ⟨η, hη0, hη1, hηa⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 ∧ L / (1 - η) < a := by
      refine ⟨(a - L) / (2 * a), div_pos (sub_pos.2 ha) h2a,
        (div_lt_one h2a).2 (by linarith), ?_⟩
      have h1 : 1 - (a - L) / (2 * a) = (a + L) / (2 * a) := by
        rw [eq_div_iff h2a.ne', sub_mul, div_mul_cancel₀ _ h2a.ne']
        ring
      rw [h1, div_div_eq_mul_div, div_lt_iff₀ (add_pos ha0 hL)]
      nlinarith [mul_pos ha0 (sub_pos.2 ha)]
    obtain ⟨C, hC⟩ := hup η hη0 hη1
    have hlin : Tendsto (fun p : ℕ ↦ (a - L / (1 - η)) * (p : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.2 hηa)
    filter_upwards [hlin.eventually_gt_atTop C, eventually_gt_atTop 0] with p h2 h3
    have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 h3
    have h4 : C < a * p - L / (1 - η) * p := by
      rw [← sub_mul]
      exact h2
    have h5 := hC p
    rw [div_lt_iff₀ hp]
    linarith

/-- **The slope of the precision law for the stage-zero waves.** For the selected construction
with every budget `B` and every threshold `N0`, and for every radix `β`:
`k(p) / p → 2 log β / (h log 2)` as the natural number `p → ∞`. Here
`k(p) = lastReach B w β p` is the last band in which the stage-zero seed oscillation `w` reaches
the threshold of precision `p`, and zero if there is no such band. A band `n ≥ 1` reaches the
threshold if at some strip point of its chart and some angle a component of `w` is not zero and
its absolute value is at least `β^(-p) / 2` times the absolute azimuthal component of the base
flow (`WaveSize.Reaches`). The number `h` is the exponent of the construction
(`ε_n = 2^(-h n)`). At `p = 0` the quotient is zero by the convention for division by zero; the
limit does not depend on it. No rate of convergence is stated. The strip points are points of
the lifted band chart (their auxiliary torus coordinate and the angle are free); nothing is
stated at the chart points of space-time points, for later stages or for the solution of
Theorem 1.1.

Why it matters: it determines the slope of the precision law for the stage-zero waves. In
radix two the limit is `2 / h`: the last band that reaches the threshold of `p` binary digits
is `(2 / h) p` up to a term of smaller order than `p`. The limit depends on the radix and on
the exponent `h` only, and not on the constants `K`, `d` of the wave bound, on `B` or on `N0`.
Proof idea: the lower bound `Lower.exists_eventually_le_lastReach` has slope
`2 log β / (h log 2)`; the upper bound `lastReach_le_affine` has slope
`2 log β / ((1 - η) h log 2)` for every `η` in `(0, 1)`; given a number above the limit, choose
`η` so small that the upper slope is below it. -/
@[answers precision : construction]
theorem tendsto_lastReach_div (B N0 : ℕ) (β : Numerics.Radix) :
    Tendsto (fun p : ℕ ↦
        (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ) / p)
      atTop (nhds (2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2))) := by
  -- a wave bound of the seed oscillation (upper side) and the lower bound for large `p`
  obtain ⟨K, d, hW⟩ := WaveSize.exists_isWaveBound B N0
  obtain ⟨A, -, U, -, hlow⟩ := Lower.exists_eventually_le_lastReach B N0
  have hc : 0 < SelectedPrimary.h * Real.log 2 :=
    mul_pos SelectedPrimary.outgoing.data.h_pos (Real.log_pos one_lt_two)
  have hL : 0 < 2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2) :=
    div_pos (mul_pos two_pos (Real.log_pos (Numerics.Radix.gt_one β))) hc
  refine tendsto_div_of_affine
    (k := fun p : ℕ ↦
      (lastReach B (SelectedInitialCoherence.seed B N0).oscillation β (p : ℤ) : ℝ))
    (X := 1 - 2 / (SelectedPrimary.h * Real.log 2) *
      (Real.log 2 + Real.log A - Real.log U)) hL ?_ (fun η hη hη1 ↦ ?_)
  -- lower side: `Lower.exists_eventually_le_lastReach`, rearranged
  · filter_upwards [hlow β] with p hp
    refine le_trans (le_of_eq ?_) hp
    ring
  -- upper side: `lastReach_le_affine` for the given `η`
  · refine ⟨max 0 (2 / ((1 - η) * (SelectedPrimary.h * Real.log 2)) *
      Real.log (2 * K * ((2 * d).factorial : ℝ) *
        (2 / (η * SelectedPrimary.h * Real.log 2)) ^ (2 * d))), fun p ↦ ?_⟩
    have e : 2 * Real.log β.toReal / (SelectedPrimary.h * Real.log 2) / (1 - η) =
        2 * Real.log β.toReal / ((1 - η) * (SelectedPrimary.h * Real.log 2)) := by
      rw [div_div, mul_comm (SelectedPrimary.h * Real.log 2) (1 - η)]
    rw [e]
    exact lastReach_le_affine hW β p hη hη1

end NavierStokes.Precision.Sharp
