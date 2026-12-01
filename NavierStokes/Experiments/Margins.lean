/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.LeiRen.ExplicitSlots
import NavierStokes.Robustness.Rounding
import NavierStokes.Profiles.Terminal.Cone
import Core.Numerics.CertifiedBounds
import Questions.NavierStokes

/-!
# Explicit margins of the construction next to a power of the radix

## Motivation

How many binary digits does one rounded addition need to keep an explicit margin of the
construction next to one? This is a part of question `precision` (Hou's sixth question: how
many digits would a computation need to see the waves beside the vortex?) and of the thought
experiment `precision` of the site (arithmetic precision).

The experiment quotes, for five explicit numbers of the forced Navier–Stokes blowup, the number
of binary digits that a rounded sum needs to see the number next to `1` (or next to `2`). This
file proves the sharp law for one rounded addition next to a power of the radix, for every radix
and every precision, and then the five numbers.

## The idea

Just above a power `β^e` of the radix the numbers of a format with `p` digits are `β^(e+1-p)`
apart. A round-to-nearest rule sends the sum of `β^e` and a nonnegative summand below half this
step back to `β^e`, and it sends the sum with a summand above half the step to a number of the
format that is at least one step above `β^e`. At exactly half a step the tie rule decides. So a
nonnegative summand that is not the midpoint is lost exactly when it is below half the step.
In radix `2` next to one, half the step is `2^(-p)`: a margin strictly between `2^(-(k+1))` and
`2^(-k)` is lost exactly in the precisions `p ≤ k`. Each number of the experiment is then one
comparison of an explicit number with two consecutive powers of two.

For the slot centres two different questions are answered. Adding the spacing of the centres to
one is an instance of the law. Rounding the centre coordinates themselves is not: there the
error of one rounding of a number below `β^e` is at most `β^(e-p) / 2`, and the centres stay
apart as long as twice this error is below their spacing.

## Main results

The rounding law, in FloatLib's format with `p ≥ 1` digits and unbounded exponents (Flocq's FLX),
for every radix `β`, every integer `e` and every round-to-nearest rule. The grid step above `β^e`
is `β^(e+1-p)`:

* **general lemma** `NavierStokes.Experiments.Margins.round_bpow_add_of_lt`: `0 ≤ x < β^(e+1-p) / 2`
  gives `round (β^e + x) = β^e`.
* **general lemma** `NavierStokes.Experiments.Margins.le_round_bpow_add_of_lt`: `β^(e+1-p) / 2 < x`
  gives `β^e + β^(e+1-p) ≤ round (β^e + x)`.
* **general lemma** `NavierStokes.Experiments.Margins.round_bpow_add_eq_iff`: for `x ≥ 0` with
  `x ≠ β^(e+1-p) / 2`, `round (β^e + x) = β^e` if and only if `x < β^(e+1-p) / 2`. At
  `x = β^(e+1-p) / 2` the result depends on the tie rule.
* **general lemma** `NavierStokes.Experiments.Margins.round_one_add_of_lt`, `round_one_add_eq_iff`:
  the case `e = 0`, next to `1`.
* **general lemma** `NavierStokes.Experiments.Margins.abs_round_sub_le`: the error of one rounding
  of `x ≠ 0` with `|x| < β^e` is at most `β^(e-p) / 2`.
* **family** `NavierStokes.Experiments.Margins.round_one_add_eq_iff_le`: in radix `2`, if
  `2^(-(k+1)) < x < 2^(-k)` for a natural number `k`, then `round (1 + x) = 1` if and only if
  `p ≤ k`.

The numbers. Each line is for radix `2`, every precision `p ≥ 1` in the stated range and every
round-to-nearest rule, so for a family of formats and one explicit number:

* **family** `NavierStokes.Experiments.Margins.kappa_lost_iff`: for the loss exponent
  `κ_s = 10⁻⁵`, `round (1 + κ_s) = 1` if and only if `p ≤ 16`.
* **definition** `NavierStokes.Experiments.Margins.slopeSlack`: at the two certified lower
  endpoints `a = 0.2450492` and `c = 0.240999` the relative excess of `4 a c` over `0.486²`. It
  lies in `(2⁻¹³, 2⁻¹²)` (`slopeSlack_mem`). This comparison bounds the slope of the energy
  polynomial of the pulse amplitude at its root from below by `0.486`, which is the denominator
  in the bound for the derivative of the amplitude (`slope_sq_le`). It is not the slack of the
  amplitude interval `(0.985, 1.021)`.
* **family** `NavierStokes.Experiments.Margins.slopeSlack_lost_iff`:
  `round (1 + slopeSlack) = 1` if and only if `p ≤ 12`.
* **definition** `NavierStokes.Experiments.Margins.debtSlack`: the slack of the certified bound
  `0.2499999999987 < (1 - e⁻²⁶) / 4`, relative to `1/4`. It lies in `(2⁻⁴⁴, 2⁻⁴³)`
  (`debtSlack_mem`).
* **family** `NavierStokes.Experiments.Margins.debtSlack_lost_iff`: `round (1 + debtSlack) = 1`
  if and only if `p ≤ 43`.
* **family** `NavierStokes.Experiments.Margins.spacing_lost_iff`, `centre_spacing_lost_iff`:
  `round (1 + 1/17503776) = 1` if and only if `p ≤ 24`; for `0 ≤ h ≤ 1/4` the covering gap is `5`
  and the common denominator of the `2250` slot centres is exactly `2251 · 6⁵ = 17,503,776`
  (`NavierStokes.LeiRen.ExplicitSlots.nativeGap_eq_five`, `denominator_nativeGap`), so this is
  the spacing of the centres.
* **family** `NavierStokes.Experiments.Margins.centres_separate`: rounded directly, the
  coordinates `k / 17503776`, `1 ≤ k ≤ 2250`, stay strictly ordered in every precision
  `p ≥ 13`.
* **one example** `NavierStokes.Experiments.Margins.centres_collide`: in `12` digits the
  coordinates `2156 / 17503776` and `2157 / 17503776` round to the same number.
* **family** `NavierStokes.Experiments.Margins.round_two_add`, `round_profileSpeed`:
  `round (2 + x) = 2` for `0 ≤ x ≤ 1/500` and `1 ≤ p ≤ 9`. So the profile speed `v_s`
  (`TerminalEdgeFactor.profileSpeed`, the shear ratio of `TerminalCone.profile_cone_margin`,
  which lies in `(2 + h, 2 + 2h]`) rounds to `2` in `1 ≤ p ≤ 9` digits, under the hypotheses of
  that theorem (`SmallTail d`, `K ≥ 32`, `0 ≤ δ ≤ 5/2`, `η ∈ [-1, 1]`) and `h ≤ 1/1000`.

## Relations

* Uses, of `NavierStokes.Robustness.Rounding`: `NavierStokes.Rounding.round_eq_of_abs_sub_lt`
  (a real within less than half a grid step of a grid point of its bin rounds to it) and, for
  the summands of at least one grid step, `NavierStokes.Rounding.le_round_flx_bpow_add`.
* `round_bpow_add_eq_iff` sharpens the pair `NavierStokes.Rounding.round_flx_bpow_add`,
  `NavierStokes.Rounding.le_round_flx_bpow_add` for `x ≥ 0`: those two leave the summands
  between `β^(e-p) / 2` and `β^(e+1-p)` open, and this one decides all of them except the
  midpoint. For `x < 0` this file has no statement.
* Inside the module: `round_one_add_of_lt` and `round_one_add_eq_iff` are the case `e = 0` of
  `round_bpow_add_of_lt` and `round_bpow_add_eq_iff`; `round_one_add_eq_iff_le` is the binary
  form of `round_one_add_eq_iff`. `kappa_lost_iff`, `slopeSlack_lost_iff`, `debtSlack_lost_iff`
  and `spacing_lost_iff` are instances of `round_one_add_eq_iff_le` (`k = 16`, `12`, `43`,
  `24`), and `centre_spacing_lost_iff` is `spacing_lost_iff` with
  `NavierStokes.LeiRen.ExplicitSlots.denominator_nativeGap`. `centres_separate` uses
  `abs_round_sub_le`. `round_two_add` is the case `e = 1` of `round_bpow_add_of_lt`, and
  `round_profileSpeed` is its corollary with `NavierStokes.TerminalCone.profile_cone_margin`.
* Used by `NavierStokes.Experiments.Orders`: `round_one_add_of_lt` and `round_one_add_eq_iff`
  give `NavierStokes.Experiments.Orders.lost_of_nonneg` and
  `NavierStokes.Experiments.Orders.monomial_lost_iff`.
* Used by `NavierStokes.Precision.Demo`: `NavierStokes.Precision.Demo.lost_iff` is
  `round_one_add_eq_iff_le` at `k = 811`.
* `NavierStokes.Precision.Relative` has absorption next to every real number, with a threshold
  that is smaller by the factor `β` (two in radix `2`); next to one the law of this file is exact.

## What stays open

The addition lemmas are about one rounded addition of an exact real number to `1` or `2`; the
lemmas on the slot centres also treat the direct rounding of the coordinates. Nothing is
said about a computation of the flow, and none of these margins is a margin of the blowup. The
slack numbers are those of the inequalities as they are stated in the library; the proofs use
them with more room in most places. Comparing the spacing of the slot centres with `1`
(`spacing_lost_iff`) is the reading of the experiment; rounding the centre coordinates
themselves is another question, answered for `p ≥ 12` by `centres_separate` and `centres_collide`.
Neither says anything about resolving the slot radius. Below `1` the numbers of the format are
closer than above: the two-sided law of `NavierStokes.Rounding.round_flx_one_add` has the
threshold `β^(-p) / 2`, so it applies to `1 - κ_s` only for `p ≤ 15`; no theorem states this case.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  (6.2): the loss exponent `κ_s`. (6.14): the covering gap `Δ_max`.
-/

noncomputable section

open Set
open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open NavierStokes.Rounding

namespace NavierStokes.Experiments.Margins

variable {β : Numerics.Radix}

/-! ## The sharp rounding law above a power of the radix -/

/-- For `0 ≤ x < β^(e+1-p)` the sum `β^e + x` has magnitude `e + 1`. -/
private theorem magnitude_bpow_add (p : ℤ) (hp : 0 < p) (e : ℤ) {x : ℝ} (h0 : 0 ≤ x)
    (hx : x < bpow β (e + 1 - p)) : magnitude β (bpow β e + x) = e + 1 := by
  have hBe := bpow.pos β e
  have hle : bpow β (e + 1 - p) ≤ bpow β e := (bpow_le_bpow_iff β _ _).2 (by omega)
  have h3 := two_mul_bpow_le β e
  apply magnitude_eq_of_bpow_bounds
  · rw [add_sub_cancel_right, abs_of_pos (by linarith)]
    linarith
  · rw [abs_of_pos (by linarith)]
    linarith

/-- **Absorption above a power of the radix, sharp.** In the unbounded-exponent format with
`p ≥ 1` digits, for every radix and every round-to-nearest rule: if `0 ≤ x < β^(e+1-p) / 2`, then
`β^e + x` rounds to `β^e`. The bound is half the grid step above `β^e`.

Why it matters: it is the sharp form of absorption above a power of the radix. Every
nonnegative summand below half the step is lost; `NavierStokes.Rounding.round_flx_bpow_add` has
this only below `β^(e-p) / 2`.
Proof idea: the sum has the magnitude `e + 1`, so its grid step is `β^(e+1-p)`. The power `β^e`
is a point of that grid, and a real within less than half a step of a grid point of its bin
rounds to that point (`NavierStokes.Rounding.round_eq_of_abs_sub_lt`). -/
theorem round_bpow_add_of_lt (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (e : ℤ)
    {x : ℝ} (h0 : 0 ≤ x) (hx : x < bpow β (e + 1 - p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) = bpow β e := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hg := bpow.pos β (e + 1 - p)
  have hmag := magnitude_bpow_add (β := β) p hp e h0 (by linarith)
  obtain ⟨N, hN⟩ := exists_bpow_eq_int_mul_bpow β (e := e) (e' := flxExp p (e + 1))
    (by simp only [flxExp]; omega)
  have key := round_eq_of_abs_sub_lt (β := β) (fexp := flxExp p) rnd (n := N) hmag
    (by rw [← hN, add_sub_cancel_left, abs_of_nonneg h0]; simpa only [flxExp] using hx)
  exact key.trans hN.symm

/-- **Visibility above a power of the radix, sharp.** In the unbounded-exponent format with
`p ≥ 1` digits, for every radix and every round-to-nearest rule: if `β^(e+1-p) / 2 < x`, then
`β^e + x` rounds to at least `β^e + β^(e+1-p)`, a number of the format above `β^e`.

Why it matters: it is the other half of the sharp law: a summand above half the step changes
the rounded sum by at least one step.
Proof idea: for a summand of at least one step this is
`NavierStokes.Rounding.le_round_flx_bpow_add`. Otherwise the sum lies in the bin of `β^e`,
within less than half a step of the grid point `β^e + β^(e+1-p)`, and rounds to it. -/
theorem le_round_bpow_add_of_lt (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    (e : ℤ) {x : ℝ} (hx : bpow β (e + 1 - p) / 2 < x) :
    bpow β e + bpow β (e + 1 - p) ≤
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hg := bpow.pos β (e + 1 - p)
  rcases le_or_gt (bpow β (e + 1 - p)) x with hge | hlt
  · exact le_round_flx_bpow_add p hp rnd e hge
  · have h0 : 0 ≤ x := by linarith
    have hmag := magnitude_bpow_add (β := β) p hp e h0 hlt
    obtain ⟨N, hN⟩ := exists_bpow_eq_int_mul_bpow β (e := e) (e' := flxExp p (e + 1))
      (by simp only [flxExp]; omega)
    have hf : flxExp p (e + 1) = e + 1 - p := rfl
    have hgrid : ((N + 1 : ℤ) : ℝ) * bpow β (flxExp p (e + 1)) =
        bpow β e + bpow β (e + 1 - p) := by
      rw [hN, hf]
      push_cast
      ring
    have key := round_eq_of_abs_sub_lt (β := β) (fexp := flxExp p) rnd (n := N + 1) hmag
      (by
        rw [hgrid, hf, add_sub_add_left_eq_sub, abs_of_neg (by linarith)]
        linarith)
    rw [key, hgrid]

/-- **The sharp rounding law above a power of the radix.** In the unbounded-exponent format with
`p ≥ 1` digits, for every radix and every round-to-nearest rule, and for `x ≥ 0` that is not the
midpoint `β^(e+1-p) / 2`: `β^e + x` rounds to `β^e` if and only if `x < β^(e+1-p) / 2`.

Why it matters: one rounded addition above a power of the radix is decided for every
nonnegative summand except the midpoint, at which the tie rule decides.
Proof idea: one direction is `round_bpow_add_of_lt`. For the other, a summand above half the
step gives a rounded sum of at least `β^e + β^(e+1-p)` (`le_round_bpow_add_of_lt`), which is
not `β^e`. -/
theorem round_bpow_add_eq_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (e : ℤ)
    {x : ℝ} (h0 : 0 ≤ x) (hne : x ≠ bpow β (e + 1 - p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) = bpow β e ↔
      x < bpow β (e + 1 - p) / 2 := by
  refine ⟨fun h ↦ ?_, round_bpow_add_of_lt p hp rnd e h0⟩
  by_contra hcon
  have hlt : bpow β (e + 1 - p) / 2 < x := lt_of_le_of_ne (not_lt.1 hcon) (Ne.symm hne)
  have hle := le_round_bpow_add_of_lt (β := β) p hp rnd e hlt
  rw [h] at hle
  linarith [bpow.pos β (e + 1 - p)]

/-- **Absorption above one, sharp.** In the unbounded-exponent format with `p ≥ 1` digits, for
every radix and every round-to-nearest rule: if `0 ≤ x < β^(1-p) / 2`, then `1 + x` rounds to
`1`.

Why it matters: this is the case next to one, which the laws for the orders of the expansion
use (`NavierStokes.Experiments.Orders.lost_of_nonneg`).
Proof idea: `round_bpow_add_of_lt` at `e = 0`. -/
theorem round_one_add_of_lt (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {x : ℝ}
    (h0 : 0 ≤ x) (hx : x < bpow β (1 - p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + x) = 1 := by
  have h := round_bpow_add_of_lt (β := β) p hp rnd 0 h0 (by rwa [zero_add])
  rwa [bpow_zero] at h

/-- **The sharp rounding law above one.** In the unbounded-exponent format with `p ≥ 1` digits,
for every radix and every round-to-nearest rule, and for `x ≥ 0` that is not the midpoint
`β^(1-p) / 2`: `1 + x` rounds to `1` if and only if `x < β^(1-p) / 2`.

Why it matters: this is the sharp law next to one. In radix two it becomes a count of digits
(`round_one_add_eq_iff_le`), and it gives the exact law for a monomial
(`NavierStokes.Experiments.Orders.monomial_lost_iff`).
Proof idea: `round_bpow_add_eq_iff` at `e = 0`. -/
theorem round_one_add_eq_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {x : ℝ}
    (h0 : 0 ≤ x) (hne : x ≠ bpow β (1 - p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + x) = 1 ↔ x < bpow β (1 - p) / 2 := by
  have h := round_bpow_add_eq_iff (β := β) p hp rnd 0 h0 (by rwa [zero_add])
  rwa [bpow_zero, zero_add] at h

/-! ## Radix 2: the digits of a margin -/

/-- In radix `2` half the grid step above one is `2^(-p)`. -/
theorem half_step_binary (p : ℤ) : bpow Numerics.binaryRadix (1 - p) / 2 = (2 : ℝ) ^ (-p) := by
  rw [bpow_binaryRadix, sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_one]
  ring

/-- **The digits of a margin next to one.** In radix `2` with `p ≥ 1` digits (unbounded
exponents) and every round-to-nearest rule: if `2^(-(k+1)) < x < 2^(-k)` for a natural number
`k`, then `1 + x` rounds to `1` if and only if `p ≤ k`.

Why it matters: it turns the size of a margin into a number of digits. A margin between
`2^(-(k+1))` and `2^(-k)` changes the rounded sum next to one exactly from `k + 1` binary digits
on. The numbers of the thought experiment are instances.
Proof idea: in radix `2` half the grid step above one is `2^(-p)` (`half_step_binary`). The
margin lies strictly between two consecutive powers of two, so it is not the midpoint, and
`round_one_add_eq_iff` decides. -/
@[answers precision : family]
theorem round_one_add_eq_iff_le (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {x : ℝ} {k : ℕ} (hlo : (2 : ℝ) ^ (-((k : ℤ) + 1)) < x) (hhi : x < (2 : ℝ) ^ (-(k : ℤ))) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (1 + x) = 1 ↔
      p ≤ k := by
  have h0 : 0 ≤ x := (zpow_pos (by norm_num) _).le.trans hlo.le
  have hstep (hx : x ≠ (2 : ℝ) ^ (-p)) :
      @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (1 + x) = 1 ↔
        x < (2 : ℝ) ^ (-p) := by
    have h := round_one_add_eq_iff (β := Numerics.binaryRadix) p hp rnd h0
      (by rwa [half_step_binary])
    rwa [half_step_binary] at h
  by_cases hpk : p ≤ k
  · have hle : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-p) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hlt : x < (2 : ℝ) ^ (-p) := hhi.trans_le hle
    exact ⟨fun _ ↦ hpk, fun _ ↦ (hstep hlt.ne).2 hlt⟩
  · have hle : (2 : ℝ) ^ (-p) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hgt : (2 : ℝ) ^ (-p) < x := hle.trans_lt hlo
    exact ⟨fun h ↦ absurd ((hstep hgt.ne').1 h) (not_lt.2 hgt.le), fun h ↦ absurd h hpk⟩

/-! ## The loss exponent `κ_s` -/

/-- **The loss exponent next to one.** In radix `2` with `p ≥ 1` digits (unbounded exponents) and
every round-to-nearest rule, `1 + κ_s` with `κ_s = 10⁻⁵` rounds to `1` if and only if `p ≤ 16`:
`2⁻¹⁷ < 10⁻⁵ < 2⁻¹⁶`.

Why it matters: the loss exponent `κ_s` of (6.2) of the paper, added to one, is lost in the
binary precisions up to 16 digits and changes the sum from 17 digits on.
Proof idea: `round_one_add_eq_iff_le` with `k = 16`. -/
@[answers precision : family]
theorem kappa_lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + ChartScales.kappa) = 1 ↔ p ≤ 16 := by
  have h := round_one_add_eq_iff_le p hp rnd (x := ChartScales.kappa) (k := 16)
    (by norm_num [ChartScales.kappa]) (by norm_num [ChartScales.kappa])
  exact_mod_cast h

/-! ## The slope of the energy polynomial of the pulse amplitude -/

/-- The relative slack of the inequality `0.486² ≤ 4 a c` at the certified lower bounds
`a = 0.2450492` of the quadratic coefficient and `c = 0.240999` of minus the constant term of the
energy polynomial of the pulse amplitude. The library uses this inequality for the slope of the
polynomial at its root (`Core.QuadraticRoot.slope_lower_bound` in
`NavierStokes.Profiles.Pulse.CorrectedPulseAmplitude`), which bounds the derivative of the
amplitude. -/
def slopeSlack : ℝ :=
  (4 * (2450492 / 10000000) * (240999 / 1000000) - (486 / 1000) ^ 2) / (486 / 1000) ^ 2

/-- The inequality that the library uses: `0.486² ≤ 4 a c` for all `a ≥ 0.2450492` and
`c ≥ 0.240999`.

Why it matters: `slopeSlack` is the relative room of this inequality at the two lower
endpoints, where the room is smallest.
Proof idea: the product `a c` is at least the product of the two lower bounds. -/
theorem slope_sq_le {a c : ℝ} (ha : 2450492 / 10000000 ≤ a) (hc : 240999 / 1000000 ≤ c) :
    (486 / 1000 : ℝ) ^ 2 ≤ 4 * a * c := by
  nlinarith [mul_le_mul ha hc (by norm_num) (by linarith : (0 : ℝ) ≤ a)]

/-- The relative slack of the slope inequality is between `2⁻¹³` and `2⁻¹²`.

Why it matters: this is the hypothesis of `round_one_add_eq_iff_le` for `k = 12`.
Proof idea: `slopeSlack` is a rational number, and the two comparisons are arithmetic. -/
theorem slopeSlack_mem :
    slopeSlack ∈ Ioo ((2 : ℝ) ^ (-((12 : ℕ) + 1 : ℤ))) ((2 : ℝ) ^ (-((12 : ℕ) : ℤ))) := by
  unfold slopeSlack
  constructor <;> norm_num

/-- **The slack of the slope inequality next to one.** In radix `2` with `p ≥ 1` digits (unbounded
exponents) and every round-to-nearest rule, `1 + slopeSlack` rounds to `1` if and only if
`p ≤ 12`.

Why it matters: the room of the slope inequality for the energy polynomial of the pulse
amplitude, added to one, is lost in the binary precisions up to 12 digits.
Proof idea: `round_one_add_eq_iff_le` with `k = 12` and `slopeSlack_mem`. -/
@[answers precision : family]
theorem slopeSlack_lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + slopeSlack) = 1 ↔ p ≤ 12 := by
  have h := round_one_add_eq_iff_le p hp rnd slopeSlack_mem.1 slopeSlack_mem.2
  exact_mod_cast h

/-! ## The energy debt of the pulse -/

/-- The slack of the certified bound `0.2499999999987 < (1 - e⁻²⁶) / 4`
(`Core.CertifiedBounds.pulse_energy_debt_lower`), relative to `1/4`. -/
def debtSlack : ℝ :=
  ((1 - Real.exp (-26)) / 4 - 2499999999987 / 10000000000000) / (1 / 4)

/-- The relative slack of the energy debt bound is between `2⁻⁴⁴` and `2⁻⁴³`.

Why it matters: this is the hypothesis of `round_one_add_eq_iff_le` for `k = 43`.
Proof idea: `debtSlack = 13 / 2500000000000 - e⁻²⁶`, and the two bounds for `e⁻²⁶` that are
needed are certified by the tactic `cega`. -/
theorem debtSlack_mem :
    debtSlack ∈ Ioo ((2 : ℝ) ^ (-((43 : ℕ) + 1 : ℤ))) ((2 : ℝ) ^ (-((43 : ℕ) : ℤ))) := by
  have h : debtSlack = 13 / 2500000000000 - Real.exp (-26) := by
    unfold debtSlack
    ring
  have hlo : (2 : ℝ) ^ (-((43 : ℕ) + 1 : ℤ)) = 1 / 17592186044416 := by norm_num
  have hhi : (2 : ℝ) ^ (-((43 : ℕ) : ℤ)) = 1 / 8796093022208 := by norm_num
  rw [h, hlo, hhi]
  constructor
  · change (1 / 17592186044416 : ℝ) < 13 / 2500000000000 - Real.exp (-26)
    cega
  · change (13 / 2500000000000 : ℝ) - Real.exp (-26) < 1 / 8796093022208
    cega

/-- **The energy debt bound next to one.** In radix `2` with `p ≥ 1` digits (unbounded exponents)
and every round-to-nearest rule, `1 + debtSlack` rounds to `1` if and only if `p ≤ 43`.

Why it matters: the room of the certified bound for the energy debt of the pulse, added to
one, is lost in the binary precisions up to 43 digits.
Proof idea: `round_one_add_eq_iff_le` with `k = 43` and `debtSlack_mem`. -/
@[answers precision : family]
theorem debtSlack_lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + debtSlack) = 1 ↔ p ≤ 43 := by
  have h := round_one_add_eq_iff_le p hp rnd debtSlack_mem.1 debtSlack_mem.2
  exact_mod_cast h

/-! ## The slot centres -/

/-- **The spacing of the slot centres next to one.** In radix `2` with `p ≥ 1` digits (unbounded
exponents) and every round-to-nearest rule, `1 + 1/17503776` rounds to `1` if and only if
`p ≤ 24`: `2²⁴ < 17,503,776 < 2²⁵`.

Why it matters: this is the reading of the thought experiment for the slot centres: their
spacing, added to one, is lost in the binary precisions up to 24 digits. Whether the rounded
centres themselves stay apart is another question (`centres_separate`, `centres_collide`).
Proof idea: `round_one_add_eq_iff_le` with `k = 24`. -/
@[answers precision : family]
theorem spacing_lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + 1 / 17503776) = 1 ↔ p ≤ 24 := by
  have h := round_one_add_eq_iff_le p hp rnd (x := 1 / 17503776) (k := 24)
    (by norm_num) (by norm_num)
  exact_mod_cast h

open SlotColoring SlotGeometry in
/-- **The spacing of the slot centres of the construction next to one.** For `0 ≤ h ≤ 1/4` the
common denominator `(m + 1) 6^Δ` of the `m = 2250` slot centres, with `Δ = nativeGap h`, is
`17,503,776` (`NavierStokes.LeiRen.ExplicitSlots.denominator_nativeGap`). So in radix `2` with
`p ≥ 1` digits (unbounded exponents) and every round-to-nearest rule, one plus the spacing of
the centres rounds to `1` if and only if `p ≤ 24`.

Why it matters: the number `17,503,776` of `spacing_lost_iff` is the denominator of the slot
centres of the construction, for every exponent `0 ≤ h ≤ 1/4`.
Proof idea: `NavierStokes.LeiRen.ExplicitSlots.denominator_nativeGap` evaluates the
denominator, and `spacing_lost_iff` applies. -/
theorem centre_spacing_lost_iff {h : ℝ} (hh : 0 ≤ h) (hh4 : h ≤ 1 / 4) (p : ℤ) (hp : 0 < p)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (1 + 1 / denominator (Fintype.card Palette) (nativeGap h)) = 1 ↔ p ≤ 24 := by
  rw [LeiRen.ExplicitSlots.denominator_nativeGap hh hh4]
  exact spacing_lost_iff p hp rnd

/-- **Two slot centres collide in twelve digits.** In radix `2` with `12` digits (unbounded
exponents) and every round-to-nearest rule, the centre coordinates `2156 / 17503776` and
`2157 / 17503776` (the colours `2155` and `2156`) round to the same number (`2067 · 2⁻²⁴` in the
proof). So `12` digits do not keep the centres apart. By `centres_separate`, `p ≥ 13` digits do.

Why it matters: the bound `p ≥ 13` of `centres_separate` cannot be replaced by `p ≥ 12`. For
fewer than `12` digits nothing is proved here.
Proof idea: both coordinates lie in the bin `[2⁻¹³, 2⁻¹²)`, whose grid step in `12` digits is
`2⁻²⁴`, and both are within less than half a step of the grid point `2067 · 2⁻²⁴`
(`NavierStokes.Rounding.round_eq_of_abs_sub_lt`). -/
@[answers precision : example]
theorem centres_collide (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp 12) (validExp_flx 12 (by norm_num)) rnd
        (2156 / 17503776) =
      @Flocq.round Numerics.binaryRadix (flxExp 12) (validExp_flx 12 (by norm_num)) rnd
        (2157 / 17503776) := by
  let : ValidExp (flxExp 12) := validExp_flx 12 (by norm_num)
  -- A number of `[2⁻¹³, 2⁻¹²)` within less than `2⁻²⁵` of `2067 · 2⁻²⁴` rounds to that number.
  have key : ∀ x : ℝ, 1 / 8192 ≤ x → x < 1 / 4096 → |x - 2067 / 16777216| < 1 / 33554432 →
      Flocq.round (β := Numerics.binaryRadix) (fexp := flxExp 12) rnd x = 2067 / 16777216 := by
    intro x h1 h2 h3
    have hx : 0 < x := by linarith
    -- In `12` digits the grid step of the bin `[2⁻¹³, 2⁻¹²)` is `2⁻²⁴`.
    have hmag : magnitude Numerics.binaryRadix x = -12 := by
      apply magnitude_eq_of_bpow_bounds
      · rw [bpow_binaryRadix, abs_of_pos hx]
        norm_num
        linarith
      · rw [bpow_binaryRadix, abs_of_pos hx]
        norm_num
        linarith
    have hf : flxExp 12 (-12) = -24 := by norm_num [flxExp]
    have hb : bpow Numerics.binaryRadix (-24) = 1 / 16777216 := by
      rw [bpow_binaryRadix]
      norm_num
    have h := round_eq_of_abs_sub_lt (β := Numerics.binaryRadix) (fexp := flxExp 12) rnd
      (n := 2067) hmag (by
        rw [hf, hb]
        push_cast
        have e : (2067 : ℝ) * (1 / 16777216) = 2067 / 16777216 := by ring
        rw [e]
        linarith)
    rw [h, hf, hb]
    push_cast
    ring
  -- Both coordinates satisfy the three conditions.
  rw [key _ (by norm_num) (by norm_num) (by rw [abs_lt]; constructor <;> norm_num),
    key _ (by norm_num) (by norm_num) (by rw [abs_lt]; constructor <;> norm_num)]

/-- **The error of one rounding below a power of the radix.** In the unbounded-exponent format
with `p ≥ 1` digits, for every radix and every round-to-nearest rule: if `x ≠ 0` and `|x| < β^e`,
then `|round x - x| ≤ β^(e-p) / 2`.

Why it matters: it bounds the error of rounding a number directly, which is what decides
whether two rounded slot centres stay apart (`centres_separate`).
Proof idea: the rounded value is the rounded mantissa times the grid step of `x`. The rule
moves the mantissa by at most `1/2`, and the grid step of a number below `β^e` is at most
`β^(e-p)`. -/
theorem abs_round_sub_le (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {x : ℝ}
    {e : ℤ} (hx0 : x ≠ 0) (hx : |x| < bpow β e) :
    |@Flocq.round β (flxExp p) (validExp_flx p hp) rnd x - x| ≤ bpow β (e - p) / 2 := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hmag : magnitude β x ≤ e := magnitude_le_of_abs_lt_bpow β x e hx0 hx
  have hc : cexp β (flxExp p) x ≤ e - p := by
    simp only [cexp, flxExp]
    omega
  have hle : bpow β (cexp β (flxExp p) x) ≤ bpow β (e - p) := (bpow_le_bpow_iff β _ _).2 hc
  have hB := bpow.pos β (cexp β (flxExp p) x)
  have hs : scaledMantissa β (flxExp p) x * bpow β (cexp β (flxExp p) x) = x := by
    rw [scaledMantissa_eq_div, div_mul_cancel₀ _ hB.ne']
  have hr : Flocq.round (β := β) (fexp := flxExp p) rnd x =
      (rnd (scaledMantissa β (flxExp p) x) : ℝ) * bpow β (cexp β (flxExp p) x) := by
    simp only [Flocq.round, toReal]
  have hhalf := ValidRndToNearest.abs_sub_le_half (rnd := rnd) (scaledMantissa β (flxExp p) x)
  have hdiff : Flocq.round (β := β) (fexp := flxExp p) rnd x - x =
      ((rnd (scaledMantissa β (flxExp p) x) : ℝ) - scaledMantissa β (flxExp p) x) *
        bpow β (cexp β (flxExp p) x) := by
    rw [hr, sub_mul, hs]
  rw [hdiff, abs_mul, abs_of_pos hB]
  calc
    |(rnd (scaledMantissa β (flxExp p) x) : ℝ) - scaledMantissa β (flxExp p) x| *
        bpow β (cexp β (flxExp p) x) ≤ 2⁻¹ * bpow β (e - p) :=
      mul_le_mul hhalf hle hB.le (by norm_num)
    _ = bpow β (e - p) / 2 := by ring

/-- **The slot centres stay apart in thirteen digits.** In radix `2` with `p ≥ 13` digits
(unbounded exponents) and every round-to-nearest rule, the coordinates `k / 17503776` with
`1 ≤ k ≤ 2250`, rounded directly, stay strictly ordered: for `1 ≤ i < j ≤ 2250`,
`round (i / 17503776) < round (j / 17503776)`. Each coordinate is below `2⁻¹²`, so each rounding
error is at most `2⁻²⁶`, and twice that is less than the spacing `1 / 17503776`.

Why it matters: thirteen binary digits keep the `2250` slot centres in their order when the
coordinates are rounded directly. The sum of one and their spacing needs `25` digits
(`spacing_lost_iff`): the two readings of "resolving the centres" give different numbers.
Proof idea: the error of one rounding of a number below `2⁻¹²` is at most `2^(-12-p) / 2`
(`abs_round_sub_le`), which is at most `2⁻²⁶` for `p ≥ 13`. Two consecutive coordinates differ
by `1 / 17503776`, which exceeds `2 · 2⁻²⁶`. -/
@[answers precision : family]
theorem centres_separate (p : ℤ) (hp : 0 < p) (hp13 : 13 ≤ p) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ 2250) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd ((i : ℝ) / 17503776) <
      @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
        ((j : ℝ) / 17503776) := by
  have hi1 : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have hj' : (j : ℝ) ≤ 2250 := by exact_mod_cast hj
  have hb12 : bpow Numerics.binaryRadix (-12) = 1 / 4096 := by
    rw [bpow_binaryRadix]
    norm_num
  -- For `p ≥ 13` the error of one rounding of a number below `2⁻¹²` is at most `2⁻²⁶`.
  have herr : bpow Numerics.binaryRadix (-12 - p) / 2 ≤ 1 / 67108864 := by
    rw [bpow_binaryRadix]
    have h25 : (2 : ℝ) ^ (-12 - p) ≤ (2 : ℝ) ^ (-25 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e25 : (2 : ℝ) ^ (-25 : ℤ) = 1 / 33554432 := by norm_num
    rw [e25] at h25
    linarith
  -- Each coordinate `k / 17503776` with `1 ≤ k ≤ 2250` is below `2⁻¹²`, so the bound applies.
  have key : ∀ k : ℝ, 1 ≤ k → k ≤ 2250 →
      |@Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (k / 17503776) -
        k / 17503776| ≤ 1 / 67108864 := by
    intro k hk1 hk2
    have hpos : (0 : ℝ) < k / 17503776 := by positivity
    refine (abs_round_sub_le (β := Numerics.binaryRadix) p hp rnd (e := -12) hpos.ne' ?_).trans
      herr
    rw [abs_of_pos hpos, hb12, div_lt_div_iff₀ (by norm_num) (by norm_num)]
    linarith
  have h1 := abs_le.1 (key i hi1 (by linarith))
  have h2 := abs_le.1 (key j (by linarith) hj')
  -- Two coordinates differ by at least the spacing, which exceeds twice the error.
  have hgap : (i : ℝ) / 17503776 + 1 / 17503776 ≤ (j : ℝ) / 17503776 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right hij' (by norm_num)
  have hnum : (2 : ℝ) / 67108864 < 1 / 17503776 := by norm_num
  linarith [h1.2, h2.1]

/-! ## The speed of the profile next to two -/

/-- **A margin of at most `1/500` next to two.** In radix `2` with `1 ≤ p ≤ 9` digits (unbounded
exponents) and every round-to-nearest rule, `2 + x` rounds to `2` for every `0 ≤ x ≤ 1/500`.

Why it matters: the speed of the profile exceeds two by at most `2 h ≤ 1/500`, so this is the
law that applies to it (`round_profileSpeed`). It is a sufficient condition for loss only.
Proof idea: `round_bpow_add_of_lt` at `e = 1`: for `p ≤ 9` half the grid step above two is at
least `1/256`, which exceeds `1/500`. -/
theorem round_two_add (p : ℤ) (hp : 0 < p) (hp9 : p ≤ 9) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1 / 500) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (2 + x) = 2 := by
  have h2 : bpow Numerics.binaryRadix 1 = 2 := by
    rw [bpow_binaryRadix, zpow_one]
  have hstep : (1 / 256 : ℝ) ≤ bpow Numerics.binaryRadix (1 + 1 - p) / 2 := by
    rw [bpow_binaryRadix]
    have h8 : (2 : ℝ) ^ (-7 : ℤ) ≤ (2 : ℝ) ^ (1 + 1 - p) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have e7 : (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 := by norm_num
    rw [e7] at h8
    linarith
  have h := round_bpow_add_of_lt (β := Numerics.binaryRadix) p hp rnd 1 h0
    (lt_of_le_of_lt hx (lt_of_lt_of_le (by norm_num) hstep))
  rwa [h2] at h

/-- **The profile speed in at most nine digits.** For a tail with `h ≤ 1/1000`, under the
hypotheses of `TerminalCone.profile_cone_margin`, the profile speed `v_s`, which satisfies
`2 + h < v_s ≤ 2 + 2 h`, rounds to `2` in radix `2` with `1 ≤ p ≤ 9` digits (unbounded exponents),
for every round-to-nearest rule.

Why it matters: in at most nine binary digits the speed of the profile is not told apart from
two: its excess over two, which lies between `h` and `2 h`, is lost.
Proof idea: `NavierStokes.TerminalCone.profile_cone_margin` gives `0 < v_s - 2 ≤ 2 h ≤ 1/500`,
and `round_two_add` applies to `x = v_s - 2`. -/
theorem round_profileSpeed (p : ℤ) (hp : 0 < p) (hp9 : p ≤ 9) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (d : OutgoingTail.TailData) (hsmall : TerminalCone.SmallTail d)
    (hh : d.h ≤ 1 / 1000) {K δ eta : ℝ} (hK : 32 ≤ K) (hδ : 0 ≤ δ) (hδ' : δ ≤ 5 / 2)
    (heta : eta ∈ Icc (-1 : ℝ) 1) :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd
      (TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
        (Real.log K - 1 / 5) (eta, δ)) = 2 := by
  obtain ⟨hlo, hhi, -⟩ := TerminalCone.profile_cone_margin d hsmall hK hδ hδ' heta
  have hpos : 0 < d.h := d.h_pos
  set v := TerminalEdgeFactor.profileSpeed (TerminalPressure.releasedNormalization d K) d
    (Real.log K - 1 / 5) (eta, δ) with hv
  have h := round_two_add p hp hp9 rnd (x := v - 2) (by linarith) (by linarith)
  rwa [add_sub_cancel] at h

end NavierStokes.Experiments.Margins
