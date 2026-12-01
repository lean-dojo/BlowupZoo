/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import FloatLib.Floats.Formats.Flocq.Theory.Format.Formats
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Order

/-!
# Rounding next to a grid point

## Motivation

Question `precision` (Hou's sixth question): how many digits would a computation need to see the
waves beside the vortex? This module holds the general facts about rounding that the answers
use. It asks: when does one rounded sum `β^e + x` lose the small summand `x`, when does it keep
it, and when does a small number round to zero? The thought experiment of the site is
`precision` (arithmetic precision).

## The idea

A format with `p` digits is a grid whose step depends on the size of the number: the step is
`β^(e-p)` just below `β^e` and `β^(e+1-p)` just above it. A round-to-nearest rule sends a real
number that is closer than half a step to a grid point of its own bin to that grid point. So a
summand smaller than half the step below `β^e` is absorbed: the sum rounds back to `β^e`. In the
other direction, `β^e + β^(e+1-p)` is a number of the format, and a monotone rule that fixes the
integers sends a real number that is at least a number of the format to a value that is at
least that number. So a summand of at least one step above `β^e` changes the rounded sum. With
a minimal exponent `emin` the step near zero is `β^emin`, and a number smaller than half of it
rounds to zero.

The statements are about FloatLib's real-valued rounding model, for every radix `β` and every
precision `p ≥ 1`. The precision is a parameter; no theorem is about one named format. A
*round-to-nearest rule* is a `rnd` with `ValidRndToNearest rnd`; a *monotone rule that fixes the
integers* is a `rnd` with `ValidRnd rnd`. The format with unbounded exponents is Flocq's FLX
(`flxExp p`): no underflow and no overflow. The format with a minimal exponent is Flocq's FLT
(`fltExp emin p`): its smallest positive number is `β^emin`, and it has no largest number.

## Main results

Every line holds for every radix `β`, and the formats have `p ≥ 1` digits.

* **general lemma** `NavierStokes.Rounding.toNearest_eq_of_abs_sub_lt`: a round-to-nearest rule
  sends a real at distance less than `1/2` from an integer to that integer.
* **general lemma** `NavierStokes.Rounding.round_eq_of_abs_sub_lt`: a real within less than half a
  grid step of a grid point of its own magnitude bin rounds to that grid point, for every valid
  exponent function and every round-to-nearest rule.
* **general lemma** `NavierStokes.Rounding.round_flx_bpow_add`,
  `NavierStokes.Rounding.round_flx_one_add`: in the unbounded-exponent format with `p` digits, for
  every round-to-nearest rule, `|x| < β^(e-p) / 2` gives `round (β^e + x) = β^e`; for `e = 0`,
  `round (1 + x) = 1`.
* **general lemma** `NavierStokes.Rounding.round_flx_one_add_mul`: hence `round (1 + c X) = 1` for
  `|c| ≤ 1` and `0 ≤ X < β^(-p) / 2`.
* **general lemma** `NavierStokes.Rounding.le_round_flx_bpow_add`,
  `NavierStokes.Rounding.le_round_flx_one_add`: in the same format, `β^(e+1-p) ≤ x` gives
  `β^e + β^(e+1-p) ≤ round (β^e + x)`, for every monotone rule that fixes the integers; for
  `e = 0`, `1 + β^(1-p) ≤ round (1 + x)`.
* **general lemma** `NavierStokes.Rounding.round_flt_eq_zero`: with a minimal exponent `emin`, for
  every round-to-nearest rule, `|x| < β^emin / 2` gives `round x = 0`.
* **general lemma** `NavierStokes.Rounding.round_flt_bpow_eq_zero`: with a minimal exponent `emin`,
  for every round-to-nearest rule, `β^e` rounds to zero for `e + 2 ≤ emin`.
* **general lemma** `NavierStokes.Rounding.bpow_eq_exp`: `β^e = exp (e log β)`.

## Relations

* The module uses FloatLib's generic rounding only (`Flocq.round`, `magnitude`, `flxExp`,
  `fltExp`, `generic_le_round`). It does not mention the Navier–Stokes construction.
* Inside the module: `round_eq_of_abs_sub_lt` follows from `toNearest_eq_of_abs_sub_lt`;
  `round_flx_bpow_add` and `round_flt_eq_zero` apply `round_eq_of_abs_sub_lt`;
  `round_flx_one_add` is the case `e = 0` of `round_flx_bpow_add`, and `round_flx_one_add_mul` is
  a corollary of `round_flx_one_add`; `le_round_flx_one_add` is the case `e = 0` of
  `le_round_flx_bpow_add`; `round_flt_bpow_eq_zero` is a corollary of `round_flt_eq_zero`.
* Module `NavierStokes.Robustness.Precision`: `NavierStokes.PrecisionLaw.lost` and
  `NavierStokes.PrecisionLaw.epsilon_lost` use `round_flx_one_add_mul`,
  `NavierStokes.PrecisionLaw.kept` uses `le_round_flx_one_add`, and
  `NavierStokes.PrecisionLaw.round_flt_Q_eq_zero` uses `round_flt_bpow_eq_zero`.
* `NavierStokes.Precision.round_add_eq` generalizes `round_flx_bpow_add` from the power `β^e` to
  every number of the format and from unbounded exponents to every format with at most `p`
  digits. The link is the theorem `NavierStokes.Precision.Relations.round_bpow_add`.
* `NavierStokes.Experiments.Margins.round_bpow_add_eq_iff` sharpens the pair `round_flx_bpow_add`,
  `le_round_flx_bpow_add` for `x ≥ 0`: when `x` is not the midpoint `β^(e+1-p) / 2`, the sum
  rounds to `β^e` exactly when `x < β^(e+1-p) / 2`.
* `NavierStokes.Precision.Exponent.time_left_rounds_to_zero` uses `round_flt_eq_zero`.

## What stays open

* The module computes `round (β^e + x)` for `|x| < β^(e-p) / 2` and bounds it from below for
  `x ≥ β^(e+1-p)`. For `β^(e-p) / 2 ≤ x < β^(e+1-p)` and for `x ≤ -β^(e-p) / 2` it proves nothing.
* That `β^e + β^(e+1-p)` is the next number of the format after `β^e` is not proved here.
* For `β = 2` and `e + 1 = emin` the power `β^e` is a tie, and `round_flt_bpow_eq_zero` does not
  cover it.
* Every statement is about one rounding of one exact real number, in formats without a largest
  number. Nothing here is about the flow of the construction or about a simulation.

## Implementation notes

The lemmas are general and can move to FloatLib. This file does not import FloatLib's theory of
neighbours (`succ`, `ulp` bounds), so visibility is proved for powers of the radix only, and
`β^e + β^(e+1-p)` is shown representable directly; that it is the next number of the format
after `β^e` is not proved here.

## References

* S. Boldo and G. Melquiond, *Flocq: A Unified Library for Proving Floating-Point Algorithms in
  Coq*, ARITH 2011, 243–252, [doi:10.1109/ARITH.2011.40](https://doi.org/10.1109/ARITH.2011.40).
  The formats FLX and FLT and generic rounding, which FloatLib follows.
-/

@[expose] public noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq

namespace NavierStokes.Rounding

variable {β : Numerics.Radix}

/-! ## Rounding next to a grid point -/

/-- A radix is at least two as a real number. -/
private theorem two_le_radix (β : Numerics.Radix) : (2 : ℝ) ≤ β.toReal := by
  have h : ((2 : ℕ) : ℝ) ≤ (β.base : ℝ) := Nat.cast_le.mpr β.base_valid
  simpa [Numerics.Radix.toReal] using h

/-- `β^0 = 1`. -/
theorem bpow_zero (β : Numerics.Radix) : bpow β 0 = 1 := by
  simp [bpow]

/-- `2 β^e ≤ β^(e+1)`. -/
theorem two_mul_bpow_le (β : Numerics.Radix) (e : ℤ) :
    2 * bpow β e ≤ bpow β (e + 1) := by
  have h : bpow β (e + 1) = β.toReal * bpow β e := by
    rw [add_comm, bpow.add_exp]
    simp [bpow]
  rw [h]
  exact mul_le_mul_of_nonneg_right (two_le_radix β) (bpow.nonneg β e)

/-- `β^e = exp (e log β)`, for every radix `β` and every integer `e`.

Why it matters: it turns a threshold in powers of the radix into a threshold for an exponent, so
that the grid step can be compared with a Gaussian envelope.
Proof idea: the definition of a real power; a real power with an integer exponent is the integer
power. -/
theorem bpow_eq_exp (β : Numerics.Radix) (e : ℤ) :
    bpow β e = Real.exp (e * Real.log β.toReal) := by
  rw [mul_comm, ← Real.rpow_def_of_pos (Numerics.Radix.pos β), Real.rpow_intCast]
  rfl

/-- A nearest integer rounding sends every real at distance less
than `1/2` from an integer `n` to `n`.

Why it matters: every absorption statement of this module reduces to it.
Proof idea: the rounded value is an integer within `1/2` of `s`, so it differs from `n` by an
integer of absolute value less than one, which is zero. -/
theorem toNearest_eq_of_abs_sub_lt (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {s : ℝ} {n : ℤ}
    (h : |s - n| < 1 / 2) : rnd s = n := by
  have h1 := ValidRndToNearest.abs_sub_le_half (rnd := rnd) s
  have h2 : |((rnd s - n : ℤ) : ℝ)| < 1 := by
    have heq : ((rnd s - n : ℤ) : ℝ) = ((rnd s : ℝ) - s) + (s - n) := by
      push_cast
      ring
    have htri := abs_add_le ((rnd s : ℝ) - s) (s - n)
    have hhalf : (2⁻¹ : ℝ) = 1 / 2 := by norm_num
    rw [heq]
    linarith
  have h3 : |rnd s - n| < 1 := by exact_mod_cast h2
  have h4 : rnd s - n = 0 := Int.abs_lt_one_iff.mp h3
  omega

/-- **Rounding next to a grid point.** Let `y` have magnitude `E`,
so that its grid step is `β^(fexp E)`. If `y` is at distance less than half a grid step from the
grid point `n β^(fexp E)`, every round-to-nearest rule sends `y` to that grid point. This holds
for every radix and every valid exponent function.

Why it matters: absorption next to a power of the radix (`round_flx_bpow_add`) and underflow to
zero (`round_flt_eq_zero`) are both cases of it.
Proof idea: divide by the grid step. The scaled mantissa of `y` is then closer than `1/2` to the
integer `n`, and `toNearest_eq_of_abs_sub_lt` applies. -/
theorem round_eq_of_abs_sub_lt {fexp : ℤ → ℤ} [ValidExp fexp] (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {y : ℝ} {E n : ℤ} (hE : magnitude β y = E)
    (hn : |y - n * bpow β (fexp E)| < bpow β (fexp E) / 2) :
    Flocq.round (β := β) (fexp := fexp) rnd y = n * bpow β (fexp E) := by
  have hpos := bpow.pos β (fexp E)
  have hs : scaledMantissa β fexp y = y / bpow β (fexp E) := by
    rw [scaledMantissa_eq_div]
    simp [cexp, hE]
  have hnear : |scaledMantissa β fexp y - n| < 1 / 2 := by
    have hdiv : y / bpow β (fexp E) - n = (y - n * bpow β (fexp E)) / bpow β (fexp E) := by
      rw [sub_div, mul_div_assoc, div_self hpos.ne', mul_one]
    rw [hs, hdiv, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos]
    linarith
  have hr := toNearest_eq_of_abs_sub_lt rnd hnear
  simp only [Flocq.round, toReal, hr]
  simp [cexp, hE]

/-- **Absorption next to a power of the radix.** In the
unbounded-exponent format with `p ≥ 1` digits, for every radix and every round-to-nearest rule:
if `|x| < β^(e-p) / 2`, then `β^e + x` rounds to `β^e`. The bound is half the grid step below
`β^e`.

Why it matters: a term below this size leaves no trace in the rounded sum, whatever its sign.
Proof idea: for `x ≥ 0` the sum stays in the bin above `β^e`, for `x < 0` in the bin below. In
both bins `β^e` is a grid point, and `round_eq_of_abs_sub_lt` applies. -/
theorem round_flx_bpow_add (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] (e : ℤ)
    {x : ℝ} (hx : |x| < bpow β (e - p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) = bpow β e := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hBe := bpow.pos β e
  have hpos1 := bpow.pos β (e - 1)
  -- `β^(e-p) ≤ β^(e-1)` and `2 β^(e-1) ≤ β^e`.
  have hle : bpow β (e - p) ≤ bpow β (e - 1) := (bpow_le_bpow_iff β _ _).2 (by omega)
  have h2 : 2 * bpow β (e - 1) ≤ bpow β e := by
    have h := two_mul_bpow_le β (e - 1)
    rwa [sub_add_cancel] at h
  rcases le_or_gt 0 x with h0 | h0
  · -- The sum stays in the bin `[β^e, β^(e+1))`, whose grid step is `β^(e+1-p)`.
    have hxabs : x < bpow β (e - p) / 2 := by rwa [abs_of_nonneg h0] at hx
    have h3 := two_mul_bpow_le β e
    have hmag : magnitude β (bpow β e + x) = e + 1 := by
      apply magnitude_eq_of_bpow_bounds
      · rw [add_sub_cancel_right, abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    obtain ⟨N, hN⟩ := exists_bpow_eq_int_mul_bpow β (e := e) (e' := flxExp p (e + 1))
      (by simp only [flxExp]; omega)
    have hstep : bpow β (e - p) ≤ bpow β (flxExp p (e + 1)) :=
      (bpow_le_bpow_iff β _ _).2 (by simp only [flxExp]; omega)
    have key := round_eq_of_abs_sub_lt (β := β) (fexp := flxExp p) rnd (n := N) hmag
      (by rw [← hN, add_sub_cancel_left, abs_of_nonneg h0]; linarith)
    exact key.trans hN.symm
  · -- The sum stays in the bin `[β^(e-1), β^e)`, whose grid step is `β^(e-p)`.
    have hxabs : -x < bpow β (e - p) / 2 := by rwa [abs_of_neg h0] at hx
    have hmag : magnitude β (bpow β e + x) = e := by
      apply magnitude_eq_of_bpow_bounds
      · rw [abs_of_pos (by linarith)]
        linarith
      · rw [abs_of_pos (by linarith)]
        linarith
    obtain ⟨N, hN⟩ := exists_bpow_eq_int_mul_bpow β (e := e) (e' := flxExp p e)
      (by simp only [flxExp]; omega)
    have key := round_eq_of_abs_sub_lt (β := β) (fexp := flxExp p) rnd (n := N) hmag
      (by rw [← hN, add_sub_cancel_left, abs_of_neg h0]; simpa only [flxExp] using hxabs)
    exact key.trans hN.symm

/-- **Absorption next to one.** In the unbounded-exponent format
with `p ≥ 1` digits, for every radix and every round-to-nearest rule: if `|x| < β^(-p) / 2`, then
`1 + x` rounds to `1`.

Why it matters: the answers to the question `precision` compare a small term with the number one.
Proof idea: the case `e = 0` of `round_flx_bpow_add`. -/
theorem round_flx_one_add (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {x : ℝ} (hx : |x| < bpow β (-p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + x) = 1 := by
  have h := round_flx_bpow_add (β := β) p hp rnd 0 (x := x) (by rwa [zero_sub])
  rwa [bpow_zero] at h

/-- **Absorption of a small multiple next to one.** In the unbounded-exponent format with `p ≥ 1`
digits, for every radix and every round-to-nearest rule: if `0 ≤ X < β^(-p) / 2` and `|c| ≤ 1`,
then `1 + c X` rounds to `1`.

Why it matters: `NavierStokes.PrecisionLaw.lost` uses this form, with `X` the envelope of a pulse
and `c` a bounded factor.
Proof idea: `|c X| ≤ X`, then `round_flx_one_add`. -/
theorem round_flx_one_add_mul (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {c X : ℝ} (hc : |c| ≤ 1) (hX : 0 ≤ X) (hlt : X < bpow β (-p) / 2) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + c * X) = 1 := by
  refine round_flx_one_add p hp rnd ?_
  rw [abs_mul, abs_of_nonneg hX]
  exact lt_of_le_of_lt (mul_le_of_le_one_left hX hc) hlt

/-- In the unbounded-exponent format with `p ≥ 1` digits, `β^e + β^(e+1-p)` is representable. -/
private theorem genericRepresentable_flx_bpow_add (p : ℤ) (hp : 0 < p) (e : ℤ) :
    @GenericRepresentable β (flxExp p) (validExp_flx p hp)
      (bpow β e + bpow β (e + 1 - p)) := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hle : bpow β (e + 1 - p) ≤ bpow β e := (bpow_le_bpow_iff β _ _).2 (by omega)
  have h2 := two_mul_bpow_le β e
  have hpos := bpow.pos β (e + 1 - p)
  rcases lt_or_ge (bpow β e + bpow β (e + 1 - p)) (bpow β (e + 1)) with hlt | hge
  · obtain ⟨N, he⟩ := exists_bpow_eq_int_mul_bpow β (e := e) (e' := e + 1 - p) (by omega)
    have hf : flxExp p (e + 1) = e + 1 - p := rfl
    have hgrid : bpow β e + bpow β (e + 1 - p) =
        ((N + 1 : ℤ) : ℝ) * bpow β (flxExp p (e + 1)) := by
      rw [hf]
      push_cast
      rw [he]
      ring
    exact genericRepresentable_of_mul_bpow_of_mem_bin (N + 1 : ℤ) hgrid
      (by rw [add_sub_cancel_right]; linarith) hlt
  · have heq : bpow β e + bpow β (e + 1 - p) = bpow β (e + 1) :=
      le_antisymm (by linarith) hge
    rw [heq]
    exact genericRepresentable_bpow (e + 1) (by simp only [flxExp]; omega)

/-- **Visibility next to a power of the radix.** In the
unbounded-exponent format with `p ≥ 1` digits, for every radix and every monotone rounding rule
that fixes the integers: if `β^(e+1-p) ≤ x`, then `β^e + x` rounds to at least
`β^e + β^(e+1-p)`, a number of the format above `β^e`.

Why it matters: a term of this size changes the rounded sum under every such rule, not only
under the round-to-nearest rules.
Proof idea: `β^e + β^(e+1-p)` is a number of the format and is at most the sum. A monotone rule
that fixes the integers sends the sum to a value that is at least this number. -/
theorem le_round_flx_bpow_add (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRnd rnd] (e : ℤ)
    {x : ℝ} (hx : bpow β (e + 1 - p) ≤ x) :
    bpow β e + bpow β (e + 1 - p) ≤
      @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (bpow β e + x) := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  exact generic_le_round rnd (genericRepresentable_flx_bpow_add p hp e) (by linarith)

/-- **Visibility next to one.** In the unbounded-exponent format
with `p ≥ 1` digits, for every radix and every monotone rounding rule that fixes the integers: if
`β^(1-p) ≤ x`, then `1 + x` rounds to at least `1 + β^(1-p)`, a number of the format above `1`.

Why it matters: `NavierStokes.PrecisionLaw.kept` uses this form next to the number one.
Proof idea: the case `e = 0` of `le_round_flx_bpow_add`. -/
theorem le_round_flx_one_add (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRnd rnd]
    {x : ℝ} (hx : bpow β (1 - p) ≤ x) :
    1 + bpow β (1 - p) ≤ @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (1 + x) := by
  have h := le_round_flx_bpow_add (β := β) p hp rnd 0 (x := x) (by rwa [zero_add])
  rwa [bpow_zero, zero_add] at h

/-! ## A minimal exponent -/

/-- **Underflow to zero.** In the format with `p ≥ 1` digits and
minimal exponent `emin` (gradual underflow), for every radix and every round-to-nearest rule: if
`|x| < β^emin / 2`, then `x` rounds to `0`. The bound is half the smallest positive number of the
format.

Why it matters: such a number is stored as zero. This happens to the band scale
(`round_flt_bpow_eq_zero`) and to the time left before the singular time
(`NavierStokes.Precision.Exponent.time_left_rounds_to_zero`).
Proof idea: the magnitude of `x` is at most `emin`, so its grid step is `β^emin`. Then
`round_eq_of_abs_sub_lt` applies with the grid point `0`. -/
theorem round_flt_eq_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {x : ℝ} (hx : |x| < bpow β emin / 2) :
    @Flocq.round β (fltExp emin p) (validExp_flt emin p hp) rnd x = 0 := by
  let : ValidExp (fltExp emin p) := validExp_flt emin p hp
  rcases eq_or_ne x 0 with rfl | h0
  · exact round_zero rnd
  · have hpos := bpow.pos β emin
    have hmag : magnitude β x ≤ emin :=
      magnitude_le_of_abs_lt_bpow β x emin h0 (by linarith)
    have hf : fltExp emin p (magnitude β x) = emin := by
      simp only [fltExp]
      exact max_eq_right (by omega)
    have key := round_eq_of_abs_sub_lt (β := β) (fexp := fltExp emin p) rnd (n := 0)
      (rfl : magnitude β x = magnitude β x) (by rw [hf]; simpa using hx)
    simpa using key

/-- In the format with `p ≥ 1` digits and minimal exponent `emin`,
every power `β^e` with `e + 2 ≤ emin` rounds to zero, for every round-to-nearest rule. For `β = 2`
the case `e + 1 = emin` is a tie; for `β ≥ 3` it also rounds to zero, by `round_flt_eq_zero`.

Why it matters: the band scale `Q n = 2⁻ⁿ` of the construction is such a power
(`NavierStokes.PrecisionLaw.round_flt_Q_eq_zero`).
Proof idea: the radix is at least two, so `β^e ≤ β^emin / 4`. Then `round_flt_eq_zero`. -/
theorem round_flt_bpow_eq_zero (emin p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {e : ℤ} (he : e + 2 ≤ emin) :
    @Flocq.round β (fltExp emin p) (validExp_flt emin p hp) rnd (bpow β e) = 0 := by
  refine round_flt_eq_zero emin p hp rnd ?_
  have h1 : bpow β e ≤ bpow β (emin - 2) := (bpow_le_bpow_iff β _ _).2 (by omega)
  have h2 := two_mul_bpow_le β (emin - 2)
  have h3 := two_mul_bpow_le β (emin - 1)
  rw [show emin - 2 + 1 = emin - 1 by ring] at h2
  rw [sub_add_cancel] at h3
  have h4 := bpow.pos β (emin - 2)
  rw [abs_of_pos (bpow.pos β e)]
  linarith

end NavierStokes.Rounding
