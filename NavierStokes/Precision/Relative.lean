/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import FloatLib.Floats.Formats.Flocq.Theory.Analysis.Neighbors
public import FloatLib.Floats.Formats.Flocq.Theory.Error.Relative
public import FloatLib.Floats.Formats.Flocq.Theory.Format.Formats
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Order
public import FloatLib.Floats.Formats.Flocq.Theory.Rounding.Properties
import Questions.NavierStokes

/-!
# Rounding a sum with a relatively small term

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? A computed field is a large part `b`
plus a part `w` that is smaller by a factor `R`. What does a number format with `p` digits keep of
`w`? This file answers that for one rounding of one real number, in FloatLib's rounding model, for
every radix `β`, every format with at most `p` digits and every round-to-nearest rule. The
precision is a parameter; no theorem is about one named format.

## The idea

Two different numbers of a format with `p` digits are at least the fraction `β^(-p)` of their size
apart (the gap lemma). A round-to-nearest rule returns a closest number of the format. So a real
number `y` with `|y - F| < (β^(-p) / 2) |F|`, where `F` is a number of the format, is sent to `F`:
every other number of the format is farther from `y`. If `b` is not a number of the format, the same
argument is applied to the two numbers of the format around `b`: the sum `b + w` cannot be rounded
past either of them, so it stays between `b` rounded down and `b` rounded up, and these are at most
one unit in the last place apart. In the other direction, with unbounded exponents, a term of size
at least `β^(1-p) |b|` reaches the next number of the format, so the rounded sum is not `b`.

A *format with at most `p` digits* is an exponent function `fexp` with `ValidExp fexp` and `e - p ≤
fexp e` for every integer `e`; the bracketing and the one-unit comparison also assume `p ≥ 0`. The
format with `p` digits and unbounded exponents (`flxExp p`, Flocq's FLX) and the format with `p`
digits and a minimal exponent (`fltExp emin p`, Flocq's FLT) are such formats. A *round-to-nearest
rule* is a `rnd` with `ValidRndToNearest rnd`; a *monotone rule that fixes the integers* is a `rnd`
with `ValidRnd rnd`. The theorems compare a real number `b` with `b + w`, where `|w| < (β^(-p) / 2)
|b|`: the term `w` is smaller than `b` by more than the factor `2 β^p`.

## Main results

Every statement holds for all radices, all rules of the stated kind and all real numbers. All but
the last bullet hold in all formats with at most `p` digits; the last bullet is for the formats
with exactly `p` digits and unbounded exponents, for every `p ≥ 1`. In the bullets from
`round_add_mem_Icc` to `abs_lt_half_ulp`, `w` is a term with `|w| < (β^(-p) / 2) |b|`.

* **general lemma** `rel_lt_ulp`: `β^(-p) |x| < ulp x` for `x ≠ 0`.
* **general lemma** `rel_le_succ_sub`: FloatLib's successor satisfies `β^(-p) |x| ≤ succ x - x` for
  every real `x`; for a nonzero number `x` of the format, `succ x` is the next larger number of the
  format.
* **general lemma** `rel_le_abs_sub` (the gap lemma): two different numbers `F`, `g` of the format
  satisfy `β^(-p) |F| ≤ |g - F|`.
* **general lemma** `round_eq_of_rel_lt` (relative absorption): if `F` is a number of the format and
  `|y - F| < (β^(-p) / 2) |F|`, every round-to-nearest rule sends `y` to `F`.
* **general lemma** `round_add_mem_Icc` (`p ≥ 0`): if `F₁ ≤ b ≤ F₂` with `F₁`, `F₂` numbers of the
  format, every round-to-nearest rule sends `b + w` into `[F₁, F₂]`.
* **general lemma** `round_add_eq`: if `b` is a number of the format, every round-to-nearest rule
  sends `b + w` to `b`.
* **general lemma** `round_add_mem_Icc_round` (`p ≥ 0`): for every real `b` and every
  round-to-nearest rule, `b + w` rounds to a number between the downward and the upward rounding of
  `b`; the two coincide when `b` is a number of the format.
* **general lemma** `abs_round_add_sub_round_le` (`p ≥ 0`): hence
  `|round (b + w) - round' b| ≤ ulp b`, where `round` is that nearest rule and `round'` any monotone
  rule that fixes the integers.
* **general lemma** `abs_lt_half_ulp`: `|w| < ulp b / 2`.
* **general lemma** `rel_lt_of_le`: `|w| ≤ R |b|`, `R < β^(-p) / 2` and `b ≠ 0` give
  `|w| < (β^(-p) / 2) |b|`.
* **family** `succ_sub_le_flx`, `round_add_ne_flx`: in the unbounded-exponent format with `p ≥ 1`
  digits, for every radix, the successor of `x ≠ 0` is at most `β^(1-p) |x|` above `x`; so for a
  nonzero number `b` of the format and `β^(1-p) |b| ≤ |w|`, every monotone rule that fixes the
  integers sends `b + w` to a number different from `b`.

## Relations

* Uses FloatLib's generic format: `round_toNearest_point` (a nearest rule returns a closest number
  of the format), `succ_le_of_lt` (the successor is the least number of the format above),
  `ulp.of_ne_zero`, `abs_lt_bpow_magnitude`, `round_ceil_eq_floor_add_ulp`, `ulp_div_abs_le_flx`,
  `generic_le_round`, `round_le_generic`. The file imports FloatLib (and `Questions`, for the
  tags) and does not mention the Navier–Stokes construction: it is a candidate for FloatLib.

* Inside the file: `round_add_eq` is `round_eq_of_rel_lt` at `y = b + w`; `round_add_mem_Icc_round`
  is `round_add_mem_Icc` at the two roundings of `b`; `abs_round_add_sub_round_le` follows from it
  and `round_ceil_sub_round_floor_le`.

* Generalizes `NavierStokes.Rounding.round_flx_bpow_add` (absorption next to a power of the radix,
  unbounded exponents): that statement is the case `b = β^e` of `round_add_eq`. The link is the
  theorem `NavierStokes.Precision.Relations.round_bpow_add`.

* Not comparable with `NavierStokes.Experiments.Margins.round_one_add_eq_iff_le`: next to the number
  one that law is exact, and its threshold is larger by the factor two; the statements here hold
  next to every real number.

* Used by `absorbed_of_ratio` (module `Absorbed`), which collects four of these bounds, and through
  it by the modules `Law`, `Stored` and `Demo`.

## What stays open

The statements are about one rounding of one real number. The relative size hypothesis does not
force `round (b + w)` and `round b` to coincide: they can differ when `b` and `b + w` lie on
different sides of a midpoint between two numbers of the format
(`NavierStokes.Precision.Relations.round_add_ne_round` gives one example).
`abs_round_add_sub_round_le` bounds the difference by one unit in the last place of `b`; equality of
the two is proved only when `b` is a number of the format. The formats have no largest number (no
overflow).

A sharp threshold for every `b` is not stated. In the format with exactly `p` digits the half unit
in the last place of `b` lies between `β^(-p) |b| / 2` and `β^(1-p) |b| / 2`; `round_add_ne_flx` is
the other side of `round_add_eq` up to the factor `2 β`.

## References

* S. Boldo and G. Melquiond, *Flocq: A Unified Library for Proving Floating-Point Algorithms in
  Coq*, ARITH 2011, 243–252, [doi:10.1109/ARITH.2011.40](https://doi.org/10.1109/ARITH.2011.40).
  The generic format, its neighbours `succ` and `pred`, and `ulp`, which FloatLib follows.
-/

@[expose] public noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq

namespace NavierStokes.Precision

variable {β : Numerics.Radix} {fexp : ℤ → ℤ} [ValidExp fexp] {p : ℤ}

/-! ### The gap between two numbers of a format with at most `p` digits -/

/-- `β^(-p) ≤ 1` for `p ≥ 0`. -/
private theorem bpow_neg_le_one (β : Numerics.Radix) (hp : 0 ≤ p) : bpow β (-p) ≤ 1 := by
  have h : bpow β (-p) ≤ bpow β 0 := (bpow_le_bpow_iff β _ _).2 (by omega)
  simpa [bpow] using h

/-- In a format with at most `p` digits (`e - p ≤ fexp e` for every `e`), `β^(-p) |x| < ulp x`
for every `x ≠ 0`.

Why it matters: it compares the relative threshold `β^(-p) |x|` with the unit in the last place,
the spacing of the format at `x`. Proof idea: with `e` the magnitude of `x`, `|x| < β^e` and
`ulp x = β^(fexp e) ≥ β^(e - p)`. -/
theorem rel_lt_ulp (hfexp : ∀ e, e - p ≤ fexp e) {x : ℝ} (hx : x ≠ 0) :
    bpow β (-p) * |x| < ulp β fexp x := by
  rw [ulp.of_ne_zero β fexp x hx]
  have h1 := abs_lt_bpow_magnitude β x
  have h2 : bpow β (magnitude β x - p) ≤ bpow β (cexp β fexp x) :=
    (bpow_le_bpow_iff β _ _).2 (hfexp _)
  have h3 : bpow β (magnitude β x - p) = bpow β (-p) * bpow β (magnitude β x) := by
    rw [← bpow.add_exp]
    congr 1
    ring
  calc
    bpow β (-p) * |x| < bpow β (-p) * bpow β (magnitude β x) :=
      mul_lt_mul_of_pos_left h1 (bpow.pos β _)
    _ = bpow β (magnitude β x - p) := h3.symm
    _ ≤ bpow β (cexp β fexp x) := h2

/-- **The gap above a real number.** In a format with at most `p` digits, FloatLib's successor
satisfies `β^(-p) |x| ≤ succ x - x` for every real `x`. For a nonzero number `x` of the format,
`succ x` is the next larger number of the format.

Why it matters: it is the one-sided form of the gap lemma `rel_le_abs_sub`. Proof idea: for
`x ≥ 0` the successor is `x + ulp x`, and `rel_lt_ulp` applies. For `x < 0` it is minus the
predecessor of `-x`, which lies below `-x` by `ulp (-x)`, or by `β^(fexp (e - 1))` when
`-x = β^(e - 1)` is a power of the radix; both steps are at least `β^(-p) |x|`. -/
theorem rel_le_succ_sub (hfexp : ∀ e, e - p ≤ fexp e) (x : ℝ) :
    bpow β (-p) * |x| ≤ succ (β := β) (fexp := fexp) x - x := by
  rcases le_or_gt 0 x with h0 | h0
  · rw [succ_eq_of_nonneg h0, add_sub_cancel_left]
    rcases eq_or_ne x 0 with rfl | hx
    · simpa using ulp.nonneg β fexp 0
    · exact (rel_lt_ulp hfexp hx).le
  · have hsucc : succ (β := β) (fexp := fexp) x = -predPos (β := β) (fexp := fexp) (-x) := by
      simp [succ, not_le.mpr h0]
    rw [hsucc]
    unfold predPos
    split_ifs with hb
    · have hm : bpow β (magnitude β (-x) - 1 - p) ≤ bpow β (fexp (magnitude β (-x) - 1)) :=
        (bpow_le_bpow_iff β _ _).2 (hfexp _)
      have habs : |x| = bpow β (magnitude β (-x) - 1) := by
        rw [← abs_neg, abs_of_pos (neg_pos.2 h0)]
        exact hb
      have e : bpow β (-p) * |x| = bpow β (magnitude β (-x) - 1 - p) := by
        rw [habs, ← bpow.add_exp]
        congr 1
        ring
      rw [e]
      linarith
    · have h := rel_lt_ulp (β := β) hfexp (neg_ne_zero.2 h0.ne)
      rw [abs_neg] at h
      linarith

/-- **The gap lemma.** In a format with at most `p` digits, two different numbers `F` and `g` of
the format satisfy `β^(-p) |F| ≤ |g - F|`.

Why it matters: the grid of the format is nowhere finer than the fraction `β^(-p)` of the size of
its numbers, which is what the absorption statements of this file use. Proof idea: the successor
of `F` is the least number of the format above `F` (`succ_le_of_lt`) and lies at least
`β^(-p) |F|` above it (`rel_le_succ_sub`); below `F` the same is applied to `-F`. -/
@[answers precision : lemma]
theorem rel_le_abs_sub (hfexp : ∀ e, e - p ≤ fexp e) {F g : ℝ}
    (hF : GenericRepresentable β fexp F) (hg : GenericRepresentable β fexp g) (hne : g ≠ F) :
    bpow β (-p) * |F| ≤ |g - F| := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := succ_le_of_lt (genericRepresentable_neg F hF) (genericRepresentable_neg g hg)
      (neg_lt_neg hlt)
    have h2 := rel_le_succ_sub (β := β) hfexp (-F)
    rw [abs_neg] at h2
    rw [abs_of_neg (sub_neg.2 hlt)]
    linarith
  · have h1 := succ_le_of_lt hF hg hgt
    have h2 := rel_le_succ_sub (β := β) hfexp F
    rw [abs_of_pos (sub_pos.2 hgt)]
    linarith

/-! ### Relative absorption -/

/-- **Relative absorption.** In a format with at most `p` digits, for every radix and every
round-to-nearest rule: if `F` is a number of the format and `|y - F| < (β^(-p) / 2) |F|`, then `y`
rounds to `F`.

Why it matters: every absorption statement of this file rests on this one. Its conclusion is an
equality because `F` is a number of the format. Proof idea: a nearest rule returns a number of the
format that is at least as close to `y` as `F` is; if it were not `F`, the gap lemma and the
triangle inequality would put it farther from `y` than `F`. -/
@[answers precision : lemma]
theorem round_eq_of_rel_lt (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {F y : ℝ} (hF : GenericRepresentable β fexp F) (hy : |y - F| < bpow β (-p) / 2 * |F|) :
    Flocq.round (β := β) (fexp := fexp) rnd y = F := by
  by_contra hne
  obtain ⟨hr, hnear⟩ := round_toNearest_point (β := β) (fexp := fexp) rnd y
  have hgap := rel_le_abs_sub hfexp hF hr hne
  have hn := hnear F hF
  rw [abs_sub_comm F y] at hn
  have htri : |Flocq.round (β := β) (fexp := fexp) rnd y - F| ≤
      |Flocq.round (β := β) (fexp := fexp) rnd y - y| + |y - F| := abs_sub_le _ _ _
  have e : bpow β (-p) / 2 * |F| = bpow β (-p) * |F| / 2 := by ring
  rw [e] at hy
  linarith

/-- `t ↦ t + c |t|` and `t ↦ t - c |t|` are monotone for `0 ≤ c ≤ 1`. -/
private theorem add_mul_abs_mono {c s t : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hst : s ≤ t) :
    s + c * |s| ≤ t + c * |t| ∧ s - c * |s| ≤ t - c * |t| := by
  have hts : |t - s| = t - s := abs_of_nonneg (sub_nonneg.2 hst)
  have h1 : |s| - |t| ≤ t - s := by
    have h := abs_sub_abs_le_abs_sub s t
    rwa [abs_sub_comm s t, hts] at h
  have h2 : |t| - |s| ≤ t - s := by
    have h := abs_sub_abs_le_abs_sub t s
    rwa [hts] at h
  have h3 : c * (|s| - |t|) ≤ 1 * (t - s) :=
    (mul_le_mul_of_nonneg_left h1 hc0).trans
      (mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 hst))
  have h4 : c * (|t| - |s|) ≤ 1 * (t - s) :=
    (mul_le_mul_of_nonneg_left h2 hc0).trans
      (mul_le_mul_of_nonneg_right hc1 (sub_nonneg.2 hst))
  rw [mul_sub] at h3 h4
  constructor <;> linarith

/-- **A relatively small term does not move a sum past a number of the format.** In a format with
at most `p ≥ 0` digits, for every radix and every round-to-nearest rule: if `F₁ ≤ b ≤ F₂`, where
`F₁` and `F₂` are numbers of the format, and `|w| < (β^(-p) / 2) |b|`, then `b + w` rounds to a
number in `[F₁, F₂]`.

Why it matters: it is the general form of `round_add_mem_Icc_round`; the two numbers of the
format need not be the neighbours of `b`. Proof idea: if the sum stays in `[F₁, F₂]`, rounding is
monotone and fixes `F₁` and `F₂`. If the sum passes `F₂` (or `F₁`), it is within
`(β^(-p) / 2) |F₂|` of it, because `t ↦ t + c |t|` is monotone for `0 ≤ c ≤ 1`, and
`round_eq_of_rel_lt` rounds it back. -/
theorem round_add_mem_Icc (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {F₁ F₂ b w : ℝ} (h₁ : GenericRepresentable β fexp F₁)
    (h₂ : GenericRepresentable β fexp F₂) (h₁b : F₁ ≤ b) (hb₂ : b ≤ F₂)
    (hw : |w| < bpow β (-p) / 2 * |b|) :
    Flocq.round (β := β) (fexp := fexp) rnd (b + w) ∈ Set.Icc F₁ F₂ := by
  have hc0 : 0 ≤ bpow β (-p) / 2 := by
    have := bpow.nonneg β (-p)
    linarith
  have hc1 : bpow β (-p) / 2 ≤ 1 := by
    have := bpow_neg_le_one β hp
    linarith
  obtain ⟨hwl, hwu⟩ := abs_lt.1 hw
  constructor
  · rcases le_or_gt F₁ (b + w) with h | h
    · exact generic_le_round rnd h₁ h
    · have hm := (add_mul_abs_mono hc0 hc1 h₁b).2
      have hlt : |b + w - F₁| < bpow β (-p) / 2 * |F₁| := by
        rw [abs_of_neg (sub_neg.2 h)]
        linarith
      exact (round_eq_of_rel_lt hfexp rnd h₁ hlt).ge
  · rcases le_or_gt (b + w) F₂ with h | h
    · exact round_le_generic rnd h₂ h
    · have hm := (add_mul_abs_mono hc0 hc1 hb₂).1
      have hlt : |b + w - F₂| < bpow β (-p) / 2 * |F₂| := by
        rw [abs_of_pos (sub_pos.2 h)]
        linarith
      exact (round_eq_of_rel_lt hfexp rnd h₂ hlt).le

/-- **A relatively small term next to a number of the format is absorbed.** In a format with at
most `p` digits, for every radix and every round-to-nearest rule: if `b` is a number of the format
and `|w| < (β^(-p) / 2) |b|`, then `b + w` rounds to `b`.

Why it matters: next to a number of the format the stored sum is exactly that number; this is the
third field of `Absorbed`. Proof idea: `round_eq_of_rel_lt` at `y = b + w`. -/
theorem round_add_eq (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ) [ValidRndToNearest rnd]
    {b w : ℝ} (hb : GenericRepresentable β fexp b) (hw : |w| < bpow β (-p) / 2 * |b|) :
    Flocq.round (β := β) (fexp := fexp) rnd (b + w) = b :=
  round_eq_of_rel_lt hfexp rnd hb (by rwa [add_sub_cancel_left])

/-- **A relatively small term stays between the two roundings of `b`.** In a format with at most
`p ≥ 0` digits, for every radix, every round-to-nearest rule and every real `b`: if
`|w| < (β^(-p) / 2) |b|`, then `b + w` rounds to a number between the downward and the upward
rounding of `b`; these coincide when `b` is a number of the format.

Why it matters: this replaces the false statement that `b + w` and `b` always round to the same
number. Proof idea: `round_add_mem_Icc` at the two roundings of `b`; if the sum passes one of them,
it is still relatively close to it and is rounded back to it. -/
@[answers precision : lemma]
theorem round_add_mem_Icc_round (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {b w : ℝ} (hw : |w| < bpow β (-p) / 2 * |b|) :
    Flocq.round (β := β) (fexp := fexp) rnd (b + w) ∈
      Set.Icc (Flocq.round (β := β) (fexp := fexp) floorRound b)
        (Flocq.round (β := β) (fexp := fexp) ceilRound b) :=
  round_add_mem_Icc hp hfexp rnd (genericRepresentable_round floorRound b)
    (genericRepresentable_round ceilRound b) (round_floor_le b) (le_round_ceil b) hw

/-- `b` rounded up is at most one unit in the last place of `b` above `b` rounded down. -/
theorem round_ceil_sub_round_floor_le (b : ℝ) :
    Flocq.round (β := β) (fexp := fexp) ceilRound b -
      Flocq.round (β := β) (fexp := fexp) floorRound b ≤ ulp β fexp b := by
  by_cases hb : GenericRepresentable β fexp b
  · rw [round_preserves_generic ceilRound b hb, round_preserves_generic floorRound b hb, sub_self]
    exact ulp.nonneg β fexp b
  · rw [round_ceil_eq_floor_add_ulp hb, add_sub_cancel_left]

/-- **The stored sum is the stored first term up to one unit in the last place.** In a format
with at most `p ≥ 0` digits, for every radix, every round-to-nearest rule `rnd`, every monotone
rule `rnd'` that fixes the integers and every real `b`: if `|w| < (β^(-p) / 2) |b|`, then
`|round (b + w) - round' b| ≤ ulp b`.

Why it matters: a relatively small term changes a stored value by at most one unit in the last
place, whatever rule stored the first term. Proof idea: both values lie between the downward and the
upward rounding of `b`, which are at most `ulp b` apart. -/
@[answers precision : lemma]
theorem abs_round_add_sub_round_le (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (rnd' : ℝ → ℤ) [ValidRnd rnd'] {b w : ℝ}
    (hw : |w| < bpow β (-p) / 2 * |b|) :
    |Flocq.round (β := β) (fexp := fexp) rnd (b + w) -
      Flocq.round (β := β) (fexp := fexp) rnd' b| ≤ ulp β fexp b := by
  obtain ⟨h1, h2⟩ := round_add_mem_Icc_round (β := β) (fexp := fexp) hp hfexp rnd hw
  have h3 := round_floor_le_round (β := β) (fexp := fexp) rnd' b
  have h4 := round_le_ceil (β := β) (fexp := fexp) rnd' b
  have h5 := round_ceil_sub_round_floor_le (β := β) (fexp := fexp) b
  rw [abs_le]
  constructor <;> linarith

/-- **Below half a unit in the last place.** In a format with at most `p` digits, a term with
`|w| < (β^(-p) / 2) |b|` satisfies `|w| < ulp b / 2`.

Why it matters: it states the smallness of the term in the unit of the format at `b`; this is the
fourth field of `Absorbed`. Proof idea: the hypothesis forces `b ≠ 0`, and `rel_lt_ulp` gives
`β^(-p) |b| < ulp b`. -/
theorem abs_lt_half_ulp (hfexp : ∀ e, e - p ≤ fexp e) {b w : ℝ}
    (hw : |w| < bpow β (-p) / 2 * |b|) : |w| < ulp β fexp b / 2 := by
  have hb : b ≠ 0 := by
    rintro rfl
    rw [abs_zero, mul_zero] at hw
    exact absurd hw (not_lt.2 (abs_nonneg w))
  have h := rel_lt_ulp (β := β) hfexp hb
  have e : bpow β (-p) / 2 * |b| = bpow β (-p) * |b| / 2 := by ring
  rw [e] at hw
  linarith

/-- If `|w| ≤ R |b|` with `R < β^(-p) / 2` and `b ≠ 0`, then `|w| < (β^(-p) / 2) |b|`.

Why it matters: the statements about the construction give a bound `|w| ≤ R |b|` with a ratio `R`;
this turns it into the strict hypothesis of the theorems above. Proof idea:
`R |b| < (β^(-p) / 2) |b|` because `|b| > 0`. -/
theorem rel_lt_of_le {R b w : ℝ} (hR : R < bpow β (-p) / 2) (hb : b ≠ 0) (hw : |w| ≤ R * |b|) :
    |w| < bpow β (-p) / 2 * |b| :=
  hw.trans_lt (mul_lt_mul_of_pos_right hR (abs_pos.2 hb))

/-! ### A term that is not absorbed, with unbounded exponents -/

/-- In the unbounded-exponent format with `p ≥ 1` digits, the successor of `x ≠ 0` is at most
`β^(1-p) |x|` above `x`.

Why it matters: with unbounded exponents the gap above `x` is also bounded from above relative to
`|x|`; `round_add_ne_flx` uses this. Proof idea: for `x > 0` the gap is `ulp x`, which is at most
`β^(1-p) |x|` (`ulp_div_abs_le_flx`); for `x < 0` it is at most `ulp (-x)`. -/
theorem succ_sub_le_flx (hp : 0 < p) {x : ℝ} (hx : x ≠ 0) :
    @succ β (flxExp p) (validExp_flx p hp) x - x ≤ bpow β (1 - p) * |x| := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  have hulp : ∀ y : ℝ, y ≠ 0 → ulp β (flxExp p) y ≤ bpow β (1 - p) * |y| := fun y hy ↦
    (div_le_iff₀ (abs_pos.2 hy)).1 (ulp_div_abs_le_flx p hp y hy)
  rcases le_or_gt 0 x with h0 | h0
  · rw [succ_eq_of_nonneg h0, add_sub_cancel_left]
    exact hulp x hx
  · have hsucc : succ (β := β) (fexp := flxExp p) x =
        -predPos (β := β) (fexp := flxExp p) (-x) := by
      simp [succ, not_le.mpr h0]
    rw [hsucc]
    have hu := hulp (-x) (neg_ne_zero.2 hx)
    rw [abs_neg] at hu
    unfold predPos
    split_ifs with hb
    · have hm : bpow β (flxExp p (magnitude β (-x) - 1)) ≤ ulp β (flxExp p) (-x) := by
        rw [ulp.of_ne_zero β (flxExp p) (-x) (neg_ne_zero.2 hx)]
        refine (bpow_le_bpow_iff β _ _).2 ?_
        simp only [cexp, flxExp]
        omega
      linarith
    · linarith

/-- **A term that is not absorbed.** In the unbounded-exponent format with `p ≥ 1` digits, for
every radix and every monotone rounding rule that fixes the integers: if `b ≠ 0` is a number of
the format and `β^(1-p) |b| ≤ |w|`, then `b + w` rounds to a number different from `b`.

Why it matters: it shows that the threshold of `round_add_eq` is sharp up to the factor `2 β`. Proof
idea: the next number of the format above `b` is at most `β^(1-p) |b|` away (`succ_sub_le_flx`), and
rounding is monotone. -/
@[answers precision : family]
theorem round_add_ne_flx (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRnd rnd] {b w : ℝ}
    (hb : @GenericRepresentable β (flxExp p) (validExp_flx p hp) b) (hb0 : b ≠ 0)
    (hw : bpow β (1 - p) * |b| ≤ |w|) :
    @Flocq.round β (flxExp p) (validExp_flx p hp) rnd (b + w) ≠ b := by
  let : ValidExp (flxExp p) := validExp_flx p hp
  rcases le_or_gt 0 w with h0 | h0
  · rw [abs_of_nonneg h0] at hw
    have h1 := succ_sub_le_flx (β := β) hp hb0
    have h2 : succ (β := β) (fexp := flxExp p) b ≤
        Flocq.round (β := β) (fexp := flxExp p) rnd (b + w) :=
      generic_le_round rnd (genericRepresentable_succ hb) (by linarith)
    have h3 := lt_succ (β := β) (fexp := flxExp p) hb0
    exact (h3.trans_le h2).ne'
  · rw [abs_of_neg h0] at hw
    have h1 := succ_sub_le_flx (β := β) hp (neg_ne_zero.2 hb0)
    rw [abs_neg] at h1
    have h2 : Flocq.round (β := β) (fexp := flxExp p) rnd (b + w) ≤
        pred (β := β) (fexp := flxExp p) b :=
      round_le_generic rnd (genericRepresentable_pred hb) (by
        change b + w ≤ -succ (β := β) (fexp := flxExp p) (-b)
        linarith)
    have h3 := pred_lt (β := β) (fexp := flxExp p) hb0
    exact (h2.trans_lt h3).ne

end NavierStokes.Precision
