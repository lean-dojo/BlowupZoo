/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
import NavierStokes.Experiments.Orders
import NavierStokes.Precision.Absorbed
import Questions.NavierStokes

/-!
# A demo: one ripple next to the reference value one

## Motivation

Question `precision` (Hou's sixth question) and the thought experiment `precision` ask what a
floating-point format keeps of the forced Navier–Stokes blowup. Of the three walls of a format, the
precision (the main result of this folder: `WaveSize.IsWaveBound`, `Law`, `Stored`), the exponent
range (`Exponent`) and the resolution of a grid (`Aliasing`, `Resolution`), this file illustrates
the first with one explicit number. It answers one question: what does one rounding do to a
reference value plus one ripple, with every number checked by the kernel?

We choose the comparison monomial `ε^(1/2) S^(1/4)` with prefactor one. The model replaces
`√ε ≤ 1/(n⁴ - 1)` and `n ≥ n₀` by equalities. This choice is not a proved value or upper bound for
the wave velocity of the construction.

## The idea

The reference value is the real number `1`. No point and no normalization of the constructed flow is
selected. In the picture of the site it stands for a value of the base flow of order one (a vortex
value). The *ripple* is the model number

`ripple = (n₀⁴ - 1)⁻¹ n₀^(1/2)` with `n₀ = 5708 · 10⁶⁶`.

It is the comparison monomial `ε^(1/2) S^(1/4)` of `NavierStokes.Experiments.Orders` with the two
one-sided bounds of the library taken as equalities: `√ε ≤ 1 / (n⁴ - 1)` at a pulse band `n`
(`FirstBand.sqrt_epsilon_mul_le`), and `n ≥ n₀` for every pulse band of the selected construction
(`Orders.selected_band_ge`). Formally, `ripple = Orders.bound (1/2) (1/4) Orders.firstBand`.

The ripple lies between `2⁻⁸¹²` and `2⁻⁸¹¹`: after squaring, the two inequalities compare natural
numbers of more than 1,800 binary digits, which the kernel evaluates. Next to `1` the numbers of a
format with `p` binary digits are `2^(1-p)` apart above `1` and `2^(-p)` apart below `1`. So
rounding to nearest sends a sum `1 + w` with `|w| ≤ ripple` back to `1` in every binary interchange
format with at most `810` digits, it sends `1 + ripple` to `1` exactly when `p ≤ 811` (unbounded
exponents), and from `813` digits on every monotone rounding of `1 + ripple` is above `1`.

## Main results

The scope words mean: "one example", the one number `ripple`, or one named format; "family",
every binary interchange format descriptor `fmt` of FloatLib with at most `810` digits;
"construction", every band from the band threshold of the selected construction on, for every `B`
and `N0`.

* **definition** `ripple`: the model number above. `ripple_eq`: `ripple = (n₀⁴ - 1)⁻¹ √n₀`.
* **one example** `ripple_mem`: `2⁻⁸¹² < ripple < 2⁻⁸¹¹`. The two inequalities are reduced to the
  inequalities `(n₀⁴ - 1)² < (2⁸¹²)² n₀` and `(2⁸¹¹)² n₀ < (n₀⁴ - 1)²` between natural numbers,
  which the kernel evaluates.
* **one example** `lost_iff`: in radix `2` with `p ≥ 1` digits and unbounded exponents (Flocq's
  FLX), for every round-to-nearest rule, `round (1 + ripple) = 1` if and only if `p ≤ 811`.
* **one example** `kept`: in radix `2` with `p ≥ 813` digits and unbounded exponents, for every
  monotone rounding rule that fixes the integers, `1 + 2^(1-p) ≤ round (1 + ripple)`. So the
  stored value is not the reference value `1`.
* **family** `lost_of_abs_le`, `lost`: in the grid of every `fmt` with `fmt.fracWidth + 2 ≤ 811`
  (at most `810` digits; gradual underflow, no largest number), for every round-to-nearest rule,
  `round (1 + w) = 1` for every real `w` with `|w| ≤ ripple`; in particular
  `round (1 + c · ripple) = 1` for every real `c` with `|c| ≤ 1`.
* **one example** `lost_bf16`, `lost_fp16`, `lost_fp32`, `lost_fp64`, `lost_fp128`: the named
  formats, with `8`, `11`, `24`, `53` and `113` digits.
* **construction** `order_le_ripple`: at every band `n` from the band threshold of the selected
  construction on, `ε^(1/2) S^(1/4) ≤ ripple`.
* **construction** `order_lost`: at every such band, `round (1 + c · ε^(1/2) S^(1/4)) = 1` for
  every `|c| ≤ 1`, in the grid of every `fmt` with `fmt.fracWidth + 2 ≤ 811` and for every
  round-to-nearest rule.

## Relations

* `lost_iff` is `Margins.round_one_add_eq_iff_le` at `k = 811` with the two bounds of `ripple_mem`.
  `kept` is `Rounding.le_round_flx_one_add` with the lower bound of `ripple_mem`.
* `lost_of_abs_le` is `absorbed_binary` at `b = 1` and `R = ripple`, followed by
  `Absorbed.eq_of_generic`; that `1` is a number of the grid of `fmt` is a private lemma over
  `Model.roundAt_one`. It needs `fmt.fracWidth + 2 ≤ 811` (at most `810` digits), one digit less
  than `lost_iff`, because below `1` the spacing of the format is half the spacing above `1`. `lost`
  is the case `w = c · ripple` of `lost_of_abs_le`, and `lost_bf16`, `lost_fp16`, `lost_fp32`,
  `lost_fp64`, `lost_fp128` are instances of `lost`.
* `order_le_ripple` is `Orders.order_le` followed by `Orders.bound_anti` and
  `Orders.selected_band_ge`. `order_lost` is `lost_of_abs_le` applied to the bound of
  `order_le_ripple`.
* The proved wave bound. `WaveSize.waveRatio_eq_order` (in `NavierStokes/Precision/Law.lean`) says
  that for `n ≥ 1` the envelope of `WaveSize.IsWaveBound` is
  `waveRatio h K d n = K * Orders.order (1/2) d h n`, with a natural number `d`. The ripple is the
  bound `Orders.bound` of the monomial with `K = 1` and the exponent `1/4`, at `n = n₀`. The
  exponent `1/4` of the model is not an instance of the natural-number degree `d` of
  `WaveSize.IsWaveBound`, so no theorem of the module `Law` applies to `ripple`.
* The monomial with unbounded exponents. `Orders.selected_wave_lost_of_nonneg` gives
  `round (1 + c · ε^(1/2) S^(1/4)) = 1` for `0 ≤ c ≤ 1` and `p ≤ 811` at every pulse band. The
  direction "lost for `p ≤ 811`" of `lost_iff` is the same statement for the model number, which is
  at least the monomial (`order_le_ripple`). Neither is derived from the other here: `lost_iff` is
  about the number `ripple` alone, and the statement for the monomial uses `Orders.order_le`,
  `Orders.bound_anti` and the lower bound of the pulse bands, as `order_le_ripple` does.
  `Orders.selected_wave_lost` (`|c| ≤ 1`, `p ≤ 810`) is the companion of `order_lost` for unbounded
  exponents.

## What stays open

The demo is an illustration with certified arithmetic. It is not a statement about the stored
velocity of the flow.

The ripple is a model number. The library bounds the stage-zero seed oscillation of the construction
by `K ε^(1/2) (max 1 S)^d` times the azimuthal component of the base velocity, with a constant `K`
and a power `d` that are not computed (`WaveSize.IsWaveBound` and `WaveSize.exists_isWaveBound` in
`NavierStokes/Precision/Law.lean`, from the bound of `NavierStokes/Precision/WaveSize.lean`); the
ripple has the constant one and the power `S^(1/4)`. The first pulse band and the exponent `h` are
known from one side only: `n₀` is a lower bound for the pulse bands, `h ≤ 1/1000`, and
`√ε ≤ 1 / (n⁴ - 1)` is an inequality. So `order_le_ripple` is an upper bound for the monomial, and
only statements of absorption transfer to the monomial at a pulse band: `lost_of_abs_le` gives
`order_lost`, and the direction "lost for `p ≤ 811`" of `lost_iff` holds for the monomial by
`Orders.selected_wave_lost_of_nonneg`. The direction "not lost for `p ≥ 812`" of `lost_iff` and the
statement `kept` are about the model number alone: the monomial at a pulse band is only known to be
at most the ripple, and no explicit precision is proved to keep it (`Orders.exists_kept` gives the
existence of one).

`kept` says that the rounded sum exceeds `1` by at least one unit in the last place; it does not say
that the ripple is carried to any relative accuracy. Every statement is about one rounding of one
exact real number in the rounding model of FloatLib, with no overflow.

## References

* OpenAI, *Finite time blowup for Navier–Stokes*,
  [PDF](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf).
  Section 6.1: the band scales and `ε = Q^h` (6.1). Section 7.3: the wave amplitude (7.29).
* IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*: the binary interchange
  formats.
-/

noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq
open FloatLib.Floats.Formats.BinaryInterchange
open NavierStokes.Experiments

namespace NavierStokes.Precision.Demo

/-! ### The ripple -/

/-- The demo ripple `(n₀⁴ - 1)⁻¹ n₀^(1/2)` with `n₀ = 5708 · 10⁶⁶`: the comparison formula
`Orders.bound (1/2) (1/4)` of the monomial `ε^(1/2) S^(1/4)`, at the lower bound `n₀` of the pulse
bands. It is a model number, not a value of the flow. -/
def ripple : ℝ := Orders.bound (1 / 2) (1 / 4) Orders.firstBand

/-- For `A > 0` and `c > 0`: `c² x < A²` gives `A⁻¹ √x < c⁻¹`. -/
private theorem inv_mul_sqrt_lt {A x c : ℝ} (hA : 0 < A) (hc : 0 < c) (h : c ^ 2 * x < A ^ 2) :
    A⁻¹ * Real.sqrt x < c⁻¹ := by
  have hs : Real.sqrt x < A * c⁻¹ := by
    rw [Real.sqrt_lt' (mul_pos hA (inv_pos.2 hc)), mul_pow, inv_pow, ← div_eq_mul_inv,
      lt_div_iff₀ (pow_pos hc 2)]
    exact (mul_comm _ _).trans_lt h
  calc
    A⁻¹ * Real.sqrt x < A⁻¹ * (A * c⁻¹) := mul_lt_mul_of_pos_left hs (inv_pos.2 hA)
    _ = c⁻¹ := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- For `A > 0` and `c > 0`: `A² < c² x` gives `c⁻¹ < A⁻¹ √x`. -/
private theorem lt_inv_mul_sqrt {A x c : ℝ} (hA : 0 < A) (hc : 0 < c) (h : A ^ 2 < c ^ 2 * x) :
    c⁻¹ < A⁻¹ * Real.sqrt x := by
  have hs : A * c⁻¹ < Real.sqrt x := by
    rw [Real.lt_sqrt (mul_pos hA (inv_pos.2 hc)).le, mul_pow, inv_pow, ← div_eq_mul_inv,
      div_lt_iff₀ (pow_pos hc 2)]
    exact h.trans_eq (mul_comm _ _)
  calc
    c⁻¹ = A⁻¹ * (A * c⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]
    _ < A⁻¹ * Real.sqrt x := mul_lt_mul_of_pos_left hs (inv_pos.2 hA)

/-- `ripple = (n₀⁴ - 1)⁻¹ √n₀` with `n₀ = 5708 · 10⁶⁶`. Why it matters: this closed form is what the
size estimate `ripple_mem` compares with powers of two. Proof: the exponents `-(2 · 1/2)` and
`2 · 1/4` of `Orders.bound` are `-1` and `1/2`. -/
theorem ripple_eq :
    ripple = ((Orders.firstBand : ℝ) ^ 4 - 1)⁻¹ * Real.sqrt (Orders.firstBand : ℝ) := by
  unfold ripple Orders.bound
  rw [show -(2 * (1 / 2 : ℝ)) = -1 by norm_num, show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num,
    Real.rpow_neg_one, ← Real.sqrt_eq_rpow]

/-- **The size of the ripple.** `2⁻⁸¹² < ripple < 2⁻⁸¹¹`. Why it matters: next to `1`, half a grid
step of a format with `p` binary digits is `2^(-p)` above `1` and `2^(-p-1)` below `1`, so these two
bounds decide every rounding statement of this file. Proof: with `n₀ = 5708 · 10⁶⁶`, clearing the
inverse and squaring turns the two inequalities into `(n₀⁴ - 1)² < (2⁸¹²)² n₀` and
`(2⁸¹¹)² n₀ < (n₀⁴ - 1)²` between natural numbers, which the kernel evaluates. -/
@[answers precision : example]
theorem ripple_mem : ripple ∈ Set.Ioo ((2 : ℝ) ^ (-812 : ℤ)) ((2 : ℝ) ^ (-811 : ℤ)) := by
  -- The two inequalities between natural numbers, evaluated by the kernel.
  have hlo : (Orders.firstBand ^ 4 - 1) ^ 2 < (2 ^ 812) ^ 2 * Orders.firstBand := by
    decide +kernel
  have hhi : (2 ^ 811) ^ 2 * Orders.firstBand < (Orders.firstBand ^ 4 - 1) ^ 2 := by
    decide +kernel
  -- The cast of `n₀⁴ - 1` to the real numbers, and its positivity.
  have hpos : 0 < Orders.firstBand ^ 4 := by unfold Orders.firstBand; positivity
  have hcast : ((Orders.firstBand ^ 4 - 1 : ℕ) : ℝ) = (Orders.firstBand : ℝ) ^ 4 - 1 := by
    rw [Nat.cast_pred hpos, Nat.cast_pow]
  have h1 : (1 : ℝ) < (Orders.firstBand : ℝ) := by norm_num [Orders.firstBand]
  have hA : (0 : ℝ) < (Orders.firstBand : ℝ) ^ 4 - 1 := sub_pos.2 (one_lt_pow₀ h1 (by norm_num))
  have h2 : (0 : ℝ) < 2 := by norm_num
  -- Write `ripple = (n₀⁴ - 1)⁻¹ √n₀` and `2^(-k) = (2^k)⁻¹`.
  rw [Set.mem_Ioo, ripple_eq, zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  constructor
  · -- `(2⁸¹²)⁻¹ < (n₀⁴ - 1)⁻¹ √n₀` follows from `(n₀⁴ - 1)² < (2⁸¹²)² n₀`.
    refine lt_inv_mul_sqrt hA (pow_pos h2 812) ?_
    rw [← hcast]
    exact_mod_cast hlo
  · -- `(n₀⁴ - 1)⁻¹ √n₀ < (2⁸¹¹)⁻¹` follows from `(2⁸¹¹)² n₀ < (n₀⁴ - 1)²`.
    refine inv_mul_sqrt_lt hA (pow_pos h2 811) ?_
    rw [← hcast]
    exact_mod_cast hhi

/-- The ripple is positive. -/
theorem ripple_pos : 0 < ripple :=
  lt_trans (zpow_pos (by norm_num : (0 : ℝ) < 2) _) ripple_mem.1

/-! ### Unbounded exponents: the exact threshold -/

/-- **The ripple next to one, the exact threshold.** In radix `2` with `p ≥ 1` digits and unbounded
exponents, for every round-to-nearest rule: `1 + ripple` rounds to `1` if and only if `p ≤ 811`. In
particular, for `p ≥ 812` the rounded sum is not `1`. Why it matters: it is the exact number of
digits from which one rounding distinguishes `1 + ripple` from `1`. Proof: half the grid step
above `1` is `2^(-p)` and the ripple lies strictly between `2⁻⁸¹²` and `2⁻⁸¹¹`; this is
`Margins.round_one_add_eq_iff_le` with `k = 811`. -/
@[answers precision : example]
theorem lost_iff (p : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] :
    @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (1 + ripple) = 1 ↔
      p ≤ 811 := by
  have h := Margins.round_one_add_eq_iff_le p hp rnd (x := ripple) (k := 811) ripple_mem.1
    ripple_mem.2
  exact_mod_cast h

/-- **The ripple changes the sum from 813 digits on.** In radix `2` with `p ≥ 813` digits and
unbounded exponents, for every monotone rounding rule that fixes the integers: `1 + ripple` rounds
to at least `1 + 2^(1-p)`, a number of the format above `1`. So the stored value differs from the
reference value `1`. Why it matters: it holds for the directed rounding rules too, not only for
rounding to nearest. Proof: for `p ≥ 813` the grid step `2^(1-p)` above `1` is at most
`2⁻⁸¹² < ripple`, so `1 + 2^(1-p)` is a number of the format that is at most `1 + ripple`
(`Rounding.le_round_flx_one_add`). -/
@[answers precision : example]
theorem kept (p : ℤ) (hp : 0 < p) (hp813 : 813 ≤ p) (rnd : ℝ → ℤ) [ValidRnd rnd] :
    1 + (2 : ℝ) ^ (1 - p) ≤
      @Flocq.round Numerics.binaryRadix (flxExp p) (validExp_flx p hp) rnd (1 + ripple) := by
  rw [← bpow_binaryRadix]
  refine Rounding.le_round_flx_one_add p hp rnd ?_
  rw [bpow_binaryRadix]
  exact (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans ripple_mem.1.le

/-! ### The binary interchange formats -/

/-- The number `1` is a number of the grid of every binary interchange format descriptor. Why it
matters: `1` is the reference value of the demo, and `Absorbed.eq_of_generic` needs it to be a
number of the format. Proof: every rounding direction fixes `1` (`Model.roundAt_one`), and a rounded
value is a number of the grid. -/
private theorem genericRepresentable_one (fmt : FloatFormat) :
    GenericRepresentable Numerics.binaryRadix (Model.fexpOf fmt) 1 := by
  have h := Model.roundAt_one fmt
  rw [Model.roundAt_eq_round] at h
  rw [← h]
  exact genericRepresentable_round _ 1

/-- **A term of the size of the ripple is lost next to one.** In the grid of every binary
interchange format descriptor `fmt` with `fmt.fracWidth + 2 ≤ 811` (precision
`fmt.fracWidth + 1 ≤ 810`, gradual underflow, no largest number), for every round-to-nearest rule:
`1 + w` rounds to `1` for every real `w` with `|w| ≤ ripple`. Why it matters: the hypothesis is a
bound for `|w|`, so the statement transfers to every quantity that is at most the ripple
(`order_lost`). Proof: the ripple is below `2^(-(fmt.fracWidth + 2))`, half the grid step below `1`,
so `absorbed_binary` applies with `b = 1`, and `1` is a number of the grid
(`Absorbed.eq_of_generic`). -/
@[answers precision : family]
theorem lost_of_abs_le (fmt : FloatFormat) (hfmt : fmt.fracWidth + 2 ≤ 811) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {w : ℝ} (hw : |w| ≤ ripple) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd (1 + w) = 1 := by
  have hR : ripple < (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2)) :=
    ripple_mem.2.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  exact (absorbed_binary fmt rnd (b := 1) (w := w) hR (by rwa [abs_one, mul_one])).eq_of_generic
    (genericRepresentable_one fmt)

/-- **The ripple is lost next to one.** In the grid of every binary interchange format descriptor
`fmt` with `fmt.fracWidth + 2 ≤ 811`, for every round-to-nearest rule: `1 + c · ripple` rounds to
`1` for every real `c` with `|c| ≤ 1`. Why it matters: this is the statement of the demo for the
named formats, with both signs of the ripple. Proof: `|c · ripple| ≤ ripple`, then `lost_of_abs_le`.
-/
theorem lost (fmt : FloatFormat) (hfmt : fmt.fracWidth + 2 ≤ 811) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd (1 + c * ripple) =
      1 := by
  refine lost_of_abs_le fmt hfmt rnd ?_
  rw [abs_mul, abs_of_pos ripple_pos]
  exact mul_le_of_le_one_left ripple_pos.le hc

/-- bfloat16 (8 digits): `1 + c · ripple` rounds to `1` for every real `c` with `|c| ≤ 1` and
every round-to-nearest rule. The instance of `lost` at the descriptor of bfloat16, a format in
use; the kernel checks `fmt.fracWidth + 2 ≤ 811`. -/
theorem lost_bf16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.bfloat16) rnd
      (1 + c * ripple) = 1 :=
  lost _ (by decide +kernel) rnd hc

/-- binary16 (11 digits): `1 + c · ripple` rounds to `1` for every real `c` with `|c| ≤ 1` and
every round-to-nearest rule. The instance of `lost` at the descriptor of binary16, a format in
use; the kernel checks `fmt.fracWidth + 2 ≤ 811`. -/
theorem lost_fp16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary16) rnd
      (1 + c * ripple) = 1 :=
  lost _ (by decide +kernel) rnd hc

/-- binary32 (24 digits): `1 + c · ripple` rounds to `1` for every real `c` with `|c| ≤ 1` and
every round-to-nearest rule. The instance of `lost` at the descriptor of binary32, a format in
use; the kernel checks `fmt.fracWidth + 2 ≤ 811`. -/
theorem lost_fp32 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary32) rnd
      (1 + c * ripple) = 1 :=
  lost _ (by decide +kernel) rnd hc

/-- binary64 (53 digits): `1 + c · ripple` rounds to `1` for every real `c` with `|c| ≤ 1` and
every round-to-nearest rule. The instance of `lost` at the descriptor of binary64, a format in
use; the kernel checks `fmt.fracWidth + 2 ≤ 811`. -/
theorem lost_fp64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary64) rnd
      (1 + c * ripple) = 1 :=
  lost _ (by decide +kernel) rnd hc

/-- binary128 (113 digits): `1 + c · ripple` rounds to `1` for every real `c` with `|c| ≤ 1` and
every round-to-nearest rule. The instance of `lost` at the descriptor of binary128, a format in
use; the kernel checks `fmt.fracWidth + 2 ≤ 811`. -/
theorem lost_fp128 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf FloatFormat.binary128) rnd
      (1 + c * ripple) = 1 :=
  lost _ (by decide +kernel) rnd hc

/-! ### The relation to the construction -/

section Selected

open CorrectionInitialization

/-- **The wave monomial of every pulse band is at most the ripple.** At every band `n` from the band
threshold of the selected construction on, `ε^(1/2) S^(1/4) ≤ ripple`, where `ε = Q^h` and `S = n²`
are the small parameter and the slow scale of band `n`. Why it matters: it is the link between the
demo and the construction, and it goes one way only. Proof: `Orders.order_le` bounds the monomial by
`Orders.bound (1/2) (1/4) n`, which decreases with `n` (`Orders.bound_anti`), and `n ≥ 5708 · 10⁶⁶`
(`Orders.selected_band_ge`). -/
theorem order_le_ripple (B N0 : ℕ) {n : ℕ} (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) :
    Orders.order (1 / 2) (1 / 4) SelectedPrimary.h n ≤ ripple := by
  have h1 : (1 : ℝ) < (Orders.firstBand : ℝ) := by norm_num [Orders.firstBand]
  have hge : (Orders.firstBand : ℝ) ≤ n := Nat.cast_le.2 (Orders.selected_band_ge B N0 hn)
  have ho : Orders.order (1 / 2) (1 / 4) SelectedPrimary.h n ≤ Orders.bound (1 / 2) (1 / 4) n :=
    Orders.order_le ((SelectedPrimary.choice B N0).prepared.large n hn) (by norm_num) _
  exact ho.trans (Orders.bound_anti (by norm_num) (by norm_num) h1 hge)

/-- **The wave monomial of every pulse band is lost next to one.** In the grid of every binary
interchange format descriptor `fmt` with `fmt.fracWidth + 2 ≤ 811`, for every round-to-nearest rule
and every band `n` from the band threshold of the selected construction on:
`1 + c · ε^(1/2) S^(1/4)` rounds to `1` for every real `c` with `|c| ≤ 1`. The statement is about
the monomial with constant one, not about the wave amplitude. Why it matters: it is the part of the
demo that holds at every pulse band. Proof: `|c · ε^(1/2) S^(1/4)| ≤ ripple` by `order_le_ripple`,
then `lost_of_abs_le`. -/
@[answers precision : construction]
theorem order_lost (fmt : FloatFormat) (hfmt : fmt.fracWidth + 2 ≤ 811) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] (B N0 : ℕ) {n : ℕ}
    (hn : (SelectedPrimary.choice B N0).prepared.N ≤ n) {c : ℝ} (hc : |c| ≤ 1) :
    Flocq.round (β := Numerics.binaryRadix) (fexp := Model.fexpOf fmt) rnd
      (1 + c * Orders.order (1 / 2) (1 / 4) SelectedPrimary.h n) = 1 := by
  have h0 := Orders.order_nonneg (1 / 2) (1 / 4) SelectedPrimary.h n
  refine lost_of_abs_le fmt hfmt rnd ?_
  rw [abs_mul, abs_of_nonneg h0]
  exact (mul_le_of_le_one_left h0 hc).trans (order_le_ripple B N0 hn)

end Selected

end NavierStokes.Precision.Demo
