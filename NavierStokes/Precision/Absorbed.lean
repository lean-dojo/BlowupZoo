/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Precision.Relative
public import FloatLib.Floats.Formats.BinaryInterchange.Rounding.Grid
public import FloatLib.Floats.Formats.BinaryInterchange.Format.Catalog
public import FloatLib.Floats.Formats.DecimalInterchange.Transcendentals.Rounding
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Questions.NavierStokes

/-!
# Four rounding guarantees for a relatively small term

## Motivation

Question `precision` (Hou's sixth question; the thought experiment `precision`): how many digits
would a computation need to see the waves beside the vortex? This file answers one part: what
exactly may be said about the stored value of `b + w` when `|w| ≤ R |b|` and `R` is below the
resolution of the format? It is tempting to say that the stored sum is the stored `b`. That fails
in general: `b` and `b + w` can lie on the two sides of a rounding midpoint. This file fixes the
four statements that are true, as one structure `Absorbed`, and proves them for every radix, every
precision and every round-to-nearest rule, with the named formats as instances.

## The idea

`Absorbed β fexp rnd b w` records four bounds of FloatLib's rounding model for the rounding of `b +
w` relative to `b`: the rounded sum lies between the downward and the upward rounding of `b` (which
coincide when `b` is a number of the format); it differs from every stored value of `b` by at most
one unit in the last place of `b`; it is `b` itself when `b` is a number of the format; and when `b
≠ 0`, `|w|` is below half a unit in the last place of `b`. All four follow from the module
`Relative` once `|w| < (β^(-p) / 2) |b|`. The hypothesis `|w| ≤ R |b|` with `R < β^(-p) / 2` gives
that inequality when `b ≠ 0` and forces `w = 0` when `b = 0`. A named format enters only through its
exponent function, which has at most `p` digits for `p` the precision of the format. For a vector
stored coordinate by coordinate, a coordinate of `b` that carries a fixed share of the norm is
absorbed in the same way.

The radix `β`, the precision `p` and the round-to-nearest rule are parameters. The format is any
exponent function with at most `p` digits (`e - p ≤ fexp e`).

## Main results

The scope word "family" below means a family of formats of one radix (the binary interchange
descriptors, the decimal layouts), and "one example" one named format.

* **definition** `Absorbed`: the four bounds above.
* **general lemma** `absorbed_of_ratio`: `|w| ≤ R |b|` and `R < β^(-p) / 2` give
  `Absorbed β fexp rnd b w`, for every radix, every format with at most `p ≥ 0` digits, every
  round-to-nearest rule and all real `b`, `w`.
* **general lemma** `absorbed_flx`, `absorbed_flt`: the same for every radix in the formats with
  `p ≥ 1` digits and unbounded exponents, and with `p ≥ 1` digits and a minimal exponent.
* **family** `absorbed_binary`: every binary interchange format descriptor `fmt` of FloatLib, whose
  precision is `fmt.fracWidth + 1`: the condition is `R < 2^(-(fmt.fracWidth + 2))`.
* **one example** `absorbed_bf16`, `absorbed_fp16`, `absorbed_fp32`, `absorbed_fp64`,
  `absorbed_fp128`: bfloat16, binary16, binary32, binary64 and binary128, with the conditions
  `R < 2⁻⁹`, `2⁻¹²`, `2⁻²⁵`, `2⁻⁵⁴`, `2⁻¹¹⁴`.
* **family** `absorbed_binary_of_le`: every binary descriptor with at most `P` digits, under the
  one condition `R < 2^(-(P + 1))`.
* **family** `absorbed_decimal`: every decimal interchange layout `f` of FloatLib, with
  `f.precision` digits (the grid `DecimalInterchange.Transcendentals.fexpOf f`): the condition is
  `R < 10^(-f.precision) / 2`.
* **one example** `absorbed_decimal64`: decimal64, with the condition `R < 10⁻¹⁶ / 2`.
* **general lemma** `absorbed_coord`: for vectors of a finite coordinate space `EuclideanSpace ℝ ι`,
  stored coordinate by coordinate, with `‖w‖ ≤ R ‖b‖`: a coordinate with `c ‖b‖ ≤ |b i|`, `c > 0`,
  is absorbed when `R < c β^(-p) / 2`.
* **general lemma** `exists_absorbed_coord`: for such vectors and a nonempty `ι` there is a
  coordinate with `‖b‖ ≤ √(card ι) |b i|`, absorbed when `√(card ι) R < β^(-p) / 2`.
* **general lemma** `abs_coord_lt_half_ulp_norm`: for such vectors, when `b ≠ 0` and
  `R < β^(-p) / 2`, every coordinate of `w` is below half a unit in the last place of `‖b‖`.

The thresholds `β^(-p) / 2` are sufficient conditions for these bounds. They are not the unit
roundoff `β^(1-p) / 2` of the format, which is larger by the factor `β`.

## Relations

* Uses the module `Relative`: the four fields are `round_add_mem_Icc_round`,
  `abs_round_add_sub_round_le`, `round_add_eq` and `abs_lt_half_ulp`, with `rel_lt_of_le`.

* Uses FloatLib: `flxExp`, `fltExp`, `BinaryInterchange.Model.fexpOf` (the grid of a binary
  descriptor `fmt` is `fltExp fmt.minSubnormalExponent (fmt.fracWidth + 1)`), the catalogue
  `FloatFormat.bfloat16`, `binary16`, `binary32`, `binary64`, `binary128`,
  `DecimalInterchange.Transcendentals.fexpOf` and `Format.decimal64`. Uses Mathlib:
  `PiLp.norm_apply_le` and `EuclideanSpace.norm_eq`.

* Inside the file every named format is a one-line corollary of `absorbed_binary` or
  `absorbed_decimal`; these are corollaries of `absorbed_of_ratio` through the digit bounds of
  the two grids; `absorbed_flx` and `absorbed_flt` are also corollaries of `absorbed_of_ratio`.
  That the stored sum need not be the stored first term is the theorem
  `NavierStokes.Precision.Relations.round_add_ne_round`.

* Used by `IsWaveBound.absorbed_swirl` (module `Law`: the chart components of the construction), by
  `IsWaveBound.absorbed_azimuthal` and `IsWaveBound.exists_absorbed_cartesian` (module `Stored`: the
  physical fields) and by `Demo.lost_of_abs_le` (the demo number). Besides the tags and the
  module `Relative`, the file imports FloatLib and Mathlib only and is a candidate for FloatLib.

## What stays open

`Absorbed` does not say that `b + w` and `b` round to the same number: they can differ by one unit
in the last place when a midpoint of the format lies between them. A coordinate of `b` that is much
smaller than `‖b‖` is not covered by `absorbed_coord`: there a coordinate of `w` can exceed the
unit in the last place of the coordinate of `b`. The named formats are FloatLib's real grids with
gradual underflow and no largest number; overflow and the encodings are not part of the statements.

## References

* IEEE Std 754-2019, *IEEE Standard for Floating-Point Arithmetic*: the binary and decimal
  interchange formats.
-/

@[expose] public noncomputable section

open FloatLib FloatLib.Floats.Formats FloatLib.Floats.Formats.Flocq

namespace NavierStokes.Precision

variable {β : Numerics.Radix} {fexp : ℤ → ℤ} [ValidExp fexp] {p : ℤ}

/-- `Absorbed` records four bounds on the rounding of `b + w` relative to `b`: with `round` the
rounding of the format by the rule `rnd`, the value `round (b + w)` lies between the downward and
the upward rounding of `b`, it differs from `round' b` by at most one unit in the last place of `b`
for every monotone rule `round'` that fixes the integers, it equals `b` when `b` is a number of
the format, and when `b ≠ 0` the term `w` is below half a unit in the last place of `b`.

Why it matters: these are the four bounds recorded by `Absorbed`. They do not assert that rounding
erases the term. The statement `round (b + w) = round b` is not among them because it can fail
(`NavierStokes.Precision.Relations.round_add_ne_round` is an example). -/
structure Absorbed (β : Numerics.Radix) (fexp : ℤ → ℤ) [ValidExp fexp] (rnd : ℝ → ℤ)
    (b w : ℝ) : Prop where
  /-- The rounded sum lies between the downward and the upward rounding of `b`. -/
  mem_Icc : Flocq.round (β := β) (fexp := fexp) rnd (b + w) ∈
    Set.Icc (Flocq.round (β := β) (fexp := fexp) floorRound b)
      (Flocq.round (β := β) (fexp := fexp) ceilRound b)
  /-- The stored sum is within one unit in the last place of `b` of every stored value of `b`. -/
  abs_sub_le : ∀ (rnd' : ℝ → ℤ) [ValidRnd rnd'],
    |Flocq.round (β := β) (fexp := fexp) rnd (b + w) -
      Flocq.round (β := β) (fexp := fexp) rnd' b| ≤ ulp β fexp b
  /-- If `b` is a number of the format, the stored sum is `b`. -/
  eq_of_generic : GenericRepresentable β fexp b →
    Flocq.round (β := β) (fexp := fexp) rnd (b + w) = b
  /-- When `b ≠ 0`, the term `w` is below half a unit in the last place of `b`. -/
  lt_half_ulp : b ≠ 0 → |w| < ulp β fexp b / 2

/-- A term with `|w| < (β^(-p) / 2) |b|` is absorbed, in every format with at most `p ≥ 0` digits
and for every round-to-nearest rule. -/
theorem absorbed_of_rel_lt (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {b w : ℝ} (hw : |w| < bpow β (-p) / 2 * |b|) :
    Absorbed β fexp rnd b w :=
  ⟨round_add_mem_Icc_round hp hfexp rnd hw,
    fun rnd' _ ↦ abs_round_add_sub_round_le hp hfexp rnd rnd' hw,
    fun hb ↦ round_add_eq hfexp rnd hb hw, fun _ ↦ abs_lt_half_ulp hfexp hw⟩

/-- The zero term is absorbed, for every monotone rule that fixes the integers. -/
theorem absorbed_zero (rnd : ℝ → ℤ) [ValidRnd rnd] (b : ℝ) : Absorbed β fexp rnd b 0 := by
  have h1 := round_floor_le_round (β := β) (fexp := fexp) rnd b
  have h2 := round_le_ceil (β := β) (fexp := fexp) rnd b
  have h3 := round_ceil_sub_round_floor_le (β := β) (fexp := fexp) b
  refine ⟨by rw [add_zero]; exact ⟨h1, h2⟩, fun rnd' _ ↦ ?_, fun hb ↦ ?_, fun hb ↦ ?_⟩
  · have h4 := round_floor_le_round (β := β) (fexp := fexp) rnd' b
    have h5 := round_le_ceil (β := β) (fexp := fexp) rnd' b
    rw [add_zero, abs_le]
    constructor <;> linarith
  · rw [add_zero]
    exact round_preserves_generic rnd b hb
  · rw [abs_zero]
    have h6 := ulp.pos_of_ne_zero β fexp b hb
    linarith

/-- **A relatively small term is absorbed.** In every format with at most `p ≥ 0` digits, for every
radix and every round-to-nearest rule: if `|w| ≤ R |b|` and `R < β^(-p) / 2`, then
`Absorbed β fexp rnd b w`.

Why it matters: this is the one rounding fact that the statements about the construction use; they
supply `R` and the two numbers. Proof idea: for `b ≠ 0` the hypotheses give `|w| < (β^(-p) / 2) |b|`
and the four fields are four theorems of the module `Relative`; for `b = 0` they give `w = 0`. -/
@[answers precision : lemma]
theorem absorbed_of_ratio (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {R b w : ℝ} (hR : R < bpow β (-p) / 2) (hw : |w| ≤ R * |b|) :
    Absorbed β fexp rnd b w := by
  rcases eq_or_ne b 0 with rfl | hb
  · rw [abs_zero, mul_zero] at hw
    rw [abs_eq_zero.1 (le_antisymm hw (abs_nonneg w))]
    exact absorbed_zero rnd 0
  · exact absorbed_of_rel_lt hp hfexp rnd (rel_lt_of_le hR hb hw)

/-! ### The formats -/

/-- The format with `p ≥ 1` digits and unbounded exponents: `|w| ≤ R |b|` and `R < β^(-p) / 2`
give `Absorbed`, for every radix and every round-to-nearest rule.

Why it matters: in this format only the precision is finite, which is the setting of the question.
Proof idea: `absorbed_of_ratio`; the exponent function `flxExp p` is `e ↦ e - p`. -/
theorem absorbed_flx (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < bpow β (-p) / 2) (hw : |w| ≤ R * |b|) :
    @Absorbed β (flxExp p) (validExp_flx p hp) rnd b w :=
  @absorbed_of_ratio β (flxExp p) (validExp_flx p hp) p hp.le (fun _ ↦ le_rfl) rnd _ R b w hR hw

/-- The format with `p ≥ 1` digits and minimal exponent `emin`: `|w| ≤ R |b|` and
`R < β^(-p) / 2` give `Absorbed`, for every radix and every round-to-nearest rule.

Why it matters: this is the format with gradual underflow; the grid of a binary interchange
descriptor is a case of it. Proof idea: `absorbed_of_ratio`; the exponent function
`fltExp emin p` is at least `e ↦ e - p`. -/
theorem absorbed_flt (emin : ℤ) (hp : 0 < p) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < bpow β (-p) / 2) (hw : |w| ≤ R * |b|) :
    @Absorbed β (fltExp emin p) (validExp_flt emin p hp) rnd b w :=
  @absorbed_of_ratio β (fltExp emin p) (validExp_flt emin p hp) p hp.le
    (fun _ ↦ le_max_left _ _) rnd _ R b w hR hw

section Binary

open FloatLib.Floats.Formats.BinaryInterchange

/-- The grid of a binary interchange format descriptor has at most `fracWidth + 1` digits. -/
private theorem binary_digits (fmt : FloatFormat) (e : ℤ) :
    e - ((fmt.fracWidth : ℤ) + 1) ≤ Model.fexpOf fmt e :=
  le_max_left _ _

/-- **Every binary interchange format.** For every format descriptor `fmt` of FloatLib (precision
`fmt.fracWidth + 1`, gradual underflow, no largest number) and every round-to-nearest rule:
`|w| ≤ R |b|` and `R < 2^(-(fmt.fracWidth + 2))` give `Absorbed`.

Why it matters: one ratio gives a statement for every binary interchange format at once; a named
format only evaluates the threshold. Proof idea: the grid of `fmt` is `fltExp` with precision
`fmt.fracWidth + 1`, and `2^(-p) / 2 = 2^(-(fmt.fracWidth + 2))` for that precision. -/
@[answers precision : family]
theorem absorbed_binary (fmt : FloatFormat) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2))) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf fmt) rnd b w := by
  refine absorbed_of_ratio (p := (fmt.fracWidth : ℤ) + 1) (by positivity) (binary_digits fmt) rnd
    ?_ hw
  rw [bpow_binaryRadix]
  have e : (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 1)) / 2 = (2 : ℝ) ^ (-((fmt.fracWidth : ℤ) + 2)) := by
    rw [show -((fmt.fracWidth : ℤ) + 2) = -((fmt.fracWidth : ℤ) + 1) - 1 by ring,
      zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
  rwa [e]

/-- **Every binary interchange format with at most `P` digits.** For every format descriptor
`fmt` whose precision `fmt.fracWidth + 1` is at most `P`, and every round-to-nearest rule:
`|w| ≤ R |b|` and `R < 2^(-(P + 1))` give `Absorbed`. One threshold serves all these formats,
because the threshold of `absorbed_binary` decreases with the precision.

Why it matters: one test of the ratio then covers every binary format up to a given precision.
Proof idea: `absorbed_binary`, whose threshold `2^(-(fmt.fracWidth + 2))` is at least
`2^(-(P + 1))`. -/
@[answers precision : family]
theorem absorbed_binary_of_le (fmt : FloatFormat) {P : ℤ} (hP : (fmt.fracWidth : ℤ) + 1 ≤ P)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ} (hR : R < (2 : ℝ) ^ (-(P + 1)))
    (hw : |w| ≤ R * |b|) : Absorbed Numerics.binaryRadix (Model.fexpOf fmt) rnd b w :=
  absorbed_binary fmt rnd (hR.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))) hw

/-- bfloat16 (8 digits): `|w| ≤ R |b|` and `R < 2⁻⁹` give `Absorbed`. The instance
`fmt = bfloat16` of `absorbed_binary`: its threshold evaluated for a format in use. -/
theorem absorbed_bf16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-9 : ℤ)) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.bfloat16) rnd b w :=
  absorbed_binary FloatFormat.bfloat16 rnd hR hw

/-- binary16 (11 digits): `|w| ≤ R |b|` and `R < 2⁻¹²` give `Absorbed`. The instance
`fmt = binary16` of `absorbed_binary`: its threshold evaluated for a format in use. -/
theorem absorbed_fp16 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-12 : ℤ)) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary16) rnd b w :=
  absorbed_binary FloatFormat.binary16 rnd hR hw

/-- binary32 (24 digits): `|w| ≤ R |b|` and `R < 2⁻²⁵` give `Absorbed`. The instance
`fmt = binary32` of `absorbed_binary`: its threshold evaluated for a format in use. -/
theorem absorbed_fp32 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-25 : ℤ)) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary32) rnd b w :=
  absorbed_binary FloatFormat.binary32 rnd hR hw

/-- binary64 (53 digits): `|w| ≤ R |b|` and `R < 2⁻⁵⁴` give `Absorbed`. The instance
`fmt = binary64` of `absorbed_binary`: its threshold evaluated for a format in use. -/
theorem absorbed_fp64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-54 : ℤ)) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary64) rnd b w :=
  absorbed_binary FloatFormat.binary64 rnd hR hw

/-- binary128 (113 digits): `|w| ≤ R |b|` and `R < 2⁻¹¹⁴` give `Absorbed`. The instance
`fmt = binary128` of `absorbed_binary`: its threshold evaluated for a format in use. -/
theorem absorbed_fp128 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (2 : ℝ) ^ (-114 : ℤ)) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.binaryRadix (Model.fexpOf FloatFormat.binary128) rnd b w :=
  absorbed_binary FloatFormat.binary128 rnd hR hw

end Binary

section Decimal

open FloatLib.Floats.Formats.DecimalInterchange

/-- The grid of a decimal interchange layout has at most `f.precision` digits. -/
private theorem decimal_digits (f : Format) (e : ℤ) :
    e - (f.precision : ℤ) ≤ Transcendentals.fexpOf f e :=
  le_max_left _ _

/-- `β^e = 10^e` in radix ten. -/
theorem bpow_decimalRadix (e : ℤ) : bpow Numerics.decimalRadix e = (10 : ℝ) ^ e := by
  simp [bpow, Numerics.decimalRadix, Numerics.Radix.toReal]

/-- **Every decimal interchange layout.** For every layout `f` of FloatLib (precision
`f.precision`, minimal exponent `f.minQuantum`, no largest number; the grid
`Transcendentals.fexpOf f`) and every round-to-nearest rule: `|w| ≤ R |b|` and
`R < 10^(-f.precision) / 2` give `Absorbed`.

Why it matters: the decimal formats have radix ten, so the absorption statement is used in a
second radix. Proof idea: the grid of the layout has at most `f.precision` digits, and
`absorbed_of_ratio` applies in radix ten. -/
@[answers precision : family]
theorem absorbed_decimal (f : Format) (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (10 : ℝ) ^ (-(f.precision : ℤ)) / 2) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.decimalRadix (Transcendentals.fexpOf f) rnd b w := by
  refine absorbed_of_ratio (fexp := Transcendentals.fexpOf f) (p := (f.precision : ℤ))
    (by positivity) (decimal_digits f) rnd ?_ hw
  rwa [bpow_decimalRadix]

/-- decimal64 (16 digits): `|w| ≤ R |b|` and `R < 10⁻¹⁶ / 2` give `Absorbed`. The instance
`f = decimal64` of `absorbed_decimal`: its threshold evaluated for a format in use. -/
theorem absorbed_decimal64 (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R b w : ℝ}
    (hR : R < (10 : ℝ) ^ (-16 : ℤ) / 2) (hw : |w| ≤ R * |b|) :
    Absorbed Numerics.decimalRadix (Transcendentals.fexpOf Format.decimal64) rnd b w :=
  absorbed_decimal Format.decimal64 rnd hR hw

end Decimal

/-! ### Vectors stored coordinate by coordinate -/

section Vector

variable {ι : Type*} [Fintype ι]

/-- A coordinate of a Euclidean vector is at most its norm. -/
private theorem abs_coord_le_norm (v : EuclideanSpace ℝ ι) (i : ι) : |v i| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v i
  rwa [Real.norm_eq_abs] at h

/-- A Euclidean vector has a coordinate `i` with `‖b‖ ≤ √(card ι) |b i|`. -/
theorem exists_norm_le_sqrt_card_mul [Nonempty ι] (b : EuclideanSpace ℝ ι) :
    ∃ i, ‖b‖ ≤ Real.sqrt (Fintype.card ι) * |b i| := by
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |b j|)
    Finset.univ_nonempty
  refine ⟨i, ?_⟩
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j, ‖b j‖ ^ 2 ≤ (Fintype.card ι : ℝ) * |b i| ^ 2 := by
    calc
      ∑ j, ‖b j‖ ^ 2 ≤ ∑ _j : ι, |b i| ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi j (Finset.mem_univ j)) 2
      _ = (Fintype.card ι : ℝ) * |b i| ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc
    Real.sqrt (∑ j, ‖b j‖ ^ 2) ≤ Real.sqrt ((Fintype.card ι : ℝ) * |b i| ^ 2) :=
      Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (Fintype.card ι) * |b i| := by
      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (abs_nonneg _)]

/-- **A coordinate comparable to the norm.** In every format with at most `p ≥ 0` digits, for
every radix and every round-to-nearest rule: if `‖w‖ ≤ R ‖b‖`, the coordinate `i` satisfies
`c ‖b‖ ≤ |b i|` with `c > 0`, and `R < c β^(-p) / 2`, then `Absorbed β fexp rnd (b i) (w i)`.

Why it matters: a ratio of norms controls a stored coordinate only when that coordinate carries a
share `c` of the norm; the threshold shrinks by that share. Proof idea:
`|w i| ≤ ‖w‖ ≤ R ‖b‖ ≤ (R / c) |b i|`, and `absorbed_of_ratio` applies with the ratio
`max R 0 / c`. -/
theorem absorbed_coord (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e) (rnd : ℝ → ℤ)
    [ValidRndToNearest rnd] {R c : ℝ} {b w : EuclideanSpace ℝ ι} {i : ι} (hc : 0 < c)
    (hci : c * ‖b‖ ≤ |b i|) (hR : R < c * (bpow β (-p) / 2)) (hw : ‖w‖ ≤ R * ‖b‖) :
    Absorbed β fexp rnd (b i) (w i) := by
  refine absorbed_of_ratio (R := max R 0 / c) hp hfexp rnd ?_ ?_
  · rw [div_lt_iff₀ hc, mul_comm]
    have h0 : 0 < c * (bpow β (-p) / 2) := mul_pos hc (by have := bpow.pos β (-p); linarith)
    exact max_lt hR h0
  · have h1 : ‖w‖ ≤ max R 0 * ‖b‖ :=
      hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have h2 : max R 0 * ‖b‖ ≤ max R 0 / c * |b i| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_assoc, mul_comm ‖b‖ c]
      exact mul_le_mul_of_nonneg_left hci (le_max_right _ _)
    exact (abs_coord_le_norm w i).trans (h1.trans h2)

/-- **A coordinate comparable to the norm exists.** In every format with at most `p ≥ 0` digits,
for every radix and every round-to-nearest rule, on a nonempty finite coordinate space: if
`‖w‖ ≤ R ‖b‖` and `√(card ι) R < β^(-p) / 2`, there is a coordinate `i` with
`‖b‖ ≤ √(card ι) |b i|` and `Absorbed β fexp rnd (b i) (w i)`.

Why it matters: a velocity is stored as coordinates, and a coordinate that is small against the norm
is not protected; this gives one coordinate that is. Proof idea: the largest coordinate carries at
least the share `1 / √(card ι)` of the norm, and each coordinate of `w` is at most `‖w‖`. -/
@[answers precision : lemma]
theorem exists_absorbed_coord [Nonempty ι] (hp : 0 ≤ p) (hfexp : ∀ e, e - p ≤ fexp e)
    (rnd : ℝ → ℤ) [ValidRndToNearest rnd] {R : ℝ} {b w : EuclideanSpace ℝ ι}
    (hR : Real.sqrt (Fintype.card ι) * R < bpow β (-p) / 2) (hw : ‖w‖ ≤ R * ‖b‖) :
    ∃ i, ‖b‖ ≤ Real.sqrt (Fintype.card ι) * |b i| ∧ Absorbed β fexp rnd (b i) (w i) := by
  obtain ⟨i, hi⟩ := exists_norm_le_sqrt_card_mul b
  have hs : 0 < Real.sqrt (Fintype.card ι) :=
    Real.sqrt_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  refine ⟨i, hi, absorbed_coord (c := (Real.sqrt (Fintype.card ι))⁻¹) hp hfexp rnd
    (inv_pos.2 hs) ?_ ?_ hw⟩
  · rw [inv_mul_le_iff₀ hs]
    exact hi
  · rw [lt_inv_mul_iff₀ hs]
    exact hR

/-- **Every coordinate, against the norm.** In every format with at most `p` digits: if
`‖w‖ ≤ R ‖b‖`, `R < β^(-p) / 2` and `b ≠ 0`, every coordinate of `w` is below half a unit in the
last place of `‖b‖`.

Why it matters: it holds for every coordinate, with no share of the norm required; the unit in the
last place is that of the norm, not of the coordinate of `b`. Proof idea: `abs_lt_half_ulp` for
the numbers `‖b‖` and `w i`, with `|w i| ≤ ‖w‖`. -/
theorem abs_coord_lt_half_ulp_norm (hfexp : ∀ e, e - p ≤ fexp e) {R : ℝ}
    {b w : EuclideanSpace ℝ ι} (hR : R < bpow β (-p) / 2) (hw : ‖w‖ ≤ R * ‖b‖) (hb : b ≠ 0)
    (i : ι) : |w i| < ulp β fexp ‖b‖ / 2 := by
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.2 hb
  refine abs_lt_half_ulp hfexp (rel_lt_of_le hR hb0 ?_)
  rw [abs_norm]
  exact (abs_coord_le_norm w i).trans hw

end Vector

end NavierStokes.Precision
