/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BlockRadial
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.BandNatSum
public import CAS.Numerics.MatrixPositivity
import Mathlib.Tactic.Linarith

/-!
# The weights of the modes of the November `Q` at the exponents of the bands

## Motivation

The part "modes times table" of the derivative bounds of a radial function of the odd sector
of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is a band sum: the masses of the bands of a
table times the weights of the modes at the exponents `64 b + 1`. Which natural numbers bound
these weights at the orders `64` and `1`, for the row budgets and the rate of the odd sector
of the November data, and how does a band sum follow from such bounds?

## The idea

The weight of the modes at an exponent is at most a natural sum over the table of the row
budgets of `Q` (`modeTableWeight_oddRowBudget_le`), with the numerator `482160 + 116364 b` of
the base rate of the band `b` on the grid `1/40000`. Forty stored natural numbers bound the
forty sums of an order, and the kernel checks them. A band sum whose weights have natural
bounds at the exponents of its bands is at most the rational band sum of the bounds, because
the masses of a budget are nonnegative.

## Main results

* `bandWeightedSum_le_natCast_bandNatSum` (scope: all weights, widths `Δ > 0`, shifts, band
  lists that are budgets): a band sum from natural bounds of the weights at the exponents of
  its bands.
* `bandRateNumerator`, `bandRateNumerator_spec` (all bands): the base rate of the band `b` at
  the rate `25/4` of the odd modes is at most `(482160 + 116364 b) / 40000`.
* `modeWeightCap`, `modeWeightCapsCheck`, `modeTableWeight_le_modeWeightCap` (all tables of
  forty natural numbers that pass the check, all orders): the weights of the modes of the
  November `Q` at the exponents `64 b + 1`, `b < 40`.
* `modeWeightCaps64`, `modeWeightCaps1`, `modeWeightCaps64_check`, `modeWeightCaps1_check`
  (the November data): the stored bounds of the weights at the orders `64` and `1` and their
  kernel checks.

## Relations

`bandNatSum`, `cast_bandNatSum`, `nonneg_of_mem_of_coeff_bandPoly_nonneg` (staged,
`Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/BandNatSum.lean`);
`bandWeightedSum` (`BudgetWeightedSum.lean`); `modeTableWeight`
(`Exact/OddBall/RadialBound.lean`); `oddRowBudget`, `oddRate`,
`modeTableWeight_oddRowBudget_le`, `bandWeightedSum_le_of_forall_lt`
(`ExactCert/OddBall/BlockRadial.lean`); `tableShiftNat` (`Exact/Forcing/ShiftBudget.lean`),
`gramTable` (`ExactCert/Forcing/GramBudget.lean`); `natAll`, `natAll_spec` (SymLean). The band
sums of the tables of the residual of the solve (`SolveBudgetNumbers.lean`) use these
statements. No table of the solve is read here: the module imports `BlockRadial.lean` and the
staged module, so `ExactCert/OddBall/RemainderNumbers.lean`, which bounds the same weights for
34 bands, can import it.

## What stays open

The numerals are upper bounds and are not sharp. The tables have forty bands; a band list
with more bands needs longer tables. `bandWeightedSum_le_natCast_bandNatSum` is general: it
is stated here, and not in the staged module, because it uses
`bandWeightedSum_le_of_forall_lt` of `BlockRadial.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddBall

open PDE.Analysis CAS.Numerics
open NavierStokes.Nonuniqueness.Exact.Forcing (tableShiftNat)
open NavierStokes.Nonuniqueness.Exact.November (gramTable)

/-! ### A band sum from natural bounds of the weights -/

/-- **A band sum from natural bounds of the weights at the exponents of its bands.** For a
band width `Δ > 0`, a shift `d`, a band list `L` whose budget `bandPoly Δ L` has nonnegative
coefficients, and natural numbers `B e`: if the weight `W (b Δ + d)` is at most `B (b Δ + d)`
for every band `b` of the list, then `bandWeightedSum W Δ d L` is at most the rational number
`bandNatSum B Δ d L`. Nothing is asked of the weights at other exponents. -/
theorem bandWeightedSum_le_natCast_bandNatSum {W : ℕ → ℝ} {Δ : ℕ} (hΔ : 0 < Δ) (d : ℕ)
    {L : List ℚ} (hL : ∀ k, 0 ≤ (bandPoly Δ L).coeff k) {B : ℕ → ℕ}
    (h : ∀ b < L.length, W (b * Δ + d) ≤ (B (b * Δ + d) : ℝ)) :
    bandWeightedSum W Δ d L ≤ ((bandNatSum B Δ d L : ℚ) : ℝ) := by
  rw [cast_bandNatSum]
  exact bandWeightedSum_le_of_forall_lt Δ d (nonneg_of_mem_of_coeff_bandPoly_nonneg hΔ hL) h

/-! ### The weights of the modes at the exponents of the bands -/

/-- The numerator `482160 + 116364 b` on the grid `1/40000` of a bound of the base rate
`1/32 + 25/4 + (64 b + 127) / 22` of the exponent `64 b + 1` of the band `b`. -/
def bandRateNumerator (b : ℕ) : ℕ := 482160 + 116364 * b

/-- **The base rate of the band `b` is at most `bandRateNumerator b / 40000`**, for every
band: the hypothesis on the numerator of `modeTableWeight_oddRowBudget_le` at the exponent
`64 b + 1`. The two sides differ by `(25 + 10 b) / 1100000`. -/
theorem bandRateNumerator_spec (b : ℕ) :
    1 / 32 + oddRate + ((b * 64 + 1 + 2 * 63 : ℕ) : ℝ) / 22 ≤
      (bandRateNumerator b : ℝ) / 40000 := by
  have hb : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  unfold oddRate bandRateNumerator
  push_cast
  linarith

/-- The entry of a table `T` of natural bounds of the weights for the exponent `e`: the entry
`e / 64`, the band of the exponent `64 b + 1`, and `0` past the end of the table. -/
def modeWeightCap (T : List ℕ) (e : ℕ) : ℕ := T.getD (e / 64) 0

/-- The check of a table `T` of forty natural bounds of the weights of the modes at the order
`n`: for every band `b < 40` the natural sum `tableShiftNat gramTable (bandRateNumerator b) n`
of the row budgets of the November `Q` is at most the entry `b` of `T` times
`2^40 · 40000^n`. -/
def modeWeightCapsCheck (T : List ℕ) (n : ℕ) : Bool :=
  natAll 40 fun b ↦ Nat.ble (tableShiftNat gramTable (bandRateNumerator b) n)
    (modeWeightCap T (b * 64 + 1) * 2 ^ 40 * 40000 ^ n)

/-- **The weights of the modes at the exponents of the bands from a table that passes its
check.** If the table `T` passes `modeWeightCapsCheck` at the order `n`, then for every band
`b < 40` the weight `modeTableWeight oddRowBudget oddRate n (64 b + 1)` of the modes of the
November `Q` is at most the entry `b` of `T`. -/
theorem modeTableWeight_le_modeWeightCap {T : List ℕ} {n : ℕ}
    (hT : modeWeightCapsCheck T n = true) {b : ℕ} (hb : b < 40) :
    modeTableWeight oddRowBudget oddRate n (b * 64 + 1) ≤
      (modeWeightCap T (b * 64 + 1) : ℝ) :=
  modeTableWeight_oddRowBudget_le (bandRateNumerator_spec b)
    (Nat.le_of_ble_eq_true (natAll_spec hT hb))

/-- Natural bounds of the weights of the modes of the November `Q` at the order `64`, at the
exponents `64 b + 1` of the bands `b < 40`: the natural sums over `2^40 · 40000^64`, rounded
up to six digits. Data; `modeWeightCaps64_check` is what is proved. -/
def modeWeightCaps64 : List ℕ :=
  [563194 * 10 ^ 93, 465342 * 10 ^ 95, 291211 * 10 ^ 97, 142683 * 10 ^ 99, 562647 * 10 ^ 100,
    182747 * 10 ^ 102, 498582 * 10 ^ 103, 116194 * 10 ^ 105, 234680 * 10 ^ 106,
    415972 * 10 ^ 107, 654207 * 10 ^ 108, 921757 * 10 ^ 109, 117346 * 10 ^ 111,
    136006 * 10 ^ 112, 144482 * 10 ^ 113, 141534 * 10 ^ 114, 128548 * 10 ^ 115,
    108782 * 10 ^ 116, 861524 * 10 ^ 116, 641150 * 10 ^ 117, 450025 * 10 ^ 118,
    298928 * 10 ^ 119, 188497 * 10 ^ 120, 113162 * 10 ^ 121, 648504 * 10 ^ 121,
    355654 * 10 ^ 122, 187095 * 10 ^ 123, 946181 * 10 ^ 123, 460981 * 10 ^ 124,
    216802 * 10 ^ 125, 986182 * 10 ^ 125, 434693 * 10 ^ 126, 186007 * 10 ^ 127,
    774047 * 10 ^ 127, 313793 * 10 ^ 128, 124129 * 10 ^ 129, 479890 * 10 ^ 129,
    181592 * 10 ^ 130, 673491 * 10 ^ 130, 245126 * 10 ^ 131]

/-- Natural bounds of the weights of the modes of the November `Q` at the order `1`, at the
exponents `64 b + 1` of the bands `b < 40`: the natural sums over `2^40 · 40000`, rounded up.
Data; `modeWeightCaps1_check` is what is proved. -/
def modeWeightCaps1 : List ℕ :=
  [165, 203, 241, 279, 317, 355, 393, 430, 468, 506, 544, 582, 620, 658, 695, 733, 771, 809,
    847, 885, 923, 961, 998, 1036, 1074, 1112, 1150, 1188, 1226, 1264, 1301, 1339, 1377, 1415,
    1453, 1491, 1529, 1566, 1604, 1642]

/-- The stored bounds of the weights at the order `64` pass their check: a kernel evaluation
of forty sums over the 300 row budgets. -/
theorem modeWeightCaps64_check : modeWeightCapsCheck modeWeightCaps64 64 = true := by
  cega

/-- The stored bounds of the weights at the order `1` pass their check: a kernel evaluation of
forty sums over the 300 row budgets. -/
theorem modeWeightCaps1_check : modeWeightCapsCheck modeWeightCaps1 1 = true := by
  cega

end NavierStokes.Nonuniqueness.Exact.OddBall
