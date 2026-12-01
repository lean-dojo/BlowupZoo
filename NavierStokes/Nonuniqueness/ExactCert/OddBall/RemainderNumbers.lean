/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnBudgets
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
public import NavierStokes.Nonuniqueness.Ball.QGram.QFrameDerivs

/-!
# The remainder of the rule of the ball for the columns, from kernel checks

## Motivation

The rule of the ball with `64` panels asks a number `η` with
`panelRemainder 64 B D ≤ η`, where `B` and `D` bound the derivatives of the orders `64` and `1`
of the radial functions. For the blocks of the raw residual columns of (4.78) of Hou, Wang and
Yang (arXiv:2509.25116v3, p. 43) these bounds are `columnRadialBound 64` and
`columnRadialBound 1`, which are given by band lists. Which checks of rational and natural
numbers give `η`?

## The idea

`columnRadialBound n` has three parts (`columnRadialBound_eq`). The part "table times table" is
`2 · 22²` times a sum of rational numbers, which a test `tableTableOk n T` compares with a
rational `T`. The part "modes times table" is a band sum of the weights of the modes: the
weight at the exponent `64 b + 1` of the band `b` is at most a natural number `B_b` if a
natural sum over the table of the row budgets passes a check at a numerator `r_b` of the rate
of the band (`weightsOk`), and then the band sum is at most the rational number
`bandBoundSum L Bs = ∑_b L_b B_b`, which a test `mixedSumOk` compares with a rational `K`. The
part "modes times modes" is bounded by the existing budgets at the orders `1` and `64`. The
remainder is monotone in `B` and `D`, so the last step is one inequality of rational numbers.

## Main results

* `bandRate_le_of_nat` (all bands and numerators): the rate of a band from an inequality of
  natural numbers.
* `weightsOk`, `bandBoundSum`, `bandWeightedSum_le_bandBoundSum` (all orders, all band lists
  with nonnegative masses and at most as many bands as bounds): the band sum of the weights of
  the modes from the test.
* `tableTableOk`, `mixedSumOk`, `columnRadialBound_le_of_checks`, `columnRadialBound_one_le`,
  `columnRadialBound_64_le` (the November data, all numbers that pass the tests): the bounds.
* `panelRemainder_le_panelRemainder` (all numbers of panels, all bounds): the remainder of the
  rule is monotone in the two bounds of the derivatives.

## Relations

Uses `columnRadialBound`, `columnBandSum` (`ExactCert/OddBall/ColumnBudgets.lean`),
`tableTableBound_bandPoly`, `modeTableBound_bandPoly`, `modeTableWeight_oddRowBudget_le`,
`modeModeBound_oddRowBudget_one_le`, `modeModeBound_oddRowBudget_64_le`
(`ExactCert/OddBall/BlockRadial.lean`), `bandWeightedSum` (`BudgetWeightedSum.lean`, staged),
`tableShiftNat` (`Exact/Forcing/ShiftBudget.lean`), `gramTable`
(`ExactCert/Forcing/GramBudget.lean`), `panelRemainder` (`Exact/BallRule/PanelRule.lean`) and
level 8's `sqrt_two_le_1415`. The pattern is that of `November.sum_tableBudget_cross_64_le`
(`ExactCert/Forcing/CrossBudget.lean`), with one base rate for each band.

## What stays open

No test is run here and no number is chosen: the statements hold for all numbers that pass
the tests. `RemainderWeights.lean` runs the tests of the weights and of the lengths,
`ExactCert/OddPrograms/ColumnRemainderChecks.lean` runs `tableTableOk`, `mixedSumOk` and the
nonnegativity of the masses of `columnBandSum`, and `RemainderBound.lean` has the number.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real
open PDE.Analysis
open NavierStokes.Nonuniqueness.Ball (sqrt_two_le_1415)
open NavierStokes.Nonuniqueness.Exact.Forcing (tableShiftNat)
open NavierStokes.Nonuniqueness.Exact.November (gramTable)
open NavierStokes.Nonuniqueness.Exact.BallRule (panelRemainder)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The weights of the modes at the bands -/

/-- **The rate of a band from natural numbers.** If
`40000 (4422 + 32 (64 b + 127)) ≤ 704 r`, then
`1/32 + oddRate + (64 b + 1 + 126) / 22 ≤ r / 40000`: `r / 40000` bounds the base rate of the
exponent `64 b + 1` of the band `b`. -/
theorem bandRate_le_of_nat {b r : ℕ} (h : 40000 * (4422 + 32 * (64 * b + 127)) ≤ r * 704) :
    1 / 32 + oddRate + ((b * 64 + 1 + 2 * 63 : ℕ) : ℝ) / 22 ≤ (r : ℝ) / 40000 := by
  have h' : (40000 : ℝ) * (4422 + 32 * (64 * (b : ℝ) + 127)) ≤ (r : ℝ) * 704 := by
    exact_mod_cast h
  unfold oddRate
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 40000)]
  push_cast
  linarith [h']

/-- **The test of the weights of the modes at the bands from `b` on**, at the order `n`: for
the band `b + t`, the numerator `rs[t]` bounds the rate of the band, and the natural sum
`tableShiftNat gramTable rs[t] n` is at most `Bs[t] · 2 ^ 40 · 40000 ^ n`. The two lists have
the same length. -/
def weightsOk (n : ℕ) : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | b, r :: rs, B :: Bs =>
    Nat.ble (40000 * (4422 + 32 * (64 * b + 127))) (r * 704) &&
      Nat.ble (tableShiftNat gramTable r n) (B * 2 ^ 40 * 40000 ^ n) &&
      weightsOk n (b + 1) rs Bs
  | _, _, _ => false

/-- The sum `∑_b L_b B_b` of the masses of a band list against a list of natural bounds, over
the indices of both lists. -/
def bandBoundSum : List ℚ → List ℕ → ℚ
  | a :: L, B :: Bs => a * B + bandBoundSum L Bs
  | _, _ => 0

/-- **The band sum of the weights of the modes from the test of the weights.** If the lists
`rs`, `Bs` pass `weightsOk n b`, then for every band list `L` with nonnegative masses and at
most as many bands as `Bs` has entries, the band sum of the weights
`modeTableWeight oddRowBudget oddRate n` at the exponents `64 (b + t) + 1` is at most
`bandBoundSum L Bs`. -/
theorem bandWeightedSum_le_bandBoundSum {n : ℕ} (b : ℕ) (rs Bs : List ℕ)
    (h : weightsOk n b rs Bs = true) (L : List ℚ) (hL : ∀ a ∈ L, 0 ≤ a)
    (hlen : L.length ≤ Bs.length) :
    bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 (b * 64 + 1) L ≤
      ((bandBoundSum L Bs : ℚ) : ℝ) := by
  induction L generalizing b rs Bs with
  | nil =>
    rw [bandWeightedSum]
    exact le_of_eq Rat.cast_zero.symm
  | cons a L ih =>
    cases Bs with
    | nil => exact absurd hlen (Nat.not_succ_le_zero _)
    | cons B Bs =>
      cases rs with
      | nil => exact absurd h Bool.false_ne_true
      | cons r rs =>
        have h' : (Nat.ble (40000 * (4422 + 32 * (64 * b + 127))) (r * 704) &&
            Nat.ble (tableShiftNat gramTable r n) (B * 2 ^ 40 * 40000 ^ n) &&
            weightsOk n (b + 1) rs Bs) = true := h
        simp only [Bool.and_eq_true, Nat.ble_eq] at h'
        obtain ⟨⟨h1, h2⟩, hrec⟩ := h'
        have hW := modeTableWeight_oddRowBudget_le (bandRate_le_of_nat h1) h2
        have ha : (0 : ℝ) ≤ (a : ℝ) :=
          Rat.cast_nonneg.mpr (hL a (List.mem_cons.mpr (Or.inl rfl)))
        have e : 64 + (b * 64 + 1) = (b + 1) * 64 + 1 := by ring
        have hsum : ((bandBoundSum (a :: L) (B :: Bs) : ℚ) : ℝ) =
            (a : ℝ) * (B : ℝ) + ((bandBoundSum L Bs : ℚ) : ℝ) := by
          rw [bandBoundSum, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
        rw [bandWeightedSum, e, hsum]
        exact add_le_add (mul_le_mul_of_nonneg_left hW ha)
          (ih (b + 1) rs Bs hrec (fun c hc ↦ hL c (List.mem_cons.mpr (Or.inr hc)))
            (Nat.le_of_succ_le_succ hlen))

/-! ### The tests of the two sums, and the bounds -/

/-- The test that the sum over the three components of the rational moments of the part "table
times table" at the order `n`, for the band lists `columnBandSum`, is at most `T`. -/
def tableTableOk (n : ℕ) (T : ℚ) : Bool :=
  decide (∑ i : Fin 3, bandMoment 22 n 64 2 (bandMul (columnBandSum i) (columnBandSum i)) ≤ T)

/-- The test that the sum over the three components of the sums `bandBoundSum` of the band
lists `columnBandSum` against the bounds `Bs` is at most `K`. -/
def mixedSumOk (Bs : List ℕ) (K : ℚ) : Bool :=
  decide (∑ i : Fin 3, bandBoundSum (columnBandSum i) Bs ≤ K)

/-- **The part "table times table" of the one bound from its test**: at most `2 · 22² · T`. -/
theorem tableTableBound_columnBandSum_le {n : ℕ} {T : ℚ} (h : tableTableOk n T = true) :
    tableTableBound (fun i ↦ bandPoly 64 (columnBandSum i))
        (fun i ↦ bandPoly 64 (columnBandSum i)) n ≤ 2 * 22 ^ 2 * (T : ℝ) := by
  have h1 : ∑ i : Fin 3,
      bandMoment 22 n 64 2 (bandMul (columnBandSum i) (columnBandSum i)) ≤ T :=
    of_decide_eq_true h
  have h2 : ((∑ i : Fin 3,
      bandMoment 22 n 64 2 (bandMul (columnBandSum i) (columnBandSum i)) : ℚ) : ℝ) ≤ (T : ℝ) :=
    Rat.cast_le.mpr h1
  rw [Rat.cast_sum] at h2
  rw [tableTableBound_bandPoly 64 columnBandSum columnBandSum n]
  exact mul_le_mul_of_nonneg_left h2 (by norm_num)

/-- **The part "modes times table" of the one bound from its tests**: if the lists `rs`, `Bs`
pass `weightsOk n 0`, the band lists `columnBandSum i` have nonnegative masses and at most as
many bands as `Bs` has entries, and the sums against `Bs` add up to at most `K ≥ 0`, then the
part is at most `32 · 22 · 1.415 · oddAmplitude · K`. -/
theorem modeTableBound_columnBandSum_le {n : ℕ} {rs Bs : List ℕ} {K : ℚ}
    (hW : weightsOk n 0 rs Bs = true) (hL : ∀ i, ∀ a ∈ columnBandSum i, 0 ≤ a)
    (hlen : ∀ i, (columnBandSum i).length ≤ Bs.length) (hK : mixedSumOk Bs K = true)
    (hK0 : 0 ≤ K) :
    modeTableBound oddRowBudget oddRate oddAmplitude (fun i ↦ bandPoly 64 (columnBandSum i)) n ≤
      32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) := by
  have hband : ∀ i, bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1
      (columnBandSum i) ≤ ((bandBoundSum (columnBandSum i) Bs : ℚ) : ℝ) := fun i ↦ by
    have h := bandWeightedSum_le_bandBoundSum 0 rs Bs hW (columnBandSum i) (hL i) (hlen i)
    rw [Nat.zero_mul, Nat.zero_add] at h
    exact h
  have hK1 : ∑ i : Fin 3, bandBoundSum (columnBandSum i) Bs ≤ K := of_decide_eq_true hK
  have hK2 : ((∑ i : Fin 3, bandBoundSum (columnBandSum i) Bs : ℚ) : ℝ) ≤ (K : ℝ) :=
    Rat.cast_le.mpr hK1
  rw [Rat.cast_sum] at hK2
  have h1 : ∑ i, bandWeightedSum (modeTableWeight oddRowBudget oddRate n) 64 1
      (columnBandSum i) ≤ (K : ℝ) :=
    (Finset.sum_le_sum fun i _ ↦ hband i).trans hK2
  have h2 := mul_le_mul_of_nonneg_left h1 oddAmplitude_nonneg
  have h3 : (32 : ℝ) * 22 * √2 ≤ 32 * 22 * (1415 / 1000) :=
    mul_le_mul_of_nonneg_left sqrt_two_le_1415 (by norm_num)
  rw [modeTableBound_bandPoly oddRowBudget oddRate oddAmplitude 64 columnBandSum n]
  exact (mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (Real.sqrt_nonneg 2))).trans
    (mul_le_mul_of_nonneg_right h3
      (mul_nonneg oddAmplitude_nonneg (Rat.cast_nonneg.mpr hK0)))

/-- **The one bound of the columns from the tests**, at every order `n`: the three parts with
the numbers `T` and `K` of the tests. -/
theorem columnRadialBound_le_of_checks {n : ℕ} {T K : ℚ} {rs Bs : List ℕ}
    (hT : tableTableOk n T = true) (hW : weightsOk n 0 rs Bs = true)
    (hL : ∀ i, ∀ a ∈ columnBandSum i, 0 ≤ a) (hlen : ∀ i, (columnBandSum i).length ≤ Bs.length)
    (hK : mixedSumOk Bs K = true) (hK0 : 0 ≤ K) :
    columnRadialBound n ≤
      2 * 22 ^ 2 * (T : ℝ) + 32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        modeModeBound oddRowBudget oddRateSum oddAmplitude oddAmplitude n := by
  unfold columnRadialBound
  exact add_le_add (add_le_add (add_le_add (tableTableBound_columnBandSum_le hT)
    (modeTableBound_columnBandSum_le hW hL hlen hK hK0))
    (modeTableBound_columnBandSum_le hW hL hlen hK hK0)) le_rfl

/-- **The one bound of the columns at the order `1`** from the tests, with the Gram part
`3 · 32² · oddAmplitude² · 2400`. -/
theorem columnRadialBound_one_le {T K : ℚ} {rs Bs : List ℕ} (hT : tableTableOk 1 T = true)
    (hW : weightsOk 1 0 rs Bs = true) (hL : ∀ i, ∀ a ∈ columnBandSum i, 0 ≤ a)
    (hlen : ∀ i, (columnBandSum i).length ≤ Bs.length) (hK : mixedSumOk Bs K = true)
    (hK0 : 0 ≤ K) :
    columnRadialBound 1 ≤
      2 * 22 ^ 2 * (T : ℝ) + 32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        3 * 32 ^ 2 * (oddAmplitude * oddAmplitude) * 2400 :=
  (columnRadialBound_le_of_checks hT hW hL hlen hK hK0).trans
    (add_le_add le_rfl modeModeBound_oddRowBudget_one_le)

/-- **The one bound of the columns at the order `64`** from the tests, with the Gram part
`3 · 32² · oddAmplitude² · 45 · 10 ^ 108`. -/
theorem columnRadialBound_64_le {T K : ℚ} {rs Bs : List ℕ} (hT : tableTableOk 64 T = true)
    (hW : weightsOk 64 0 rs Bs = true) (hL : ∀ i, ∀ a ∈ columnBandSum i, 0 ≤ a)
    (hlen : ∀ i, (columnBandSum i).length ≤ Bs.length) (hK : mixedSumOk Bs K = true)
    (hK0 : 0 ≤ K) :
    columnRadialBound 64 ≤
      2 * 22 ^ 2 * (T : ℝ) + 32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        32 * 22 * (1415 / 1000) * (oddAmplitude * (K : ℝ)) +
        3 * 32 ^ 2 * (oddAmplitude * oddAmplitude) * (45 * 10 ^ 108) :=
  (columnRadialBound_le_of_checks hT hW hL hlen hK hK0).trans
    (add_le_add le_rfl modeModeBound_oddRowBudget_64_le)

/-! ### The remainder of the rule -/

/-- **The remainder of the rule is monotone in the two bounds**, for every number of panels:
if `B ≤ B'` and `D ≤ D'`, then `panelRemainder P B D ≤ panelRemainder P B' D'`. -/
theorem panelRemainder_le_panelRemainder {P : ℕ} {B B' D D' : ℝ} (hB : B ≤ B') (hD : D ≤ D') :
    panelRemainder P B D ≤ panelRemainder P B' D' := by
  unfold panelRemainder
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hB (by positivity)) (by positivity)) (by positivity)))
    (Nat.cast_nonneg P)

end NavierStokes.Nonuniqueness.Exact.OddBall
