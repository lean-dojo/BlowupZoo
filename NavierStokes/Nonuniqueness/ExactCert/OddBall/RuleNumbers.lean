/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.ColumnRule
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.RemainderNumbers
public import NavierStokes.Nonuniqueness.ExactCert.OddBall.BallAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The numbers of the rule over the nodes of the ball family

## Motivation

The rule over the `2048` nodes encloses the integral over the ball of a pair of fields of a
block of the columns behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
with an error `panelGramError δ Z Ra Rb G_aa G_bb + 2π η`, where `δ`, `Z`, `Ra`, `Rb` are
expressions in the error functions of the node kernel. Which rational numbers bound these
expressions, for all pairs at once?

## The idea

Every expression is a polynomial in a few quantities with bounds in the tree: the bound
`2.2 · 10⁻¹³` of the error of the entry rows at every scale, the error
`oddRowError ≤ 5 · 10⁻¹⁴` of the rows of the fields, the multipliers `|μ_k| ≤ 21`, used as
`≤ 32`, and `√(2π) ≤ 2.51`. The distance of the table of a column at the weight zero is at
most `1.09 · 10⁻¹¹`, so the pointwise error for one unit of the scale is at most `3 · 10⁻¹¹`
and the coefficient of the weight is at most `7.2 · 10⁻¹²`. With
`scaledWeightBound + 1 ≤ 14682` the sum of the squares of the pointwise errors is at most
`(6 · 10⁻⁹)²`. The rounding `sectorQRE 4` is at most `3.4 · 10⁻¹²`, which bounds the two
other expressions. The enclosure of a pair with these numbers follows from the
rule at the columns, the monotonicity of the error in its arguments and the bound of the
derivatives of the radial functions of all pairs.

## Main results

* `ruleFieldError`, `ruleRounding`, `ruleSlotError` (definitions): `6 · 10⁻⁹`, `5 · 10⁻⁸`,
  `4 · 10⁻¹⁰`; `ruleFieldError_nonneg`; `scaledWeightBound_add_one_le` (the family):
  `scaledWeightBound + 1 ≤ 14682`.
* `abs_multiplierNumerator_div_le` (the 25 stored multipliers): `|μ_k| ≤ 32`.
* `columnTableDist_zero_le` (all multipliers with `|μ| ≤ 32`), `nodeRhoUnit_nonneg`,
  `nodeRhoUnit_le`, `nodeRhoSlope_nonneg`, `nodeRhoSlope_le` (all entries `k`): the bounds of
  the error functions.
* `nodeRhoSqBound_le`, `sqrt_nodeRhoSqBound_le` (all entries `k`):
  `nodeRhoSqBound k ≤ ruleFieldError²`.
* `sectorQRE_mul_le_ruleRounding` (the family): the weighted sum of the rounding.
* `abs_integral_ball_inner_blockField_columnTableField_sub_ballGramValue_le` (one example, the
  November data and the rule with `64` panels; every block `g < 5`, all entries `a ≤ b < 30`;
  conditional on the checks of the `2048` nodes and on a bound `η` of the remainder of the
  rule): the integral of `⟨X_a, X_b⟩` over the ball is within
  `panelGramError ruleSlotError ruleRounding ruleFieldError ruleFieldError G_aa G_bb + 2π η`
  of `ballGramValue g a b`.

## Relations

`abs_integral_ball_inner_blockField_columnTableField_sub_le` (`ColumnRule.lean`);
`nodeRhoSqBound`, `nodeRhoUnit`, `nodeRhoSlope`, `nodeRho_nonneg`, `nodeRho_zero_le`,
`columnTableDist_nonneg` (`FamilyRule.lean`); `hasFrequencyBudget_eval_columnTableTrig`,
`columnRadialBound`, `blockRadialBound_columnBandList_le` (`ColumnBudgets.lean`);
`panelRemainder_le_panelRemainder` (`RemainderNumbers.lean`); `ballGramValue`
(`BallAssembly.lean`); `scaledWeightBound` (`TotalSums.lean`); `OddMatrix.abs_multiplier_le`
(`ExactCert/OddMatrix/BallEnclosures.lean`); `multiplier_eq_multiplierNumerator_div`
(`ColumnEnclosures.lean`); `columnTableDist`, `columnTableBound`, `sectorQRE_four_le`
(`NodeEnclosure.lean`); `blockRho_of_lt`, `blockRho_of_le` (`ColumnNode.lean`);
`BallRule.panelGramError_mono` (`Exact/BallRule/PanelRule.lean`); `sectorQRE`
(`Exact/Forcing/SectorQNode.lean`); `November.oddRowError_le`
(`Exact/Forcing/NovemberFieldRows.lean`); level 8's `sqrt_two_pi_le`, `tableRowErr`
(`Ball/QGram/TableFieldError.lean`).

## What stays open

The checks of the nodes and the bound `η` of the remainder are hypotheses here:
`RemainderBound.lean` proves `η = 10⁻¹⁴`, and `TotalEnclosure.lean` takes the enclosure of a
pair to `OddMatrix.BallEnclosures`. The diagonal values `ballGramValue g a a` are not
evaluated here. (4.78) is not proved here.
-/

@[expose] public noncomputable section

open MeasureTheory Real
open PDE.Analysis PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.BallRule
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-! ### The three numbers -/

/-- **The bound of the weighted root mean square of the pointwise errors of the rows of an
entry over the nodes**: `6 · 10⁻⁹`. -/
def ruleFieldError : ℝ := 6 / 10 ^ 9

/-- **The bound of the weighted sum of the rounding of the pairings over the nodes**:
`5 · 10⁻⁸`. -/
def ruleRounding : ℝ := 5 / 10 ^ 8

/-- **The bound of the error of the slots of the totals**, from the rounding of the integer
weights: `4 · 10⁻¹⁰`. -/
def ruleSlotError : ℝ := 4 / 10 ^ 10

/-- The bound of the errors of the fields is nonnegative. -/
theorem ruleFieldError_nonneg : 0 ≤ ruleFieldError := by
  unfold ruleFieldError
  positivity

/-! ### The error functions -/

/-- **The 25 stored multipliers, as the integers of the programs over `2^61`, are at most `32`
in absolute value**, for an index `k < 25` that is a natural number:
`OddMatrix.abs_multiplier_le` gives the bound `21` for the index in `Fin 25`. -/
theorem abs_multiplierNumerator_div_le {k : ℕ} (hk : k < 25) :
    |(multiplierNumerator k : ℝ) / 2 ^ 61| ≤ 32 := by
  have h := OddMatrix.abs_multiplier_le ⟨k, hk⟩
  rw [multiplier_eq_multiplierNumerator_div] at h
  exact h.trans (by norm_num)

/-- **The distance of the table of a column at the weight zero is at most `1.09 · 10⁻¹¹`**,
for every multiplier with `|μ| ≤ 32`. -/
theorem columnTableDist_zero_le {μ : ℝ} (hμ : |μ| ≤ 32) :
    columnTableDist 0 μ ≤ 109 / 10 ^ 13 := by
  have a0 : (0 : ℝ) * (14 / 10 ^ 13 + |μ| * (1 / 2 ^ 51)) = 0 := zero_mul _
  have a1 : (484 : ℝ) * 2 / 2 ^ 88 * (2 ^ 245 / (22 ^ 2 * 2 ^ 222) + |μ| * (2 ^ 92 / 2 ^ 80)) ≤
      484 * 2 / 2 ^ 88 * (2 ^ 245 / (22 ^ 2 * 2 ^ 222) + 32 * (2 ^ 92 / 2 ^ 80)) :=
    mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hμ (by positivity))) (by positivity)
  have a2 : (2 : ℝ) * (1002 / 2 ^ 49 + 0 +
      484 * 2 / 2 ^ 88 * (2 ^ 245 / (22 ^ 2 * 2 ^ 222) + 32 * (2 ^ 92 / 2 ^ 80)) +
        2 ^ 10 / 2 ^ 48) ≤ 109 / 10 ^ 13 := by
    norm_num
  unfold columnTableDist rowTableErr
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith

/-- The pointwise error at the weight zero for one unit of the scale is nonnegative. -/
theorem nodeRhoUnit_nonneg (k : ℕ) : 0 ≤ nodeRhoUnit k := by
  have h := (nodeRho_nonneg (le_refl (0 : ℝ)) 0 k).trans (nodeRho_zero_le 0 k)
  rw [pow_zero, one_mul] at h
  exact h

/-- **The pointwise error at the weight zero for one unit of the scale is at most
`3 · 10⁻¹¹`**, for every entry: from the bound `2.2 · 10⁻¹³` of the error of the entry rows in
`nodeRhoUnit`, `oddRowError ≤ 5 · 10⁻¹⁴`, `√(2π) ≤ 2.51` and the distance `1.09 · 10⁻¹¹` of the
table of a column at the weight zero. -/
theorem nodeRhoUnit_le (k : ℕ) : nodeRhoUnit k ≤ 3 / 10 ^ 11 := by
  have ho := November.oddRowError_le
  have a1 : 3 * (12 + 22 / 10 ^ 14) * November.oddRowError ≤
      3 * (12 + 22 / 10 ^ 14) * (5 / 10 ^ 14) :=
    mul_le_mul_of_nonneg_left ho (by norm_num)
  unfold nodeRhoUnit
  by_cases hk : k < 25
  · have hd0 := columnTableDist_nonneg (le_refl (0 : ℝ)) ((multiplierNumerator k : ℝ) / 2 ^ 61)
    have hd := columnTableDist_zero_le (abs_multiplierNumerator_div_le hk)
    have a2 : √(2 * π) * columnTableDist 0 ((multiplierNumerator k : ℝ) / 2 ^ 61) ≤
        251 / 100 * (109 / 10 ^ 13) := mul_le_mul sqrt_two_pi_le hd hd0 (by norm_num)
    have a4 : (2 * 2 ^ 60 / 2 ^ 48 + columnTableDist 0 ((multiplierNumerator k : ℝ) / 2 ^ 61) +
          columnTableDist 0 ((multiplierNumerator k : ℝ) / 2 ^ 61)) / 2 ^ 60 ≤
        (2 * 2 ^ 60 / 2 ^ 48 + 109 / 10 ^ 13 + 109 / 10 ^ 13) / 2 ^ 60 :=
      div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl hd) hd) (by positivity)
    have a3 : (799 : ℝ) / 2 ^ 56 + (2 * 2 ^ 60 / 2 ^ 48 + 109 / 10 ^ 13 + 109 / 10 ^ 13) / 2 ^ 60 +
        (22 / 10 ^ 14 * 2 + 3 * (12 + 22 / 10 ^ 14) * (5 / 10 ^ 14)) +
        251 / 100 * (109 / 10 ^ 13) ≤ 3 / 10 ^ 11 := by
      norm_num
    rw [blockRho_of_lt _ _ _ hk]
    unfold tableRowErr columnTableBound
    linarith
  · have b0 : √(2 * π) * (0 : ℝ) = 0 := mul_zero _
    have b3 : (799 : ℝ) / 2 ^ 56 + (0 + 0) / 2 ^ 60 +
        (22 / 10 ^ 14 * 2 + 3 * (12 + 22 / 10 ^ 14) * (5 / 10 ^ 14)) ≤ 3 / 10 ^ 11 := by
      norm_num
    rw [blockRho_of_le _ _ _ (Nat.not_lt.mp hk)]
    unfold tableRowErr
    linarith

/-- The coefficient of the weight in the pointwise error is nonnegative, for every entry. -/
theorem nodeRhoSlope_nonneg (k : ℕ) : 0 ≤ nodeRhoSlope k := by
  unfold nodeRhoSlope
  exact mul_nonneg (by positivity) (Set.indicator_nonneg (fun c _ ↦ by positivity) k)

/-- **The coefficient of the weight in the pointwise error is at most `7.2 · 10⁻¹²`**, for
every entry: from `|μ_k| ≤ 32` and `√(2π) ≤ 2.51`. -/
theorem nodeRhoSlope_le (k : ℕ) : nodeRhoSlope k ≤ 72 / 10 ^ 13 := by
  unfold nodeRhoSlope
  by_cases hk : k < 25
  · have hm := abs_multiplierNumerator_div_le hk
    have a0 : (0 : ℝ) ≤
        2 * (14 / 10 ^ 13 + |(multiplierNumerator k : ℝ) / 2 ^ 61| * (1 / 2 ^ 51)) := by
      positivity
    have a1 : 2 * (14 / 10 ^ 13 + |(multiplierNumerator k : ℝ) / 2 ^ 61| * (1 / 2 ^ 51)) ≤
        2 * (14 / 10 ^ 13 + 32 * (1 / 2 ^ 51)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm (by positivity))) (by norm_num)
    have a2 : (2 / 2 ^ 60 + √(2 * π)) *
          (2 * (14 / 10 ^ 13 + |(multiplierNumerator k : ℝ) / 2 ^ 61| * (1 / 2 ^ 51))) ≤
        (2 / 2 ^ 60 + 251 / 100) * (2 * (14 / 10 ^ 13 + 32 * (1 / 2 ^ 51))) :=
      mul_le_mul (add_le_add le_rfl sqrt_two_pi_le) a1 a0 (by norm_num)
    rw [Set.indicator_of_mem (Set.mem_Iio.mpr hk)]
    exact a2.trans (by norm_num)
  · have hk' : k ∉ Set.Iio 25 := fun h ↦ hk (Set.mem_Iio.mp h)
    rw [Set.indicator_of_notMem hk', mul_zero]
    norm_num

/-- The bound of the scaled weights plus one is at most `14682`. -/
theorem scaledWeightBound_add_one_le : (scaledWeightBound : ℝ) + 1 ≤ 14682 := by
  unfold scaledWeightBound
  norm_num

/-- **The bound of the sum of the squares of the pointwise errors of every entry is at most
`ruleFieldError²`**: `2 (3 · 10⁻¹¹)² · 14682 + 2 (7.2 · 10⁻¹²)² · 484 · 32 ≤ (6 · 10⁻⁹)²`. -/
theorem nodeRhoSqBound_le (k : ℕ) : nodeRhoSqBound k ≤ ruleFieldError ^ 2 := by
  have hu := pow_le_pow_left₀ (nodeRhoUnit_nonneg k) (nodeRhoUnit_le k) 2
  have hs := pow_le_pow_left₀ (nodeRhoSlope_nonneg k) (nodeRhoSlope_le k) 2
  have a1 : 2 * nodeRhoUnit k ^ 2 * ((scaledWeightBound : ℝ) + 1) ≤
      2 * (3 / 10 ^ 11) ^ 2 * 14682 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) scaledWeightBound_add_one_le
      (by positivity) (by positivity)
  have a2 : 2 * nodeRhoSlope k ^ 2 * (484 * 32) ≤ 2 * (72 / 10 ^ 13) ^ 2 * (484 * 32) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num)) (by norm_num)
  have a3 : (2 : ℝ) * (3 / 10 ^ 11) ^ 2 * 14682 + 2 * (72 / 10 ^ 13) ^ 2 * (484 * 32) ≤
      (6 / 10 ^ 9) ^ 2 := by
    norm_num
  unfold nodeRhoSqBound ruleFieldError
  exact (add_le_add a1 a2).trans a3

/-- The root of the bound of the sum of the squares of the pointwise errors of every entry is
at most `ruleFieldError`. -/
theorem sqrt_nodeRhoSqBound_le (k : ℕ) : √(nodeRhoSqBound k) ≤ ruleFieldError :=
  (Real.sqrt_le_left ruleFieldError_nonneg).mpr (nodeRhoSqBound_le k)

/-- **The weighted sum of the rounding of the pairings is at most `ruleRounding`**:
`sectorQRE 4 · (scaledWeightBound + 1) ≤ 34 / 10^13 · 14682 ≤ 5 · 10⁻⁸`
(`sectorQRE_four_le`). -/
theorem sectorQRE_mul_le_ruleRounding : sectorQRE 4 * (scaledWeightBound + 1) ≤ ruleRounding :=
  (mul_le_mul sectorQRE_four_le scaledWeightBound_add_one_le (by positivity) (by norm_num)).trans
    (by unfold ruleRounding; norm_num)

/-! ### The enclosure of a pair with the three numbers -/

/-- **The integral over the ball of a pair of fields of a block of the columns, with one set
of numbers.** Let every node of the rule with `64` panels have its checks, and let `η` bound
the remainder `panelRemainder 64 (columnRadialBound 64) (columnRadialBound 1)` of the rule.
Then for every block `g < 5` and all entries `a ≤ b < 30`

`|∫_{B(0,32)} ⟨X_a, X_b⟩ - G_ab| ≤
  panelGramError ruleSlotError ruleRounding ruleFieldError ruleFieldError G_aa G_bb + 2π η`,

with `X_k = blockField columnTableField g k` and `G = ballGramValue g`. It is the rule at the
columns with the budgets `bandPoly 64 (columnBandList c i)` of their tables; the bound of the
derivatives of the radial function of every pair is at most `columnRadialBound`, and the
error is monotone in its arguments. The error of the slots of the totals,
`32 (64 · 4^8) (6 · 4² + sectorQRE 4) / 2^65`, is at most `ruleSlotError` because
`sectorQRE 4 ≤ 34 / 10^13`. -/
theorem abs_integral_ball_inner_blockField_columnTableField_sub_ballGramValue_le
    (hchecks : ∀ p < 64, ∀ i < 32, ∃ out, NodeChecks p i out) {η : ℝ}
    (hη : panelRemainder 64 (columnRadialBound 64) (columnRadialBound 1) ≤ η) :
    ∀ g < 5, ∀ a b, a ≤ b → b < 30 →
      |(∫ y in Metric.ball (0 : ℝ^3) 32,
          ⟪blockField columnTableField g a y, blockField columnTableField g b y⟫) -
        ballGramValue g a b| ≤
        panelGramError ruleSlotError ruleRounding ruleFieldError ruleFieldError
          (ballGramValue g a a) (ballGramValue g b b) + 2 * π * η := by
  intro g hg a b hab hb
  have hrem : panelRemainder 64
      (blockRadialBound (fun c i ↦ bandPoly 64 (columnBandList c i)) a b 64)
      (blockRadialBound (fun c i ↦ bandPoly 64 (columnBandList c i)) a b 1) ≤ η :=
    (panelRemainder_le_panelRemainder (blockRadialBound_columnBandList_le a b 64)
      (blockRadialBound_columnBandList_le a b 1)).trans hη
  have h := abs_integral_ball_inner_blockField_columnTableField_sub_le hchecks
    (S := fun c i ↦ bandPoly 64 (columnBandList c i)) hasFrequencyBudget_eval_columnTableTrig
    hg hab hb hrem
  have hδ : 32 * (64 * 4 ^ 8) * (6 * 4 ^ 2 + sectorQRE 4) / 2 ^ 65 ≤ ruleSlotError := by
    have hq := sectorQRE_four_le
    unfold ruleSlotError
    linarith
  unfold ballGramValue
  exact h.trans (add_le_add (panelGramError_mono hδ
    sectorQRE_mul_le_ruleRounding (Real.sqrt_nonneg _) (sqrt_nodeRhoSqBound_le a)
    (Real.sqrt_nonneg _) (sqrt_nodeRhoSqBound_le b) le_rfl le_rfl) le_rfl)

end NavierStokes.Nonuniqueness.Exact.OddBall
