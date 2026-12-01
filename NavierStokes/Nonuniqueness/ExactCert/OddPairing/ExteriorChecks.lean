/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.NodesAll
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.ExteriorEnclosure
public import NavierStokes.Nonuniqueness.ExactCert.OddPairing.ExteriorWeights
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import CAS.Numerics.Tactic
public import Mathlib.Tactic.IntervalCases

/-!
# The norms off the ball of the table parts of the odd residual columns

## Motivation

(4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) is reduced to the enclosures of the
ball integrals of the raw residual columns and a bound `d` of the 25 norms
`∫_{|x| ≥ 32} |T_i|²` of their table parts off the ball
(`OddMatrix.residual_le_of_ballEnclosures`). Which `d` do the stored values of the node family
give?

## The idea

`ExteriorEnclosure.lean` bounds every norm by `(q₀ + m ρ r)²` from the passed tests of all 8032
nodes (`node_checks`), the ends of the weights of the interval from the node `1238` to `π/2`
(`intervalPeriodWeight_mem_exteriorWeight`), comparisons of block sums over the nodes with
stored integers, and comparisons of rational numbers formed from the stored integers. Here the
kernel runs these checks on the stored values `storedNode`. The stored integers are the sums
themselves, printed once by the interpreter; they prove nothing. With `q₀ = 684 · 10⁻⁶`,
`m = 21`, `ρ = 2.001 · 10⁻⁶` and `r = 1.000001` the bound is `5.3 · 10⁻⁷`. This `ρ` is the one
of the node family of the block of the eigenfunction. The smaller `ρ = 10⁻⁹` that the same
nodes give (`PairingChecks.lean`) would make it `4.68 · 10⁻⁷`; it is not used, so that this
module does not depend on the sums of the pairings.

## Main results

One example, the November data.

* `storedCapT_le`, `exteriorAbsSum_le`, `exteriorCapSum_le`, `exteriorCapSqSum_le`,
  `le_columnUpperBound_0` to `le_columnUpperBound_24`: the kernel sums.
* `columnHighQ_le`: the 25 comparisons of rational numbers.
* `setIntegral_compl_ball_norm_sq_residualTableOdd_le` (no hypothesis): for every `i`,
  `∫_{|x| ≥ 32} |T_i|² ≤ 53 · 10⁻⁸`, the hypothesis `hd` of
  `OddMatrix.residual_le_of_ballEnclosures`.

## Relations

`node_checks` (`NodesAll.lean`),
`setIntegral_compl_ball_norm_sq_residualTableOdd_le_of_nodeChecks`, `columnHighQ`
(`ExteriorEnclosure.lean`), `intervalPeriodWeight_mem_exteriorWeight`, `exteriorWeightLow`,
`exteriorWeightUp`, `exteriorWeightDenQ` (`ExteriorWeights.lean`), `rawNorm_le`
(`ExteriorEnclosure.lean`), `OddMatrix.abs_multiplier_le`
(`ExactCert/OddMatrix/BallEnclosures.lean`), `OddFields.abs_inv_rawNorm_sub_one_le`
(`ExactCert/OddFields/CrossFinal.lean`).

## What stays open

Nothing of the norms off the ball. The enclosures of the ball integrals of the raw residual
columns (`OddMatrix.BallEnclosures`), the other hypothesis of
`OddMatrix.residual_le_of_ballEnclosures`, are in `ExactCert/OddBall/Bound.lean`, and (4.78) in
`ExactCert/OddMatrix/OddFamilyBounds.lean`.

Written by `Computation/Exact/generate-odd-exterior-totals.py`; do not edit.
-/

@[expose] public noncomputable section

-- the declarations are elaborated one after the other, so that no two kernel sums run at once
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddPairing

open CAS.Numerics MeasureTheory PDE.Analysis NavierStokes.Nonuniqueness.Exact.November
open NavierStokes.Nonuniqueness.Exact.RowPairing

/-! ### The stored bounds -/

/-- The stored upper bounds of the block sums of the 25 norms off the ball. -/
def columnUpperBound (j : ℕ) : ℤ :=
  match j with
  | 0 => 6787479592422605948601287793153021966925252130780102000640
  | 1 => 6971146980456275632541595460015573433965417513897217228800
  | 2 => 6398586498633525099581297075060539858823485766426280591360
  | 3 => 4882990208430294762980599145522212225019215670600594882560
  | 4 => 4002605072663226341012344775682948345795731400010068131840
  | 5 => 3399255044130571971965949939992236581342306720127133941760
  | 6 => 2584917973532508074912065844617175368102752052835547873280
  | 7 => 307378052784577213938848661865371178173225516265918955520
  | 8 => 2077856336372626254615343282223313487831165276312410521600
  | 9 => 1572271600883379057350294967782961240967401043528777728000
  | 10 => 1013552575791521865846868232804489982152244686496611696640
  | 11 => 382709170580403428135348840098593157510809527050441850880
  | 12 => 722337871951598643381482880556849028447324450649622446080
  | 13 => 16750231112613781882900058587944378951002221014448865280
  | 14 => 537812086101014621512254200686530392165706807448552079360
  | 15 => 84165201103845782646565941216095343405358320272487219200
  | 16 => 204061230172641408767319978292514684594554448616798289920
  | 17 => 264560295642894597603994352177981304303302523579824865280
  | 18 => 21557337071518996245559682153583347171153952613104353280
  | 19 => 261895548506608695539987186055126366832462252332181094400
  | 20 => 63643531889155835219448474747983886040989382151304642560
  | 21 => 113819939875902151284002882269443347750652522698385653760
  | 22 => 69465302594322855309583481733033453637974442758394347520
  | 23 => 51416354960208545791427909960070156908396546928798597120
  | 24 => 44987283360091446317381261138690224863568568792509317120
  | _ => 0

/-- The stored bound of the sum of the larger absolute ends of the weights. -/
def exteriorAbsBound : ℕ :=
  4596924022842193272670399573793489885465841500160

/-- The stored bound of the sum of the larger absolute ends of the weights times the stored
caps of the rows of the columns (the sum, rounded up in its top 64 bits). -/
def exteriorCapBound : ℕ :=
  Nat.mul 13376358348507506750 (Nat.pow 2 319)

/-- The stored bound of the sum of the larger absolute ends of the weights times the squares of
the stored caps of the rows of the columns (the sum, rounded up in its top 64 bits). -/
def exteriorCapSqBound : ℕ :=
  Nat.mul 17166262493040223882 (Nat.pow 2 551)

/-! ### The kernel sums -/

/-- The stored caps of the rows of the columns of all 8032 nodes are at most `2^236`: one
kernel check over the nodes. -/
theorem storedCapT_check : natAll 8032 (fun a ↦
    Nat.ble (storedCapT (storedNode a)) (Nat.pow 2 236)) = true := by
  cega

/-- The sum of the larger absolute ends of the weights is at most its stored bound (kernel). -/
theorem exteriorAbsSum_le :
    absEndSumBlocks 251 32 exteriorWeightLow exteriorWeightUp ≤ exteriorAbsBound := by
  cega

/-- The sum of the absolute ends times the stored caps is at most its stored bound (kernel). -/
theorem exteriorCapSum_le :
    absEndMulSumBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ storedCapT (storedNode a)) ≤
      exteriorCapBound := by
  cega

/-- The sum of the absolute ends times the squares of the stored caps is at most its stored
bound (kernel). -/
theorem exteriorCapSqSum_le :
    absEndMulSumBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ Nat.mul (storedCapT (storedNode a)) (storedCapT (storedNode a))) ≤
      exteriorCapSqBound := by
  cega

/-- The upper block sum of the field `0` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_0 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 0) (fun a ↦ columnHighGrid (storedNode a) 0) ≤
      columnUpperBound 0 := by
  cega

/-- The upper block sum of the field `1` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_1 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 1) (fun a ↦ columnHighGrid (storedNode a) 1) ≤
      columnUpperBound 1 := by
  cega

/-- The upper block sum of the field `2` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_2 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 2) (fun a ↦ columnHighGrid (storedNode a) 2) ≤
      columnUpperBound 2 := by
  cega

/-- The upper block sum of the field `3` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_3 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 3) (fun a ↦ columnHighGrid (storedNode a) 3) ≤
      columnUpperBound 3 := by
  cega

/-- The upper block sum of the field `4` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_4 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 4) (fun a ↦ columnHighGrid (storedNode a) 4) ≤
      columnUpperBound 4 := by
  cega

/-- The upper block sum of the field `5` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_5 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 5) (fun a ↦ columnHighGrid (storedNode a) 5) ≤
      columnUpperBound 5 := by
  cega

/-- The upper block sum of the field `6` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_6 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 6) (fun a ↦ columnHighGrid (storedNode a) 6) ≤
      columnUpperBound 6 := by
  cega

/-- The upper block sum of the field `7` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_7 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 7) (fun a ↦ columnHighGrid (storedNode a) 7) ≤
      columnUpperBound 7 := by
  cega

/-- The upper block sum of the field `8` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_8 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 8) (fun a ↦ columnHighGrid (storedNode a) 8) ≤
      columnUpperBound 8 := by
  cega

/-- The upper block sum of the field `9` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_9 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 9) (fun a ↦ columnHighGrid (storedNode a) 9) ≤
      columnUpperBound 9 := by
  cega

/-- The upper block sum of the field `10` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_10 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 10) (fun a ↦ columnHighGrid (storedNode a) 10) ≤
      columnUpperBound 10 := by
  cega

/-- The upper block sum of the field `11` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_11 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 11) (fun a ↦ columnHighGrid (storedNode a) 11) ≤
      columnUpperBound 11 := by
  cega

/-- The upper block sum of the field `12` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_12 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 12) (fun a ↦ columnHighGrid (storedNode a) 12) ≤
      columnUpperBound 12 := by
  cega

/-- The upper block sum of the field `13` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_13 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 13) (fun a ↦ columnHighGrid (storedNode a) 13) ≤
      columnUpperBound 13 := by
  cega

/-- The upper block sum of the field `14` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_14 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 14) (fun a ↦ columnHighGrid (storedNode a) 14) ≤
      columnUpperBound 14 := by
  cega

/-- The upper block sum of the field `15` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_15 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 15) (fun a ↦ columnHighGrid (storedNode a) 15) ≤
      columnUpperBound 15 := by
  cega

/-- The upper block sum of the field `16` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_16 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 16) (fun a ↦ columnHighGrid (storedNode a) 16) ≤
      columnUpperBound 16 := by
  cega

/-- The upper block sum of the field `17` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_17 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 17) (fun a ↦ columnHighGrid (storedNode a) 17) ≤
      columnUpperBound 17 := by
  cega

/-- The upper block sum of the field `18` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_18 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 18) (fun a ↦ columnHighGrid (storedNode a) 18) ≤
      columnUpperBound 18 := by
  cega

/-- The upper block sum of the field `19` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_19 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 19) (fun a ↦ columnHighGrid (storedNode a) 19) ≤
      columnUpperBound 19 := by
  cega

/-- The upper block sum of the field `20` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_20 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 20) (fun a ↦ columnHighGrid (storedNode a) 20) ≤
      columnUpperBound 20 := by
  cega

/-- The upper block sum of the field `21` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_21 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 21) (fun a ↦ columnHighGrid (storedNode a) 21) ≤
      columnUpperBound 21 := by
  cega

/-- The upper block sum of the field `22` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_22 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 22) (fun a ↦ columnHighGrid (storedNode a) 22) ≤
      columnUpperBound 22 := by
  cega

/-- The upper block sum of the field `23` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_23 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 23) (fun a ↦ columnHighGrid (storedNode a) 23) ≤
      columnUpperBound 23 := by
  cega

/-- The upper block sum of the field `24` is at most its stored bound (kernel). -/
theorem le_columnUpperBound_24 :
    intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) 24) (fun a ↦ columnHighGrid (storedNode a) 24) ≤
      columnUpperBound 24 := by
  cega

/-! ### The comparisons of rational numbers -/

/-- **The rational upper ends of the 25 norms off the ball are at most `(684 · 10⁻⁶)²`**: a
comparison of rational numbers by the kernel, on the stored bounds, with the distance
`15 · 10⁻¹³` of the rows. -/
theorem columnHighQ_le : ∀ j : Fin 25,
    columnHighQ (columnUpperBound j) exteriorAbsBound exteriorCapBound exteriorCapSqBound
        exteriorWeightDenQ (15 / 10 ^ 13) ≤ (684 / 10 ^ 6) ^ 2 := by
  cega

/-! ### The result -/

/-- The stored caps of the rows of the columns are at most `2^236`. -/
theorem storedCapT_le {a : ℕ} (ha : a < 2 * 4016) : storedCapT (storedNode a) ≤ 2 ^ 236 :=
  Nat.le_of_ble_eq_true (natAll_spec storedCapT_check ha)

-- the comparison of the cap has `2 ^ 639`, above the default threshold of evaluated powers
set_option exponentiation.threshold 700 in
/-- **The norms off the ball of the table parts of the raw residual columns** (the hypothesis
`hd` of `OddMatrix.residual_le_of_ballEnclosures`, for (4.78)): for every field `i`,
`∫_{|x| ≥ 32} |T_i|² ≤ 53 · 10⁻⁸`, with `T_i = R_i - μ_i v̄` the table part of the raw residual
column of the November data at the stored eigenvalue. No hypothesis: the tests of all 8032
nodes, the tested ends of the weights, the kernel sums and the comparisons of this module. The
bound is `(q₀ + m ρ r)²` with `q₀ = 684 · 10⁻⁶`, `m = 21`, `ρ = 2.001 · 10⁻⁶`, `r = 1.000001`. -/
theorem setIntegral_compl_ball_norm_sq_residualTableOdd_le (i : Fin 25) :
    ∫ x in (Metric.ball (0 : ℝ^3) 32)ᶜ, ‖residualTableOdd rawEigenvalue i x‖ ^ 2 ≤
      53 / 10 ^ 8 := by
  have hU : ∀ j < 25, intervalUpperBlocks 251 32 exteriorWeightLow exteriorWeightUp
      (fun a ↦ columnLowGrid (storedNode a) j) (fun a ↦ columnHighGrid (storedNode a) j) ≤
        columnUpperBound j := by
    intro j hj
    interval_cases j
    exacts [le_columnUpperBound_0, le_columnUpperBound_1, le_columnUpperBound_2,
    le_columnUpperBound_3, le_columnUpperBound_4, le_columnUpperBound_5, le_columnUpperBound_6,
    le_columnUpperBound_7, le_columnUpperBound_8, le_columnUpperBound_9, le_columnUpperBound_10,
    le_columnUpperBound_11, le_columnUpperBound_12, le_columnUpperBound_13,
    le_columnUpperBound_14, le_columnUpperBound_15, le_columnUpperBound_16,
    le_columnUpperBound_17, le_columnUpperBound_18, le_columnUpperBound_19,
    le_columnUpperBound_20, le_columnUpperBound_21, le_columnUpperBound_22,
    le_columnUpperBound_23, le_columnUpperBound_24]
  have h := setIntegral_compl_ball_norm_sq_residualTableOdd_le_of_nodeChecks
    (fun a ha ↦ node_checks ha) (by norm_num [exteriorWeightDenQ])
    (fun a ha ↦ intervalPeriodWeight_mem_exteriorWeight ha) (fun a ha ↦ storedCapT_le ha)
    (by norm_num) OddMatrix.abs_multiplier_le OddFields.abs_inv_rawNorm_sub_one_le rawNorm_le
    (ε := 15 / 10 ^ 13) (by norm_num) hU exteriorAbsSum_le exteriorCapSum_le exteriorCapSqSum_le
    (q₀ := 684 / 10 ^ 6) (by norm_num) columnHighQ_le i
  refine h.trans ?_
  norm_num

end NavierStokes.Nonuniqueness.Exact.OddPairing
