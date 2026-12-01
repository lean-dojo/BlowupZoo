/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorTotalCoef
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowWeights

/-!
# The sum of the errors of the mesh rows at the weights of the split rule

## Motivation

`sum_polarErr_le` (`OperatorTotalCoef.lean`) bounds the sum of the errors `polarErr` of the
mesh rows when the first two weights lie in `[0, τb]` and the mixed weights lie in `[0, 1]` and
have a sum at most `1`. Do the weights `splitTau`, `splitPress 1`, `splitMix 1` of the split
rule of (4.77) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) satisfy this, on every mesh?

## The idea

Yes. The first weight is `π d_i / (4 Nn)` with `d_i` equal to `1` or `2`, so it lies in
`[0, 2π / (4 Nn)]`. The second is the first times `cos² β_i`, which lies in `[0, 1]`. The mixed
weights are the weights of the sine rule at the reversed nodes: these are positive and have
the sum `1`, and the reversal of the nodes does not change the sum. So the sum of the errors
over the `Nn + 1` rows is at most `Nn + 1` times the part of the bound with the small factor
`2π / (4 Nn)`, plus the part that goes with the mixed weight once.

## Main results

* `splitTau_nonneg`, `splitTau_le`, `splitPress_one_nonneg`, `splitPress_one_le_splitTau`,
  `splitMix_one_nonneg`, `sum_splitMix_one`, `splitMix_one_le_one` (scope: all meshes, and
  `Nn > 0` where the sine rule is used): the signs, the upper bounds and the sum of the
  weights of the split rule.
* `sum_polarErr_split_le` (scope: all meshes `Nn > 0`, all `c > 0`, all `τb ≥ 2π / (4 Nn)`, all
  errors that are not negative): the sum over the rows `i ≤ Nn` of the errors `polarErr` at the
  three weights is at most `(Nn + 1) polarErrBase τb … + polarErrSlope τb …`.

## Relations

`sum_polarErr_le`, `polarErrBase`, `polarErrSlope` (`OperatorTotalCoef.lean`); `polarErr`
(`OperatorRowProgram.lean`); `splitTau_eq`, `splitPress_one_eq`, `splitMix_one_eq`
(`OperatorRowWeights.lean`); SymLean's `sum_quarterSinWeight`, `quarterSinWeight_pos`,
`trapezoidDouble`. The last result is the hypothesis `herr` of
`integral_sq_fieldOperator_sub_le_sq_of_opTotal` (`OperatorTotal.lean`) and of
`November.integral_sq_operatorEven_sub_le_of_rows` (`ExactCert/OperatorRows/Final.lean`) when
the error of every row is `polarErr` at the three weights with the same `c`, `ex`, `ey`, `εV`,
`εG`, `εC`. Level 8 has `sum_splitTau` and `splitTau_pos` for the mesh `1806` only. All
statements are general and have no constant of the November data.

## What stays open

The bound of `2π / (4 Nn)` by a rational number `τb` and the inequality between numbers that
compares the result with the room of the total are not in this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Analysis CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Determinant (betaNode splitTau splitPress splitMix)

/-- The doubled factor of the trapezoid rule is `1` or `2`, so it is at most `2`. -/
private theorem trapezoidDouble_le_two (N k : ℕ) : trapezoidDouble N k ≤ 2 := by
  unfold trapezoidDouble
  cases (Nat.beq k 0 || Nat.beq k N) <;> decide

/-- The first weight of every row of every mesh is not negative. -/
theorem splitTau_nonneg (Nn : ℕ) (i : Fin (Nn + 1)) : 0 ≤ splitTau Nn i := by
  rw [splitTau_eq]
  positivity

/-- The first weight of every row is at most `2π / (4 Nn)`: the factor `d_i` is at most `2`. -/
theorem splitTau_le (Nn : ℕ) (i : Fin (Nn + 1)) :
    splitTau Nn i ≤ Real.pi * 2 / (4 * Nn) := by
  have hd : (trapezoidDouble Nn i : ℝ) ≤ 2 := by
    exact_mod_cast trapezoidDouble_le_two Nn i
  rw [splitTau_eq]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd Real.pi_pos.le)
    (by positivity)

/-- The second weight of every row, with the factor `1` of the pressure, is not negative. -/
theorem splitPress_one_nonneg (Nn : ℕ) (i : Fin (Nn + 1)) : 0 ≤ splitPress 1 Nn i := by
  rw [splitPress_one_eq, ← splitTau_eq Nn i]
  exact mul_nonneg (splitTau_nonneg Nn i) (sq_nonneg _)

/-- The second weight of every row is at most the first: `cos² β_i ≤ 1`. -/
theorem splitPress_one_le_splitTau (Nn : ℕ) (i : Fin (Nn + 1)) :
    splitPress 1 Nn i ≤ splitTau Nn i := by
  rw [splitPress_one_eq, ← splitTau_eq Nn i]
  exact mul_le_of_le_one_right (splitTau_nonneg Nn i) (Real.cos_sq_le_one _)

/-- The mixed weight of every row of a mesh `Nn > 0`, with the factor `1` of the pressure, is
not negative: it is a weight of the sine rule. -/
theorem splitMix_one_nonneg {Nn : ℕ} (hN : 0 < Nn) (i : Fin (Nn + 1)) :
    0 ≤ splitMix 1 Nn i := by
  rw [splitMix_one_eq]
  exact (quarterSinWeight_pos hN _).le

/-- **The mixed weights of a mesh have the sum `1`.** They are the weights of the sine rule at
the reversed nodes, and the weights of the sine rule have the sum `1`. -/
theorem sum_splitMix_one {Nn : ℕ} (hN : 0 < Nn) :
    ∑ i : Fin (Nn + 1), splitMix 1 Nn i = 1 := by
  refine Eq.trans ?_ (sum_quarterSinWeight hN)
  refine Eq.trans ?_
    (Equiv.sum_comp Fin.revPerm fun n : Fin (Nn + 1) ↦ quarterSinWeight Nn n)
  refine sum_congr rfl fun i _ ↦ ?_
  rw [splitMix_one_eq, Fin.revPerm_apply, Fin.val_rev, Nat.add_sub_add_right]

/-- The mixed weight of every row of a mesh `Nn > 0` is at most `1`: the mixed weights are not
negative and have the sum `1`. -/
theorem splitMix_one_le_one {Nn : ℕ} (hN : 0 < Nn) (i : Fin (Nn + 1)) :
    splitMix 1 Nn i ≤ 1 :=
  (single_le_sum (fun j _ ↦ splitMix_one_nonneg hN j) (mem_univ i)).trans_eq
    (sum_splitMix_one hN)

/-- **The sum of the errors of the rows at the weights of the split rule.** On a mesh
`Nn > 0`, for `c > 0`, `τb ≥ 2π / (4 Nn)` and errors that are not negative, the sum over the
rows `i ≤ Nn` of `polarErr (splitTau Nn i) (splitPress 1 Nn i) (splitMix 1 Nn i) c …` is at
most `(Nn + 1) polarErrBase τb … + polarErrSlope τb …`. -/
theorem sum_polarErr_split_le {Nn : ℕ} (hN : 0 < Nn) {c ex ey εV εG εC τb : ℝ} (hc : 0 < c)
    (hτb : Real.pi * 2 / (4 * Nn) ≤ τb) (hεV : 0 ≤ εV) (hεG : 0 ≤ εG) (hεC : 0 ≤ εC)
    (hex : 0 ≤ ex) (hey : 0 ≤ ey) :
    ∑ i : Fin (Nn + 1),
        polarErr (splitTau Nn i) (splitPress 1 Nn i) (splitMix 1 Nn i) c ex ey εV εG εC ≤
      ((Nn + 1 : ℕ) : ℝ) * polarErrBase τb c ex ey εV εG +
        polarErrSlope τb c ex ey εV εG εC :=
  sum_polarErr_le (τ := fun i : Fin (Nn + 1) ↦ splitTau Nn i)
    (P := fun i : Fin (Nn + 1) ↦ splitPress 1 Nn i)
    (M := fun i : Fin (Nn + 1) ↦ splitMix 1 Nn i) hc (le_trans (by positivity) hτb)
    (fun i ↦ splitTau_nonneg Nn i) (fun i ↦ (splitTau_le Nn i).trans hτb)
    (fun i ↦ splitPress_one_nonneg Nn i)
    (fun i ↦ ((splitPress_one_le_splitTau Nn i).trans (splitTau_le Nn i)).trans hτb)
    (fun i ↦ splitMix_one_nonneg hN i) (fun i ↦ splitMix_one_le_one hN i)
    (sum_splitMix_one hN).le hεV hεG hεC hex hey

end NavierStokes.Nonuniqueness.Exact.InverseResidual
