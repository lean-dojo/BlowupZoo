/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradSinWeights
public import NavierStokes.Nonuniqueness.ExactCert.TrialGram.GradWeightSums
public import NavierStokes.Nonuniqueness.Exact.Trial.GradColumnSound

/-!
# The stored row of the upper sine weights is the row of the weights

## Motivation

The tests of the stored columns of the gradient rows read their node weights from the stored
row `trialGradSinWeights`. Are its slots the weights `sinWeightUpper 612 100` of the rule?

## The idea

The kernel builds the packed row of the `613` weights once and finds the stored number. Each
weight is below `2¹²⁸`, because the sum of all of them is at most `612 · 2¹⁰⁰ + 2⁴⁹`
(`GradWeightSums.lean`), so slot `b` of the packed row is the weight of the node `b`.

## Main results

All for one example, the rule `612` with level 8's words.

* `packSlots_sinWeightUpper`: the kernel's packed row of the weights is the stored row.
* `sinWeightUpper_le`: every weight is at most `612 · 2¹⁰⁰ + 2⁴⁹`.
* `slot_trialGradSinWeights`: slot `b` of the stored row is the upper sine weight of the node
  `b`, for `b < 613`.
* `trialGradWeight_eq`: the weights that the tests read are `gradAngularWeight 612` at the
  `613` nodes, for every stored matrix.

## Relations

`trialGradSinWeights`, `trialGradWeight` (`GradSinWeights.lean`); `sum_sinWeightUpper`,
`trialGradSinWeightSum_le` (`GradWeightSums.lean`); `gradStoredWeight_eq`
(`Exact/Trial/GradColumnSound.lean`). Used by `GradColumnChecks.lean`.

## What stays open

Nothing.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The kernel builds the packed row of the `613` upper sine weights and finds the stored
number. -/
theorem packSlots_sinWeightUpper :
    packSlots 128 613 (fun b ↦ sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b) =
      trialGradSinWeights := by
  cega

/-- Every upper sine weight of the rule `612` is at most `612 · 2¹⁰⁰ + 2⁴⁹`: the sum of the
`613` weights is. -/
theorem sinWeightUpper_le {b : ℕ} (hb : b < 613) :
    sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b ≤ 612 * 2 ^ 100 + 2 ^ 49 :=
  (single_le_sum (f := fun b ↦ sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b)
    (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr hb)).trans
      (sum_sinWeightUpper.trans_le trialGradSinWeightSum_le)

/-- **Slot `b` of the stored row is the upper sine weight of the node `b`**, for `b < 613`. -/
theorem slot_trialGradSinWeights {b : ℕ} (hb : b < 613) :
    slot 128 b trialGradSinWeights =
      sinWeightUpper 612 100 (cosWord 612 trigTableLiteral612) b := by
  rw [← packSlots_sinWeightUpper, slot_packed_eq (fun k hk ↦ (sinWeightUpper_le hk).trans_lt
    (by norm_num)), ite_eq_left hb]

/-- **The weights that the tests of the columns read are the weights of the gradient rule**:
`trialGradWeight m b = gradAngularWeight 612 trigTableLiteral612 m b` at the `613` nodes, for
every stored matrix `m`. -/
theorem trialGradWeight_eq (m : ℕ) {b : ℕ} (hb : b < 613) :
    trialGradWeight m b = gradAngularWeight 612 trigTableLiteral612 m b :=
  gradStoredWeight_eq (fun _ hb' ↦ slot_trialGradSinWeights hb') m hb

end NavierStokes.Nonuniqueness.Exact.November
