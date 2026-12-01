/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddBall.PanelSums
public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule
public import CAS.Numerics.Tactic

/-!
# The totals of the ball family from the sums of its panels

## Motivation

The rule over the ball behind the bound (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) reads the value of a pair of fields from two slots of a total: the sum over the `2048`
nodes of the pair rows with the scaled integer weights. The panel modules of the ball family
store the sums of the `64` panels, one for each of the five blocks of fields. Which number is
the total of a block, and what do its slots hold?

## The idea

The total of a block is the sum of the `64` stored panel sums, each less its bias, plus one
bias: a loop that the kernel evaluates. If every stored panel sum is the sum
`BallRule.panelPairSum` of its panel plus the bias, the total is the total of the rule plus
the bias, and its signed slots are the weighted sums of the pair slots over all nodes
(`BallRule.totalSlot_eq_panelSlotSum_of_panels`). The one condition of that statement is that
the scaled integer weights of the `2048` nodes add up to at most `2^63 · 2^64`; they add up to
at most `scaledWeightBound · 2^64` (the weights are those of `∫₀³² r² dr = 10922.7`, the first
panel has the scale `4^8`, and the panels with a scale of their own count `4^s` times), which
is one kernel check.

## Main results

* `scaledWeightBound`, `sum_scaledNodeWeight_le` (one example, the rule with `64` panels and
  the scales of the family): the scaled integer weights add up to at most
  `scaledWeightBound · 2^64`.
* `totalSumInt sums`, `totalSumNat sums` (definitions that the kernel evaluates): the total of
  the stored panel sums `sums p`, with its bias.
* `totalSumInt_eq`: the total as a sum over `Finset.range 64`.
* `signedSlot_total_eq` (scope: every block `g`, all stored panel sums that are the sums of the
  rule, every literal `T` that is the total): for `k < 930` the signed slot `k` of `T` is
  `panelSlotSum panelScale 64 (ballBlockOut g) k`.

## Relations

`BallRule.panelPairSum`, `panelSlotSum`, `totalSlot_eq_panelSlotSum_of_panels`,
`panelGramValue_eq_of_totalSlot` (`Exact/BallRule/`); `panelScale`, `panelSumInt_eq`
(`PanelSums.lean`); the theorems `oballPanelPairSumP<p>` of the panel modules; SymLean's
`zSum`, `natSum`.

## What stays open

No total is computed here.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.BallRule

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **The bound of the sum of the scaled weights of the family**, in units of `2^64` for the
integer weights: the weights of the rule add up to `32³ / 3`, those of the first panel count
`4^8` times, and those of a panel with the scale `s` count `4^s` times (`14680.3` for the
scales `familyShift`). -/
def scaledWeightBound : ℕ := 14681

/-- The bound of the scaled weights is at most `2^63`: the sums of the slots of a total fit. -/
theorem scaledWeightBound_le : scaledWeightBound ≤ 2 ^ 63 := by
  unfold scaledWeightBound
  norm_num

/-- The test that the scaled integer weights of the `2048` nodes of the rule with `64` panels
add up to at most `scaledWeightBound · 2^64`. -/
def weightSumOk : Bool :=
  Nat.ble (natSum 64 fun p ↦ natSum 32 fun i ↦ scaledNodeWeight panelScale 64 p i)
    (Nat.mul scaledWeightBound (Nat.pow 2 64))

/-- The scaled integer weights of the family pass the test `weightSumOk`. -/
theorem weightSumOk_eq_true : weightSumOk = true := by
  cega [fast]

/-- **The scaled integer weights of the `2048` nodes add up to at most
`scaledWeightBound · 2^64`.** -/
theorem sum_scaledNodeWeight_le :
    ∑ p ∈ range 64, ∑ i ∈ range 32, scaledNodeWeight panelScale 64 p i ≤
      scaledWeightBound * 2 ^ 64 := by
  have h := Nat.le_of_ble_eq_true weightSumOk_eq_true
  rw [natSum_eq_sum] at h
  simp only [natSum_eq_sum] at h
  exact h

/-- **The total of the stored panel sums of a block, with its bias**: the sum over the `64`
panels of `sums p` less the bias of `930` slots of `256` bits, plus one bias. -/
def totalSumInt (sums : ℕ → ℕ) : ℤ :=
  Int.add (zSum 64 fun p ↦ Int.sub (Int.ofNat (sums p)) (zBias 256 930)) (zBias 256 930)

/-- The number `totalSumInt sums` as a natural number: the literal of the totals module. -/
def totalSumNat (sums : ℕ → ℕ) : ℕ := Int.toNat (totalSumInt sums)

/-- The total of the stored panel sums as a sum over the panels. -/
theorem totalSumInt_eq (sums : ℕ → ℕ) :
    totalSumInt sums = (∑ p ∈ range 64, ((sums p : ℤ) - zBias 256 930)) + zBias 256 930 := by
  unfold totalSumInt
  rw [zSum_eq]
  rfl

/-- **The slots of the total of a block are the weighted sums of the pair slots over all
nodes.** For a block `g`, stored panel sums `sums p` that are the sums of the rule plus the bias
for every `p < 64` (as the panel modules prove), and a natural number `T` that is their total
`totalSumInt sums`: for `k < 930` the signed slot `k` of `T` is
`panelSlotSum panelScale 64 (ballBlockOut g) k`. -/
theorem signedSlot_total_eq (g : ℕ) {sums : ℕ → ℕ}
    (hsums : ∀ p < 64, (sums p : ℤ) =
      panelPairSum panelScale 64 930 (ballBlockOut g) p + zBias 256 930)
    {T : ℕ} (hT : (T : ℤ) = totalSumInt sums) {k : ℕ} (hk : k < 930) :
    signedSlot 256 k T = panelSlotSum panelScale 64 (ballBlockOut g) k := by
  rw [totalSumInt_eq] at hT
  refine totalSlot_eq_panelSlotSum_of_panels (S := scaledWeightBound) (by norm_num)
    sum_scaledNodeWeight_le scaledWeightBound_le (ballBlockOut g)
    (fun p ↦ (sums p : ℤ) - zBias 256 930) (fun p hp ↦ ?_) hT hk
  rw [hsums p hp, add_sub_cancel_right]

end NavierStokes.Nonuniqueness.Exact.OddBall
