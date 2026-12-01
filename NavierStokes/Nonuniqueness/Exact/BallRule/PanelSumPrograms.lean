/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRule

/-!
# The sum of a panel and the total of a node family, as programs for the kernel

## Motivation

A family of node modules for the rule on the ball with `P` panels stores the output of a node
kernel at each of its `32 P` nodes. The value of a pair of fields is read from two slots of the
total of the family (`panelGramValue_eq_of_totalSlot`), and the statement about the total,
`totalSlot_eq_panelSlotSum_of_panels`, speaks of the sums `panelPairSum c P n out p` of the
panels, which are sums over a `Finset` of the outputs as programs of the node. Which programs
does the kernel evaluate to form the sum of a panel and the total from stored literals, and why
are their values the sums of the rule?

## The idea

The sum of a panel is a loop over its `32` nodes. The first `n` slots of the stored output of
a node are widened to `256` bits, multiplied by the scaled integer weight of the node and
added; the bias of `n` slots of `256` bits is added at the end, so that the result is a natural
number, which a literal can store. The loop `zSum` is a sum over `Finset.range 32`, and the
stored outputs are those of the family at the nodes of the panel, so the stored number is
`panelPairSum c P n out p` plus the bias.

The total is a loop over the `P` stored sums: each less its bias, added, plus one bias. When
every stored sum is the sum of its panel plus the bias, this is the hypothesis of
`totalSlot_eq_panelSlotSum_of_panels`, and the signed slots of the total are the weighted sums
of the pair slots over all nodes. That statement asks that the scaled integer weights of the
family add up to at most `S · 2 ^ 64` with `S ≤ 2 ^ 63`; the test `scaledWeightSumOk c P S` is
this comparison as a loop for the kernel.

## Main results

Scope of every item: all numbers of panels `P`, all scales `c : ℕ → ℕ` of the panels, all
numbers `n` of slots (`n ≤ 1024` where a slot of the total is read) and all stored numbers.

* `panelPairSumInt c P n p out`, `panelPairSumNat c P n p out` (definitions that the kernel
  evaluates): the sum of the panel `p` from the stored outputs `out i` of its nodes, with the
  bias, as an integer and as a natural number.
* `panelPairSumInt_eq`: if `outP p i = out i` for `i < 32`, the program is
  `panelPairSum c P n outP p + zBias 256 n`.
* `panelTotalInt P n sums`, `panelTotalNat P n sums` (definitions that the kernel evaluates):
  the total of the stored sums `sums p` of the panels, with one bias.
* `panelTotalInt_eq`: the total as a sum over `Finset.range P`.
* `totalSlot_eq_panelSlotSum_of_panelTotal`: if `sums p` is `panelPairSum c P n out p` plus the
  bias for `p < P` and `T` is `panelTotalInt P n sums`, then the signed slot `k < n` of `T` is
  `panelSlotSum c P out k`.
* `scaledWeightSumOk c P S` (a definition that the kernel evaluates),
  `sum_scaledNodeWeight_le_of_scaledWeightSumOk`: the test of the sum of the scaled integer
  weights, and the bound that a passed test gives.

## Relations

`scaledNodeWeight`, `panelPairSum` are of `Exact/BallRule/PanelRulePrograms.lean`;
`panelSlotSum`, `totalSlot_eq_panelSlotSum_of_panels`, `panelGramValue_eq_of_totalSlot` of
`Exact/BallRule/PanelRule.lean`; `pairsWide` is level 8's (`Ball/QGram/GramNodes.lean`);
`zSum`, `zSum_eq`, `zBias`, `natSum`, `natSum_eq_sum`, `signedSlot` are SymLean's.

The ball family of the residual of the solve uses these programs at `c = solvePanelScale`,
`P = 64`, `n = 930` (`ExactCert/AuxSolve/BallNodeFacts.lean` and the modules `BallPanel<p>.lean`,
`BallTotals.lean` that `Computation/Exact/generate-solve-ball.py` writes). The ball family of
the odd residual columns has the same programs at `c = OddBall.panelScale`, `P = 64`, `n = 930`
under its own names (`OddBall.panelSumInt`, `panelSumNat`, `totalSumInt`, `totalSumNat`,
`weightSumOk` with the proofs `panelSumInt_eq`, `signedSlot_total_eq`,
`sum_scaledNodeWeight_le`, in `ExactCert/OddBall/PanelSums.lean` and `TotalSums.lean`);
`ExactCert/AuxSolve/PanelSumCases.lean` proves that they are cases. This module imports no
family.

## What stays open

Nothing is evaluated here: the stored outputs and the stored sums are functions `ℕ → ℕ`, and
that they are the literals of a family is proved in its panel modules. The ball family of the
odd residual columns keeps its copies of the programs until its modules import this one.
Level 8's families for `40` panels write their totals term by term
(`ExactCert/OddQGram/Total.lean`) and are not restated with these programs.
-/

@[expose] public section

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball (pairsWide)

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-! ### The sum of a panel -/

/-- **The sum of the panel `p` that the kernel computes from stored outputs, with its bias.**
For the stored outputs `out i` of the `32` nodes of the panel: the first `n` slots of `out i`,
widened to `256` bits, times the scaled integer weight `scaledNodeWeight c P p i` of the node,
added over the nodes, plus the bias `zBias 256 n` of `n` slots of `256` bits. -/
def panelPairSumInt (c : ℕ → ℕ) (P n p : ℕ) (out : ℕ → ℕ) : ℤ :=
  Int.add (zSum 32 fun i ↦ Int.mul (Int.ofNat (scaledNodeWeight c P p i)) (pairsWide n (out i)))
    (zBias 256 n)

/-- The number `panelPairSumInt c P n p out` as a natural number: the literal that a panel
module of a family stores. -/
def panelPairSumNat (c : ℕ → ℕ) (P n p : ℕ) (out : ℕ → ℕ) : ℕ :=
  Int.toNat (panelPairSumInt c P n p out)

/-- **The sum that the kernel computes for a panel is the sum of the rule, plus the bias.** For
all scales `c`, numbers of panels `P`, numbers of slots `n` and panels `p`, every family of
outputs `outP` and all stored outputs `out` with `outP p i = out i` at the `32` nodes of the
panel: `panelPairSumInt c P n p out` is the sum `panelPairSum c P n outP p` of the wide pair
rows of the outputs with the scaled integer weights, plus the bias `zBias 256 n`. -/
theorem panelPairSumInt_eq (c : ℕ → ℕ) (P n p : ℕ) {outP : ℕ → ℕ → ℕ} {out : ℕ → ℕ}
    (h : ∀ i < 32, outP p i = out i) :
    panelPairSumInt c P n p out = panelPairSum c P n outP p + zBias 256 n := by
  have hsum : zSum 32 (fun i ↦ Int.mul (Int.ofNat (scaledNodeWeight c P p i))
        (pairsWide n (out i))) =
      ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * pairsWide n (outP p i) := by
    rw [zSum_eq]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [h i (mem_range.mp hi)]
    rfl
  unfold panelPairSumInt panelPairSum
  rw [hsum]
  rfl

/-! ### The total of the panels -/

/-- **The total of the stored sums of the panels, with one bias.** For stored sums `sums p` of
the `P` panels, each a sum of the rule plus the bias `zBias 256 n`: the sum over the panels of
`sums p` less the bias, plus one bias. -/
def panelTotalInt (P n : ℕ) (sums : ℕ → ℕ) : ℤ :=
  Int.add (zSum P fun p ↦ Int.sub (Int.ofNat (sums p)) (zBias 256 n)) (zBias 256 n)

/-- The number `panelTotalInt P n sums` as a natural number: the literal that the module of the
totals of a family stores. -/
def panelTotalNat (P n : ℕ) (sums : ℕ → ℕ) : ℕ := Int.toNat (panelTotalInt P n sums)

/-- The total of the stored sums of the panels as a sum over `Finset.range P`: the sum of the
numbers `sums p - zBias 256 n`, plus `zBias 256 n`, for all `P`, `n` and stored sums. With
`panel p = sums p - zBias 256 n` this is the form of the hypothesis `hT` of
`totalSlot_eq_panelSlotSum_of_panels`. -/
theorem panelTotalInt_eq (P n : ℕ) (sums : ℕ → ℕ) :
    panelTotalInt P n sums = (∑ p ∈ range P, ((sums p : ℤ) - zBias 256 n)) + zBias 256 n := by
  unfold panelTotalInt
  rw [zSum_eq]
  rfl

/-- **The slots of the total of the stored sums of the panels are the weighted pair sums.** Let
the scaled integer weights of the `32 P` nodes add up to at most `S · 2 ^ 64` with `S ≤ 2 ^ 63`,
let `n ≤ 1024`, let the stored sum `sums p` of every panel `p < P` be the sum
`panelPairSum c P n out p` of the rule plus the bias `zBias 256 n` (as `panelPairSumInt_eq`
gives for a stored literal), and let the natural number `T` be the total
`panelTotalInt P n sums`. Then for `k < n` the signed slot `k` of `T` is
`panelSlotSum c P out k`, the sum over all nodes of the slot `k` of the outputs with the scaled
integer weights. The outputs are arbitrary. -/
theorem totalSlot_eq_panelSlotSum_of_panelTotal {c : ℕ → ℕ} {P S n : ℕ} (hn : n ≤ 1024)
    (hS : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64)
    (hS63 : S ≤ 2 ^ 63) (out : ℕ → ℕ → ℕ) {sums : ℕ → ℕ}
    (hsums : ∀ p < P, (sums p : ℤ) = panelPairSum c P n out p + zBias 256 n) {T : ℕ}
    (hT : (T : ℤ) = panelTotalInt P n sums) {k : ℕ} (hk : k < n) :
    signedSlot 256 k T = panelSlotSum c P out k := by
  rw [panelTotalInt_eq] at hT
  refine totalSlot_eq_panelSlotSum_of_panels hn hS hS63 out
    (fun p ↦ (sums p : ℤ) - zBias 256 n) (fun p hp ↦ ?_) hT hk
  rw [hsums p hp, add_sub_cancel_right]

/-! ### The sum of the scaled weights -/

/-- **The test that the scaled integer weights of the `32 P` nodes add up to at most
`S · 2 ^ 64`**, as a loop that the kernel evaluates. -/
def scaledWeightSumOk (c : ℕ → ℕ) (P S : ℕ) : Bool :=
  Nat.ble (natSum P fun p ↦ natSum 32 fun i ↦ scaledNodeWeight c P p i)
    (Nat.mul S (Nat.pow 2 64))

/-- **A passed test bounds the sum of the scaled integer weights.** For all scales, numbers of
panels and `S`: if `scaledWeightSumOk c P S` is `true`, the weights `scaledNodeWeight c P p i`
of the `32 P` nodes add up to at most `S · 2 ^ 64`. This is the hypothesis `hS` of
`totalSlot_eq_panelSlotSum_of_panelTotal`. -/
theorem sum_scaledNodeWeight_le_of_scaledWeightSumOk {c : ℕ → ℕ} {P S : ℕ}
    (h : scaledWeightSumOk c P S = true) :
    ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64 := by
  unfold scaledWeightSumOk at h
  have h' := Nat.le_of_ble_eq_true h
  rw [natSum_eq_sum] at h'
  simp only [natSum_eq_sum] at h'
  exact h'

end NavierStokes.Nonuniqueness.Exact.BallRule
