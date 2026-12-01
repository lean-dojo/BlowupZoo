/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableRule

/-!
# The total of a node family on the radial rule: its slots and the value of a pair

## Motivation

A node family of the radial rule with `40` panels ends in one literal, the total: the sum over
the `1280` nodes of the pair rows of the node outputs with the integer weights of the rule. The
Gram matrix of the fields `Q ψ̄_a` behind (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) is read from such a total. What does a slot of a total hold, and which
real number do the two slots of a pair of fields stand for?

## The idea

The pair row of a node output has signed slots of `128` bits. Before the nodes are added it is
widened to slots of `256` bits. A slot of an output is at most `2¹²⁷` in absolute value, a weight
is at most `2⁷⁵` and there are `1280` nodes, so a slot of the weighted sum is at most `2²¹³` in
absolute value and no slot carries into the next one. Hence slot `k` of the total is the
weighted sum `tabPairSum out k` of the slots `k` of the node outputs. The bound uses the width
of a slot only, so this holds for every family of outputs.

The two slots `2 q` and `2 q + 1` of a pair of fields hold a rational part and a part that
multiplies `π / 2`, on the grids `2⁻¹⁰⁴` and `2⁻¹¹²` at a node. The weights are on the grid
`2⁻⁶⁴`. So the sum over the nodes of the weights times the values of the pair is
`(R + (π / 2) P / 2⁸) / 2¹⁶⁸` for the two slots `R`, `P` of the total. This is an identity, with
no error.

## Main results

All for every family of node outputs `out : ℕ → ℕ → ℕ` (scope: all).

* `totalSlot_eq_tabPairSum`: if `T` is the biased sum of the weighted wide pair rows of
  `n ≤ 1024` pair slots, then `signedSlot 256 k T = tabPairSum out k` for `k < n`.
* `totalSlot_eq_tabPairSum_of_panels`: the same for a total whose equation names the sums of
  the panels, which is the form of the total modules of the node families.
* `two_mul_pairIdx_add_one_lt` (all `a ≤ b < m`): the two slots of a pair of `m` fields are
  below `m (m + 1)`.
* `sum_gramNodeWeight_mul_slotValue`, `sum_gramNodeWeight_mul_tabPairValue`: the sum over the
  nodes of the weights times the values of two neighbouring slots, or of a pair of fields, is
  `(R + (π / 2) P / 2 ^ 8) / 2 ^ 168` with the weighted sums `R`, `P` of the two slots.
* `sum_gramNodeWeight_mul_tabPairValue_of_totalSlot`: the same with `R`, `P` read from a total.

## Relations

`totalSlot_eq_tabPairSum` is level 8's `gramTotal_slot`
(`NavierStokes/Nonuniqueness/Ball/QGram/GramAssembly.lean`) with the sum written as level 8's
`tabPairSum` (`TableRule.lean`). `gramTotal_slot` rests on `panelSum_eq_zPack`, `sum_zPack`,
`signedSlot_of_eq_zPack` and `abs_gramPairSum_le`, and `n ≤ 1024` is the hypothesis of
`pairsWide_eq` (`GramNodes.lean`).

Level 8's `evenTabTotal_slot` (`EvenTableGram.lean`) is the case `out = evenTabOut`, `n = 380`,
`T = evenTabTotalLit`, and `oddTabTotal_slot` (`OddTableGram.lean`) is the case
`out = oddTabOut`, `n = 650`, `T = oddTabTotalLit`. Both prove it again from the same lemmas.
With this module the proof of the first is `totalSlot_eq_tabPairSum_of_panels (by norm_num)
evenTabOut evenTabPanelSum (fun p _ ↦ by rw [evenTabPanelSum]) evenTabTotal hk`. It is not an
example in this module, because the total `evenTabTotal` is in a module that imports the `80`
node modules of level 8's family. Level 8's `velCrossTotal_slot` (`VelCrossGram.lean`) is not a
case: it has `1250` slots and its own widening `pairsWide1250`.

The identity of the values is a step inside the proof of level 8's `slot_value_sub_le`
(`TableRule.lean`), there with the factor `1 / (4 π)` of level 8's normalization. The values are
level 8's `slotValue` and `tabPairValue` (`TableNodeCS.lean`), the index of a pair is `pairIdx`
with `pairIdx_lt` (`NodeSound.lean`), the weights are `gramNodeWeight` (`GramNodes.lean`). The
sums over the nodes have the form of the value in
`GramBudgets.abs_integral_ball_sub_gramNodeWeight_le` (`Forcing/GramNodeWeights.lean`).

`Forcing/EvenQEnclosure.lean` uses `totalSlot_eq_tabPairSum_of_panels` and
`two_mul_pairIdx_add_one_lt`; the theorems about values have no user yet. The module is written
for the total of the fields `Q ψ̄_a` of
the even sector (`ExactCert/EvenQGram/Total.lean`): `out = evenQOut`, `n = 342`, `m = 18`,
panels `evenQPanelSum` (`Forcing/EvenQPrograms.lean`).

## What stays open

* The equation of a total is a hypothesis here. It is the kernel check of the last module of a
  node family.
* Level 8's `evenTabTotal_slot` and `oddTabTotal_slot` are not derived from this module (see
  Relations).
* `two_mul_pairIdx_add_one_lt` belongs next to level 8's `pairIdx_lt`. Seven modules of level 8
  and `Forcing/NodeSound.lean` prove it inside other proofs.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics
open NavierStokes.Nonuniqueness.Ball

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The slots of a total -/

/-- **The slots of a total are the weighted pair sums.** Let `T` be a natural number whose value
is the sum, over the `40` panels and the `32` nodes of a panel, of the wide pair rows
`pairsWide n (out p i)` with the integer weights `gramNodeWeight p i`, plus the bias
`zBias 256 n` of `n ≤ 1024` slots of `256` bits. Then for `k < n` the signed slot `k` of `T` is
`tabPairSum out k`, the sum of the signed slots `k` of the outputs with the same weights. The
outputs `out` are arbitrary. This is level 8's `gramTotal_slot` with the sum written as
`tabPairSum`. -/
theorem totalSlot_eq_tabPairSum {n : ℕ} (hn : n ≤ 1024) (out : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : (T : ℤ) =
      (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i)) +
        zBias 256 n) {k : ℕ} (hk : k < n) : signedSlot 256 k T = tabPairSum out k := by
  unfold tabPairSum
  exact gramTotal_slot (out := out) hn hT hk

/-- **The slots of a total whose equation names the sums of the panels.** Let `panel p` be, for
`p < 40`, the sum of the wide pair rows of the `32` nodes of panel `p` with the integer weights,
and let `T` be the sum of the `40` numbers `panel p` plus the bias of `n ≤ 1024` slots. Then for
`k < n` the signed slot `k` of `T` is `tabPairSum out k`. The total modules of the node families
state their equation with a definition for `panel`, so the equation is used as it stands and no
program is unfolded: for the fields `Q ψ̄_a` of the even sector the arguments are `evenQOut`,
`evenQPanelSum`, `fun p _ ↦ by rw [evenQPanelSum]` and `evenQTotal`. -/
theorem totalSlot_eq_tabPairSum_of_panels {n : ℕ} (hn : n ≤ 1024) (out : ℕ → ℕ → ℕ)
    (panel : ℕ → ℤ)
    (hpanel : ∀ p < 40,
      panel p = ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i))
    {T : ℕ} (hT : (T : ℤ) = (∑ p ∈ range 40, panel p) + zBias 256 n) {k : ℕ} (hk : k < n) :
    signedSlot 256 k T = tabPairSum out k := by
  have h : ∑ p ∈ range 40, panel p =
      ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * pairsWide n (out p i) :=
    sum_congr rfl fun p hp ↦ hpanel p (mem_range.mp hp)
  rw [h] at hT
  exact totalSlot_eq_tabPairSum hn out hT hk

/-! ### The two slots of a pair of fields -/

/-- The slots `2 q` and `2 q + 1` of the pair `a ≤ b` of `m` fields, with `q = pairIdx m a b`,
are below `m (m + 1)`, the number of pair slots of a node output for `m` fields. -/
theorem two_mul_pairIdx_add_one_lt {m a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    2 * pairIdx m a b + 1 < m * (m + 1) := by
  have h := pairIdx_lt hab hb
  omega

/-! ### The value of a pair on the rule -/

/-- **The sum over the nodes of the weights times the values of two neighbouring slots.** The
value of the slots `k`, `k + 1` of a node output is `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` for its
two signed slots `R`, `P`. With the weights `gramNodeWeight p i / 2 ^ 64` of the `1280` nodes
these values add up to `(R + (π / 2) P / 2 ^ 8) / 2 ^ 168`, where now `R = tabPairSum out k` and
`P = tabPairSum out (k + 1)` are the weighted sums of the two slots. The identity is exact and
holds for all outputs. -/
theorem sum_gramNodeWeight_mul_slotValue (out : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ p ∈ range 40, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * slotValue (out p i) k =
      ((tabPairSum out k : ℝ) + π / 2 * (tabPairSum out (k + 1) : ℝ) / 2 ^ 8) / 2 ^ 168 := by
  have e1 : ∀ p, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * slotValue (out p i) k =
      ∑ i ∈ range 32, ((gramNodeWeight p i : ℝ) * (signedSlot 128 k (out p i) : ℝ) +
        π / 2 * ((gramNodeWeight p i : ℝ) * (signedSlot 128 (k + 1) (out p i) : ℝ)) / 2 ^ 8) /
          2 ^ 168 := by
    intro p
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64 * slotValue (out p i) k) 32]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold slotValue
    ring
  rw [sum_congr rfl fun p _ ↦ e1 p]
  unfold tabPairSum
  push_cast
  simp only [← sum_div, sum_add_distrib, ← mul_sum]

/-- **The sum over the nodes of the weights times the values of a pair of fields.** For the pair
`(a, b)` of `m` fields the values `tabPairValue m (out p i) a b` of the node outputs, with the
weights `gramNodeWeight p i / 2 ^ 64`, add up to `(R + (π / 2) P / 2 ^ 8) / 2 ^ 168` with
`R = tabPairSum out (2 q)`, `P = tabPairSum out (2 q + 1)` and `q = pairIdx m a b`. The node
values of the kernel of the forcing rows are close to `4 cψ²` times angular integrals
(`nodeOut_cs_zeroTable`), so for that kernel this number over `4 cψ²` is close to the
sum of the angular integrals with the same weights. -/
theorem sum_gramNodeWeight_mul_tabPairValue (m : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    ∑ p ∈ range 40, ∑ i : Fin 32,
        (gramNodeWeight p i : ℝ) / 2 ^ 64 * tabPairValue m (out p i) a b =
      ((tabPairSum out (2 * pairIdx m a b) : ℝ) +
        π / 2 * (tabPairSum out (2 * pairIdx m a b + 1) : ℝ) / 2 ^ 8) / 2 ^ 168 :=
  sum_gramNodeWeight_mul_slotValue out (2 * pairIdx m a b)

/-- **The value of a pair of fields read from a total.** Let the signed slots `k < n` of `T` be
the weighted pair sums `tabPairSum out k`, as `totalSlot_eq_tabPairSum` gives for a total, and
let the outputs have room for `m` fields, `m (m + 1) ≤ n`. Then for `a ≤ b < m` the sum over the
nodes of the weights times the values of the pair `(a, b)` is `(R + (π / 2) P / 2 ^ 8) / 2 ^ 168`
for the two slots `R = signedSlot 256 (2 q) T` and `P = signedSlot 256 (2 q + 1) T` of the
total, `q = pairIdx m a b`. -/
theorem sum_gramNodeWeight_mul_tabPairValue_of_totalSlot {m n : ℕ} (hmn : m * (m + 1) ≤ n)
    {out : ℕ → ℕ → ℕ} {T : ℕ} (hslot : ∀ k < n, signedSlot 256 k T = tabPairSum out k)
    {a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    ∑ p ∈ range 40, ∑ i : Fin 32,
        (gramNodeWeight p i : ℝ) / 2 ^ 64 * tabPairValue m (out p i) a b =
      ((signedSlot 256 (2 * pairIdx m a b) T : ℝ) +
        π / 2 * (signedSlot 256 (2 * pairIdx m a b + 1) T : ℝ) / 2 ^ 8) / 2 ^ 168 := by
  have h := two_mul_pairIdx_add_one_lt hab hb
  rw [hslot (2 * pairIdx m a b) (by omega), hslot (2 * pairIdx m a b + 1) (by omega)]
  exact sum_gramNodeWeight_mul_tabPairValue m out a b

end NavierStokes.Nonuniqueness.Exact.Forcing
