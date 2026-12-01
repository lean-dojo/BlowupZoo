/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder
public import NavierStokes.Nonuniqueness.Ball.QGram.GramAssembly

/-!
# The Gram matrix of the fields `Q ψ` with level 8's integer node weights

## Motivation

A kernel computation of the Gram matrix `∫_Ω ⟪Q ψ̄_j, Q ψ̄_k⟫` behind (4.84) of Hou, Wang and Yang
(arXiv:2509.25116v3, Section 4.5.1, p. 43) adds up the angular pairings at the `1280` nodes of
the radial rule with integer weights. Level 8 has such weights for its rule with `40` panels.
What does the weighted sum of approximate angular pairings say about an entry, for the `Q` of any
expansion?

## The idea

Level 8's weight `gramNodeWeight p i / 2 ^ 64` is within `2 ^ (-65)` of the weight `h wᵢ r²` of
the rule at node `i` of panel `p`, and the `1280` weights add up to at most `10923`. So the
statement for weights near the weights of the rule applies with `δ = 2 ^ (-65)`. The node is the
rational number `32 u / v` of level 8's node table, and there the entries of `Q` are evaluated at
`u π / (2 v)`.

## Main results

All for every expansion with budgets for `40` panels and every pair of finite combinations of
Bessel fields with rates within the budget (scope: all).

* `abs_gramRuleWeight_sub_gramNodeWeight_le`: level 8's weights against the weights of the rule.
* `Expansion.gramAngularPairing_panelNode_eq`: the angular pairing at a node of the rule, with
  the entries of `Q` at `u π / (2 v)`.
* `GramBudgets.abs_integral_ball_sub_gramNodeWeight_le`: the entry from numbers `X` within `ε`
  of the angular pairings, `|X| ≤ T`: value `2π ∑ₚ ∑ᵢ (gramNodeWeight / 2 ^ 64) X`, error
  `2π (∑ₚ ∑ᵢ (gramNodeWeight / 2 ^ 64 + 2 ^ (-65)) ε + 1280 · 2 ^ (-65) T + A A' c)`.
* `GramBudgets.abs_integral_ball_sub_gramNodeWeight_le_of_uniform`: the same for one error `ε₀`
  at all nodes: error `2π ((10923 + 1280 / 2 ^ 65) ε₀ + 1280 · 2 ^ (-65) T + A A' c)`.

## Relations

`gramNodeWeight`, `abs_gramNodeWeight_sub_le`, `gramNodeU`, `gramNodeV`, `panelNode_eq` and
`sum_gramNodeWeight_le` are level 8's (`NavierStokes/Nonuniqueness/Ball/QGram/`); they do not
depend on the compensation matrix. `GramBudgets.abs_integral_ball_sub_weighted_le` and
`Expansion.gramAngularPairing_node_eq` are those of `Forcing/GramRemainder.lean` and
`Forcing/GramIntegral.lean`. Level 8's `evenGram_pair_sub_le_of` and `oddGram_pair_sub_le_of`
have these steps inside their proofs, for the March matrix and its node outputs.

## What stays open

The numbers `X` and their errors are inputs. For the node kernel of the forcing rows, whose pair
values are near `2π` times the pairing, the sum over the nodes is
`GramBudgets.abs_integral_ball_sub_tabGramValue_le` (`Forcing/GramTableRule.lean`).
`Forcing/EvenQNode.lean` uses `gramAngularPairing_panelNode_eq` of this module; the two
statements with a rule sum have no user yet.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball (compensationSlot BasisParameters basisRadialRate
  combinationFrame gramAmplitude radialRule gramNodeU gramNodeV gramNodeWeight
  abs_gramNodeWeight_sub_le panelNode_eq sum_gramNodeWeight_le)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact

/-- **The angular pairing at a node of the rule with `40` panels.** Node `i` of panel `p` is
the radius `32 u / v` with level 8's `u = gramNodeU p i`, `v = gramNodeV 40 i`, and there the
entries of the matrix are evaluated at `u π / (2 v)`. -/
theorem Expansion.gramAngularPairing_panelNode_eq {M L : ℕ} (Q : Expansion M L) {p : ℕ}
    (hp : p < 40) (i : Fin 32) (c d : ℝ → ℝ → Fin 3 → ℝ) :
    Q.gramAngularPairing 32 c d (radialRule.panelNode 0 32 40 p i) =
      ∫ θ in (0 : ℝ)..π,
        (∑ a, (∑ j, Q.normalizedEntry (compensationSlot a j)
            (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ *
              c (32 * gramNodeU p i / gramNodeV 40 i) θ j) *
          (∑ k, Q.normalizedEntry (compensationSlot a k)
            (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ *
              d (32 * gramNodeU p i / gramNodeV 40 i) θ k)) * sin θ := by
  rw [panelNode_eq p hp i]
  exact Q.gramAngularPairing_node_eq c d

namespace Forcing

/-- Level 8's integer weight of a node of the rule with `40` panels, divided by `2 ^ 64`, is
within `2 ^ (-65)` of the weight `h wᵢ r²` of the rule. -/
theorem abs_gramRuleWeight_sub_gramNodeWeight_le {p : ℕ} (hp : p < 40) (i : Fin 32) :
    |gramRuleWeight 40 p i - (gramNodeWeight p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
  rw [abs_sub_comm, gramRuleWeight, panelNode_eq p hp i]
  simpa only [Nat.cast_ofNat] using abs_gramNodeWeight_sub_le p i i.isLt

/-- Level 8's `1280` node weights over `2 ^ 64`, each increased by `2 ^ (-65)`, add up to at most
`10923 + 1280 / 2 ^ 65`. -/
theorem sum_gramNodeWeight_add_le :
    ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) ≤
      10923 + 1280 / 2 ^ 65 := by
  have hs := sum_gramNodeWeight_le
  have hs' : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) ≤ 10923 * 2 ^ 64 := by
    exact_mod_cast hs
  have h1 : ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) =
      (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 + 1280 / 2 ^ 65 := by
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, card_range,
      nsmul_eq_mul]
    rw [sum_div]
    congr 1
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [sum_div, ← Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64) 32]
    · norm_num
  rw [h1]
  have : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 ≤ 10923 := by
    rw [div_le_iff₀ (by positivity)]
    exact hs'
  linarith

namespace GramBudgets

variable {M L : ℕ} {Q : Expansion M L} {R : ℝ} {qw : Fin M → ℝ} {K₁ K c : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The Gram entries from the angular pairing at the nodes, with level 8's integer weights.**
For an expansion with budgets for `40` panels, two combinations of Bessel fields whose rates add
up to at most `R` in every pair, and numbers `X p i` within `ε p i` of the angular pairing at
the nodes, with `|X p i| ≤ T`,

`|∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ - 2π ∑ₚ ∑ᵢ (gramNodeWeight / 2⁶⁴) X| ≤
  2π (∑ₚ ∑ᵢ (gramNodeWeight / 2⁶⁴ + 2⁻⁶⁵) ε + 1280 · 2⁻⁶⁵ T + A A' c)`. -/
theorem abs_integral_ball_sub_gramNodeWeight_le (hQ : GramBudgets Q R qw K₁ K 40 c)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    (X ε : ℕ → Fin 32 → ℝ)
    (hX : ∀ p < 40, ∀ i, |Q.gramAngularPairing 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 40 p i) - X p i| ≤ ε p i)
    {T : ℝ} (hT : ∀ p < 40, ∀ i, |X p i| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ∑ p ∈ range 40, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * X p i| ≤
      2 * π * (∑ p ∈ range 40, ∑ i : Fin 32,
          ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) * ε p i +
        40 * 32 * (1 / 2 ^ 65 * T) + gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have h := hQ.abs_integral_ball_sub_weighted_le (by norm_num) hPa w hPa' w' hR X ε hX
    (fun p i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64)
    (fun p hp i ↦ abs_gramRuleWeight_sub_gramNodeWeight_le hp i) hT
  simpa only [Nat.cast_ofNat] using h

/-- **The Gram entries with level 8's integer weights and one error at all nodes.** Under the
hypotheses of `abs_integral_ball_sub_gramNodeWeight_le` with the same error `ε₀` at every node,

`|∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ - 2π ∑ₚ ∑ᵢ (gramNodeWeight / 2⁶⁴) X| ≤
  2π ((10923 + 1280 / 2⁶⁵) ε₀ + 1280 · 2⁻⁶⁵ T + A A' c)`. -/
theorem abs_integral_ball_sub_gramNodeWeight_le_of_uniform (hQ : GramBudgets Q R qw K₁ K 40 c)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ a, BasisParameters (k a) (l a) (α a))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ b, BasisParameters (k' b) (l' b) (α' b)) (w' : κ → ℝ)
    (hR : ∀ a b, basisRadialRate 32 (l a) (α a) + basisRadialRate 32 (l' b) (α' b) ≤ R)
    (X : ℕ → Fin 32 → ℝ) {ε₀ : ℝ}
    (hX : ∀ p < 40, ∀ i, |Q.gramAngularPairing 32 (combinationFrame k l α w)
      (combinationFrame k' l' α' w') (radialRule.panelNode 0 32 40 p i) - X p i| ≤ ε₀)
    {T : ℝ} (hT : ∀ p < 40, ∀ i, |X p i| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ a, w a • besselBasis 32 (k a) (l a) (α a) x),
        Q.operator 32 x (∑ b, w' b • besselBasis 32 (k' b) (l' b) (α' b) x)⟫) -
        2 * π * ∑ p ∈ range 40, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * X p i| ≤
      2 * π * ((10923 + 1280 / 2 ^ 65) * ε₀ + 40 * 32 * (1 / 2 ^ 65 * T) +
        gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have h := hQ.abs_integral_ball_sub_gramNodeWeight_le hPa w hPa' w' hR X (fun _ _ ↦ ε₀) hX hT
  have hε0 : 0 ≤ ε₀ := (abs_nonneg _).trans (hX 0 (by norm_num) 0)
  have hsum : ∑ p ∈ range 40, ∑ i : Fin 32,
      ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) * ε₀ ≤ (10923 + 1280 / 2 ^ 65) * ε₀ := by
    simp only [← sum_mul]
    exact mul_le_mul_of_nonneg_right sum_gramNodeWeight_add_le hε0
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith

end GramBudgets

end Forcing

end NavierStokes.Nonuniqueness.Exact
