/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.BallRule.PanelRulePrograms
public import NavierStokes.Nonuniqueness.Exact.Forcing.BallPairRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.RuleTotals
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSqrtSum
public import Upstream.SymLean.Numerics.RoundedQuotient

/-!
# The radial rule on the ball for any number of panels, with data that depend on the node

## Motivation

The certificates of integrals over the ball of radius `32` add the pair values of a node kernel
over the nodes of the composite rule with `40` panels, and they take one rounding term and one
error of the rows for all nodes (`Exact/Forcing/BallPairRule.lean`, `Forcing/RuleTotals.lean`).
The fields behind the bounds (4.78) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
are known through tables in the compactified radius. Their pairings on the ball need more
panels, a table is known at a node within an error that grows like `1 / r` near the centre, and
in the inner panels the kernel runs on the fields divided by a power of two. What does the rule
give for `P` panels when the value of a pair, its rounding term and the errors of the two
fields are functions of the node, and which number does the total of the node family then
hold?

## The idea

Node `i` of panel `p` has the weight `ω = (32 / P / 2) wᵢ r²`. For an integrand `F` that is
invariant under the rotations about the axis, with a smooth radial function, the rule gives
`|∫ F - ∑ ω K| ≤ ∑ ω E + 2π η` when `K` is within `E` of `2π` times the angular integral of `F`
at every node, and `η` bounds the remainder of the rule.

The node kernel gives `E = RE + √6 (ρb √(K_aa + RE) + ρa √(K_bb + RE)) + 6 ρa ρb`, with the
values `K_aa`, `K_bb` of the two diagonal pairs and the errors `ρa`, `ρb` of the two fields. The
inequality of Cauchy and Schwarz over the nodes, with the weights `ω`, bounds the weighted sum:
`∑ ω E ≤ Z + √6 (Rb √(∑ ω K_aa + Z) + Ra √(∑ ω K_bb + Z)) + 6 Ra Rb` whenever `∑ ω RE ≤ Z`,
`∑ ω ρa² ≤ Ra²` and `∑ ω ρb² ≤ Rb²`. The weight carries `r²`, so an error of the size `1 / r`
has a bounded sum `∑ ω ρ²`.

The kernel adds with integer weights. The integer weight of a node is within `2⁻⁶⁵` of `ω`
after the division by `2 ^ 64`, so the two weighted sums of values bounded by `T` differ by at
most `∑ T / 2 ^ 65`. If the kernel of the panel `p` ran on fields divided by `2 ^ s`, the value
of a pair is `c p = 4 ^ s` times the value of the output, and the factor goes into the integer
weight. The sum of the slots of the outputs with these weights is slot by slot the total of
the family, because the weighted sums fit the slots of `256` bits as soon as the sum of the
weights is at most `2 ^ 127`.

## Main results

* `abs_panelNodeWeight_sub_le`, `abs_panelNodeWeight_sub_panelRuleWeight_le` (scope: all
  `P > 0`, all nodes): the integer weight over `2 ^ 64` is within `2⁻⁶⁵` of the weight of the
  rule. `panelNodeWeight_forty`: level 8's `gramNodeWeight` is the case `P = 40`.
* `sum_panelRuleWeight_mul_scale_le_of_forall_mem` (all finite sets of panels below `P`, all
  scales `c p ≤ C` on the set): the sum of the weights of the rule times the scales, from the
  sum of the scaled integer weights. `sum_panelRuleWeight_le` and `sum_range_panelRuleWeight_le`
  are its cases of the scale `1`, for a set of panels and for all panels.
* `panelRemainder_mul`, `ballQuadratureError_le_of_panelRemainder_le` (all `P`, all bounds
  `B, D ≥ 0`, all node errors): the remainder of the rule is homogeneous in the two derivative
  bounds, and the error terms of the rule are at most the weighted node errors plus a bound of
  the remainder.
* `abs_integral_ball_sub_panelRule_le`, `abs_integral_ball_sub_sum_panelRuleWeight_mul_le` (all
  axisymmetric integrable `F` with a smooth radial function and derivative bounds, all `P > 0`,
  all node values): the rule, and the rule for node values near `2π` times the angular integral.
* `sum_mul_crossError_le`, `sum_panelRuleWeight_mul_crossError_le` (all finite sets and weights,
  all node data): the weighted sum of the node errors.
* `panelGramError`, `le_panelGramError`, `panelGramError_mono`, `panelGramError_le_of_sqrt_le`
  (all real arguments with `Ra, Rb ≥ 0`): the error as a function of six numbers, its
  monotonicity, and a bound without square roots from bounds of its two square roots.
  `Forcing.tabGramErrorOf` is the case of one rounding term and one error
  (`tabGramErrorOf_eq_panelGramError`, `FortyPanels.lean`).
* `abs_integral_ball_sub_sum_panelNodeWeight_mul_le` (all node data): the integral against the
  sum with the integer weights.
* `abs_integral_ball_sub_panelGramValue_le` (all scales `c` of the panels, all families of
  outputs): the case of the values `c p` times the pair values of the outputs, against
  `panelGramValue c P n out a b`. `abs_integral_ball_sub_panelGramValue_le_of_const`: the
  case of the scale `1`, one rounding term and one bound of the values.
* `abs_panelSlotSum_le_mul`, `totalSlot_eq_panelSlotSum`, `totalSlot_eq_panelSlotSum_of_panels`,
  `panelGramValue_eq_of_totalSlot`, `panelGramValue_eq_totalSlot_div` (all `P`, all scales, all
  outputs): a weighted sum of a slot is at most `S · 2 ^ 191` when the integer weights add up
  to at most `S · 2 ^ 64`; the slots of a total and the value of a pair read from them.

## Relations

`Ball.integral_ball_mem`, `ballQuadratureValue`, `ballQuadratureError`, `radialRule` with its
constants, `gramNode_spec`, `mem_Icc_of_mem_panel`, `tabPairValue`, `slotValue`, `pairIdx`,
`pairsWide`, `panelSum_eq_zPack`, `sum_zPack`, `signedSlot_of_eq_zPack`, `abs_signedSlot_le`
are level 8's (`NavierStokes/Nonuniqueness/Ball/`); `radialRule_node_strict` is of
`Profile/FiniteRank/IntermediateBallRule.lean`; `Forcing.abs_sq_mul_sub_four_pi_mul_le`,
`Forcing.two_mul_pairIdx_add_one_lt` are of `Exact/Forcing/`;
`PDE.Analysis.sum_mul_mul_sqrt_le_mul_sqrt`, `abs_sum_mul_mul_le_of_sum_mul_sq_le` and
`CAS.Numerics.abs_div_two_mul_sub_round_le` are staged in `Upstream/`; `slot`
(`CAS/Numerics/Binary64.lean`), `slotBias` and `signedSlot` (`CAS/Numerics/PackedSlots.lean`)
are SymLean's. The weight `panelRuleWeight` has the body of `Forcing.gramRuleWeight`
(`Exact/Forcing/GramRemainder.lean`), which is older: `panelRuleWeight_eq_gramRuleWeight` is the
link. Both definitions are kept, so that the released proof stays as published.
`Forcing.ballQuadratureError_le_of_constant` of the same module, stated for every `P`, is the
case of `ballQuadratureError_le_of_panelRemainder_le` at the bounds `3 · 32² X K` and
`3 · 32² X K₁` (an `example` here).
`sum_panelRuleWeight_mul_scale_le` (`Exact/BallRule/ScaledWeightSum.lean`) is the case of all
panels of `sum_panelRuleWeight_mul_scale_le_of_forall_mem`. The closing of the ball family of
the residual of the solve applies `panelGramError_le_of_sqrt_le`
(`ExactCert/AuxSolve/BallClosing.lean`), and the reading of its total applies
`panelGramValue_eq_totalSlot_div` (`ExactCert/AuxSolve/BallTotalClosing.lean`).

The statements for `40` panels are cases. `Forcing.abs_integral_ball_sub_rule_le` is
`abs_integral_ball_sub_panelRule_le` at `P = 40`; `Forcing.tabGramValue` is `panelGramValue`
at the scale `1` and `P = 40` (`panelGramValue_forty`);
`Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound` is
`abs_integral_ball_sub_panelGramValue_le_of_const` at `P = 40` with two equal constant errors
`ρ`, `S = 10923 + 1280 / 2 ^ 65` and `Ra = Rb = ρ √S`; `Forcing.totalSlot_eq_tabPairSum`,
`sum_gramNodeWeight_mul_tabPairValue` and level 8's `gramTotal_slot`, `abs_gramNodeWeight_sub_le`,
`panelNode_eq`, `panelNode_mem_Ioo`, `sum_tabWeight_le` are the cases of the statements of the
same content here. The links of the weights, of the slot sums, of the values and of level 8's
`sum_mul_sqrt_le` are proved in this module. The other links are proved in
`Exact/BallRule/FortyPanels.lean`, by `example`s whose types are read from the statements for
`40` panels; level 8's `abs_gramPairSum_le` is there the case `S = 10923` of
`abs_panelSlotSum_le_mul`. Level 8's `tab_errSum_le` has another form and no link; that module
lists the statements without a link. The modules for `40` panels are built and are not
edited. The hypothesis on a node has the form of the conclusion of `Forcing.nodeOut_cs`
(`Exact/Forcing/RowError.lean`), where the two fields have one error. Here each field has its
own, as in level 8's
`abs_sub_sinForm_le_of_approx` (`Ball/QGram/TableNodeCS.lean`).

## What stays open

The radial function of an integrand, its smoothness and the two derivative bounds are
hypotheses, and so is the statement of the kernel at the nodes. The derivative bounds are
taken on `[0, 32]`; bounds panel by panel, which `Ball.integral_ball_mem` allows, are not
used. For a number of panels and a scale the sum of the integer weights is a kernel check of
the family. The three sums over the nodes `∑ ω RE`, `∑ ω ρa²`, `∑ ω ρb²` are bounded by
hypotheses `Z`, `Ra²`, `Rb²`. The scale is a natural number for each panel; a scale for each
node, or a scale that is not a natural number, has no statement here. The two comparisons of a
slot of a total with the bias, which a test of a total makes, are staged for SymLean
(`Upstream/SymLean/Numerics/SignedSlotBias.lean`). The weight `panelRuleWeight` and
`Forcing.gramRuleWeight` are one definition written twice (`panelRuleWeight_eq_gramRuleWeight`).
Both are kept, with `panelRuleWeight_nonneg`, so that the released proof stays as published.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (radialRule radialRule_valid radialRule_slopeMass_le
  radialRule_nodalSquareIntegral_le radialRule_weight_pos radialRuleWeights radialRuleNodes
  ballQuadratureValue ballQuadratureError integral_ball_mem mem_Icc_of_mem_panel tabPairValue
  slotValue pairIdx gramNodeU gramNodeV gramNode_spec gramNodeWeight pairsWide tabPairSum
  panelSum_eq_zPack sum_zPack signedSlot_of_eq_zPack abs_signedSlot_le)
open NavierStokes.Nonuniqueness.FiniteRank (radialRule_node_strict)
open NavierStokes.Nonuniqueness.Exact.Forcing (abs_sq_mul_sub_four_pi_mul_le tabGramValue
  tabGramErrorOf two_mul_pairIdx_add_one_lt)
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.BallRule

/-! ### The integer weights -/

/-- **The program of a node weight in the usual notation.** With `wᵢ = A / B`,
`u = gramNodeU p i` and `v = gramNodeV P i`, the weight `panelNodeWeight P p i` is the quotient
`(2 ^ 79 A u² + P B v²) / (2 (P B v²))` of natural numbers, for all `P`, `p`, `i`. -/
theorem panelNodeWeight_eq (P p i : ℕ) :
    panelNodeWeight P p i =
      (2 ^ 79 * (radialRuleWeights.getD i 0).num.toNat * (gramNodeU p i * gramNodeU p i) +
          P * (radialRuleWeights.getD i 0).den * (gramNodeV P i * gramNodeV P i)) /
        (2 * (P * (radialRuleWeights.getD i 0).den * (gramNodeV P i * gramNodeV P i))) := by
  have hdiv (a b : ℕ) : Nat.div a b = a / b := rfl
  unfold panelNodeWeight
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, hdiv]

/-- **The rounded quotient of a node weight.** For natural numbers `P`, `B`, `v > 0` and `A`,
`u`, the quotient `(2 ^ 79 A u² + P B v²) / (2 (P B v²))` of natural numbers, divided by
`2 ^ 64`, is within `2⁻⁶⁵` of `(32 / P / 2) (A / B) (32 u / v)²`. The quotient is
`2 ^ 78 A u² / (P B v²)` rounded to the nearest integer, and `2 ^ 78 = 2 ^ 64 · 16 · 32²`. -/
theorem abs_roundedQuotient_div_sub_le {P A B u v : ℕ} (hP : 0 < P) (hB : 0 < B) (hv : 0 < v) :
    |(((2 ^ 79 * A * (u * u) + P * B * (v * v)) / (2 * (P * B * (v * v))) : ℕ) : ℝ) / 2 ^ 64 -
      32 / P / 2 * ((A : ℝ) / B) * (32 * u / v) ^ 2| ≤ 1 / 2 ^ 65 := by
  have hb : 0 < P * B * (v * v) := Nat.mul_pos (Nat.mul_pos hP hB) (Nat.mul_pos hv hv)
  have h := abs_div_two_mul_sub_round_le (2 ^ 79 * A * (u * u)) hb
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  have key : (32 : ℝ) / P / 2 * ((A : ℝ) / B) * (32 * u / v) ^ 2 =
      ((2 ^ 79 * A * (u * u) : ℕ) : ℝ) / (2 * ((P * B * (v * v) : ℕ) : ℝ)) / 2 ^ 64 := by
    push_cast
    field
  rw [key, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 64), abs_sub_comm]
  exact (div_le_div_of_nonneg_right h (by positivity)).trans (le_of_eq (by norm_num))

/-- **The integer weight of a node against the weight of the rule.** For `P > 0`, every panel
index `p` and every `i < 32`, `panelNodeWeight P p i / 2 ^ 64` is within `2⁻⁶⁵` of
`(32 / P / 2) wᵢ r²` with `r = 32 gramNodeU p i / gramNodeV P i`. Level 8's
`abs_gramNodeWeight_sub_le` is the case `P = 40`. -/
theorem abs_panelNodeWeight_sub_le {P : ℕ} (hP : 0 < P) (p i : ℕ) (hi : i < 32) :
    |(panelNodeWeight P p i : ℝ) / 2 ^ 64 - 32 / P / 2 * (radialRule.weight ⟨i, hi⟩ : ℝ) *
      (32 * gramNodeU p i / gramNodeV P i) ^ 2| ≤ 1 / 2 ^ 65 := by
  have hwq : radialRule.weight ⟨i, hi⟩ = radialRuleWeights.getD i 0 := rfl
  have hpos : 0 < radialRuleWeights.getD i 0 := hwq ▸ radialRule_weight_pos ⟨i, hi⟩
  have hnum : 0 < (radialRuleWeights.getD i 0).num := Rat.num_pos.mpr hpos
  have hwR : (radialRule.weight ⟨i, hi⟩ : ℝ) =
      ((radialRuleWeights.getD i 0).num.toNat : ℝ) / (radialRuleWeights.getD i 0).den := by
    rw [hwq, Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hnum.le).symm
  have hv0 : 0 < gramNodeV P i := by
    unfold gramNodeV
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hP) (radialRuleNodes.getD i 0).den_pos
  rw [hwR, panelNodeWeight_eq]
  exact abs_roundedQuotient_div_sub_le hP (radialRuleWeights.getD i 0).den_pos hv0

/-- **Level 8's node weight is the case of `40` panels**: `panelNodeWeight 40 p i` is
`gramNodeWeight p i`, for all `p`, `i`. The two quotients differ by the common factor `8` of the
numerator and the denominator. -/
theorem panelNodeWeight_forty (p i : ℕ) : panelNodeWeight 40 p i = gramNodeWeight p i := by
  have hdiv (a b : ℕ) : Nat.div a b = a / b := rfl
  have key : ∀ A B u v : ℕ,
      (2 ^ 79 * A * (u * u) + 40 * B * (v * v)) / (2 * (40 * B * (v * v))) =
        (2 ^ 76 * A * (u * u) + 5 * B * (v * v)) / (10 * B * (v * v)) := by
    intro A B u v
    have e1 : 2 ^ 79 * A * (u * u) + 40 * B * (v * v) =
        8 * (2 ^ 76 * A * (u * u) + 5 * B * (v * v)) := by ring
    have e2 : 2 * (40 * B * (v * v)) = 8 * (10 * B * (v * v)) := by ring
    rw [e1, e2, Nat.mul_div_mul_left _ _ (by norm_num : (0 : ℕ) < 8)]
  rw [panelNodeWeight_eq, key]
  unfold gramNodeWeight
  simp only [Nat.add_eq, Nat.mul_eq, Nat.pow_eq, hdiv]

/-- The scaled weight of a node is the product of the scale of its panel and the integer weight
of the node. -/
theorem scaledNodeWeight_eq (c : ℕ → ℕ) (P p i : ℕ) :
    scaledNodeWeight c P p i = c p * panelNodeWeight P p i := rfl

/-- With the scale `1` in every panel the scaled weight of a node is its integer weight. -/
theorem scaledNodeWeight_one (P p i : ℕ) :
    scaledNodeWeight (fun _ ↦ 1) P p i = panelNodeWeight P p i := by
  rw [scaledNodeWeight_eq]
  exact Nat.one_mul _

/-! ### The nodes -/

/-- **A node of the rule with `P` panels as a quotient of natural numbers.** For `p < P` and
every `i`, node `i` of panel `p` of the rule on `[0, 32]` is `32 gramNodeU p i / gramNodeV P i`.
Level 8's `panelNode_eq` is the case `P = 40`. -/
theorem panelNode_eq_of_lt {P p : ℕ} (hp : p < P) (i : Fin 32) :
    radialRule.panelNode 0 32 P p i = 32 * (gramNodeU p i : ℝ) / gramNodeV P i := by
  obtain ⟨hnode, -, -⟩ := gramNode_spec (P := P) hp i
  rw [mul_div_assoc, hnode]
  ring

/-- **The nodes of the rule with `P` panels lie inside `(0, 32)`**, for `p < P` and every `i`:
the nodes of the 32-node rule lie strictly inside `(-1, 1)`. `FiniteRank.panelNode_mem_Ioo` is
the case `P = 40`. -/
theorem panelNode_mem_Ioo_of_lt {P p : ℕ} (hp : p < P) (i : Fin 32) :
    radialRule.panelNode 0 32 P p i ∈ Ioo (0 : ℝ) 32 := by
  obtain ⟨h1, h2⟩ := radialRule_node_strict i
  have h1' : (-1 : ℝ) < radialRule.node i := by exact_mod_cast h1
  have h2' : (radialRule.node i : ℝ) < 1 := by exact_mod_cast h2
  have hP : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hp' : (p : ℝ) + 1 ≤ P := by exact_mod_cast hp
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hs : (0 : ℝ) < (32 - 0) / P := div_pos (by norm_num) hP
  have hle : ((p : ℝ) + 1) * ((32 - 0) / P) ≤ 32 := by
    rw [mul_div_assoc', div_le_iff₀ hP]
    linarith
  have key : radialRule.panelNode 0 32 P p i =
      (0 + (p : ℝ) * ((32 - 0) / P) + (0 + ((p : ℝ) + 1) * ((32 - 0) / P))) / 2 +
        (32 - 0) / P / 2 * (radialRule.node i : ℝ) := by
    unfold CAS.Continuum.HermiteRule.panelNode CAS.Continuum.HermiteRule.panelPoint
    rw [Nat.cast_add_one]
  rw [key]
  generalize (32 - 0) / (P : ℝ) = s at hs hle ⊢
  have ha := mul_nonneg hp0 hs.le
  have hb := mul_pos hs (show (0 : ℝ) < (radialRule.node i : ℝ) + 1 by linarith)
  have hc := mul_pos hs (show (0 : ℝ) < 1 - (radialRule.node i : ℝ) by linarith)
  constructor <;> nlinarith

/-! ### The weights of the rule -/

/-- **The weight of node `i` of panel `p` of the rule with `P` panels**: `(32 / P / 2) wᵢ r²`
with the weight `wᵢ` of the 32-node rule and the radius `r` of the node. -/
def panelRuleWeight (P p : ℕ) (i : Fin 32) : ℝ :=
  32 / (P : ℝ) / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 P p i ^ 2

/-- The weight of the rule at a node is nonnegative, for all `P`, `p`, `i`: the weights of the
32-node rule are positive. It is `Forcing.gramRuleWeight_nonneg`, the two weights being one
definition written twice. -/
theorem panelRuleWeight_nonneg (P p : ℕ) (i : Fin 32) : 0 ≤ panelRuleWeight P p i :=
  Forcing.gramRuleWeight_nonneg P p i

/-- The weight of the rule is `Forcing.gramRuleWeight` (`Exact/Forcing/GramRemainder.lean`), for
all `P`, `p`, `i`: the two definitions have one body. -/
theorem panelRuleWeight_eq_gramRuleWeight (P p : ℕ) (i : Fin 32) :
    panelRuleWeight P p i = Forcing.gramRuleWeight P p i :=
  rfl

/-- **The integer weight of a node is within `2⁻⁶⁵` of the weight of the rule** after the
division by `2 ^ 64`, for `p < P` and every `i`. -/
theorem abs_panelNodeWeight_sub_panelRuleWeight_le {P p : ℕ} (hp : p < P) (i : Fin 32) :
    |(panelNodeWeight P p i : ℝ) / 2 ^ 64 - panelRuleWeight P p i| ≤ 1 / 2 ^ 65 := by
  have hP : 0 < P := Nat.zero_lt_of_lt hp
  unfold panelRuleWeight
  rw [panelNode_eq_of_lt hp i]
  exact abs_panelNodeWeight_sub_le hP p i i.isLt

/-- **The weights of the rule times the scales of the panels over a set of panels, from the
scaled integer weights.** Let `s` be a finite set of panel indices below `P`, let `c` be scales
with `c p ≤ C` for `p` in `s`, and let the scaled integer weights `scaledNodeWeight c P p i` of
the nodes of these panels add up to at most `N`. Then the weights of the rule at these nodes
times the scales add up to at most `N / 2 ^ 64 + 32 #s C / 2 ^ 65`. Each of the `32 #s`
integer weights is within `2⁻⁶⁵` of the weight of the rule after the division by `2 ^ 64`, and
the scale is at most `C`. The sums without scales, `sum_panelRuleWeight_le` and
`sum_range_panelRuleWeight_le`, and the sum over all panels with scales,
`sum_panelRuleWeight_mul_scale_le`, are its cases. -/
theorem sum_panelRuleWeight_mul_scale_le_of_forall_mem {P C N : ℕ} {c : ℕ → ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, p < P) (hc : ∀ p ∈ s, c p ≤ C)
    (hN : ∑ p ∈ s, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ N) :
    ∑ p ∈ s, ∑ i : Fin 32, panelRuleWeight P p i * (c p : ℝ) ≤
      N / 2 ^ 64 + 32 * s.card * C / 2 ^ 65 := by
  have hpt : ∀ p ∈ s, ∀ i : Fin 32,
      panelRuleWeight P p i * (c p : ℝ) ≤
        (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 + C / 2 ^ 65 := fun p hp i ↦ by
    have h1 := abs_le.mp (abs_panelNodeWeight_sub_panelRuleWeight_le (hs p hp) i)
    have hω : panelRuleWeight P p i ≤ (panelNodeWeight P p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65 := by
      linarith [h1.1]
    have h0 : (0 : ℝ) ≤ c p := Nat.cast_nonneg _
    have hC : (c p : ℝ) ≤ C := by exact_mod_cast hc p hp
    rw [scaledNodeWeight_eq, Nat.cast_mul]
    calc panelRuleWeight P p i * (c p : ℝ)
        ≤ ((panelNodeWeight P p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) * (c p : ℝ) :=
          mul_le_mul_of_nonneg_right hω h0
      _ = (c p : ℝ) * (panelNodeWeight P p i : ℝ) / 2 ^ 64 + (c p : ℝ) / 2 ^ 65 := by ring
      _ ≤ (c p : ℝ) * (panelNodeWeight P p i : ℝ) / 2 ^ 64 + C / 2 ^ 65 :=
          add_le_add le_rfl (div_le_div_of_nonneg_right hC (by positivity))
  have hN' : (∑ p ∈ s, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℝ)) ≤ N := by
    exact_mod_cast hN
  have e : ∑ p ∈ s, ∑ i : Fin 32, (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 =
      (∑ p ∈ s, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℝ)) / 2 ^ 64 := by
    rw [sum_div]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_div]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ (scaledNodeWeight c P p i : ℝ) / 2 ^ 64) 32
  calc ∑ p ∈ s, ∑ i : Fin 32, panelRuleWeight P p i * (c p : ℝ)
      ≤ ∑ p ∈ s, ∑ i : Fin 32, ((scaledNodeWeight c P p i : ℝ) / 2 ^ 64 + C / 2 ^ 65) :=
        sum_le_sum fun p hp ↦ sum_le_sum fun i _ ↦ hpt p hp i
    _ = (∑ p ∈ s, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℝ)) / 2 ^ 64 +
          32 * s.card * C / 2 ^ 65 := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [e]
        push_cast
        ring
    _ ≤ N / 2 ^ 64 + 32 * s.card * C / 2 ^ 65 :=
        add_le_add (div_le_div_of_nonneg_right hN' (by positivity)) le_rfl

/-- **The sum of the weights of the rule over a set of panels, from the integer weights.** Let
`s` be a finite set of panel indices below `P`, and let the integer weights of the nodes of
these panels add up to at most `N`. Then the weights of the rule at these nodes add up to at
most `N / 2 ^ 64 + 32 #s / 2 ^ 65`: each of the `32 #s` integer weights is within `2⁻⁶⁵` of the
weight of the rule. It is `sum_panelRuleWeight_mul_scale_le_of_forall_mem` at the scale `1` in
every panel. Level 8's `sum_tabWeight_le` is the case `P = 40`, `s = range 40`,
`N = 10923 · 2 ^ 64`. -/
theorem sum_panelRuleWeight_le {P : ℕ} (s : Finset ℕ) (hs : ∀ p ∈ s, p < P) {N : ℕ}
    (hN : ∑ p ∈ s, ∑ i ∈ range 32, panelNodeWeight P p i ≤ N) :
    ∑ p ∈ s, ∑ i : Fin 32, panelRuleWeight P p i ≤ N / 2 ^ 64 + 32 * s.card / 2 ^ 65 := by
  have h := sum_panelRuleWeight_mul_scale_le_of_forall_mem (P := P) (C := 1) (N := N)
    (c := fun _ ↦ 1) s hs (fun _ _ ↦ le_rfl) (by simpa only [scaledNodeWeight_one] using hN)
  simpa only [Nat.cast_one, mul_one] using h

/-- **The sum of the weights of the rule over all panels, from the integer weights.** If the
integer weights of the `32 P` nodes add up to at most `N`, the weights of the rule add up to at
most `N / 2 ^ 64 + 32 P / 2 ^ 65`. It is `sum_panelRuleWeight_le` for the set of all panels. -/
theorem sum_range_panelRuleWeight_le {P N : ℕ}
    (hN : ∑ p ∈ range P, ∑ i ∈ range 32, panelNodeWeight P p i ≤ N) :
    ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i ≤ N / 2 ^ 64 + 32 * P / 2 ^ 65 := by
  have h := sum_panelRuleWeight_le (range P) (fun p hp ↦ Finset.mem_range.mp hp) hN
  rw [card_range] at h
  exact h

/-! ### The rule for an axisymmetric integrand -/

/-- **The remainder of the rule with `P` panels of `32` nodes on `[0, 32]`** for a bound `B` of
the derivative of order `64` and a bound `D` of the first derivative of the radial function:
`P ((32 / P / 2)² D · 10⁻²⁹ + (32 / P / 2)⁶⁵ (B / 64!) · 17 · 10⁻²⁰)`. The two constants bound
the sum of the slope weights and the nodal constant of the 32-node rule. -/
def panelRemainder (P : ℕ) (B D : ℝ) : ℝ :=
  P * ((32 / (P : ℝ) / 2) ^ 2 * D * (1 / 10 ^ 29) +
    (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20)))

/-- **The remainder of the rule is homogeneous in the two derivative bounds**: for all `P` and
all real `X`, `B`, `D`, `panelRemainder P (X B) (X D) = X · panelRemainder P B D`. -/
theorem panelRemainder_mul (P : ℕ) (X B D : ℝ) :
    panelRemainder P (X * B) (X * D) = X * panelRemainder P B D := by
  unfold panelRemainder
  ring

/-- **The error terms of the rule with `P` panels from a bound of the remainder.** For
derivative bounds `B ≥ 0` (order `64`) and `D ≥ 0` (order `1`) on every panel, a bound `η` of
`panelRemainder P B D` and all node errors `e`, the error of the rule
`ballQuadratureError radialRule 32 P` is at most `∑ₚ h ∑ᵢ |wᵢ| e p i + η`, `h = 32 / P / 2`: the
slope mass of the 32-node rule is at most `10⁻²⁹` and its nodal square integral at most
`17 · 10⁻²⁰`. `Forcing.ballQuadratureError_le_of_constant` is the case `B = 3 · 32² X K`,
`D = 3 · 32² X K₁`, `η = X c`. -/
theorem ballQuadratureError_le_of_panelRemainder_le {P : ℕ} {B D η : ℝ} (hB0 : 0 ≤ B)
    (hD0 : 0 ≤ D) (hη : panelRemainder P B D ≤ η) (e : ℕ → Fin 32 → ℝ) :
    ballQuadratureError radialRule 32 P (fun _ ↦ B) (fun _ ↦ D) e ≤
      ∑ p ∈ range P, 32 / P / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + η := by
  have hdef : ballQuadratureError radialRule 32 P (fun _ ↦ B) (fun _ ↦ D) e =
      ∑ p ∈ range P, (32 / P / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
        ((32 / (P : ℝ) / 2) ^ 2 * D * radialRule.slopeMass +
          (32 / (P : ℝ) / 2) ^ (2 * 32 + 1) *
            (B / ((2 * 32).factorial : ℝ) * radialRule.nodalSquareIntegral))) := rfl
  have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
    push_cast at h
    exact h
  have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
    have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
    push_cast at h
    exact h
  have h32 : (0 : ℝ) ≤ 32 / (P : ℝ) / 2 :=
    div_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg P)) (by norm_num)
  rw [hdef, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  refine add_le_add le_rfl (le_trans ?_ hη)
  unfold panelRemainder
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hs (mul_nonneg (sq_nonneg _) hD0))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn
      (div_nonneg hB0 (Nat.cast_nonneg _))) (pow_nonneg h32 _))) (Nat.cast_nonneg P)

/-- `Forcing.ballQuadratureError_le_of_constant` (`Exact/Forcing/GramRemainder.lean`), the error
terms of the rule for the derivative bounds `3 · 32² X K` and `3 · 32² X K₁`, is the case of
`ballQuadratureError_le_of_panelRemainder_le` at these bounds and `η = X c`, by the homogeneity
of the remainder. -/
example : type_of% @Forcing.ballQuadratureError_le_of_constant := by
  intro P K₁ K c X hX hK₁ hK hc e
  have hB : 3 * 32 ^ 2 * X * K = X * (3 * 32 ^ 2 * K) := by ring
  have hD : 3 * 32 ^ 2 * X * K₁ = X * (3 * 32 ^ 2 * K₁) := by ring
  rw [hB, hD]
  refine ballQuadratureError_le_of_panelRemainder_le (by positivity) (by positivity) ?_ e
  rw [panelRemainder_mul]
  exact mul_le_mul_of_nonneg_left hc hX

/-- **The rule on the ball for an axisymmetric integrand, with `P` panels.** Let `F` be
integrable on `B(0, 32)` and invariant under the rotations about the axis, with a smooth radial
function `f r = r² ∫₀^π F(point r θ 0) sin θ dθ` whose derivatives of order `64` and `1` are at
most `B` and `D` on `[0, 32]`, let `P > 0` and let `η` bound the remainder
`panelRemainder P B D`. For node values `y` within `e` of `f` at the nodes,

`|∫_{B(0,32)} F - 2π V(y)| ≤ 2π (∑ₚ h ∑ᵢ |wᵢ| e p i + η)`,

with the rule value `V` and `h = 32 / P / 2`. `Forcing.abs_integral_ball_sub_rule_le` is the
case `P = 40`. -/
theorem abs_integral_ball_sub_panelRule_le {F : ℝ^3 → ℝ} (hrot : IsInvariantUnderAxisRotation F)
    (hF : IntegrableOn F (ball (0 : ℝ^3) 32)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < P, ∀ i, |f (radialRule.panelNode 0 32 P p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - 2 * π * ballQuadratureValue radialRule 32 P y| ≤
      2 * π * (∑ p ∈ range P, 32 / P / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + η) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨le_rfl, by norm_num⟩)
  have hmem := integral_ball_mem radialRule radialRule_valid hP
    (by norm_num : (0 : ℝ) < 32) hrot hF hf hfF (fun _ ↦ B) (fun _ ↦ D)
    (fun p hp x hx ↦ hB x (mem_Icc_of_mem_panel hp hx))
    (fun p hp x hx ↦ hD x (mem_Icc_of_mem_panel hp hx)) y e hy
  have hE := ballQuadratureError_le_of_panelRemainder_le hB0 hD0 hη e
  have herr := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * π)
  obtain ⟨h1, h2⟩ := hmem
  rw [mul_sub] at h1
  rw [mul_add] at h2
  have h1' := le_trans (sub_le_sub le_rfl herr) h1
  have h2' := le_trans h2 (add_le_add le_rfl herr)
  rw [abs_le]
  constructor <;> linarith

/-- The factors `2π` of the rule, `4π` of a node value and `8 π²` of its normalization cancel:
`2π (h (w (4π (r² g / (8 π²))))) = h w r² g`, for all real numbers. -/
theorem two_pi_mul_mul_four_pi_mul_div (h w r g : ℝ) :
    2 * π * (h * (w * (4 * π * (r ^ 2 * g / (8 * π ^ 2))))) = h * w * r ^ 2 * g := by
  have hπ : (0 : ℝ) < π := pi_pos
  field

/-- **The rule value of the node values `4π r² g / (8 π²)` is the sum of `g` with the weights of
the rule**, up to the factor `2π`: for every `P` and all numbers `g p i`,
`2π V(4π r² g / (8 π²)) = ∑ₚ ∑ᵢ ω g p i` with `ω = panelRuleWeight P p i`. -/
theorem two_pi_mul_ballQuadratureValue (P : ℕ) (g : ℕ → Fin 32 → ℝ) :
    2 * π * ballQuadratureValue radialRule 32 P
        (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * g p i / (8 * π ^ 2))) =
      ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * g p i := by
  have hdef : ballQuadratureValue radialRule 32 P
      (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * g p i / (8 * π ^ 2))) =
      ∑ p ∈ range P, 32 / (P : ℝ) / 2 * ∑ i, (radialRule.weight i : ℝ) *
        (4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * g p i / (8 * π ^ 2))) := rfl
  rw [hdef, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold panelRuleWeight
  exact two_pi_mul_mul_four_pi_mul_div _ _ _ _

/-- **The weighted sum of the node errors of the rule is the rule value of the errors**, for
every `P` and all numbers `e p i`: the weights of the 32-node rule are positive. -/
theorem sum_abs_weight_mul_eq_ballQuadratureValue (P : ℕ) (e : ℕ → Fin 32 → ℝ) :
    ∑ p ∈ range P, 32 / P / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i =
      ballQuadratureValue radialRule 32 P e := by
  have habs : ∀ i : Fin 32, |(radialRule.weight i : ℝ)| = radialRule.weight i := fun i ↦
    abs_of_pos (by exact_mod_cast radialRule_weight_pos i)
  have hdef : ballQuadratureValue radialRule 32 P e =
      ∑ p ∈ range P, 32 / (P : ℝ) / 2 * ∑ i, (radialRule.weight i : ℝ) * e p i := rfl
  rw [hdef]
  simp only [habs]

/-- **The rule for node values near `2π` times the angular integral.** Under the hypotheses of
`abs_integral_ball_sub_panelRule_le` on `F`, `f`, `B`, `D`, `P`, `η`, let `K p i` be within
`E p i` of `2π ∫₀^π F(point r θ 0) sin θ dθ` at the radius `r` of every node. Then

`|∫_{B(0,32)} F - ∑ₚ ∑ᵢ ω K p i| ≤ ∑ₚ ∑ᵢ ω E p i + 2π η`,

with the weights `ω = panelRuleWeight P p i` of the rule. -/
theorem abs_integral_ball_sub_sum_panelRuleWeight_mul_le {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (K E : ℕ → Fin 32 → ℝ)
    (hK : ∀ p < P, ∀ i : Fin 32,
      |K p i - 2 * π * ∫ θ in (0 : ℝ)..π,
          F (point (radialRule.panelNode 0 32 P p i) θ 0) * sin θ| ≤ E p i) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) -
        ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * K p i| ≤
      ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * E p i + 2 * π * η := by
  have hy : ∀ p < P, ∀ i : Fin 32,
      |f (radialRule.panelNode 0 32 P p i) -
          4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * K p i / (8 * π ^ 2))| ≤
        4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * E p i / (8 * π ^ 2)) := by
    intro p hp i
    rw [← hfF _ (panelNode_mem_Ioo_of_lt hp i)]
    exact abs_sq_mul_sub_four_pi_mul_le (hK p hp i)
  have h := abs_integral_ball_sub_panelRule_le hrot hF hf hfF hB hD hP hη
    (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * K p i / (8 * π ^ 2)))
    (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * E p i / (8 * π ^ 2))) hy
  rw [two_pi_mul_ballQuadratureValue P K, sum_abs_weight_mul_eq_ballQuadratureValue P
      (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 P p i ^ 2 * E p i / (8 * π ^ 2))),
    mul_add, two_pi_mul_ballQuadratureValue P E] at h
  exact h

/-! ### The node errors on the rule -/

/-- Level 8's inequality `Ball.sum_mul_sqrt_le`, `∑ c √x ≤ √(∑ c) √(∑ c x)` for `c, x ≥ 0` on a
finite set, is the case `u = 1`, `A = √(∑ c)`, `X = ∑ c x` of
`PDE.Analysis.sum_mul_mul_sqrt_le_mul_sqrt`. -/
example : type_of% @NavierStokes.Nonuniqueness.Ball.sum_mul_sqrt_le := by
  intro ι S c x hc hx
  have hu : ∑ k ∈ S, c k * (1 : ℝ) ^ 2 ≤ √(∑ k ∈ S, c k) ^ 2 := by
    rw [Real.sq_sqrt (sum_nonneg hc)]
    exact le_of_eq (sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one])
  have h := PDE.Analysis.sum_mul_mul_sqrt_le_mul_sqrt S (u := fun _ ↦ 1) hc hx
    (Real.sqrt_nonneg _) hu le_rfl
  simpa only [one_mul] using h

/-- **The weighted sum of the node errors of a pair, by Cauchy-Schwarz over the nodes.** On a
finite set of nodes let `w ≥ 0` be weights, `RE` rounding terms, `ρa`, `ρb` errors of two fields
and `Ka`, `Kb` the values of the two diagonal pairs, with `Ka + RE ≥ 0` and `Kb + RE ≥ 0`. If
`∑ w RE ≤ Z`, `∑ w ρa² ≤ Ra²` and `∑ w ρb² ≤ Rb²` with `Ra, Rb ≥ 0`, then

`∑ w (RE + √6 (ρb √(Ka + RE) + ρa √(Kb + RE)) + 6 ρa ρb) ≤
  Z + √6 (Rb √(∑ w Ka + Z) + Ra √(∑ w Kb + Z)) + 6 Ra Rb`.

The error of one field multiplies the size of the other. No sign of `RE`, `ρa`, `ρb` is
used. -/
theorem sum_mul_crossError_le {ι : Type*} (s : Finset ι) {w RE ρa ρb Ka Kb : ι → ℝ}
    {Z Ra Rb : ℝ} (hw : ∀ x ∈ s, 0 ≤ w x) (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hKa : ∀ x ∈ s, 0 ≤ Ka x + RE x) (hKb : ∀ x ∈ s, 0 ≤ Kb x + RE x)
    (hZ : ∑ x ∈ s, w x * RE x ≤ Z) (hρa : ∑ x ∈ s, w x * ρa x ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ x ∈ s, w x * ρb x ^ 2 ≤ Rb ^ 2) :
    ∑ x ∈ s, w x * (RE x + √6 * (ρb x * √(Ka x + RE x) + ρa x * √(Kb x + RE x)) +
        6 * ρa x * ρb x) ≤
      Z + √6 * (Rb * √(∑ x ∈ s, w x * Ka x + Z) + Ra * √(∑ x ∈ s, w x * Kb x + Z)) +
        6 * Ra * Rb := by
  have hsum : ∀ K : ι → ℝ, ∑ x ∈ s, w x * (K x + RE x) ≤ ∑ x ∈ s, w x * K x + Z := by
    intro K
    have e : ∑ x ∈ s, w x * (K x + RE x) = ∑ x ∈ s, w x * K x + ∑ x ∈ s, w x * RE x := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ mul_add _ _ _
    rw [e]
    exact add_le_add le_rfl hZ
  have ha : ∑ x ∈ s, w x * (ρb x * √(Ka x + RE x)) ≤ Rb * √(∑ x ∈ s, w x * Ka x + Z) :=
    PDE.Analysis.sum_mul_mul_sqrt_le_mul_sqrt s hw hKa hRb hρb (hsum Ka)
  have hb : ∑ x ∈ s, w x * (ρa x * √(Kb x + RE x)) ≤ Ra * √(∑ x ∈ s, w x * Kb x + Z) :=
    PDE.Analysis.sum_mul_mul_sqrt_le_mul_sqrt s hw hKb hRa hρa (hsum Kb)
  have hab : ∑ x ∈ s, w x * (ρa x * ρb x) ≤ Ra * Rb :=
    (le_abs_self _).trans
      (PDE.Analysis.abs_sum_mul_mul_le_of_sum_mul_sq_le s hw hRa hRb hρa hρb)
  calc ∑ x ∈ s, w x * (RE x + √6 * (ρb x * √(Ka x + RE x) + ρa x * √(Kb x + RE x)) +
        6 * ρa x * ρb x)
      = ∑ x ∈ s, (w x * RE x + √6 * (w x * (ρb x * √(Ka x + RE x))) +
          √6 * (w x * (ρa x * √(Kb x + RE x))) + 6 * (w x * (ρa x * ρb x))) :=
        sum_congr rfl fun x _ ↦ by ring
    _ = ∑ x ∈ s, w x * RE x + √6 * ∑ x ∈ s, w x * (ρb x * √(Ka x + RE x)) +
          √6 * ∑ x ∈ s, w x * (ρa x * √(Kb x + RE x)) +
          6 * ∑ x ∈ s, w x * (ρa x * ρb x) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ Z + √6 * (Rb * √(∑ x ∈ s, w x * Ka x + Z)) +
          √6 * (Ra * √(∑ x ∈ s, w x * Kb x + Z)) + 6 * (Ra * Rb) :=
        add_le_add (add_le_add (add_le_add hZ
          (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg 6)))
          (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg 6)))
          (mul_le_mul_of_nonneg_left hab (by norm_num))
    _ = Z + √6 * (Rb * √(∑ x ∈ s, w x * Ka x + Z) + Ra * √(∑ x ∈ s, w x * Kb x + Z)) +
          6 * Ra * Rb := by ring

/-- **The weighted sum of the node errors of a pair on the rule with `P` panels.** The
statement of `sum_mul_crossError_le` for the nodes `(p, i)`, `p < P`, of the rule and the
weights `panelRuleWeight P p i`, with the sums written panel by panel. -/
theorem sum_panelRuleWeight_mul_crossError_le {P : ℕ} {RE ρa ρb Ka Kb : ℕ → Fin 32 → ℝ}
    {Z Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hKa : ∀ p < P, ∀ i : Fin 32, 0 ≤ Ka p i + RE p i)
    (hKb : ∀ p < P, ∀ i : Fin 32, 0 ≤ Kb p i + RE p i)
    (hZ : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE p i ≤ Z)
    (hρa : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρa p i ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρb p i ^ 2 ≤ Rb ^ 2) :
    ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i *
        (RE p i + √6 * (ρb p i * √(Ka p i + RE p i) + ρa p i * √(Kb p i + RE p i)) +
          6 * ρa p i * ρb p i) ≤
      Z + √6 * (Rb * √(∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * Ka p i + Z) +
        Ra * √(∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * Kb p i + Z)) +
        6 * Ra * Rb := by
  have key := sum_mul_crossError_le (range P ×ˢ (univ : Finset (Fin 32)))
    (w := fun x ↦ panelRuleWeight P x.1 x.2) (RE := fun x ↦ RE x.1 x.2)
    (ρa := fun x ↦ ρa x.1 x.2) (ρb := fun x ↦ ρb x.1 x.2)
    (Ka := fun x ↦ Ka x.1 x.2) (Kb := fun x ↦ Kb x.1 x.2)
    (fun x _ ↦ panelRuleWeight_nonneg P x.1 x.2) hRa hRb
    (fun x hx ↦ hKa x.1 (Finset.mem_range.mp (Finset.mem_product.mp hx).1) x.2)
    (fun x hx ↦ hKb x.1 (Finset.mem_range.mp (Finset.mem_product.mp hx).1) x.2)
    ((Finset.sum_product' (range P) univ fun p i ↦ panelRuleWeight P p i * RE p i).trans_le hZ)
    ((Finset.sum_product' (range P) univ
      fun p i ↦ panelRuleWeight P p i * ρa p i ^ 2).trans_le hρa)
    ((Finset.sum_product' (range P) univ
      fun p i ↦ panelRuleWeight P p i * ρb p i ^ 2).trans_le hρb)
  rw [Finset.sum_product' (range P) univ fun p i ↦ panelRuleWeight P p i *
      (RE p i + √6 * (ρb p i * √(Ka p i + RE p i) + ρa p i * √(Kb p i + RE p i)) +
        6 * ρa p i * ρb p i),
    Finset.sum_product' (range P) univ fun p i ↦ panelRuleWeight P p i * Ka p i,
    Finset.sum_product' (range P) univ fun p i ↦ panelRuleWeight P p i * Kb p i] at key
  exact key

/-! ### The rounding of the node weights -/

/-- **The weighted sums with the weights of the rule and with the integer weights.** For
numbers `K p i` at the nodes with `|K p i| ≤ T p i` for `p < P`, the sum of `K` with the
weights of the rule and its sum with the integer weights over `2 ^ 64` differ by at most
`(∑ₚ ∑ᵢ T p i) / 2 ^ 65`: each integer weight is within `2⁻⁶⁵` of the weight of the rule. -/
theorem abs_sum_panelRuleWeight_mul_sub_le {P : ℕ} (K T : ℕ → Fin 32 → ℝ)
    (hT : ∀ p < P, ∀ i : Fin 32, |K p i| ≤ T p i) :
    |(∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * K p i) -
      ∑ p ∈ range P, ∑ i : Fin 32, (panelNodeWeight P p i : ℝ) / 2 ^ 64 * K p i| ≤
      (∑ p ∈ range P, ∑ i : Fin 32, T p i) / 2 ^ 65 := by
  have hpt : ∀ p ∈ range P, ∀ i : Fin 32,
      |panelRuleWeight P p i * K p i - (panelNodeWeight P p i : ℝ) / 2 ^ 64 * K p i| ≤
        T p i / 2 ^ 65 := by
    intro p hp i
    have h1 : |panelRuleWeight P p i - (panelNodeWeight P p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
      rw [abs_sub_comm]
      exact abs_panelNodeWeight_sub_panelRuleWeight_le (Finset.mem_range.mp hp) i
    rw [← sub_mul, abs_mul]
    exact (mul_le_mul h1 (hT p (Finset.mem_range.mp hp) i) (abs_nonneg _)
      (by positivity)).trans (le_of_eq (by ring))
  rw [← sum_sub_distrib]
  calc |∑ p ∈ range P, (∑ i : Fin 32, panelRuleWeight P p i * K p i -
        ∑ i : Fin 32, (panelNodeWeight P p i : ℝ) / 2 ^ 64 * K p i)|
      ≤ ∑ p ∈ range P, ∑ i : Fin 32, T p i / 2 ^ 65 := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hpt p hp i)
    _ = (∑ p ∈ range P, ∑ i : Fin 32, T p i) / 2 ^ 65 := by
        rw [sum_div]
        exact sum_congr rfl fun p _ ↦ (sum_div _ _ _).symm

/-! ### The error of a pair -/

/-- **The error of a pair on the rule**, as a function of the rounding `δ` of the node weights,
a bound `Z` of the weighted sum of the rounding terms of the nodes, bounds `Ra`, `Rb` of the
weighted root mean squares of the errors of the two fields, and the values `Va`, `Vb` of the
two diagonal pairs:

`Z + √6 (Rb √(Va + δ + Z) + Ra √(Vb + δ + Z)) + 6 Ra Rb + δ`.

The remainder of the rule is not part of it. `Forcing.tabGramErrorOf δ RE ρ Va Vb` is the case
`Z = RE S`, `Ra = Rb = ρ √S` with `S = 10923 + 1280 / 2 ^ 65`. -/
def panelGramError (δ Z Ra Rb Va Vb : ℝ) : ℝ :=
  Z + √6 * (Rb * √(Va + δ + Z) + Ra * √(Vb + δ + Z)) + 6 * Ra * Rb + δ

/-- **A bound by the error of a pair.** If `δ ≤ δ'`, `Z ≤ Z'`, `0 ≤ Ra ≤ Ra'`, `0 ≤ Rb ≤ Rb'`,
`xa ≤ Va + δ'` and `xb ≤ Vb + δ'`, then
`Z + √6 (Rb √(xa + Z) + Ra √(xb + Z)) + 6 Ra Rb + δ ≤ panelGramError δ' Z' Ra' Rb' Va Vb`. -/
theorem le_panelGramError {δ δ' Z Z' Ra Ra' Rb Rb' xa xb Va Vb : ℝ} (hδ : δ ≤ δ')
    (hZ : Z ≤ Z') (hRa0 : 0 ≤ Ra) (hRa : Ra ≤ Ra') (hRb0 : 0 ≤ Rb) (hRb : Rb ≤ Rb')
    (ha : xa ≤ Va + δ') (hb : xb ≤ Vb + δ') :
    Z + √6 * (Rb * √(xa + Z) + Ra * √(xb + Z)) + 6 * Ra * Rb + δ ≤
      panelGramError δ' Z' Ra' Rb' Va Vb := by
  have hsa : √(xa + Z) ≤ √(Va + δ' + Z') := Real.sqrt_le_sqrt (add_le_add ha hZ)
  have hsb : √(xb + Z) ≤ √(Vb + δ' + Z') := Real.sqrt_le_sqrt (add_le_add hb hZ)
  have h2 : Rb * √(xa + Z) + Ra * √(xb + Z) ≤
      Rb' * √(Va + δ' + Z') + Ra' * √(Vb + δ' + Z') :=
    add_le_add (mul_le_mul hRb hsa (Real.sqrt_nonneg _) (hRb0.trans hRb))
      (mul_le_mul hRa hsb (Real.sqrt_nonneg _) (hRa0.trans hRa))
  have h3 : 6 * Ra * Rb ≤ 6 * Ra' * Rb' :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRa (by norm_num)) hRb hRb0
      (mul_nonneg (by norm_num) (hRa0.trans hRa))
  unfold panelGramError
  exact add_le_add (add_le_add (add_le_add hZ
    (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg 6))) h3) hδ

/-- **The error of a pair is monotone in its six arguments**, for `Ra, Rb ≥ 0`. -/
theorem panelGramError_mono {δ δ' Z Z' Ra Ra' Rb Rb' Va Va' Vb Vb' : ℝ} (hδ : δ ≤ δ')
    (hZ : Z ≤ Z') (hRa0 : 0 ≤ Ra) (hRa : Ra ≤ Ra') (hRb0 : 0 ≤ Rb) (hRb : Rb ≤ Rb')
    (ha : Va ≤ Va') (hb : Vb ≤ Vb') :
    panelGramError δ Z Ra Rb Va Vb ≤ panelGramError δ' Z' Ra' Rb' Va' Vb' :=
  le_panelGramError hδ hZ hRa0 hRa hRb0 hRb (add_le_add ha hδ) (add_le_add hb hδ)

/-- **The error of a pair from bounds of its two square roots.** For `Ra, Rb ≥ 0`, if
`√(Va + δ + Z) ≤ sa` and `√(Vb + δ + Z) ≤ sb`, then

`panelGramError δ Z Ra Rb Va Vb ≤ Z + (5/2) (Rb sa + Ra sb) + 6 Ra Rb + δ`,

because `√6 ≤ 5/2`. The right side has no square root, so for numbers it is an inequality
between rational numbers. -/
theorem panelGramError_le_of_sqrt_le {δ Z Ra Rb Va Vb sa sb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hsa : √(Va + δ + Z) ≤ sa) (hsb : √(Vb + δ + Z) ≤ sb) :
    panelGramError δ Z Ra Rb Va Vb ≤ Z + 5 / 2 * (Rb * sa + Ra * sb) + 6 * Ra * Rb + δ := by
  have h6 : √6 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hX : Rb * √(Va + δ + Z) + Ra * √(Vb + δ + Z) ≤ Rb * sa + Ra * sb :=
    add_le_add (mul_le_mul_of_nonneg_left hsa hRb) (mul_le_mul_of_nonneg_left hsb hRa)
  have hX0 : 0 ≤ Rb * √(Va + δ + Z) + Ra * √(Vb + δ + Z) :=
    add_nonneg (mul_nonneg hRb (Real.sqrt_nonneg _)) (mul_nonneg hRa (Real.sqrt_nonneg _))
  unfold panelGramError
  exact add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul h6 hX hX0 (by norm_num)))
    le_rfl) le_rfl

/-! ### The integral from the sums with the integer weights -/

/-- **The integral of an axisymmetric integrand from sums over the nodes with the integer
weights, for data that depend on the node.** Under the hypotheses of
`abs_integral_ball_sub_panelRule_le` on `F`, `f`, `B`, `D`, `P`, `η`, let `Kab`, `Kaa`, `Kbb`
be numbers at the nodes such that at every node

`|Kab - 2π ∫₀^π F(point r θ 0) sin θ dθ| ≤ RE + √6 (ρb √(Kaa + RE) + ρa √(Kbb + RE)) + 6 ρa ρb`,

`Kaa + RE ≥ 0` and `Kbb + RE ≥ 0`, where `RE`, `ρa`, `ρb` are numbers at the nodes too. Let
`∑ ω RE ≤ Z`, `∑ ω ρa² ≤ Ra²`, `∑ ω ρb² ≤ Rb²` for the weights `ω = panelRuleWeight P p i` of
the rule, with `Ra, Rb ≥ 0`, and let the three values be at most `T p i` in absolute value,
with `∑ T ≤ M`. Then, with `G_xy = ∑ₚ ∑ᵢ (panelNodeWeight P p i / 2 ^ 64) K_xy p i`,

`|∫_{B(0,32)} F - G_ab| ≤ panelGramError (M / 2 ^ 65) Z Ra Rb G_aa G_bb + 2π η`. -/
theorem abs_integral_ball_sub_sum_panelNodeWeight_mul_le {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (Kab Kaa Kbb RE ρa ρb T : ℕ → Fin 32 → ℝ)
    (hnode : ∀ p < P, ∀ i : Fin 32,
      |Kab p i - 2 * π * ∫ θ in (0 : ℝ)..π,
          F (point (radialRule.panelNode 0 32 P p i) θ 0) * sin θ| ≤
        RE p i + √6 * (ρb p i * √(Kaa p i + RE p i) + ρa p i * √(Kbb p i + RE p i)) +
          6 * ρa p i * ρb p i)
    (ha : ∀ p < P, ∀ i : Fin 32, 0 ≤ Kaa p i + RE p i)
    (hb : ∀ p < P, ∀ i : Fin 32, 0 ≤ Kbb p i + RE p i) {Z Ra Rb M : ℝ} (hRa : 0 ≤ Ra)
    (hRb : 0 ≤ Rb) (hZ : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE p i ≤ Z)
    (hρa : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρa p i ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρb p i ^ 2 ≤ Rb ^ 2)
    (hTab : ∀ p < P, ∀ i : Fin 32, |Kab p i| ≤ T p i)
    (hTa : ∀ p < P, ∀ i : Fin 32, |Kaa p i| ≤ T p i)
    (hTb : ∀ p < P, ∀ i : Fin 32, |Kbb p i| ≤ T p i)
    (hM : ∑ p ∈ range P, ∑ i : Fin 32, T p i ≤ M) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) -
        ∑ p ∈ range P, ∑ i : Fin 32, (panelNodeWeight P p i : ℝ) / 2 ^ 64 * Kab p i| ≤
      panelGramError (M / 2 ^ 65) Z Ra Rb
        (∑ p ∈ range P, ∑ i : Fin 32, (panelNodeWeight P p i : ℝ) / 2 ^ 64 * Kaa p i)
        (∑ p ∈ range P, ∑ i : Fin 32, (panelNodeWeight P p i : ℝ) / 2 ^ 64 * Kbb p i) +
        2 * π * η := by
  have h1 := abs_integral_ball_sub_sum_panelRuleWeight_mul_le hrot hF hf hfF hB hD hP hη Kab
    (fun p i ↦ RE p i + √6 * (ρb p i * √(Kaa p i + RE p i) + ρa p i * √(Kbb p i + RE p i)) +
      6 * ρa p i * ρb p i) hnode
  have h2 := sum_panelRuleWeight_mul_crossError_le (P := P) (RE := RE) (ρa := ρa) (ρb := ρb)
    (Ka := Kaa) (Kb := Kbb) hRa hRb ha hb hZ hρa hρb
  have hδ : (∑ p ∈ range P, ∑ i : Fin 32, T p i) / 2 ^ 65 ≤ M / 2 ^ 65 :=
    div_le_div_of_nonneg_right hM (by positivity)
  have d := (abs_sum_panelRuleWeight_mul_sub_le Kab T hTab).trans hδ
  have da := (abs_sum_panelRuleWeight_mul_sub_le Kaa T hTa).trans hδ
  have db := (abs_sum_panelRuleWeight_mul_sub_le Kbb T hTb).trans hδ
  have h3 := le_panelGramError (Z := Z) (le_refl (M / 2 ^ 65)) le_rfl hRa le_rfl hRb le_rfl
    (sub_le_iff_le_add'.mp (abs_le.mp da).2) (sub_le_iff_le_add'.mp (abs_le.mp db).2)
  refine (abs_sub_le _ (∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * Kab p i)
    _).trans ?_
  refine (add_le_add (h1.trans (add_le_add h2 le_rfl)) d).trans ?_
  exact (add_right_comm _ _ _).le.trans (add_le_add h3 le_rfl)

/-! ### The value of a pair from the sums of its slots -/

/-- Slot `k` of the weighted pair rows of a family of outputs on the rule with `P` panels and
the scales `c` of the panels: `∑ₚ ∑ᵢ scaledNodeWeight c P p i · (signed slot k of out p i)`.
Level 8's `tabPairSum out k` is the case `P = 40` with the scale `1`. -/
def panelSlotSum (c : ℕ → ℕ) (P : ℕ) (out : ℕ → ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * signedSlot 128 k (out p i)

/-- **The value of the pair `(a, b)` of `n` fields** from the outputs `out p i` of a kernel at
the nodes of the rule with `P` panels and the scales `c`: `R / 2 ^ 168 + (π / 2) S / 2 ^ 176`,
where `R` and `S` are the sums over all nodes of the two slots of the pair with the scaled
integer weights. A slot is on the grid `2⁻¹⁰⁴` or `2⁻¹¹²` and a weight on the grid `2⁻⁶⁴`.
`Forcing.tabGramValue n out a b` is the case `P = 40` with the scale `1`. -/
def panelGramValue (c : ℕ → ℕ) (P n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) : ℝ :=
  ((panelSlotSum c P out (2 * pairIdx n a b) : ℤ) : ℝ) / 2 ^ 168 +
    π / 2 * ((panelSlotSum c P out (2 * pairIdx n a b + 1) : ℤ) : ℝ) / 2 ^ 176

/-- When the sum of the second slot of a pair over the nodes is `0`, the value of the pair is
its rational part `R / 2 ^ 168`. `Forcing.tabGramValue_eq_of_pi_sum_eq_zero` is the case
`P = 40` with the scale `1`. -/
theorem panelGramValue_eq_of_pi_sum_eq_zero {c : ℕ → ℕ} {P n : ℕ} {out : ℕ → ℕ → ℕ} {a b : ℕ}
    (h : panelSlotSum c P out (2 * pairIdx n a b + 1) = 0) :
    panelGramValue c P n out a b =
      ((panelSlotSum c P out (2 * pairIdx n a b) : ℤ) : ℝ) / 2 ^ 168 := by
  simp only [panelGramValue, h, Int.cast_zero, mul_zero, zero_div, add_zero]

/-- **The sum over the nodes of the scaled weights times the values of two neighbouring
slots.** The value of the slots `k`, `k + 1` of an output is `R / 2 ^ 104 + (π / 2) S / 2 ^ 112`
for its two signed slots. With the weights `scaledNodeWeight c P p i / 2 ^ 64` of the `32 P`
nodes these values add up to `(R + (π / 2) S / 2 ^ 8) / 2 ^ 168` with `R = panelSlotSum c P out k`
and `S = panelSlotSum c P out (k + 1)`. The identity is exact and holds for all `P`, all scales
and all outputs. `Forcing.sum_gramNodeWeight_mul_slotValue` is the case `P = 40` with the
scale `1`. -/
theorem sum_scaledNodeWeight_mul_slotValue (c : ℕ → ℕ) (P : ℕ) (out : ℕ → ℕ → ℕ) (k : ℕ) :
    ∑ p ∈ range P, ∑ i : Fin 32,
        (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 * slotValue (out p i) k =
      ((panelSlotSum c P out k : ℝ) + π / 2 * (panelSlotSum c P out (k + 1) : ℝ) / 2 ^ 8) /
        2 ^ 168 := by
  have e1 : ∀ p, ∑ i : Fin 32, (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 * slotValue (out p i) k =
      ∑ i ∈ range 32, ((scaledNodeWeight c P p i : ℝ) * (signedSlot 128 k (out p i) : ℝ) +
        π / 2 * ((scaledNodeWeight c P p i : ℝ) * (signedSlot 128 (k + 1) (out p i) : ℝ)) /
          2 ^ 8) / 2 ^ 168 := by
    intro p
    rw [Fin.sum_univ_eq_sum_range
      (fun i ↦ (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 * slotValue (out p i) k) 32]
    refine sum_congr rfl fun i _ ↦ ?_
    unfold slotValue
    ring
  rw [sum_congr rfl fun p _ ↦ e1 p]
  unfold panelSlotSum
  push_cast
  simp only [← sum_div, sum_add_distrib, ← mul_sum]

/-- **The sum over the nodes of the scaled weights times the values of a pair of fields** is
the value of the pair: for all `P`, all scales, all outputs and all `a`, `b`,
`∑ₚ ∑ᵢ (scaledNodeWeight c P p i / 2 ^ 64) tabPairValue m (out p i) a b` is
`panelGramValue c P m out a b`. -/
theorem sum_scaledNodeWeight_mul_tabPairValue (c : ℕ → ℕ) (P m : ℕ) (out : ℕ → ℕ → ℕ)
    (a b : ℕ) :
    ∑ p ∈ range P, ∑ i : Fin 32,
        (scaledNodeWeight c P p i : ℝ) / 2 ^ 64 * tabPairValue m (out p i) a b =
      panelGramValue c P m out a b := by
  have h := sum_scaledNodeWeight_mul_slotValue c P out (2 * pairIdx m a b)
  unfold panelGramValue
  exact h.trans (by ring)

/-- **The sum over the nodes of the integer weights times the scaled values of a pair** is the
value of the pair: the scale `c p` of a panel goes from the value into the weight. -/
theorem sum_panelNodeWeight_mul_scale_mul_tabPairValue (c : ℕ → ℕ) (P m : ℕ)
    (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    ∑ p ∈ range P, ∑ i : Fin 32,
        (panelNodeWeight P p i : ℝ) / 2 ^ 64 * ((c p : ℝ) * tabPairValue m (out p i) a b) =
      panelGramValue c P m out a b := by
  rw [← sum_scaledNodeWeight_mul_tabPairValue c P m out a b]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun i _ ↦ ?_
  rw [scaledNodeWeight_eq, Nat.cast_mul]
  ring

/-- **The sum over the nodes of the integer weights times the values of a pair** is the value
of the pair at the scale `1`. -/
theorem sum_panelNodeWeight_mul_tabPairValue (P m : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    ∑ p ∈ range P, ∑ i : Fin 32,
        (panelNodeWeight P p i : ℝ) / 2 ^ 64 * tabPairValue m (out p i) a b =
      panelGramValue (fun _ ↦ 1) P m out a b := by
  rw [← sum_scaledNodeWeight_mul_tabPairValue (fun _ ↦ 1) P m out a b]
  simp only [scaledNodeWeight_one]

/-- Level 8's weighted pair sums are the case of `40` panels and the scale `1`. -/
theorem panelSlotSum_forty (out : ℕ → ℕ → ℕ) (k : ℕ) :
    panelSlotSum (fun _ ↦ 1) 40 out k = tabPairSum out k := by
  unfold panelSlotSum tabPairSum
  simp only [scaledNodeWeight_one, panelNodeWeight_forty]

/-- `Forcing.tabGramValue` is the value of a pair for `40` panels and the scale `1`. -/
theorem panelGramValue_forty (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    panelGramValue (fun _ ↦ 1) 40 n out a b = tabGramValue n out a b := by
  unfold panelGramValue tabGramValue
  rw [panelSlotSum_forty, panelSlotSum_forty]

/-! ### The integral from the sums of the pair slots -/

/-- **The integral of an axisymmetric integrand from the sums of the pair slots, with a scale
of every panel.** Under the hypotheses of `abs_integral_ball_sub_panelRule_le` on `F`, `f`,
`B`, `D`, `P`, `η`, let `out p i` be numbers and `c p` natural numbers such that at every node
the scaled value `c p · K_ab` of the pair `(a, b)` of `n` fields of the output satisfies

`|c K_ab - 2π ∫₀^π F(point r θ 0) sin θ dθ| ≤
  RE + √6 (ρb √(c K_aa + RE) + ρa √(c K_bb + RE)) + 6 ρa ρb`,

with `c K_aa + RE ≥ 0` and `c K_bb + RE ≥ 0`, for numbers `RE`, `ρa`, `ρb` at the nodes. Let
`∑ ω RE ≤ Z`, `∑ ω ρa² ≤ Ra²`, `∑ ω ρb² ≤ Rb²` for the weights `ω` of the rule, with
`Ra, Rb ≥ 0`, and let the values of the pairs `(a, b)`, `(a, a)`, `(b, b)` of the outputs be at
most `T` in absolute value at all nodes. Then

`|∫_{B(0,32)} F - G_ab| ≤ panelGramError (32 (∑ₚ c p) T / 2 ^ 65) Z Ra Rb G_aa G_bb + 2π η`,

with `G = panelGramValue c P n out`, read from the sums of the slots over the nodes with the
scaled integer weights. A kernel that ran in the panel `p` on fields divided by `2 ^ s` has
`c p = 4 ^ s`, the rounding term `c p` times its own, and the errors of the fields
themselves. -/
theorem abs_integral_ball_sub_panelGramValue_le {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (c : ℕ → ℕ) (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ)
    (RE ρa ρb : ℕ → Fin 32 → ℝ)
    (hnode : ∀ p < P, ∀ i : Fin 32,
      |c p * tabPairValue n (out p i) a b - 2 * π * ∫ θ in (0 : ℝ)..π,
          F (point (radialRule.panelNode 0 32 P p i) θ 0) * sin θ| ≤
        RE p i + √6 * (ρb p i * √(c p * tabPairValue n (out p i) a a + RE p i) +
          ρa p i * √(c p * tabPairValue n (out p i) b b + RE p i)) + 6 * ρa p i * ρb p i)
    (ha : ∀ p < P, ∀ i : Fin 32, 0 ≤ c p * tabPairValue n (out p i) a a + RE p i)
    (hb : ∀ p < P, ∀ i : Fin 32, 0 ≤ c p * tabPairValue n (out p i) b b + RE p i)
    {Z Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hZ : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE p i ≤ Z)
    (hρa : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρa p i ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρb p i ^ 2 ≤ Rb ^ 2) {T : ℝ}
    (hTab : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a b| ≤ T)
    (hTa : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a a| ≤ T)
    (hTb : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) b b| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - panelGramValue c P n out a b| ≤
      panelGramError (32 * (∑ p ∈ range P, (c p : ℝ)) * T / 2 ^ 65) Z Ra Rb
        (panelGramValue c P n out a a) (panelGramValue c P n out b b) + 2 * π * η := by
  have hscale : ∀ (p : ℕ) (x : ℝ), |x| ≤ T → |(c p : ℝ) * x| ≤ (c p : ℝ) * T := by
    intro p x hx
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)
  have hM : ∑ p ∈ range P, ∑ _i : Fin 32, (c p : ℝ) * T =
      32 * (∑ p ∈ range P, (c p : ℝ)) * T := by
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h := abs_integral_ball_sub_sum_panelNodeWeight_mul_le hrot hF hf hfF hB hD hP hη
    (fun p i ↦ c p * tabPairValue n (out p i) a b)
    (fun p i ↦ c p * tabPairValue n (out p i) a a)
    (fun p i ↦ c p * tabPairValue n (out p i) b b) RE ρa ρb (fun p _ ↦ c p * T) hnode ha hb
    hRa hRb hZ hρa hρb (fun p hp i ↦ hscale p _ (hTab p hp i i.isLt))
    (fun p hp i ↦ hscale p _ (hTa p hp i i.isLt)) (fun p hp i ↦ hscale p _ (hTb p hp i i.isLt))
    hM.le
  rw [sum_panelNodeWeight_mul_scale_mul_tabPairValue c P n out a b,
    sum_panelNodeWeight_mul_scale_mul_tabPairValue c P n out a a,
    sum_panelNodeWeight_mul_scale_mul_tabPairValue c P n out b b] at h
  exact h

/-- **The integral of an axisymmetric integrand from the sums of the pair slots, without
scales and with one rounding term.** Under the hypotheses of
`abs_integral_ball_sub_panelRule_le` on `F`, `f`, `B`, `D`, `P`, `η`, let `out p i` be numbers
such that at every node the value `K_ab` of the pair `(a, b)` of `n` fields is within
`RE + √6 (ρb √(K_aa + RE) + ρa √(K_bb + RE)) + 6 ρa ρb` of `2π` times the angular integral of
`F`, with `K_aa + RE ≥ 0` and `K_bb + RE ≥ 0`, for one number `RE ≥ 0` and errors `ρa`, `ρb` at
the nodes. Let the weights `ω` of the rule add up to at most `S`, let `∑ ω ρa² ≤ Ra²` and
`∑ ω ρb² ≤ Rb²` with `Ra, Rb ≥ 0`, and let the values of the three pairs be at most `T` in
absolute value at all nodes. Then

`|∫_{B(0,32)} F - G_ab| ≤ panelGramError (32 P T / 2 ^ 65) (RE S) Ra Rb G_aa G_bb + 2π η`,

with `G = panelGramValue (fun _ ↦ 1) P n out`. It is the case of
`abs_integral_ball_sub_sum_panelNodeWeight_mul_le` with constant `RE` and `T`.
`Forcing.abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound` is its case `P = 40` with
two equal constant errors. -/
theorem abs_integral_ball_sub_panelGramValue_le_of_const {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D η : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D) {P : ℕ} (hP : 0 < P)
    (hη : panelRemainder P B D ≤ η) (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE : ℝ}
    (hRE : 0 ≤ RE) (ρa ρb : ℕ → Fin 32 → ℝ)
    (hnode : ∀ p < P, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b - 2 * π * ∫ θ in (0 : ℝ)..π,
          F (point (radialRule.panelNode 0 32 P p i) θ 0) * sin θ| ≤
        RE + √6 * (ρb p i * √(tabPairValue n (out p i) a a + RE) +
          ρa p i * √(tabPairValue n (out p i) b b + RE)) + 6 * ρa p i * ρb p i)
    (ha : ∀ p < P, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < P, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE)
    {S Ra Rb : ℝ} (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hS : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i ≤ S)
    (hρa : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρa p i ^ 2 ≤ Ra ^ 2)
    (hρb : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * ρb p i ^ 2 ≤ Rb ^ 2) {T : ℝ}
    (hTab : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a b| ≤ T)
    (hTa : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) a a| ≤ T)
    (hTb : ∀ p < P, ∀ i < 32, |tabPairValue n (out p i) b b| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - panelGramValue (fun _ ↦ 1) P n out a b| ≤
      panelGramError (32 * P * T / 2 ^ 65) (RE * S) Ra Rb
        (panelGramValue (fun _ ↦ 1) P n out a a) (panelGramValue (fun _ ↦ 1) P n out b b) +
        2 * π * η := by
  have hZ : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE ≤ RE * S := by
    have e : ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i * RE =
        RE * ∑ p ∈ range P, ∑ i : Fin 32, panelRuleWeight P p i := by
      rw [mul_sum]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [e]
    exact mul_le_mul_of_nonneg_left hS hRE
  have hM : ∑ p ∈ range P, ∑ _i : Fin 32, T = 32 * P * T := by
    simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have h := abs_integral_ball_sub_sum_panelNodeWeight_mul_le hrot hF hf hfF hB hD hP hη
    (fun p i ↦ tabPairValue n (out p i) a b) (fun p i ↦ tabPairValue n (out p i) a a)
    (fun p i ↦ tabPairValue n (out p i) b b) (fun _ _ ↦ RE) ρa ρb (fun _ _ ↦ T) hnode ha hb
    hRa hRb hZ hρa hρb (fun p hp i ↦ hTab p hp i i.isLt) (fun p hp i ↦ hTa p hp i i.isLt)
    (fun p hp i ↦ hTb p hp i i.isLt) hM.le
  rw [sum_panelNodeWeight_mul_tabPairValue P n out a b,
    sum_panelNodeWeight_mul_tabPairValue P n out a a,
    sum_panelNodeWeight_mul_tabPairValue P n out b b] at h
  exact h

/-! ### The total of a node family -/

/-- **A weighted sum of a slot is at most `S · 2 ^ 191`.** If the scaled integer weights of the
`32 P` nodes add up to at most `S · 2 ^ 64`, then for all outputs and all `k` the weighted sum
`panelSlotSum c P out k` is at most `S · 2 ^ 191` in absolute value: a signed slot of `128`
bits is at most `2 ^ 127`. Level 8's `abs_gramPairSum_le`, the bound `2 ^ 213` for `40` panels,
is the case `S = 10923` (`FortyPanels.lean`). -/
theorem abs_panelSlotSum_le_mul {c : ℕ → ℕ} {P S : ℕ}
    (hS : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64)
    (out : ℕ → ℕ → ℕ) (k : ℕ) : |panelSlotSum c P out k| ≤ (S : ℤ) * 2 ^ 191 := by
  have hSZ : ∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) ≤
      (S : ℤ) * 2 ^ 64 := by
    exact_mod_cast hS
  have h1 : |panelSlotSum c P out k| ≤
      ∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * 2 ^ 127 := by
    unfold panelSlotSum
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ ↦ ?_)
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (abs_signedSlot_le 128 k _ (by norm_num))
      (Nat.cast_nonneg _)
  have h2 : ∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * 2 ^ 127 =
      (∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ)) * 2 ^ 127 := by
    rw [sum_mul]
    exact sum_congr rfl fun p _ ↦ (sum_mul _ _ _).symm
  calc |panelSlotSum c P out k|
      ≤ (∑ p ∈ range P, ∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ)) * 2 ^ 127 :=
        h1.trans h2.le
    _ ≤ (S : ℤ) * 2 ^ 64 * 2 ^ 127 := mul_le_mul_of_nonneg_right hSZ (by positivity)
    _ = (S : ℤ) * 2 ^ 191 := by ring

/-- **The weighted sums of a slot fit the slots of a total.** If the scaled integer weights of
the `32 P` nodes add up to at most `S · 2 ^ 64` with `S ≤ 2 ^ 63`, then for all outputs and all
`k` the weighted sum `panelSlotSum c P out k` is at most `2 ^ 254` in absolute value. The bound
does not depend on the number of panels. It is `abs_panelSlotSum_le_mul` at `S ≤ 2 ^ 63`. -/
theorem abs_panelSlotSum_le {c : ℕ → ℕ} {P S : ℕ}
    (hS : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64)
    (hS63 : S ≤ 2 ^ 63) (out : ℕ → ℕ → ℕ) (k : ℕ) : |panelSlotSum c P out k| ≤ 2 ^ 254 := by
  have hS63Z : (S : ℤ) ≤ 2 ^ 63 := by exact_mod_cast hS63
  calc |panelSlotSum c P out k| ≤ (S : ℤ) * 2 ^ 191 := abs_panelSlotSum_le_mul hS out k
    _ ≤ 2 ^ 63 * 2 ^ 191 := mul_le_mul_of_nonneg_right hS63Z (by positivity)
    _ = 2 ^ 254 := by norm_num

/-- **The slots of a total are the weighted pair sums.** Let `T` be a natural number whose
value is the sum `panelPairTotal c P n out` of the wide pair rows of the `32 P` nodes with the
scaled integer weights, plus the bias `zBias 256 n` of `n ≤ 1024` slots of `256` bits, and let
the scaled weights add up to at most `S · 2 ^ 64` with `S ≤ 2 ^ 63`. Then for `k < n` the signed
slot `k` of `T` is `panelSlotSum c P out k`. The outputs are arbitrary.
`Forcing.totalSlot_eq_tabPairSum` is the case `P = 40` with the scale `1`. -/
theorem totalSlot_eq_panelSlotSum {c : ℕ → ℕ} {P S n : ℕ} (hn : n ≤ 1024)
    (hS : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64)
    (hS63 : S ≤ 2 ^ 63) (out : ℕ → ℕ → ℕ) {T : ℕ}
    (hT : (T : ℤ) = panelPairTotal c P n out + zBias 256 n) {k : ℕ} (hk : k < n) :
    signedSlot 256 k T = panelSlotSum c P out k := by
  unfold panelPairTotal panelPairSum at hT
  have hp : ∀ p ∈ range P,
      (∑ i ∈ range 32, (scaledNodeWeight c P p i : ℤ) * pairsWide n (out p i)) =
        zPack 256 n fun j ↦ ∑ i ∈ range 32,
          (scaledNodeWeight c P p i : ℤ) * signedSlot 128 j (out p i) :=
    fun p _ ↦ panelSum_eq_zPack hn _ _ 32
  rw [sum_congr rfl hp, sum_zPack] at hT
  exact signedSlot_of_eq_zPack (by norm_num)
    (zFits_of_abs_le (g := 254) (by norm_num) fun j _ ↦ abs_panelSlotSum_le hS hS63 out j)
    hT hk

/-- **The slots of a total whose equation names the sums of the panels.** Let `panel p` be, for
`p < P`, the sum `panelPairSum c P n out p` of the wide pair rows of the nodes of panel `p`, and
let `T` be the sum of the `P` numbers `panel p` plus the bias of `n ≤ 1024` slots. Under the
bound of the weights of `totalSlot_eq_panelSlotSum`, the signed slot `k < n` of `T` is
`panelSlotSum c P out k`. `Forcing.totalSlot_eq_tabPairSum_of_panels` is the case `P = 40` with
the scale `1`. -/
theorem totalSlot_eq_panelSlotSum_of_panels {c : ℕ → ℕ} {P S n : ℕ} (hn : n ≤ 1024)
    (hS : ∑ p ∈ range P, ∑ i ∈ range 32, scaledNodeWeight c P p i ≤ S * 2 ^ 64)
    (hS63 : S ≤ 2 ^ 63) (out : ℕ → ℕ → ℕ) (panel : ℕ → ℤ)
    (hpanel : ∀ p < P, panel p = panelPairSum c P n out p) {T : ℕ}
    (hT : (T : ℤ) = (∑ p ∈ range P, panel p) + zBias 256 n) {k : ℕ} (hk : k < n) :
    signedSlot 256 k T = panelSlotSum c P out k := by
  have h : ∑ p ∈ range P, panel p = ∑ p ∈ range P, panelPairSum c P n out p :=
    sum_congr rfl fun p hp ↦ hpanel p (Finset.mem_range.mp hp)
  rw [h] at hT
  exact totalSlot_eq_panelSlotSum hn hS hS63 out hT hk

/-- **The value of a pair of fields read from a total.** Let the signed slots `k < n` of `T` be
the weighted pair sums `panelSlotSum c P out k`, as `totalSlot_eq_panelSlotSum` gives for a
total, and let the outputs have room for `m` fields, `m (m + 1) ≤ n`. Then for `a ≤ b < m` the
value of the pair `(a, b)` is `R / 2 ^ 168 + (π / 2) S / 2 ^ 176` for the two slots
`R = signedSlot 256 (2 q) T` and `S = signedSlot 256 (2 q + 1) T` of the total,
`q = pairIdx m a b`. -/
theorem panelGramValue_eq_of_totalSlot {c : ℕ → ℕ} {P m n : ℕ} (hmn : m * (m + 1) ≤ n)
    {out : ℕ → ℕ → ℕ} {T : ℕ} (hslot : ∀ k < n, signedSlot 256 k T = panelSlotSum c P out k)
    {a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    panelGramValue c P m out a b =
      (signedSlot 256 (2 * pairIdx m a b) T : ℝ) / 2 ^ 168 +
        π / 2 * (signedSlot 256 (2 * pairIdx m a b + 1) T : ℝ) / 2 ^ 176 := by
  have h := two_mul_pairIdx_add_one_lt hab hb
  unfold panelGramValue
  rw [hslot (2 * pairIdx m a b) (by omega), hslot (2 * pairIdx m a b + 1) (by omega)]

/-- **The value of a pair is a rational slot of the total when its second slot vanishes.**
Under the hypotheses of `panelGramValue_eq_of_totalSlot`, if the slot `2 q + 1` of `T`, the part
that multiplies `π / 2`, is `0`, then the value of the pair `(a, b)` is the signed slot `2 q` of
`T` over `2 ^ 168`, `q = pairIdx m a b`. -/
theorem panelGramValue_eq_totalSlot_div {c : ℕ → ℕ} {P m n : ℕ} (hmn : m * (m + 1) ≤ n)
    {out : ℕ → ℕ → ℕ} {T : ℕ} (hslot : ∀ k < n, signedSlot 256 k T = panelSlotSum c P out k)
    {a b : ℕ} (hab : a ≤ b) (hb : b < m)
    (hpi : signedSlot 256 (2 * pairIdx m a b + 1) T = 0) :
    panelGramValue c P m out a b = (signedSlot 256 (2 * pairIdx m a b) T : ℝ) / 2 ^ 168 := by
  rw [panelGramValue_eq_of_totalSlot hmn hslot hab hb, hpi, Int.cast_zero, mul_zero, zero_div,
    add_zero]

end NavierStokes.Nonuniqueness.Exact.BallRule
