/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramRemainder
public import NavierStokes.Nonuniqueness.Ball.QGram.VelCrossAssembly

/-!
# The Gram entries of the fields `Q ψ` from the pair slots of the node kernel

## Motivation

A Gram entry `∫_Ω ⟪Q ψ, Q ψ'⟫` behind (4.84) of Hou, Wang and Yang (arXiv:2509.25116v3,
Section 4.5.1, p. 43) is `2π ∫₀³² f` for a smooth radial function `f`, and the rule with `40`
panels reaches it from the angular pairing at `1280` nodes (`Forcing/GramRemainder.lean`). The
kernel of the forcing rows gives at a node two integers for each pair of fields, and a node
family keeps only their sums over the nodes with integer weights. How far is the entry from the
number read from these sums, in terms of the two errors of a node?

## The idea

At a node the value `K = R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the two slots of the pair `(a, b)`
is near `2π X`, with `X` the angular pairing, and the error has the Cauchy-Schwarz form
`rE + √6 ρ (√(K_aa + rE) + √(K_bb + rE)) + 6 ρ²` in the diagonal values of the same output. So
`4π · r² K / (8 π²)` is a node value of the radial integrand `r² X`. Level 8 has two statements
about the node values `r² K / (8 π²)`, for its kernel with `K` near `8 π² X`. Their rule value is
the sum of the slots with the integer node weights, up to the rounding of the weights. The
weighted sum of node errors of the form above is bounded by Cauchy-Schwarz over the nodes. Both
sums are linear in a common factor, so they are used with the factor `4π`, and the powers of `π`
cancel:

`|∫_Ω ⟪Q ψ, Q ψ'⟫ - G_ab| ≤
  (rE + 6 ρ²) S + √6 ρ √S (√(G_aa + δ + rE S) + √(G_bb + δ + rE S)) + δ + 2π A A' c`.

Here `G_ab = R_ab / 2 ^ 168 + (π / 2) P_ab / 2 ^ 176` for the sums `R_ab`, `P_ab` of the two
slots over the nodes, `S = 10923 + 1280 / 2 ^ 65` is above the sum of the weights of the rule,
`δ = 1280 · 2 ^ 24 / 2 ^ 65` is the rounding of the weights, and `A A' c` is the remainder of the
rule. The right side is a function of the two diagonal numbers `G_aa`, `G_bb`.

## Main results

* `tabGramValue n out a b`, `tabGramError rE ρ Va Vb`: the number `G_ab` and the error without
  the remainder of the rule.
* `GramBudgets.abs_integral_ball_sub_tabRule_le` (scope: all expansions with budgets for `40`
  panels, all pairs of combinations with rates within `R`, all families of outputs and all
  slots with the node hypotheses): the entry against `8 π²` times the rule value of level 8's
  node values, with the rule values of the diagonal pairs in the error.
* `abs_rule_sub_tabGramValue_le` (scope: all families of outputs, all slots): `8 π²` times the
  rule value is within `δ` of `tabGramValue`.
* `GramBudgets.abs_integral_ball_sub_tabGramValue_le` (same scope as the first): the entry is
  within `tabGramError rE ρ G_aa G_bb + 2π A A' c` of `tabGramValue n out a b`.
* `tabGramError_mono`, `tabGramError_le_of_sq_le` (scope: all real arguments): the error is
  monotone, and it has a bound without square roots.
* `tabGramValue_eq_of_pi_sum_eq_zero`: the value is its rational part when the sum of the second
  slot is `0`.

## Relations

The rule is `GramBudgets.abs_integral_ball_sub_le` (`Forcing/GramRemainder.lean`). `tabY`,
`tabPairSum`, `tab_value_sub_le` and `tab_errSum_le` are level 8's
(`NavierStokes/Nonuniqueness/Ball/QGram/TableRule.lean`), `tabPairValue` is of `TableNodeCS.lean`
and `ballQuadratureValue_const_mul` of `VelCrossAssembly.lean`. The node hypothesis is the
conclusion of `nodeOut_cs` (`Forcing/RowError.lean`) for a kernel whose target is `2π` times the
angular pairing. Level 8 does the same steps for the diagonal pairs of its own kernel in
`EvenTableAssembly.lean` and `EvenTableGram.lean`, with `8 π²` in the place of `2π`.
`tabGramValue` is the right side of `sum_gramNodeWeight_mul_tabPairValue`
(`Forcing/RuleTotals.lean`) with the division carried out. `Forcing/EvenQRule.lean` applies the
last theorem to the retained even eigenfunctions of the November data.

## What stays open

The statement of the kernel at the nodes is a hypothesis, and so are the budgets of the
expansion. The rounding `δ` of the integer weights does not depend on the node errors: a
smaller `δ` needs weights on a finer grid than level 8's `2 ^ (-64)`.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.5.1, p. 43.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset
open PDE.Fluid.Stokes.Ball
open NavierStokes.Nonuniqueness.Ball (BasisParameters basisRadialRate combinationFrame
  gramAmplitude radialRule ballQuadratureValue ballQuadratureValue_const_mul tabPairValue tabY
  tabPairSum pairIdx tab_value_sub_le tab_errSum_le)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The value and the error of a pair -/

/-- **The value of the pair `(a, b)` of `n` fields** from the outputs `out p i` of a kernel at
the nodes of the rule with `40` panels: `R / 2 ^ 168 + (π / 2) P / 2 ^ 176`, where `R` and `P`
are the sums over all nodes of the two slots of the pair with the integer node weights. A slot
is on the grid `2 ^ (-104)` or `2 ^ (-112)` and a weight on the grid `2 ^ (-64)`. -/
def tabGramValue (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) : ℝ :=
  ((tabPairSum out (2 * pairIdx n a b) : ℤ) : ℝ) / 2 ^ 168 +
    π / 2 * ((tabPairSum out (2 * pairIdx n a b + 1) : ℤ) : ℝ) / 2 ^ 176

/-- **The error of a pair** as a function of the rounding `RE` of the pairings at a node, the
pointwise error `ρ` of the rows and the values `Va`, `Vb` of the two diagonal pairs:
`(RE + 6 ρ²) S + √6 ρ √S (√(Va + δ + RE S) + √(Vb + δ + RE S)) + δ`, with
`S = 10923 + 1280 / 2 ^ 65` and `δ = 1280 · 2 ^ 24 / 2 ^ 65`. The remainder of the rule is not
part of it. -/
def tabGramError (RE ρ Va Vb : ℝ) : ℝ :=
  (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) +
    √6 * ρ * √(10923 + 1280 / 2 ^ 65) *
      (√(Va + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) +
        √(Vb + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65))) +
    1280 * 2 ^ 24 / 2 ^ 65

/-- When the sum of the second slot of a pair over the nodes is `0`, the value of the pair is
its rational part `R / 2 ^ 168`. -/
theorem tabGramValue_eq_of_pi_sum_eq_zero {n : ℕ} {out : ℕ → ℕ → ℕ} {a b : ℕ}
    (h : tabPairSum out (2 * pairIdx n a b + 1) = 0) :
    tabGramValue n out a b = ((tabPairSum out (2 * pairIdx n a b) : ℤ) : ℝ) / 2 ^ 168 := by
  simp only [tabGramValue, h, Int.cast_zero, mul_zero, zero_div, add_zero]

/-! ### The factors of `π` -/

/-- Rescaling a node error for a kernel whose pair values are `2π` times the angular pairing:
`|K - 2π X| ≤ E` gives `|r² X - 4π (r² K / (8 π²))| ≤ 4π (r² E / (8 π²))`. The numbers
`r² K / (8 π²)` are the node values of level 8's rule sums. -/
theorem abs_sq_mul_sub_four_pi_mul_le {r X K E : ℝ} (h : |K - 2 * π * X| ≤ E) :
    |r ^ 2 * X - 4 * π * (r ^ 2 * K / (8 * π ^ 2))| ≤ 4 * π * (r ^ 2 * E / (8 * π ^ 2)) := by
  have hπ : (0 : ℝ) < π := pi_pos
  have hid : r ^ 2 * X - 4 * π * (r ^ 2 * K / (8 * π ^ 2)) =
      -(r ^ 2 / (2 * π)) * (K - 2 * π * X) := by
    field
  have hE : r ^ 2 / (2 * π) * E = 4 * π * (r ^ 2 * E / (8 * π ^ 2)) := by
    field
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / (2 * π))]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq hE)

/-- A common factor of the node errors comes out of their weighted sum on the rule with `40`
panels. -/
theorem sum_abs_weight_const_mul (c : ℝ) (e : ℕ → Fin 32 → ℝ) :
    ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * (c * e p i) =
      c * ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- The factors `4π` of the node values and `8 π²` of the node errors cancel: from the bound of
the rule for node values `4π y` with errors `4π e`, and a bound `X / (8 π²)` of the weighted sum
`Es` of the errors `e`, the bound `X + 2π A` for `8 π²` times the rule value `V` of `y`. -/
theorem abs_sub_eight_pi_sq_mul_le {I V Es X A : ℝ}
    (h : |I - 2 * π * (4 * π * V)| ≤ 2 * π * (4 * π * Es + A)) (hE : Es ≤ X / (8 * π ^ 2)) :
    |I - 8 * π ^ 2 * V| ≤ X + 2 * π * A := by
  have hπ : (0 : ℝ) < π := pi_pos
  have e1 : 2 * π * (4 * π * V) = 8 * π ^ 2 * V := by ring
  have e2 : 2 * π * (4 * π * Es + A) = 8 * π ^ 2 * Es + 2 * π * A := by ring
  have e3 : 8 * π ^ 2 * (X / (8 * π ^ 2)) = X := by field
  rw [e1, e2] at h
  calc |I - 8 * π ^ 2 * V| ≤ 8 * π ^ 2 * Es + 2 * π * A := h
    _ ≤ 8 * π ^ 2 * (X / (8 * π ^ 2)) + 2 * π * A :=
        add_le_add (mul_le_mul_of_nonneg_left hE (by positivity)) le_rfl
    _ = X + 2 * π * A := by rw [e3]

/-- Level 8's bound of `2π` times a rule value against `(R + (π / 2) P / 2 ^ 8) / (4π 2 ^ 168)`,
multiplied by `4π`. -/
theorem abs_eight_pi_sq_mul_sub_le {V R P : ℝ}
    (h : |2 * π * V - (R + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168)| ≤
      1280 * 2 ^ 24 / (4 * π * 2 ^ 65)) :
    |8 * π ^ 2 * V - (R / 2 ^ 168 + π / 2 * P / 2 ^ 176)| ≤ 1280 * 2 ^ 24 / 2 ^ 65 := by
  have hπ : (0 : ℝ) < π := pi_pos
  have e1 : 8 * π ^ 2 * V - (R / 2 ^ 168 + π / 2 * P / 2 ^ 176) =
      4 * π * (2 * π * V - (R + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168)) := by
    field
  have e2 : 4 * π * (1280 * 2 ^ 24 / (4 * π * 2 ^ 65)) = 1280 * 2 ^ 24 / 2 ^ 65 := by
    field
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq e2)

/-! ### The rule value against the sums of the slots -/

/-- **The rule value of a pair against the sums of its slots.** For every family of outputs,
`8 π²` times the rule value of level 8's node values `r² K / (8 π²)` of the pair `(a, b)` is
within `1280 · 2 ^ 24 / 2 ^ 65` of `tabGramValue n out a b`: each of the `1280` integer node
weights is within `2 ^ (-65)` of the weight of the rule, and a pair value is at most `2 ^ 24`. -/
theorem abs_rule_sub_tabGramValue_le (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    |8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b) -
      tabGramValue n out a b| ≤ 1280 * 2 ^ 24 / 2 ^ 65 := by
  unfold tabGramValue
  exact abs_eight_pi_sq_mul_sub_le (tab_value_sub_le n out a b)

/-! ### Bounds of the error -/

/-- The bound of the entry in the rule values `xa`, `xb` of the diagonal pairs is at most the
error of the pair, when `xa ≤ Va + δ` and `xb ≤ Vb + δ`. -/
theorem le_tabGramError {RE ρ Va Vb xa xb : ℝ} (hρ : 0 ≤ ρ)
    (ha : xa ≤ Va + 1280 * 2 ^ 24 / 2 ^ 65) (hb : xb ≤ Vb + 1280 * 2 ^ 24 / 2 ^ 65) :
    (RE + 6 * ρ * ρ) * (10923 + 1280 / 2 ^ 65) + √6 * ρ * (√(10923 + 1280 / 2 ^ 65) *
        √(xa + RE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
        √(xb + RE * (10923 + 1280 / 2 ^ 65))) + 1280 * 2 ^ 24 / 2 ^ 65 ≤
      tabGramError RE ρ Va Vb := by
  have hsa : √(xa + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Va + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) :=
    Real.sqrt_le_sqrt (add_le_add ha le_rfl)
  have hsb : √(xb + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Vb + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) :=
    Real.sqrt_le_sqrt (add_le_add hb le_rfl)
  have hS : 0 ≤ √(10923 + 1280 / 2 ^ 65 : ℝ) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsa hS)
    (mul_le_mul_of_nonneg_left hsb hS)) (mul_nonneg (Real.sqrt_nonneg 6) hρ)
  unfold tabGramError
  refine (add_le_add (add_le_add le_rfl h) le_rfl).trans (le_of_eq ?_)
  ring

/-- The error of a pair is monotone in its four arguments, for `ρ ≥ 0`. -/
theorem tabGramError_mono {RE RE' ρ ρ' Va Va' Vb Vb' : ℝ} (hRE : RE ≤ RE') (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ ρ') (ha : Va ≤ Va') (hb : Vb ≤ Vb') :
    tabGramError RE ρ Va Vb ≤ tabGramError RE' ρ' Va' Vb' := by
  have hS : (0 : ℝ) ≤ 10923 + 1280 / 2 ^ 65 := by positivity
  have h1 : (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) ≤
      (RE' + 6 * ρ' ^ 2) * (10923 + 1280 / 2 ^ 65) :=
    mul_le_mul_of_nonneg_right (add_le_add hRE (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hρ0 hρ 2) (by norm_num))) hS
  have h2 : √6 * ρ * √(10923 + 1280 / 2 ^ 65) ≤ √6 * ρ' * √(10923 + 1280 / 2 ^ 65) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ (Real.sqrt_nonneg 6))
      (Real.sqrt_nonneg _)
  have h3 : √(Va + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) +
      √(Vb + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Va' + 1280 * 2 ^ 24 / 2 ^ 65 + RE' * (10923 + 1280 / 2 ^ 65)) +
        √(Vb' + 1280 * 2 ^ 24 / 2 ^ 65 + RE' * (10923 + 1280 / 2 ^ 65)) :=
    add_le_add
      (Real.sqrt_le_sqrt (add_le_add (add_le_add ha le_rfl)
        (mul_le_mul_of_nonneg_right hRE hS)))
      (Real.sqrt_le_sqrt (add_le_add (add_le_add hb le_rfl)
        (mul_le_mul_of_nonneg_right hRE hS)))
  have h4 : 0 ≤ √6 * ρ' * √(10923 + 1280 / 2 ^ 65) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg 6) (hρ0.trans hρ)) (Real.sqrt_nonneg _)
  unfold tabGramError
  exact add_le_add (add_le_add h1 (mul_le_mul h2 h3
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h4)) le_rfl

/-- **A bound of the error of a pair without square roots.** If `s ≥ 0` and `s²` is at least
`V + δ + RE S` for both diagonal values, then
`tabGramError RE ρ Va Vb ≤ (RE + 6 ρ²) S + 525 ρ s + δ`, by `√6 ≤ 5 / 2` and `√S ≤ 105`. -/
theorem tabGramError_le_of_sq_le {RE ρ Va Vb s : ℝ} (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ha : Va + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65) ≤ s ^ 2)
    (hb : Vb + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65) ≤ s ^ 2) :
    tabGramError RE ρ Va Vb ≤
      (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) + 525 * ρ * s + 1280 * 2 ^ 24 / 2 ^ 65 := by
  have h6 : √6 ≤ 5 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hS : √(10923 + 1280 / 2 ^ 65 : ℝ) ≤ 105 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsa : √(Va + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) ≤ s :=
    (Real.sqrt_le_left hs).mpr ha
  have hsb : √(Vb + 1280 * 2 ^ 24 / 2 ^ 65 + RE * (10923 + 1280 / 2 ^ 65)) ≤ s :=
    (Real.sqrt_le_left hs).mpr hb
  have h1 : √6 * ρ * √(10923 + 1280 / 2 ^ 65) ≤ 5 / 2 * ρ * 105 :=
    mul_le_mul (mul_le_mul_of_nonneg_right h6 hρ) hS (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) hρ)
  have h2 := mul_le_mul h1 (add_le_add hsa hsb)
    (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) hρ) (by norm_num))
  unfold tabGramError
  refine (add_le_add (add_le_add le_rfl h2) le_rfl).trans (le_of_eq ?_)
  ring

/-! ### The Gram entry -/

namespace GramBudgets

variable {M L : ℕ} {Q : Expansion M L} {R : ℝ} {qw : Fin M → ℝ} {K₁ K c : ℝ}
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **The Gram entry of two combinations against the rule value of the pair slots.** Let `Q`
have budgets for the rule with `40` panels, and let two combinations of Bessel fields have rates
that add up to at most `R` in every pair. Let `out p i` be numbers such that at every node the
value `K_ab` of the pair `(a, b)` of `n` fields is within
`RE + √6 (ρ √(K_aa + RE) + ρ √(K_bb + RE)) + 6 ρ²` of `2π` times the angular pairing of the two
combinations, with `K_aa + RE ≥ 0` and `K_bb + RE ≥ 0`. Then `∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫` is within

`(RE + 6 ρ²) S + √6 ρ √S (√(8 π² V_aa + RE S) + √(8 π² V_bb + RE S)) + 2π A A' c`

of `8 π² V_ab`, where `V` are the rule values of level 8's node values `tabY`,
`S = 10923 + 1280 / 2 ^ 65`, and `A`, `A'` are the amplitudes of the two combinations. -/
theorem abs_integral_ball_sub_tabRule_le (hQ : GramBudgets Q R qw K₁ K 40 c)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ s, BasisParameters (k s) (l s) (α s))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ t, BasisParameters (k' t) (l' t) (α' t)) (w' : κ → ℝ)
    (hR : ∀ s t, basisRadialRate 32 (l s) (α s) + basisRadialRate 32 (l' t) (α' t) ≤ R)
    (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE ρ : ℝ} (hRE : 0 ≤ RE) (hρ : 0 ≤ ρ)
    (hnode : ∀ p < 40, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b - 2 * π * Q.gramAngularPairing 32
          (combinationFrame k l α w) (combinationFrame k' l' α' w')
          (radialRule.panelNode 0 32 40 p i)| ≤
        RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
          ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ s, w s • besselBasis 32 (k s) (l s) (α s) x),
        Q.operator 32 x (∑ t, w' t • besselBasis 32 (k' t) (l' t) (α' t) x)⟫) -
        8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b)| ≤
      (RE + 6 * ρ * ρ) * (10923 + 1280 / 2 ^ 65) + √6 * ρ * (√(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) +
          RE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out b b) +
          RE * (10923 + 1280 / 2 ^ 65))) +
        2 * π * (gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have hy : ∀ p < 40, ∀ i : Fin 32,
      |Q.gramRadialFunction 32 (combinationFrame k l α w) (combinationFrame k' l' α' w')
          (radialRule.panelNode 0 32 40 p i) - 4 * π * tabY n out a b p i| ≤
        4 * π * (radialRule.panelNode 0 32 40 p i ^ 2 *
          (RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
            √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ) / (8 * π ^ 2)) := by
    intro p hp i
    have h := hnode p hp i
    rw [show RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
        ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ =
        RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
          √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ by ring] at h
    rw [Expansion.gramRadialFunction]
    unfold tabY
    exact abs_sq_mul_sub_four_pi_mul_le h
  have h := hQ.abs_integral_ball_sub_le (by norm_num) hPa w hPa' w' hR
    (fun p i ↦ 4 * π * tabY n out a b p i)
    (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 40 p i ^ 2 *
      (RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
        √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ) / (8 * π ^ 2))) hy
  rw [ballQuadratureValue_const_mul (4 * π) (tabY n out a b)] at h
  simp only [Nat.cast_ofNat] at h
  rw [sum_abs_weight_const_mul (4 * π)] at h
  exact abs_sub_eight_pi_sq_mul_le h (tab_errSum_le n out a b (c := √6 * ρ) (d := 6 * ρ * ρ)
    hRE (mul_nonneg (Real.sqrt_nonneg 6) hρ) (mul_nonneg (mul_nonneg (by norm_num) hρ) hρ)
    ha hb)

/-- **The Gram entry of two combinations from the sums of the pair slots.** Under the hypotheses
of `abs_integral_ball_sub_tabRule_le`,

`|∫_{B(0,32)} ⟪Q ψ, Q ψ'⟫ - G_ab| ≤ tabGramError RE ρ G_aa G_bb + 2π A A' c`,

with `G = tabGramValue n out` read from the sums of the slots over the nodes with the integer
weights. The error is a function of `RE`, `ρ`, the two diagonal numbers `G_aa`, `G_bb` and the
remainder `A A' c` of the rule. -/
theorem abs_integral_ball_sub_tabGramValue_le (hQ : GramBudgets Q R qw K₁ K 40 c)
    {k : ι → ModeKind} {l : ι → ℕ} {α : ι → ℝ} (hPa : ∀ s, BasisParameters (k s) (l s) (α s))
    (w : ι → ℝ) {k' : κ → ModeKind} {l' : κ → ℕ} {α' : κ → ℝ}
    (hPa' : ∀ t, BasisParameters (k' t) (l' t) (α' t)) (w' : κ → ℝ)
    (hR : ∀ s t, basisRadialRate 32 (l s) (α s) + basisRadialRate 32 (l' t) (α' t) ≤ R)
    (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE ρ : ℝ} (hRE : 0 ≤ RE) (hρ : 0 ≤ ρ)
    (hnode : ∀ p < 40, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b - 2 * π * Q.gramAngularPairing 32
          (combinationFrame k l α w) (combinationFrame k' l' α' w')
          (radialRule.panelNode 0 32 40 p i)| ≤
        RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
          ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) :
    |(∫ x in ball (0 : ℝ^3) 32,
      ⟪Q.operator 32 x (∑ s, w s • besselBasis 32 (k s) (l s) (α s) x),
        Q.operator 32 x (∑ t, w' t • besselBasis 32 (k' t) (l' t) (α' t) x)⟫) -
        tabGramValue n out a b| ≤
      tabGramError RE ρ (tabGramValue n out a a) (tabGramValue n out b b) +
        2 * π * (gramAmplitude k l α w * gramAmplitude k' l' α' w' * c) := by
  have h1 := hQ.abs_integral_ball_sub_tabRule_le hPa w hPa' w' hR n out a b hRE hρ hnode ha hb
  have h2 := abs_rule_sub_tabGramValue_le n out a b
  have h3 := le_tabGramError (RE := RE) hρ
    (sub_le_iff_le_add'.mp (abs_le.mp (abs_rule_sub_tabGramValue_le n out a a)).2)
    (sub_le_iff_le_add'.mp (abs_le.mp (abs_rule_sub_tabGramValue_le n out b b)).2)
  refine (abs_sub_le _ (8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b))
    _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  exact (add_right_comm _ _ _).le.trans (add_le_add h3 le_rfl)

end GramBudgets

end NavierStokes.Nonuniqueness.Exact.Forcing
