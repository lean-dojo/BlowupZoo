/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Forcing.GramTableRule
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallRule

/-!
# The radial rule for any axisymmetric pairing from the pair slots of a node kernel

## Motivation

`Forcing/GramTableRule.lean` reads a Gram entry `∫_Ω ⟪Q ψ, Q ψ'⟫` from the sums over the nodes of
the two slots of a pair in the output of the node kernel. The certificate of the residuals of the
inverse fields (Hou, Wang and Yang, arXiv:2509.25116v3, (4.77), p. 43) pairs other fields on the
ball: `Q ψ_a + P_a` for table fields `P_a`, with entries of size `10⁻⁸`. Which part of that
statement does not depend on the fields, and how small can its error be for small entries?

## The idea

All of it except two inputs. The rule of level 8 on `[0, 32]` needs a smooth radial function
`f r = r² ∫₀^π F(point r θ 0) sin θ dθ` of an axisymmetric integrand `F`, and bounds of its
derivatives of order `64` and `1`. The bookkeeping of the nodes needs, at every node, the value
of a pair of slots within the Cauchy-Schwarz error of `2π` times the angular integral. The steps
between are those of `GramBudgets.abs_integral_ball_sub_tabRule_le`: the node values
`4π r² K / (8 π²)`, the weighted sum of the node errors by Cauchy-Schwarz over the nodes, and
the rounding of the integer node weights.

The rounding of the weights is `1280 T / 2 ^ 65` when every value of the pair at a node is at
most `T` in absolute value: each of the `1280` integer weights is within `2 ^ (-65)` of the
weight of the rule. Level 8 takes `T = 2 ^ 24`, which holds for all slots. For the rows of small
differences a value is at most `6 A B` plus the rounding of the pairings, with `A`, `B` bounds of
the two rows, and the rounding of the weights becomes negligible.

## Main results

All for every axisymmetric integrable `F` on `B(0, 32)` with a smooth radial function and
derivative bounds `B`, `D` on `[0, 32]`, all families of node outputs and all slots (scope: all).

* `abs_integral_ball_sub_rule_le`: `|∫_Ω F - 2π V(y)| ≤ 2π (∑ₚ h ∑ᵢ |wᵢ| e p i + c)` for node
  values `y` within `e` of `f`.
* `abs_integral_ball_sub_tabRule_le_of_radial`: `∫_Ω F` against `8 π²` times the rule value of
  level 8's node values, under the node hypothesis.
* `abs_slotValue_rule_sub_le`, `abs_rule_sub_tabGramValue_le_of_bound`: the rule value against
  the sums of the slots, within `1280 T / 2 ^ 65` for slot values bounded by `T`.
* `tabGramErrorOf`, `tabGramError_eq_tabGramErrorOf`, `le_tabGramErrorOf`: the error of a pair
  with the rounding of the weights as a parameter.
* `abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`: `∫_Ω F` is within
  `tabGramErrorOf (1280 T / 2 ^ 65) RE ρ G_aa G_bb + 2π c` of `tabGramValue n out a b`.
* `abs_integral_ball_sub_tabGramValue_le_of_radial`: the case `T = 2 ^ 24`, with `tabGramError`.
* `abs_le_of_abs_sub_sinForm_le` (scope: all continuous triples of functions): a number within
  `rE` of the pairing of two triples bounded by `A`, `B` is at most `6 A B + rE`.

## Relations

`integral_ball_mem`, `ballQuadratureError`, `radialRule` and its two constants,
`mem_Icc_of_mem_panel`, `tabY`, `slotY`, `slotValue`, `tabPairSum`, `gramNodeWeight`,
`panelNode_eq`, `abs_gramNodeWeight_sub_le`, `abs_slotValue_le`, `tab_errSum_le`,
`ballQuadratureValue_const_mul`, `sinForm`, `abs_sinForm_le`, `sinForm_self_le` are level 8's
(`NavierStokes/Nonuniqueness/Ball/`), `panelNode_mem_Ioo` is of
`Profile/FiniteRank/IntermediateBallRule.lean`; `tabGramValue`, `tabGramError`,
`abs_sq_mul_sub_four_pi_mul_le`, `sum_abs_weight_const_mul`, `abs_sub_eight_pi_sq_mul_le` are of
`Forcing/GramTableRule.lean`. `GramBudgets.abs_integral_ball_sub_tabGramValue_le` there is the
case `F = ⟪Q ψ, Q ψ'⟫`, `c = A A' c_Q`, `T = 2 ^ 24`; level 8's `slot_value_sub_le` is
`abs_slotValue_rule_sub_le` at `T = 2 ^ 24`; level 8's `abs_integral_ball_evenTable_sub_le` is
the first statement for its 19 diagonal integrands with `B = 23·10¹²⁰`, `D = 3·10¹⁵`. These three
are not derived from the statements here: their modules are built and not edited.
`abs_pairValue_sub_sinForm_le` (`Forcing/RowError.lean`) gives the hypothesis of the last
statement at a node.

## What stays open

For `F = ⟪Q ψ_a + P_a, Q ψ_b + P_b⟫` the radial function, its smoothness and the two derivative
bounds are not proved here. They are the sum of `Expansion.iteratedDerivBoundOn_gramRadialFunction`
(the part `Q ψ_a · Q ψ_b`), of level 8's bounds of table factors along the radius for a variable
table, and of their Leibniz convolution.

## References

* T. Y. Hou, Y. Wang and C. Yang, *Nonuniqueness of Leray–Hopf solutions to the unforced
  incompressible 3D Navier–Stokes Equation*,
  [arXiv:2509.25116v3](https://arxiv.org/abs/2509.25116v3): Section 4.5.1, p. 43.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real Finset CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (radialRule radialRule_valid radialRule_slopeMass_le
  radialRule_nodalSquareIntegral_le ballQuadratureValue ballQuadratureError
  ballQuadratureValue_const_mul integral_ball_mem mem_Icc_of_mem_panel tabPairValue tabY
  tab_errSum_le slotValue slotY tabPairSum gramNodeWeight panelNode_eq
  abs_gramNodeWeight_sub_le abs_slotValue_le pairIdx sinForm abs_sinForm_le sinForm_self_le)
open NavierStokes.Nonuniqueness.FiniteRank (panelNode_mem_Ioo)
open scoped ContDiff

namespace NavierStokes.Nonuniqueness.Exact.Forcing

/-! ### The rule for an axisymmetric integrand -/

/-- **The rule on the ball for an axisymmetric integrand with derivative bounds.** Let `F` be
integrable on `B(0, 32)` and invariant under the rotations about the axis, with a smooth radial
function `f r = r² ∫₀^π F(point r θ 0) sin θ dθ` whose derivatives of order `64` and `1` are at
most `B` and `D` on `[0, 32]`, and let `c` bound the remainder constant of the rule with `40`
panels of `32` nodes for `B`, `D`. For node values `y` within `e` of `f` at the nodes,

`|∫_{B(0,32)} F - 2π V(y)| ≤ 2π (∑ₚ h ∑ᵢ |wᵢ| e p i + c)`,

with the rule value `V` and `h = 32 / 40 / 2`. -/
theorem abs_integral_ball_sub_rule_le {F : ℝ^3 → ℝ} (hrot : IsInvariantUnderAxisRotation F)
    (hF : IntegrableOn F (ball (0 : ℝ^3) 32)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    (y e : ℕ → Fin 32 → ℝ)
    (hy : ∀ p < 40, ∀ i, |f (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - 2 * π * ballQuadratureValue radialRule 32 40 y| ≤
      2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + c) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, by norm_num⟩)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD 0 ⟨le_rfl, by norm_num⟩)
  have hmem := integral_ball_mem radialRule radialRule_valid (P := 40) (by norm_num)
    (by norm_num : (0 : ℝ) < 32) hrot hF hf hfF (fun _ ↦ B) (fun _ ↦ D)
    (fun p hp x hx ↦ hB x (mem_Icc_of_mem_panel hp hx))
    (fun p hp x hx ↦ hD x (mem_Icc_of_mem_panel hp hx)) y e hy
  have hE : ballQuadratureError radialRule 32 40 (fun _ ↦ B) (fun _ ↦ D) e ≤
      ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i + c := by
    unfold ballQuadratureError
    simp only [Nat.cast_ofNat]
    rw [sum_add_distrib]
    refine add_le_add le_rfl ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    have hs : (radialRule.slopeMass : ℝ) ≤ 1 / 10 ^ 29 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_slopeMass_le
      push_cast at h
      exact h
    have hn : (radialRule.nodalSquareIntegral : ℝ) ≤ 17 / 10 ^ 20 := by
      have h := (Rat.cast_le (K := ℝ)).mpr radialRule_nodalSquareIntegral_le
      push_cast at h
      exact h
    refine le_trans ?_ hc
    push_cast
    gcongr
  have herr := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ 2 * π)
  obtain ⟨h1, h2⟩ := hmem
  rw [mul_sub] at h1
  rw [mul_add] at h2
  have h1' := le_trans (sub_le_sub le_rfl herr) h1
  have h2' := le_trans h2 (add_le_add le_rfl herr)
  rw [abs_le]
  constructor <;> linarith

/-- **The integral of an axisymmetric integrand against the rule value of the pair slots.**
Under the hypotheses of `abs_integral_ball_sub_rule_le`, let `out p i` be numbers such that at
every node the value `K_ab` of the pair `(a, b)` of `n` fields is within
`RE + √6 (ρ √(K_aa + RE) + ρ √(K_bb + RE)) + 6 ρ²` of `2π` times the angular integral of `F`
at the node, with `K_aa + RE ≥ 0` and `K_bb + RE ≥ 0`. Then `∫_{B(0,32)} F` is within

`(RE + 6 ρ²) S + √6 ρ √S (√(8 π² V_aa + RE S) + √(8 π² V_bb + RE S)) + 2π c`

of `8 π² V_ab`, where `V` are the rule values of level 8's node values `tabY` and
`S = 10923 + 1280 / 2 ^ 65`. -/
theorem abs_integral_ball_sub_tabRule_le_of_radial {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE ρ : ℝ} (hRE : 0 ≤ RE) (hρ : 0 ≤ ρ)
    (hnode : ∀ p < 40, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b -
          2 * π * ∫ θ in (0 : ℝ)..π, F (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ| ≤
        RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
          ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) -
        8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b)| ≤
      (RE + 6 * ρ * ρ) * (10923 + 1280 / 2 ^ 65) + √6 * ρ * (√(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) +
          RE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out b b) +
          RE * (10923 + 1280 / 2 ^ 65))) + 2 * π * c := by
  have hy : ∀ p < 40, ∀ i : Fin 32,
      |f (radialRule.panelNode 0 32 40 p i) - 4 * π * tabY n out a b p i| ≤
        4 * π * (radialRule.panelNode 0 32 40 p i ^ 2 *
          (RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
            √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ) / (8 * π ^ 2)) := by
    intro p hp i
    have h := hnode p hp i
    rw [show RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
        ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ =
        RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
          √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ by ring] at h
    rw [← hfF _ (panelNode_mem_Ioo hp i)]
    unfold tabY
    exact abs_sq_mul_sub_four_pi_mul_le h
  have h := abs_integral_ball_sub_rule_le hrot hF hf hfF hB hD hc
    (fun p i ↦ 4 * π * tabY n out a b p i)
    (fun p i ↦ 4 * π * (radialRule.panelNode 0 32 40 p i ^ 2 *
      (RE + √6 * ρ * (√(tabPairValue n (out p i) a a + RE) +
        √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ) / (8 * π ^ 2))) hy
  rw [ballQuadratureValue_const_mul (4 * π) (tabY n out a b)] at h
  rw [sum_abs_weight_const_mul (4 * π)] at h
  exact abs_sub_eight_pi_sq_mul_le h (tab_errSum_le n out a b (c := √6 * ρ) (d := 6 * ρ * ρ)
    hRE (mul_nonneg (Real.sqrt_nonneg 6) hρ) (mul_nonneg (mul_nonneg (by norm_num) hρ) hρ)
    ha hb)

/-! ### The rounding of the node weights from a bound of the slot values -/

/-- **The value of the rule of a pair of slots, from a bound of the slot values.** If the value
`slotValue (out p i) k` of the slots `k`, `k + 1` is at most `T` in absolute value at all nodes,
then `2π` times the rule value of the node values `slotY out k` is within
`1280 T / (4π 2 ^ 65)` of the number read from the two weighted slot sums: each of the `1280`
integer node weights is within `2 ^ (-65)` of the weight of the rule. Level 8's
`slot_value_sub_le` is the case `T = 2 ^ 24`, which holds for all outputs. -/
theorem abs_slotValue_rule_sub_le (out : ℕ → ℕ → ℕ) (k : ℕ) {T : ℝ}
    (hT : ∀ p < 40, ∀ i < 32, |slotValue (out p i) k| ≤ T) :
    |2 * π * ballQuadratureValue radialRule 32 40 (slotY out k) -
      (((tabPairSum out k : ℤ) : ℝ) + π / 2 * (tabPairSum out (k + 1) : ℤ) / 2 ^ 8) /
        (4 * π * 2 ^ 168)| ≤ 1280 * T / (4 * π * 2 ^ 65) := by
  have hπ := pi_pos
  set K : ℕ → ℕ → ℝ := fun p i ↦ slotValue (out p i) k with hKdef
  have hBQV : 2 * π * ballQuadratureValue radialRule 32 40 (slotY out k) =
      ∑ p ∈ range 40, ∑ i : Fin 32, 32 / 40 / 2 * (radialRule.weight i : ℝ) *
        radialRule.panelNode 0 32 40 p i ^ 2 * K p i / (4 * π) := by
    unfold ballQuadratureValue slotY
    rw [mul_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hKdef]
    field_simp
    ring
  have hC : (((tabPairSum out k : ℤ) : ℝ) + π / 2 * (tabPairSum out (k + 1) : ℤ) / 2 ^ 8) /
      (4 * π * 2 ^ 168) = ∑ p ∈ range 40, ∑ i : Fin 32,
        (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π) := by
    unfold tabPairSum
    push_cast
    have e1 : ∀ p, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π) =
        ∑ i ∈ range 32, ((gramNodeWeight p i : ℝ) * (signedSlot 128 k (out p i) : ℝ) +
          π / 2 * ((gramNodeWeight p i : ℝ) * (signedSlot 128 (k + 1) (out p i) : ℝ)) /
            2 ^ 8) / (4 * π * 2 ^ 168) := by
      intro p
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i /
        (4 * π)) 32]
      refine sum_congr rfl fun i _ ↦ ?_
      simp only [hKdef]
      unfold slotValue
      field_simp
    rw [sum_congr rfl fun p _ ↦ e1 p]
    simp only [← sum_div, sum_add_distrib, ← mul_sum]
  rw [hBQV, hC, ← sum_sub_distrib]
  have hpt : ∀ p ∈ range 40, ∀ i : Fin 32,
      |32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
          K p i / (4 * π) - (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π)| ≤
        T / (4 * π * 2 ^ 65) := by
    intro p hp i
    have h1 : |32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
        (gramNodeWeight p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
      rw [abs_sub_comm, panelNode_eq p (mem_range.mp hp) i]
      exact abs_gramNodeWeight_sub_le p i i.isLt
    have h2 : |K p i| ≤ T := hT p (mem_range.mp hp) i i.isLt
    have hid : 32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
        K p i / (4 * π) - (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π) =
        (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
          (gramNodeWeight p i : ℝ) / 2 ^ 64) * K p i / (4 * π) := by ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    refine (div_le_div_of_nonneg_right h3 (by positivity)).trans (le_of_eq ?_)
    ring
  calc |∑ p ∈ range 40, (∑ i : Fin 32, 32 / 40 / 2 * (radialRule.weight i : ℝ) *
        radialRule.panelNode 0 32 40 p i ^ 2 * K p i / (4 * π) -
        ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π))|
      ≤ ∑ p ∈ range 40, ∑ i : Fin 32, T / (4 * π * 2 ^ 65) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hpt p hp i)
    _ = 1280 * T / (4 * π * 2 ^ 65) := by
        simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- A bound of `2π` times a rule value against `(R + (π / 2) P / 2 ^ 8) / (4π 2 ^ 168)`,
multiplied by `4π`, for any numerator `1280 T`. -/
theorem abs_eight_pi_sq_mul_sub_le_of_bound {V R P T : ℝ}
    (h : |2 * π * V - (R + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168)| ≤
      1280 * T / (4 * π * 2 ^ 65)) :
    |8 * π ^ 2 * V - (R / 2 ^ 168 + π / 2 * P / 2 ^ 176)| ≤ 1280 * T / 2 ^ 65 := by
  have hπ : (0 : ℝ) < π := pi_pos
  have e1 : 8 * π ^ 2 * V - (R / 2 ^ 168 + π / 2 * P / 2 ^ 176) =
      4 * π * (2 * π * V - (R + π / 2 * P / 2 ^ 8) / (4 * π * 2 ^ 168)) := by
    field
  have e2 : 4 * π * (1280 * T / (4 * π * 2 ^ 65)) = 1280 * T / 2 ^ 65 := by
    field
  rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq e2)

/-- **The rule value of a pair against the sums of its slots, from a bound of the pair
values.** If the value of the pair `(a, b)` is at most `T` in absolute value at all nodes, then
`8 π²` times the rule value of level 8's node values is within `1280 T / 2 ^ 65` of
`tabGramValue n out a b`. -/
theorem abs_rule_sub_tabGramValue_le_of_bound (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {T : ℝ}
    (hT : ∀ p < 40, ∀ i < 32, |tabPairValue n (out p i) a b| ≤ T) :
    |8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b) -
      tabGramValue n out a b| ≤ 1280 * T / 2 ^ 65 := by
  unfold tabGramValue
  exact abs_eight_pi_sq_mul_sub_le_of_bound
    (abs_slotValue_rule_sub_le out (2 * pairIdx n a b) hT)

/-- **The error of a pair with the rounding `δ` of the node weights as a parameter**:
`(RE + 6 ρ²) S + √6 ρ √S (√(Va + δ + RE S) + √(Vb + δ + RE S)) + δ`, with
`S = 10923 + 1280 / 2 ^ 65`. The remainder of the rule is not part of it. -/
def tabGramErrorOf (δ RE ρ Va Vb : ℝ) : ℝ :=
  (RE + 6 * ρ ^ 2) * (10923 + 1280 / 2 ^ 65) +
    √6 * ρ * √(10923 + 1280 / 2 ^ 65) *
      (√(Va + δ + RE * (10923 + 1280 / 2 ^ 65)) +
        √(Vb + δ + RE * (10923 + 1280 / 2 ^ 65))) +
    δ

/-- `tabGramError` is `tabGramErrorOf` at the rounding `1280 · 2 ^ 24 / 2 ^ 65` of level 8. -/
theorem tabGramError_eq_tabGramErrorOf (RE ρ Va Vb : ℝ) :
    tabGramError RE ρ Va Vb = tabGramErrorOf (1280 * 2 ^ 24 / 2 ^ 65) RE ρ Va Vb := rfl

/-- The bound of the entry in the rule values `xa`, `xb` of the diagonal pairs is at most the
error of the pair, when `xa ≤ Va + δ` and `xb ≤ Vb + δ`. -/
theorem le_tabGramErrorOf {δ RE ρ Va Vb xa xb : ℝ} (hρ : 0 ≤ ρ) (ha : xa ≤ Va + δ)
    (hb : xb ≤ Vb + δ) :
    (RE + 6 * ρ * ρ) * (10923 + 1280 / 2 ^ 65) + √6 * ρ * (√(10923 + 1280 / 2 ^ 65) *
        √(xa + RE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
        √(xb + RE * (10923 + 1280 / 2 ^ 65))) + δ ≤ tabGramErrorOf δ RE ρ Va Vb := by
  have hsa : √(xa + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Va + δ + RE * (10923 + 1280 / 2 ^ 65)) :=
    Real.sqrt_le_sqrt (add_le_add ha le_rfl)
  have hsb : √(xb + RE * (10923 + 1280 / 2 ^ 65)) ≤
      √(Vb + δ + RE * (10923 + 1280 / 2 ^ 65)) :=
    Real.sqrt_le_sqrt (add_le_add hb le_rfl)
  have hS : 0 ≤ √(10923 + 1280 / 2 ^ 65 : ℝ) := Real.sqrt_nonneg _
  have h := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hsa hS)
    (mul_le_mul_of_nonneg_left hsb hS)) (mul_nonneg (Real.sqrt_nonneg 6) hρ)
  unfold tabGramErrorOf
  refine (add_le_add (add_le_add le_rfl h) le_rfl).trans (le_of_eq ?_)
  ring

/-! ### The integral from the sums of the pair slots -/

/-- **The integral of an axisymmetric integrand from the sums of the pair slots, with a bound
of the pair values.** Under the hypotheses of `abs_integral_ball_sub_tabRule_le_of_radial`, let
the values of the pairs `(a, b)`, `(a, a)`, `(b, b)` be at most `T` in absolute value at all
nodes. Then

`|∫_{B(0,32)} F - G_ab| ≤ tabGramErrorOf (1280 T / 2 ^ 65) RE ρ G_aa G_bb + 2π c`,

with `G = tabGramValue n out` read from the sums of the slots over the nodes with the integer
weights. With `F = ⟪Q ψ_a + P_a, Q ψ_b + P_b⟫` and the node kernel with the rows of `-P_a` as
tables, `G_ab` is the entry of the Gram matrix that (4.77) needs on the ball. -/
theorem abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE ρ : ℝ} (hRE : 0 ≤ RE) (hρ : 0 ≤ ρ)
    (hnode : ∀ p < 40, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b -
          2 * π * ∫ θ in (0 : ℝ)..π, F (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ| ≤
        RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
          ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) {T : ℝ}
    (hTab : ∀ p < 40, ∀ i < 32, |tabPairValue n (out p i) a b| ≤ T)
    (hTa : ∀ p < 40, ∀ i < 32, |tabPairValue n (out p i) a a| ≤ T)
    (hTb : ∀ p < 40, ∀ i < 32, |tabPairValue n (out p i) b b| ≤ T) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - tabGramValue n out a b| ≤
      tabGramErrorOf (1280 * T / 2 ^ 65) RE ρ (tabGramValue n out a a) (tabGramValue n out b b) +
        2 * π * c := by
  have h1 := abs_integral_ball_sub_tabRule_le_of_radial hrot hF hf hfF hB hD hc n out a b hRE hρ
    hnode ha hb
  have h2 := abs_rule_sub_tabGramValue_le_of_bound n out a b hTab
  have h3 := le_tabGramErrorOf (RE := RE) hρ
    (sub_le_iff_le_add'.mp (abs_le.mp (abs_rule_sub_tabGramValue_le_of_bound n out a a hTa)).2)
    (sub_le_iff_le_add'.mp (abs_le.mp (abs_rule_sub_tabGramValue_le_of_bound n out b b hTb)).2)
  refine (abs_sub_le _ (8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a b))
    _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  exact (add_right_comm _ _ _).le.trans (add_le_add h3 le_rfl)

/-- **The integral of an axisymmetric integrand from the sums of the pair slots.** The statement
of `abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound` with the bound `2 ^ 24` that every
pair value has, and `tabGramError`. -/
theorem abs_integral_ball_sub_tabGramValue_le_of_radial {F : ℝ^3 → ℝ}
    (hrot : IsInvariantUnderAxisRotation F) (hF : IntegrableOn F (ball (0 : ℝ^3) 32))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfF : ∀ r ∈ Ioo (0 : ℝ) 32, r ^ 2 * ∫ θ in (0 : ℝ)..π, F (point r θ 0) * sin θ = f r)
    {B D c : ℝ} (hB : ∀ x ∈ Icc (0 : ℝ) 32, |iteratedDeriv 64 f x| ≤ B)
    (hD : ∀ x ∈ Icc (0 : ℝ) 32, |deriv f x| ≤ D)
    (hc : 40 * ((32 / 40 / 2 : ℝ) ^ 2 * D * (1 / 10 ^ 29) +
      (32 / 40 / 2 : ℝ) ^ (2 * 32 + 1) * (B / ((2 * 32).factorial : ℝ) * (17 / 10 ^ 20))) ≤ c)
    (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE ρ : ℝ} (hRE : 0 ≤ RE) (hρ : 0 ≤ ρ)
    (hnode : ∀ p < 40, ∀ i : Fin 32,
      |tabPairValue n (out p i) a b -
          2 * π * ∫ θ in (0 : ℝ)..π, F (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ| ≤
        RE + √6 * (ρ * √(tabPairValue n (out p i) a a + RE) +
          ρ * √(tabPairValue n (out p i) b b + RE)) + 6 * ρ * ρ)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) :
    |(∫ x in ball (0 : ℝ^3) 32, F x) - tabGramValue n out a b| ≤
      tabGramError RE ρ (tabGramValue n out a a) (tabGramValue n out b b) + 2 * π * c :=
  abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound hrot hF hf hfF hB hD hc n out a b hRE
    hρ hnode ha hb (T := 2 ^ 24)
    (fun p _ i _ ↦ abs_slotValue_le (out p i) (2 * pairIdx n a b))
    (fun p _ i _ ↦ abs_slotValue_le (out p i) (2 * pairIdx n a a))
    (fun p _ i _ ↦ abs_slotValue_le (out p i) (2 * pairIdx n b b))

/-! ### A bound of the pair values -/

/-- **A number near a pairing is small when the two triples are small.** If `K` is within `rE`
of the pairing `sinForm Wa Wb = ∫₀^π ∑ᵢ Wa_i Wb_i sin θ` of two continuous triples of functions
bounded by `A` and `B` on `[0, π]`, then `|K| ≤ 6 A B + rE`. With `K` a pair value of the node
kernel, `rE` the rounding of the pairings (`abs_pairValue_sub_sinForm_le`) and `A`, `B` bounds
of the fields of the two rows, this is the bound `T` of
`abs_integral_ball_sub_tabGramValue_le_of_radial_of_bound`. -/
theorem abs_le_of_abs_sub_sinForm_le {Wa Wb : Fin 3 → ℝ → ℝ} (hWa : ∀ i, Continuous (Wa i))
    (hWb : ∀ i, Continuous (Wb i)) {A B rE K : ℝ}
    (hA : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wa i θ| ≤ A) (hB : ∀ i, ∀ θ ∈ Set.Icc 0 π, |Wb i θ| ≤ B)
    (hK : |K - sinForm Wa Wb| ≤ rE) : |K| ≤ 6 * A * B + rE := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0 0 ⟨le_rfl, pi_pos.le⟩)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 0 ⟨le_rfl, pi_pos.le⟩)
  have hsa : √(sinForm Wa Wa) ≤ √6 * A :=
    (Real.sqrt_le_sqrt (sinForm_self_le hWa hA)).trans
      (le_of_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hA0]))
  have hsb : √(sinForm Wb Wb) ≤ √6 * B :=
    (Real.sqrt_le_sqrt (sinForm_self_le hWb hB)).trans
      (le_of_eq (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hB0]))
  have h6 : √6 * √6 = (6 : ℝ) := Real.mul_self_sqrt (by norm_num)
  have h2 : |sinForm Wa Wb| ≤ 6 * A * B :=
    calc |sinForm Wa Wb| ≤ √(sinForm Wa Wa) * √(sinForm Wb Wb) := abs_sinForm_le hWa hWb
      _ ≤ √6 * A * (√6 * B) :=
          mul_le_mul hsa hsb (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg 6) hA0)
      _ = 6 * A * B := by linear_combination A * B * h6
  have h3 := abs_sub_abs_le_abs_sub K (sinForm Wa Wb)
  linarith

end NavierStokes.Nonuniqueness.Exact.Forcing
