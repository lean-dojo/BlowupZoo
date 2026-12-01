/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.TableNodeCS
public import NavierStokes.Nonuniqueness.Ball.QGram.OddGramEnclosure
public import NavierStokes.Nonuniqueness.Ball.QGram.NodeFieldError

/-!
# The rule sums of the table kernel

For kernel outputs `out p i` at the nodes of the rule with `40` panels, the node values
`slotY out k p i = r² K / (8 π²)` of the slots `k`, `k + 1` (`K = slotValue (out p i) k`, and
`tabY n out a b` for the slots of the pair `(a, b)` of `n` fields) have the rule value of the
weighted pair sums `tabPairSum out k` (`slot_value_sub_le`, `tab_value_sub_le`, the node weights
`gramNodeWeight` within `2 ^ (-65)` of the rule weights), and node errors of the form
`rE + c (√(K_aa + rE) + √(K_bb + rE)) + d` sum, by Cauchy-Schwarz over the nodes, to at most
`((rE + d) S + c √S (√(8 π² V_aa + rE S) + √(8 π² V_bb + rE S))) / (8 π²)` with the rule values
`V_cc` of the diagonal and `S = 10923 + 1280 / 2 ^ 65` (`tab_errSum_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics PDE.Fluid.Stokes.Ball

/-- The nodes of the rule with `40` panels have `0 < u` and `v ≤ 2 ^ 15 u`
(`s = u / v ≥ 3.4 · 10 ^ (-5)`). -/
theorem gramNodeU_bounds :
    ∀ p < 40, ∀ i < 32, 0 < gramNodeU p i ∧ gramNodeV 40 i ≤ 2 ^ 15 * gramNodeU p i := by
  decide +kernel

/-- Rescaling a node error: `|K - 8 π² X| ≤ E` gives `|r² X - r² K / (8 π²)| ≤ r² E / (8 π²)`. -/
theorem abs_sq_mul_sub_div_le {r X K E : ℝ} (h : |K - 8 * π ^ 2 * X| ≤ E) :
    |r ^ 2 * X - r ^ 2 * K / (8 * π ^ 2)| ≤ r ^ 2 * E / (8 * π ^ 2) := by
  have hπ : (0 : ℝ) < 8 * π ^ 2 := by positivity
  have hid : r ^ 2 * X - r ^ 2 * K / (8 * π ^ 2) =
      -(r ^ 2 / (8 * π ^ 2)) * (K - 8 * π ^ 2 * X) := by
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / (8 * π ^ 2))]
  calc r ^ 2 / (8 * π ^ 2) * |K - 8 * π ^ 2 * X| ≤ r ^ 2 / (8 * π ^ 2) * E :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

/-- The node value `r² K / (8 π²)` of the pair `(a, b)` at node `i` of panel `p`. -/
def tabY (n : ℕ) (out : ℕ → ℕ → ℕ) (a b p : ℕ) (i : Fin 32) : ℝ :=
  radialRule.panelNode 0 32 40 p i ^ 2 * tabPairValue n (out p i) a b / (8 * π ^ 2)

/-- Slot `k` of the weighted pair rows: `∑ₚ ∑ᵢ cₚᵢ Pairₖ(p, i)`. -/
def tabPairSum (out : ℕ → ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 k (out p i)

/-- The value `R / 2 ^ 104 + (π / 2) P / 2 ^ 112` of the slots `k`, `k + 1` of a kernel output. -/
def slotValue (out k : ℕ) : ℝ :=
  (signedSlot 128 k out : ℝ) / 2 ^ 104 + π / 2 * (signedSlot 128 (k + 1) out : ℝ) / 2 ^ 112

/-- The node value `r² K / (8 π²)` of the slots `k`, `k + 1` at node `i` of panel `p`. -/
def slotY (out : ℕ → ℕ → ℕ) (k p : ℕ) (i : Fin 32) : ℝ :=
  radialRule.panelNode 0 32 40 p i ^ 2 * slotValue (out p i) k / (8 * π ^ 2)

/-- Any two signed 128-bit output digits define a value of magnitude at most `2^24` at the table
kernel's respective 104-bit and 112-bit scales. No successful node guard is needed. -/
theorem abs_slotValue_le (out k : ℕ) : |slotValue out k| ≤ 2 ^ 24 := by
  have h1 : |(signedSlot 128 k out : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 _ _ (by norm_num)
  have h2 : |(signedSlot 128 (k + 1) out : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 _ _ (by norm_num)
  have hπ := pi_pos
  have hπ4 := pi_le_four
  unfold slotValue
  have ha : |(signedSlot 128 k out : ℝ) / 2 ^ 104| ≤ 2 ^ 23 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104), div_le_iff₀ (by positivity)]
    linarith
  have hb : |π / 2 * (signedSlot 128 (k + 1) out : ℝ) / 2 ^ 112| ≤ 2 ^ 23 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 112),
      abs_of_pos (by positivity : (0 : ℝ) < π / 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (signedSlot 128 (k + 1) out : ℝ)]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 ^ 23 + 2 ^ 23 := add_le_add ha hb
    _ = 2 ^ 24 := by norm_num

/-- **The value of the rule** of the slots `k`, `k + 1`. -/
theorem slot_value_sub_le (out : ℕ → ℕ → ℕ) (k : ℕ) :
    |2 * π * ballQuadratureValue radialRule 32 40 (slotY out k) -
      (((tabPairSum out k : ℤ) : ℝ) + π / 2 * (tabPairSum out (k + 1) : ℤ) / 2 ^ 8) /
        (4 * π * 2 ^ 168)| ≤ 1280 * 2 ^ 24 / (4 * π * 2 ^ 65) := by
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
        2 ^ 24 / (4 * π * 2 ^ 65) := by
    intro p hp i
    have h1 : |32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
        (gramNodeWeight p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
      rw [abs_sub_comm, panelNode_eq p (mem_range.mp hp) i]
      exact abs_gramNodeWeight_sub_le p i i.isLt
    have h2 : |K p i| ≤ 2 ^ 24 := abs_slotValue_le (out p i) k
    have hid : 32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
        K p i / (4 * π) - (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π) =
        (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
          (gramNodeWeight p i : ℝ) / 2 ^ 64) * K p i / (4 * π) := by ring
    rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π),
      div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    nlinarith
  calc |∑ p ∈ range 40, (∑ i : Fin 32, 32 / 40 / 2 * (radialRule.weight i : ℝ) *
        radialRule.panelNode 0 32 40 p i ^ 2 * K p i / (4 * π) -
        ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * K p i / (4 * π))|
      ≤ ∑ p ∈ range 40, ∑ i : Fin 32, 2 ^ 24 / (4 * π * 2 ^ 65) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hpt p hp i)
    _ = 1280 * 2 ^ 24 / (4 * π * 2 ^ 65) := by
        simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The value of the rule** of the pair `(a, b)`. -/
theorem tab_value_sub_le (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) :
    |2 * π * ballQuadratureValue radialRule 32 40 (tabY n out a b) -
      (((tabPairSum out (2 * pairIdx n a b) : ℤ) : ℝ) +
        π / 2 * (tabPairSum out (2 * pairIdx n a b + 1) : ℤ) / 2 ^ 8) / (4 * π * 2 ^ 168)| ≤
      1280 * 2 ^ 24 / (4 * π * 2 ^ 65) :=
  slot_value_sub_le out (2 * pairIdx n a b)

/-- The rule weight `(32 / 40 / 2) wᵢ r²` of node `i` of panel `p`. -/
def tabWeight (x : ℕ × Fin 32) : ℝ :=
  32 / 40 / 2 * (radialRule.weight x.2 : ℝ) * radialRule.panelNode 0 32 40 x.1 x.2 ^ 2

/-- The radial quadrature weight including the squared radius is nonnegative for every panel index;
the rule weight is positive and the radius is squared. -/
theorem tabWeight_nonneg (x : ℕ × Fin 32) : 0 ≤ tabWeight x := by
  have : (0 : ℝ) < radialRule.weight x.2 := by exact_mod_cast radialRule_weight_pos x.2
  unfold tabWeight
  positivity

/-- The rule weights sum to at most `10923 + 1280 / 2 ^ 65` (`∫₀³² r² dr = 32768 / 3`). -/
theorem sum_tabWeight_le : ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), tabWeight x ≤
    10923 + 1280 / 2 ^ 65 := by
  have hpt : ∀ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)),
      tabWeight x ≤ (gramNodeWeight x.1 x.2 : ℝ) / 2 ^ 64 + 1 / 2 ^ 65 := by
    intro x hx
    obtain ⟨hp, -⟩ := mem_product.mp hx
    have h1 := abs_gramNodeWeight_sub_le x.1 x.2 x.2.isLt
    rw [← panelNode_eq x.1 (mem_range.mp hp) x.2] at h1
    rw [abs_le] at h1
    unfold tabWeight
    linarith
  have h2 : ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)),
      ((gramNodeWeight x.1 x.2 : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) =
      (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 + 1280 / 2 ^ 65 := by
    rw [sum_add_distrib, sum_const, card_product, card_range, card_univ, Fintype.card_fin,
      sum_product, Finset.sum_div]
    congr 1
    · refine sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_div]
      exact Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64) 32
    · norm_num
  have hs' : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) ≤ 10923 * 2 ^ 64 := by
    exact_mod_cast sum_gramNodeWeight_le
  have h3 : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 ≤ 10923 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith [sum_le_sum hpt]

/-- `8 π²` times the rule value of the diagonal pair `(a, a)` is the weighted sum of its values. -/
theorem eight_pi_sq_mul_value (n : ℕ) (out : ℕ → ℕ → ℕ) (a : ℕ) :
    8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) =
      ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), tabWeight x *
        tabPairValue n (out x.1 x.2) a a := by
  have hπ := pi_pos
  unfold ballQuadratureValue tabY
  rw [sum_product, mul_sum]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  unfold tabWeight
  field_simp
  ring

/-- **Cauchy-Schwarz over the nodes** for the square roots of the diagonal values. -/
theorem sum_tabWeight_mul_sqrt_le (n : ℕ) (out : ℕ → ℕ → ℕ) (a : ℕ) {RE : ℝ} (hRE : 0 ≤ RE)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE) :
    ∑ x ∈ range 40 ×ˢ (univ : Finset (Fin 32)), tabWeight x *
        √(tabPairValue n (out x.1 x.2) a a + RE) ≤
      √(10923 + 1280 / 2 ^ 65) * √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40
        (tabY n out a a) + RE * (10923 + 1280 / 2 ^ 65)) := by
  set S := range 40 ×ˢ (univ : Finset (Fin 32))
  have hcs := sum_mul_sqrt_le S tabWeight (fun x ↦ tabPairValue n (out x.1 x.2) a a + RE)
    (fun x _ ↦ tabWeight_nonneg x) (fun x hx ↦ ha x.1 (mem_range.mp (mem_product.mp hx).1) x.2)
  have hSc := sum_tabWeight_le
  have hcK : ∑ x ∈ S, tabWeight x * (tabPairValue n (out x.1 x.2) a a + RE) =
      8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) +
        RE * ∑ x ∈ S, tabWeight x := by
    simp only [mul_add, sum_add_distrib, ← sum_mul]
    rw [eight_pi_sq_mul_value]
    ring
  have hsq1 : √(∑ x ∈ S, tabWeight x) ≤ √(10923 + 1280 / 2 ^ 65) := Real.sqrt_le_sqrt hSc
  have hsq2 : √(∑ x ∈ S, tabWeight x * (tabPairValue n (out x.1 x.2) a a + RE)) ≤
      √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) +
        RE * (10923 + 1280 / 2 ^ 65)) := by
    rw [hcK]
    exact Real.sqrt_le_sqrt (by nlinarith)
  exact hcs.trans (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- **The node errors on the rule.** For node errors
`r² (rE + c (√(K_aa + rE) + √(K_bb + rE)) + d) / (8 π²)` with nonnegative diagonal values plus
`rE`, the weighted sum is at most
`((rE + d) S + c √S (√(8 π² V_aa + rE S) + √(8 π² V_bb + rE S))) / (8 π²)`. -/
theorem tab_errSum_le (n : ℕ) (out : ℕ → ℕ → ℕ) (a b : ℕ) {RE c d : ℝ} (hRE : 0 ≤ RE)
    (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) a a + RE)
    (hb : ∀ p < 40, ∀ i : Fin 32, 0 ≤ tabPairValue n (out p i) b b + RE) :
    ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| *
      (radialRule.panelNode 0 32 40 p i ^ 2 * (RE + c * (√(tabPairValue n (out p i) a a + RE) +
        √(tabPairValue n (out p i) b b + RE)) + d) / (8 * π ^ 2)) ≤
      ((RE + d) * (10923 + 1280 / 2 ^ 65) + c * (√(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out a a) +
          RE * (10923 + 1280 / 2 ^ 65)) + √(10923 + 1280 / 2 ^ 65) *
        √(8 * π ^ 2 * ballQuadratureValue radialRule 32 40 (tabY n out b b) +
          RE * (10923 + 1280 / 2 ^ 65)))) / (8 * π ^ 2) := by
  have hπ := pi_pos
  have h8 : (0 : ℝ) < 8 * π ^ 2 := by positivity
  set S := range 40 ×ˢ (univ : Finset (Fin 32))
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < radialRule.weight i := fun i ↦ by
    exact_mod_cast radialRule_weight_pos i
  have hL : ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| *
      (radialRule.panelNode 0 32 40 p i ^ 2 * (RE + c * (√(tabPairValue n (out p i) a a + RE) +
        √(tabPairValue n (out p i) b b + RE)) + d) / (8 * π ^ 2)) =
      ((RE + d) * ∑ x ∈ S, tabWeight x + c * (∑ x ∈ S, tabWeight x *
        √(tabPairValue n (out x.1 x.2) a a + RE) + ∑ x ∈ S, tabWeight x *
        √(tabPairValue n (out x.1 x.2) b b + RE))) / (8 * π ^ 2) := by
    have e1 : ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| *
        (radialRule.panelNode 0 32 40 p i ^ 2 * (RE + c * (√(tabPairValue n (out p i) a a + RE) +
          √(tabPairValue n (out p i) b b + RE)) + d) / (8 * π ^ 2)) =
        ∑ x ∈ S, ((RE + d) * tabWeight x + c * (tabWeight x *
          √(tabPairValue n (out x.1 x.2) a a + RE)) + c * (tabWeight x *
          √(tabPairValue n (out x.1 x.2) b b + RE))) / (8 * π ^ 2) := by
      rw [sum_product]
      refine sum_congr rfl fun p _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_pos (hwpos i)]
      unfold tabWeight
      field_simp
      ring
    rw [e1, ← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    ring
  rw [hL]
  refine div_le_div_of_nonneg_right ?_ h8.le
  have hA := mul_le_mul_of_nonneg_left sum_tabWeight_le (by linarith : 0 ≤ RE + d)
  have hB := sum_tabWeight_mul_sqrt_le n out a hRE ha
  have hC := sum_tabWeight_mul_sqrt_le n out b hRE hb
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hB hC) hc]

end NavierStokes.Nonuniqueness.Ball
