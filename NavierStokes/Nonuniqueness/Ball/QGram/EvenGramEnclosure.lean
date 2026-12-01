/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramAssembly

/-!
# The Gram entries of the even fields from the node outputs

`evenPairSum j = ∑ₚ ∑ᵢ cₚᵢ Pairⱼ(p, i)` is slot `j` of the weighted pair rows of the node outputs
`evenOut p i`. If every node passes its guards, then for every pair `a ≤ b` the ball integral of
`⟪Q ψ̄_a, Q ψ̄_b⟫` is within `evenGramErr` of
`(evenPairSum (2 k) + (π / 2) evenPairSum (2 k + 1)) / (4 π 2 ^ 168)`, `k = pairIdx 19 a b`
(`evenGram_pair_sub_le_of`): each node output is within `evenNodeErr` of `8 π²` times the
angular integral (`evenNode_sub_le`), the weights are within `2 ^ (-65)` of the rule weights
(`abs_gramNodeWeight_sub_le`), and the radial rule has the remainder
`abs_integral_ball_gram_evenCombination_sub_le'`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Ball

open Real Finset CAS.Numerics NavierStokes.SpectralProfile PDE.Fluid.Stokes.Ball
open MeasureTheory Set Metric PDE.Analysis CAS.Continuum
open scoped RealInnerProductSpace

/-- Slot `j` of the weighted pair rows: `∑ₚ ∑ᵢ cₚᵢ Pairⱼ(p, i)`. -/
def evenPairSum (j : ℕ) : ℤ :=
  ∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℤ) * signedSlot 128 j (evenOut p i)


/-! ### The enclosure -/

/-- The error of the Gram entries of the even sector. -/
def evenGramErr : ℝ :=
  evenNodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) + 2 * π * (20000 ^ 2 / 2 ^ 64) +
    1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65)

/-- For arbitrary panel, node and slot indices, two adjacent signed even output slots,
combined as the rational and `π/2` parts at scale `2^(-104)`, have absolute value at most
`3 * 2^23`. -/
theorem abs_evenT_le (p i k : ℕ) :
    |(signedSlot 128 k (evenOut p i) : ℝ) / 2 ^ 104 +
      π / 2 * (signedSlot 128 (k + 1) (evenOut p i) : ℝ) / 2 ^ 104| ≤ 3 * 2 ^ 23 := by
  have h1 : |(signedSlot 128 k (evenOut p i) : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 k _ (by norm_num)
  have h2 : |(signedSlot 128 (k + 1) (evenOut p i) : ℝ)| ≤ 2 ^ 127 := by
    exact_mod_cast abs_signedSlot_le 128 (k + 1) _ (by norm_num)
  have hπ := pi_pos
  have hπ4 := pi_le_four
  have ha : |(signedSlot 128 k (evenOut p i) : ℝ) / 2 ^ 104| ≤ 2 ^ 23 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104), div_le_iff₀ (by positivity)]
    linarith
  have hb : |π / 2 * (signedSlot 128 (k + 1) (evenOut p i) : ℝ) / 2 ^ 104| ≤ 2 * 2 ^ 23 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 104),
      abs_of_pos (by positivity : (0 : ℝ) < π / 2), div_le_iff₀ (by positivity)]
    nlinarith [abs_nonneg (signedSlot 128 (k + 1) (evenOut p i) : ℝ)]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 2 ^ 23 + 2 * 2 ^ 23 := add_le_add ha hb
    _ = 3 * 2 ^ 23 := by ring

/-- **The Gram entries of the even fields.** For `a ≤ b` the ball integral of
`⟪Q ψ̄_a, Q ψ̄_b⟫` is within `evenGramErr` of the value of the weighted pair sums. -/
theorem evenGram_pair_sub_le_of
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut p i) = 1)
    (hr : ∀ i, basisRadialRate 32 (evenMode i).degree (evenRoot i) ≤ 25 / 4)
    {a b : Fin 19} (hab : a ≤ b) :
    |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction a x),
          publishedCompensation.cartesianOperator x (evenApproximateEigenfunction b x)⟫) -
      ((evenPairSum (2 * pairIdx 19 a b) : ℝ) +
        π / 2 * evenPairSum (2 * pairIdx 19 a b + 1)) / (4 * π * 2 ^ 168)| ≤ evenGramErr := by
  have hπ := pi_pos
  set k := 2 * pairIdx 19 a b with hk
  set wa : Fin 1257 → ℝ := fun m ↦ eigenvectorNormalization * evenEigenvectors m a
  set wb : Fin 1257 → ℝ := fun m ↦ eigenvectorNormalization * evenEigenvectors m b
  set T : ℕ → Fin 32 → ℝ := fun p i ↦ (signedSlot 128 k (evenOut p i) : ℝ) / 2 ^ 104 +
    π / 2 * (signedSlot 128 (k + 1) (evenOut p i) : ℝ) / 2 ^ 104 with hT
  set y : ℕ → Fin 32 → ℝ :=
    fun p i ↦ radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2) with hy
  set e : ℕ → Fin 32 → ℝ :=
    fun p i ↦ radialRule.panelNode 0 32 40 p i ^ 2 * evenNodeErr / (8 * π ^ 2) with he
  have hnode : ∀ p < 40, ∀ i, |gramRadialFunction publishedCompensation
      (evenCombinationFrame wa evenRoot) (evenCombinationFrame wb evenRoot)
        (radialRule.panelNode 0 32 40 p i) - y p i| ≤ e p i := by
    intro p hp i
    obtain ⟨-, hv, huv⟩ := gramNode_spec (P := 40) hp i
    have hflag := hflags p hp i i.isLt
    have hkk := evenNode_sub_le (u := gramNodeU p i) (v := gramNodeV 40 i) hv huv hflag hab
    rw [show (4 : ℝ) * psiScale ^ 2 = 8 * π ^ 2 by rw [psiScale_sq]; ring] at hkk
    set X := ∫ θ in (0 : ℝ)..π,
        (∑ i_1, (∑ j, publishedCompensation.normalizedEntry (compensationSlot i_1 j)
            ((gramNodeU p i : ℝ) * π / (2 * (gramNodeV 40 i : ℝ))) θ *
              evenFrame a (32 * (gramNodeU p i : ℝ) / (gramNodeV 40 i : ℝ)) θ j) *
          (∑ k_1, publishedCompensation.normalizedEntry (compensationSlot i_1 k_1)
            ((gramNodeU p i : ℝ) * π / (2 * (gramNodeV 40 i : ℝ))) θ *
              evenFrame b (32 * (gramNodeU p i : ℝ) / (gramNodeV 40 i : ℝ)) θ k_1)) * sin θ
      with hX
    have hg : gramRadialFunction publishedCompensation (evenCombinationFrame wa evenRoot)
        (evenCombinationFrame wb evenRoot) (radialRule.panelNode 0 32 40 p i) =
        radialRule.panelNode 0 32 40 p i ^ 2 * X := by
      rw [panelNode_eq p hp i, gramRadialFunction_node_eq]
      rfl
    have hTk : T p i - 8 * π ^ 2 * X = _ := rfl
    rw [hg]
    simp only [hy, he]
    set r := radialRule.panelNode 0 32 40 p i
    have h8 : (0 : ℝ) < 8 * π ^ 2 := by positivity
    have hid : r ^ 2 * X - r ^ 2 * T p i / (8 * π ^ 2) =
        -(r ^ 2 / (8 * π ^ 2)) * (T p i - 8 * π ^ 2 * X) := by field_simp; ring
    have hkk' : |T p i - 8 * π ^ 2 * X| ≤ evenNodeErr := hkk
    rw [hid, abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ r ^ 2 / (8 * π ^ 2))]
    calc r ^ 2 / (8 * π ^ 2) * |T p i - 8 * π ^ 2 * X| ≤ r ^ 2 / (8 * π ^ 2) * evenNodeErr :=
          mul_le_mul_of_nonneg_left hkk' (by positivity)
      _ = r ^ 2 * evenNodeErr / (8 * π ^ 2) := by ring
  have hq := abs_integral_ball_gram_evenCombination_sub_le' basisParameters_evenRoot hr wa wb y e
    hnode
  have hI : (∫ x in Metric.ball (0 : ℝ^3) 32,
      ⟪publishedCompensation.cartesianOperator x (evenApproximateEigenfunction a x),
        publishedCompensation.cartesianOperator x (evenApproximateEigenfunction b x)⟫) =
      ∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (evenBasisCombination wa evenRoot x),
          publishedCompensation.cartesianOperator x (evenBasisCombination wb evenRoot x)⟫ := rfl
  rw [hI]
  -- the weights
  have hw : ∀ p < 40, ∀ i : Fin 32, |32 / 40 / 2 * (radialRule.weight i : ℝ) *
      radialRule.panelNode 0 32 40 p i ^ 2 - (gramNodeWeight p i : ℝ) / 2 ^ 64| ≤ 1 / 2 ^ 65 := by
    intro p hp i
    rw [abs_sub_comm, panelNode_eq p hp i]
    exact abs_gramNodeWeight_sub_le p i i.isLt
  have hwpos : ∀ i : Fin 32, (0 : ℝ) < radialRule.weight i := fun i ↦ by
    exact_mod_cast radialRule_weight_pos i
  have hTle : ∀ p (i : Fin 32), |T p i| ≤ 3 * 2 ^ 23 := fun p i ↦ abs_evenT_le p i k
  -- the value of the rule
  have hBQV : ballQuadratureValue radialRule 32 40 y = ∑ p ∈ range 40, ∑ i : Fin 32,
      32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
        T p i / (8 * π ^ 2) := by
    unfold ballQuadratureValue
    refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hy]
    push_cast
    ring
  have hC : (((evenPairSum k : ℤ) : ℝ) + π / 2 * (evenPairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168) =
      ∑ p ∈ range 40, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
        (2 * π) := by
    unfold evenPairSum
    push_cast
    have e1 : ∀ p, ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
        (2 * π) = ∑ i ∈ range 32, ((gramNodeWeight p i : ℝ) *
          (signedSlot 128 k (evenOut p i) : ℝ) + π / 2 * ((gramNodeWeight p i : ℝ) *
            (signedSlot 128 (k + 1) (evenOut p i) : ℝ))) / (4 * π * 2 ^ 168) := by
      intro p
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64 *
        ((signedSlot 128 k (evenOut p i) : ℝ) / 2 ^ 104 +
          π / 2 * (signedSlot 128 (k + 1) (evenOut p i) : ℝ) / 2 ^ 104) / (8 * π ^ 2) *
            (2 * π)) 32]
      refine sum_congr rfl fun i _ ↦ ?_
      field_simp
      ring
    rw [sum_congr rfl fun p _ ↦ e1 p]
    simp only [← sum_div, sum_add_distrib, ← mul_sum]
  -- the rule against the weights
  have hval : |2 * π * ballQuadratureValue radialRule 32 40 y -
      (((evenPairSum k : ℤ) : ℝ) + π / 2 * (evenPairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168)| ≤
      1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
    rw [hBQV, hC, mul_sum, ← sum_sub_distrib]
    have hpt : ∀ p ∈ range 40, ∀ i : Fin 32,
        |2 * π * (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 *
          T p i / (8 * π ^ 2)) - (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) *
            (2 * π)| ≤ (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
      intro p hp i
      have h1 := hw p (mem_range.mp hp) i
      have h2 := hTle p i
      have hid : 2 * π * (32 / 40 / 2 * (radialRule.weight i : ℝ) *
          radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2)) -
          (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) * (2 * π) =
          (32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
            (gramNodeWeight p i : ℝ) / 2 ^ 64) * T p i / (4 * π) := by
        field_simp; ring
      rw [hid, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * π)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : |32 / 40 / 2 * (radialRule.weight i : ℝ) * radialRule.panelNode 0 32 40 p i ^ 2 -
          (gramNodeWeight p i : ℝ) / 2 ^ 64| * |T p i| ≤ 1 / 2 ^ 65 * (3 * 2 ^ 23) :=
        mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
      nlinarith
    calc |∑ p ∈ range 40, (2 * π * ∑ i : Fin 32, 32 / 40 / 2 * (radialRule.weight i : ℝ) *
          radialRule.panelNode 0 32 40 p i ^ 2 * T p i / (8 * π ^ 2) -
          ∑ i : Fin 32, (gramNodeWeight p i : ℝ) / 2 ^ 64 * T p i / (8 * π ^ 2) * (2 * π))|
        ≤ ∑ p ∈ range 40, ∑ i : Fin 32, (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp ↦ ?_)
          rw [mul_sum, ← sum_sub_distrib]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ hpt p hp i)
      _ = 1280 * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) := by
          simp only [sum_const, card_range, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  -- the error of the rule
  have herr : 2 * π * (∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i +
      evenGramAmplitude wa evenRoot * evenGramAmplitude wb evenRoot / 2 ^ 64) ≤
      evenNodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) + 2 * π * (20000 ^ 2 / 2 ^ 64) := by
    have hE0 : 0 ≤ evenNodeErr := by
      have hs : 0 ≤ evenNodeS := by
        unfold evenNodeS
        have := qRowsError_nonneg
        have := evenPsiError_nonneg
        positivity
      have hg : 0 ≤ gramNodeErr 2 2 12 := by
        unfold gramNodeErr
        have := pi_pos
        positivity
      unfold evenNodeErr
      positivity
    have hsum : ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i ≤
        evenNodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2) := by
      have hpt : ∀ p ∈ range 40, ∀ i : Fin 32, 32 / 40 / 2 * (|(radialRule.weight i : ℝ)| *
          e p i) ≤ ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) * evenNodeErr /
            (8 * π ^ 2) := by
        intro p hp i
        have h1 := hw p (mem_range.mp hp) i
        rw [abs_le] at h1
        rw [abs_of_pos (hwpos i)]
        simp only [he]
        rw [show 32 / 40 / 2 * ((radialRule.weight i : ℝ) * (radialRule.panelNode 0 32 40 p i ^ 2 *
            evenNodeErr / (8 * π ^ 2))) = 32 / 40 / 2 * (radialRule.weight i : ℝ) *
              radialRule.panelNode 0 32 40 p i ^ 2 * evenNodeErr / (8 * π ^ 2) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hE0)
          (by positivity)
      calc ∑ p ∈ range 40, 32 / 40 / 2 * ∑ i, |(radialRule.weight i : ℝ)| * e p i
          ≤ ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65) *
              evenNodeErr / (8 * π ^ 2) := by
            refine sum_le_sum fun p hp ↦ ?_
            rw [mul_sum]
            exact sum_le_sum fun i _ ↦ hpt p hp i
        _ = (∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 + 1 / 2 ^ 65)) *
              evenNodeErr / (8 * π ^ 2) := by
            simp only [← sum_div, ← sum_mul]
        _ ≤ (10923 + 1280 / 2 ^ 65) * evenNodeErr / (8 * π ^ 2) := by
            refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hE0) (by positivity)
            have hs := sum_gramNodeWeight_le
            have hs' : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) ≤
                10923 * 2 ^ 64 := by exact_mod_cast hs
            have h1 : ∑ p ∈ range 40, ∑ i : Fin 32, ((gramNodeWeight p i : ℝ) / 2 ^ 64 +
                1 / 2 ^ 65) = (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) /
                  2 ^ 64 + 1280 / 2 ^ 65 := by
              simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, card_range,
                nsmul_eq_mul]
              rw [sum_div]
              congr 1
              · refine sum_congr rfl fun p _ ↦ ?_
                rw [sum_div,
                  ← Fin.sum_univ_eq_sum_range (fun i ↦ (gramNodeWeight p i : ℝ) / 2 ^ 64) 32]
              · norm_num
            rw [h1]
            have : (∑ p ∈ range 40, ∑ i ∈ range 32, (gramNodeWeight p i : ℝ)) / 2 ^ 64 ≤ 10923 := by
              rw [div_le_iff₀ (by positivity)]; exact hs'
            linarith
        _ = evenNodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2) := by ring
    have hA := evenGramAmplitude_le a
    have hB := evenGramAmplitude_le b
    have hA0 : 0 ≤ evenGramAmplitude wa evenRoot := gramAmplitude_nonneg _ _ _ _
    have hB0 : 0 ≤ evenGramAmplitude wb evenRoot := gramAmplitude_nonneg _ _ _ _
    have hAB : evenGramAmplitude wa evenRoot * evenGramAmplitude wb evenRoot ≤ 20000 ^ 2 := by
      rw [sq]; exact mul_le_mul hA hB hB0 (by norm_num)
    have h2π : (0 : ℝ) < 2 * π := by positivity
    have : 2 * π * (evenNodeErr * (10923 + 1280 / 2 ^ 65) / (8 * π ^ 2)) =
        evenNodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hsum h2π.le,
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hAB (by positivity : (0 : ℝ) ≤ 2 ^ 64))
        h2π.le]
  unfold evenGramErr
  calc _ ≤ |(∫ x in Metric.ball (0 : ℝ^3) 32,
        ⟪publishedCompensation.cartesianOperator x (evenBasisCombination wa evenRoot x),
          publishedCompensation.cartesianOperator x (evenBasisCombination wb evenRoot x)⟫) -
        2 * π * ballQuadratureValue radialRule 32 40 y| +
      |2 * π * ballQuadratureValue radialRule 32 40 y -
        (((evenPairSum k : ℤ) : ℝ) + π / 2 * (evenPairSum (k + 1) : ℤ)) / (4 * π * 2 ^ 168)| :=
        abs_sub_le _ _ _
    _ ≤ _ := by linarith [hq.trans herr]

/-- **The size of the error.** -/
theorem evenGramErr_le : evenGramErr ≤ 4 / 10 ^ 6 := by
  have h1 := evenNodeErr_le
  have hlo := pi_gt_d2
  have hhi := pi_lt_d2
  have hE0 : 0 ≤ evenNodeErr := by
    have hs : 0 ≤ evenNodeS := by
      unfold evenNodeS
      have := qRowsError_nonneg
      have := evenPsiError_nonneg
      positivity
    have hg : 0 ≤ gramNodeErr 2 2 12 := by
      unfold gramNodeErr
      have := pi_pos
      positivity
    unfold evenNodeErr
    positivity
  have hA : evenNodeErr * (10923 + 1280 / 2 ^ 65) / (4 * π) ≤
      43 / 10 ^ 10 * (10923 + 1280 / 2 ^ 65) / (4 * 3.14) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)
      (by linarith)
  have hB : 2 * π * (20000 ^ 2 / 2 ^ 64) ≤ 2 * 3.15 * (20000 ^ 2 / 2 ^ 64) := by
    have : (0 : ℝ) ≤ 20000 ^ 2 / 2 ^ 64 := by positivity
    nlinarith
  have hC : (1280 : ℝ) * (3 * 2 ^ 23) / (4 * π * 2 ^ 65) ≤
      1280 * (3 * 2 ^ 23) / (4 * 3.14 * 2 ^ 65) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  unfold evenGramErr
  have : 43 / 10 ^ 10 * (10923 + 1280 / 2 ^ 65) / (4 * 3.14) + 2 * 3.15 * (20000 ^ 2 / 2 ^ 64) +
      1280 * (3 * 2 ^ 23) / (4 * 3.14 * 2 ^ 65) ≤ (4 / 10 ^ 6 : ℝ) := by norm_num
  linarith

end NavierStokes.Nonuniqueness.Ball
