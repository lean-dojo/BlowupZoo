/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRowErrors
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.ResidualNodeRows

/-!
# The decoded residual rows of a family at a checked node against the exact rows

For the data rows `R : ResidualData 𝒟` of a family, as in
`NavierStokes.Nonuniqueness.Determinant.ResidualNodeRowErrors`: at a node whose check passes, the
decoded row `nodeXi / 2^48` of the component `k` of the field `a` is within `2^-49 + resErr / 2^116`
of the exact row `resEx X G F k` at every coefficient (`abs_nodeXi_sub_resEx`), and summed over the
coefficients within `rowL1` of the `ℓ¹` errors of the field series, the `ℓ¹` sizes of the exact
series and combinations and the `ℓ¹` errors of the combinations (**`sum_abs_nodeXi_sub_resEx_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Shifted

open Determinant
open CAS.Numerics Finset ResidualRows

variable {𝒟 : TableFamily} (ℛ : ResidualData 𝒟)

section Node

variable {j lit : ℕ} (hc : residualRows.nodeCheck (stAt ℛ j) (pstAt j) j lit = true) {a : ℕ}
  (ha : a < 25)
include hc ha

variable {H δ HA δA : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- **The decoded row at a coefficient**, with the actual errors of the rounded inputs. -/
theorem abs_nodeXi_sub_resEx {k : ℕ} (hk : k < 3) {t : ℕ} (ht : t < rLen k) :
    |(nodeXi (stAt ℛ j) (pstAt j) j a k t : ℝ) / 2 ^ 48 -
        resEx (nodeXex H κ k) (nodeGex HA κ) (nodeFex H κ) k t| ≤
      1 / 2 ^ 49 + resErr (fun g q ↦ |(nodeGv j g q : ℝ)|) (nodeXex H κ k)
        (fun p i ↦ |(nodeXv ℛ j a k p i : ℝ) - 2 ^ 56 * nodeXex H κ k p i|)
        (fun g q ↦ |(nodeGv j g q : ℝ) - 2 ^ 60 * nodeGex HA κ g q|)
        (fun p i ↦ |(nodeFv ℛ j a p i : ℝ) - 2 ^ 100 * nodeFex H κ p i|) k t / 2 ^ 116 := by
  have hq : t < 602 := lt_of_lt_of_le ht (rLen_le k).1
  have e := nodeXi_eq_xiVal ℛ hc ha hk ht
  have h1 := abs_xiVal_sub_le (nodeT ℛ j a k) t
  have h2 := abs_resTarget_sub_le (xv := nodeXv ℛ j a k) (gv := nodeGv j) (Fv := nodeFv ℛ j a)
    (X := nodeXex H κ k) (G := nodeGex HA κ) (F := nodeFex H κ)
    (ex := fun p i ↦ |(nodeXv ℛ j a k p i : ℝ) - 2 ^ 56 * nodeXex H κ k p i|)
    (eg := fun g q ↦ |(nodeGv j g q : ℝ) - 2 ^ 60 * nodeGex HA κ g q|)
    (eF := fun p i ↦ |(nodeFv ℛ j a p i : ℝ) - 2 ^ 100 * nodeFex H κ p i|) (k := k) hq
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
  rw [e]
  set T : ℝ := (nodeT ℛ j a k t : ℝ)
  set R := resEx (nodeXex H κ k) (nodeGex HA κ) (nodeFex H κ) k t
  have e2 : (xiVal (nodeT ℛ j a k) t : ℝ) / 2 ^ 48 - R =
      ((xiVal (nodeT ℛ j a k) t : ℝ) - (T - 2 ^ 143) / 2 ^ 68) / 2 ^ 48 +
        (T - 2 ^ 143 - 2 ^ 116 * R) / 2 ^ 116 := by ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    calc _ ≤ (1 / 2) / 2 ^ 48 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 ^ 49 := by norm_num
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 116)]
    exact div_le_div_of_nonneg_right h2 (by positivity)

/-- The `ℓ¹` form, with the actual errors of the rounded inputs. -/
theorem sum_abs_nodeXi_sub_resEx {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (rLen k), |(nodeXi (stAt ℛ j) (pstAt j) j a k t : ℝ) / 2 ^ 48 -
        resEx (nodeXex H κ k) (nodeGex HA κ) (nodeFex H κ) k t| ≤
      rLen k / 2 ^ 49 + (((prodTerms k).map fun t ↦
          (∑ i ∈ range 301, |(nodeXv ℛ j a k t.1 i : ℝ) - 2 ^ 56 * nodeXex H κ k t.1 i|) *
            (∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ)|) +
          (∑ i ∈ range 301, 2 ^ 56 * |nodeXex H κ k t.1 i|) *
            (∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ) - 2 ^ 60 * nodeGex HA κ t.2 q|)).sum +
        2 ^ 16 * ((onlyTerms k).map fun p ↦ ∑ i ∈ range (fLen p),
          |(nodeFv ℛ j a p i : ℝ) - 2 ^ 100 * nodeFex H κ p i|).sum) / 2 ^ 116 := by
  refine (sum_le_sum fun t ht ↦ abs_nodeXi_sub_resEx ℛ hc ha hk (mem_range.mp ht)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  have hn : (rLen k : ℝ) * (1 / 2 ^ 49) = rLen k / 2 ^ 49 := by ring
  rw [hn]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold resErr
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_list_map_comm]
    refine List.sum_le_sum fun t _ ↦ ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · exact sum_rconv_le (fun i _ ↦ abs_nonneg _) (fun q _ ↦ abs_nonneg _)
    · exact sum_rconv_le (fun i _ ↦ by positivity) (fun q _ ↦ abs_nonneg _)
  · rw [← mul_sum, sum_list_map_comm]
    refine mul_le_mul_of_nonneg_left (List.sum_le_sum fun p _ ↦ ?_) (by positivity)
    exact sum_onlyAt_le _ (fun _ _ ↦ abs_nonneg _) k p _

variable (hH : ∀ v < 15, ∀ l < 150,
    |(ℛ.kernel.stageVal (stAt ℛ j) a v l : ℝ) - 2 ^ 99 * H v l| ≤ δ v l)
  (hHA : ∀ v < 6, ∀ l < 150, |(residualKernel.pstageVal (pstAt j) v l : ℝ) - 2 ^ 194 * HA v l| ≤
    δA v l)
  (hκ : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
include hH hHA hκ

/-- **The `ℓ¹` error of a decoded residual row of a checked node.** -/
theorem sum_abs_nodeXi_sub_resEx_le {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (rLen k), |(nodeXi (stAt ℛ j) (pstAt j) j a k t : ℝ) / 2 ^ 48 -
        resEx (nodeXex H κ k) (nodeGex HA κ) (nodeFex H κ) k t| ≤
      rowL1 k (seriesErrL1 H δ κ ε) (fun p ↦ ∑ u ∈ range (fLen p), |seriesEx H κ p u|)
        (comboErrL1 HA δA κ ε) (fun g ↦ ∑ t ∈ range (gLen g), |comboEx HA κ g t|) := by
  have hG : ∀ p < 11, residualKernel.PPassSpec (pstAt j) (residualKernel.profProgram j p)
      profStageMax := fun p hp ↦ residualKernel_pPassSpec (nodeCheck_coefs hc) hp
  refine (sum_abs_nodeXi_sub_resEx ℛ hc ha (H := H) (HA := HA) (κ := κ) hk).trans ?_
  unfold rowL1
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity))
  · refine List.sum_le_sum fun t ht ↦ ?_
    obtain ⟨hp, hg⟩ := prodTerms_lt k t ht
    have hS := nodeCheck_seriesSpec ℛ hc ha hp
    have hgd := seriesGuard_of_fieldGuards (nodeCheck_field ℛ hc ha) hp
    have hX := sum_abs_xpVal_sub_le hS hp hgd hH hκ (Nat.beq k 2)
    have hC := sum_abs_comboVal_sub_le hG hHA hκ hg
    have hE : ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ) - 2 ^ 60 * nodeGex HA κ t.2 q| ≤
        comboErrL1 HA δA κ ε t.2 := by
      rw [sum_range_302_eq (g := t.2) fun q hq ↦ by
        rw [nodeGv_eq_zero_of_le hg hq, nodeGex, comboEx_eq_zero_of_le HA κ hg hq]; simp]
      refine le_trans (le_of_eq (sum_congr rfl fun q _ ↦ ?_)) hC
      have e60 : (2 : ℝ) ^ 60 * nodeGex HA κ t.2 q = 2 ^ 55 * comboEx HA κ t.2 q := by
        unfold nodeGex; ring
      rw [e60]
      rfl
    have hA : ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ)| ≤
        2 ^ 55 * (∑ q ∈ range (gLen t.2), |comboEx HA κ t.2 q|) + comboErrL1 HA δA κ ε t.2 := by
      rw [sum_range_302_eq (g := t.2) fun q hq ↦ by rw [nodeGv_eq_zero_of_le hg hq]; simp]
      have hpt : ∀ q, |(nodeGv j t.2 q : ℝ)| ≤
          |(residualRows.comboVal (residualRows.profSAt (pstAt j) j) t.2 q : ℝ) -
            2 ^ 55 * comboEx HA κ t.2 q| + 2 ^ 55 * |comboEx HA κ t.2 q| := by
        intro q
        have h3 := abs_sub_abs_le_abs_sub (nodeGv j t.2 q : ℝ) (2 ^ 55 * comboEx HA κ t.2 q)
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 55)] at h3
        unfold nodeGv at h3 ⊢
        linarith
      calc _ ≤ ∑ q ∈ range (gLen t.2), (|(residualRows.comboVal (residualRows.profSAt (pstAt j) j)
            t.2 q : ℝ) - 2 ^ 55 * comboEx HA κ t.2 q| + 2 ^ 55 * |comboEx HA κ t.2 q|) :=
            sum_le_sum fun q _ ↦ hpt q
        _ = _ + _ := by rw [sum_add_distrib, ← mul_sum]
        _ ≤ comboErrL1 HA δA κ ε t.2 + 2 ^ 55 * (∑ q ∈ range (gLen t.2), |comboEx HA κ t.2 q|) :=
            add_le_add hC le_rfl
        _ = _ := by ring
    have hXA : ∑ i ∈ range 301, 2 ^ 56 * |nodeXex H κ k t.1 i| ≤
        2 ^ 56 * ∑ u ∈ range (fLen t.1), |seriesEx H κ t.1 u| := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_abs_xpEx_le t.1 _) (by positivity)
    have hX' : ∑ i ∈ range 301, |(nodeXv ℛ j a k t.1 i : ℝ) - 2 ^ 56 * nodeXex H κ k t.1 i| ≤
        fLen t.1 / 2 + seriesErrL1 H δ κ ε t.1 / 2 ^ 44 := hX
    have h0 : 0 ≤ ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ)| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have h0' : 0 ≤ ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ) - 2 ^ 60 * nodeGex HA κ t.2 q| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have h0x : 0 ≤ ∑ i ∈ range 301, |(nodeXv ℛ j a k t.1 i : ℝ) - 2 ^ 56 * nodeXex H κ k t.1 i| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have hfl : (0 : ℝ) ≤ fLen t.1 / 2 + seriesErrL1 H δ κ ε t.1 / 2 ^ 44 := h0x.trans hX'
    have hxa : (0 : ℝ) ≤ 2 ^ 56 * ∑ u ∈ range (fLen t.1), |seriesEx H κ t.1 u| := by positivity
    dsimp only
    exact add_le_add (mul_le_mul hX' hA h0 hfl) (mul_le_mul hXA hE h0' hxa)
  · refine mul_le_mul_of_nonneg_left (List.sum_le_sum fun p hp ↦ ?_) (by positivity)
    have hp' := onlyTerms_lt k p hp
    exact sum_abs_fieldSeries_sub_le (nodeCheck_seriesSpec ℛ hc ha hp') hp' hH hκ

end Node

end NavierStokes.Nonuniqueness.Shifted
