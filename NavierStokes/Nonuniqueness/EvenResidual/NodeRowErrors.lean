/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.NodeRows

/-!
# The decoded even residual rows of a checked node against the exact rows

At a node whose even and odd checks pass, the decoded row `evNodeXi / 2^48` of the component `k`
of an even field is within `2^-49 + evResErr / 2^116` of the exact row `evResEx X G F k` at every
coefficient (`abs_evNodeXi_sub_evResEx`), with `X`, `F` the exact even field series over `2^16`
(`evNodeXex`, `evNodeFex`) and `G` the exact profile combinations of the odd program, for any
approximations of the first stages and of the node constants. Summed over the coefficients the
bound is `evRowL1` of the `ℓ¹` errors of the field series, the `ℓ¹` sizes of the exact series and
of the exact combinations, and the `ℓ¹` errors of the combinations
(**`sum_abs_evNodeXi_sub_evResEx_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open CAS.Numerics Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms xiVal gLen)

/-! ### The field rows in `ℓ¹` -/

section Field

variable {st : ℕ → ℕ} {a j p : ℕ} {H δ : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- The `ℓ¹` error bound of the even field series `p` (scale `2^100`). -/
def evSeriesErrL1 (H δ : ℕ → ℕ → ℝ) (κ ε : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ u ∈ range (evFLen p), evSeriesErr H δ κ ε p u

/-- The `ℓ¹` size of the exact even field series `p`. -/
def evSeriesAbs (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p : ℕ) : ℝ :=
  ∑ u ∈ range (evFLen p), |evSeriesEx H κ p u|

/-- For a valid even series, summing its coefficient errors at scale `2^100` gives at most
`evSeriesErrL1`, from the supplied stage and node-constant approximation bounds. -/
theorem sum_abs_evFieldSeries_sub_le (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16)
    (hH : ∀ v < 17, ∀ l < 150,
      |(evStageVal evenKernel st a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ u ∈ range (evFLen p),
        |(signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) : ℝ) -
          2 ^ 100 * evSeriesEx H κ p u| ≤ evSeriesErrL1 H δ κ ε p :=
  sum_le_sum fun _ hu ↦ abs_evFieldSeries_sub_le hS hp hH hκ (mem_range.mp hu)

/-- The rounded field row has total error at scale `2^40` at most one half per compact coefficient
plus its series ℓ¹ error divided by `2^60`. -/
theorem sum_abs_evXVal_sub_le (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16)
    (hH : ∀ v < 17, ∀ l < 150,
      |(evStageVal evenKernel st a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) :
    ∑ u ∈ range (evFLen p),
        |(evXVal evenRows (evFieldSAt evenRows st a j p) (u + 1) : ℝ) -
          2 ^ 40 * evSeriesEx H κ p u| ≤ evFLen p / 2 + evSeriesErrL1 H δ κ ε p / 2 ^ 60 := by
  calc _ ≤ ∑ u ∈ range (evFLen p), (1 / 2 +
        |(signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) : ℝ) -
          2 ^ 100 * evSeriesEx H κ p u| / 2 ^ 60) :=
        sum_le_sum fun u hu ↦ abs_evXVal_sub_le_abs hS hp (mem_range.mp hu) _
    _ = evFLen p / 2 + (∑ u ∈ range (evFLen p),
        |(signedSlot 160 (u + 1) (evFieldSeriesOf evenKernel st a j p) : ℝ) -
          2 ^ 100 * evSeriesEx H κ p u|) / 2 ^ 60 := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div]; ring
    _ ≤ evFLen p / 2 + evSeriesErrL1 H δ κ ε p / 2 ^ 60 := by
        gcongr
        exact sum_abs_evFieldSeries_sub_le hS hp hH hκ

/-- **The padded rounded even field rows in `ℓ¹`.** -/
theorem sum_abs_evXpVal_sub_le (hS : EvSeriesSpec evenKernel st a j p) (hp : p < 16)
    (hg : signedGuardCheck 160 (evSeriesBits p) (evFLen p + 1)
      (evFieldSeriesOf evenKernel st a j p) = true)
    (hH : ∀ v < 17, ∀ l < 150,
      |(evStageVal evenKernel st a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
    (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n) (top : Bool) :
    ∑ t ∈ range 301, |(evXpVal evenRows (evFieldXAt evenRows st a j p) p top t : ℝ) -
        2 ^ 40 * evXpEx H κ p top t| ≤ evFLen p / 2 + evSeriesErrL1 H δ κ ε p / 2 ^ 60 := by
  refine le_trans (le_of_eq ?_) (sum_abs_evXVal_sub_le hS hp hH hκ)
  have hx : ∀ t < 301, evXpVal evenRows (evFieldXAt evenRows st a j p) p top t = _ :=
    fun t ht ↦ evXpVal_eq hS hp hg top ht
  rcases evFLen_cases p with h | h
  · cases top
    · rw [sum_range_succ', h]
      simp only [hx _ (by omega : 0 < 301), h, evXpEx]
      norm_num
      refine sum_congr rfl fun t ht ↦ ?_
      rw [hx _ (by have := mem_range.mp ht; omega)]
      simp [h]
    · rw [sum_range_succ, h]
      simp only [hx _ (by omega : 300 < 301), h, evXpEx]
      norm_num
      refine sum_congr rfl fun t ht ↦ ?_
      have ht' := mem_range.mp ht
      rw [hx _ (by omega)]
      simp [h, ht']
  · rw [h]
    refine sum_congr rfl fun t ht ↦ ?_
    rw [hx _ (mem_range.mp ht)]
    simp [evXpEx, h]

omit st a j in
/-- Padding a 300-slot exact series at either end, or retaining a 301-slot series, does not increase
its ℓ¹ size. -/
theorem sum_abs_evXpEx_le (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (p : ℕ) (top : Bool) :
    ∑ i ∈ range 301, |evXpEx H κ p top i| ≤ evSeriesAbs H κ p := by
  unfold evSeriesAbs
  rcases evFLen_cases p with h | h
  · rw [h]
    cases top
    · rw [sum_range_succ' _ 300]
      unfold evXpEx
      simp only [h, show (300 : ℕ) ≠ 301 by norm_num, Bool.false_eq_true, ↓reduceIte,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, abs_zero, add_zero, le_refl]
    · rw [sum_range_succ _ 300]
      unfold evXpEx
      have e2 : ∀ i ∈ range 300, (if evFLen p = 301 then evSeriesEx H κ p i else
          if true = true then (if i < 300 then evSeriesEx H κ p i else 0) else
          if i = 0 then 0 else evSeriesEx H κ p (i - 1)) = evSeriesEx H κ p i := by
        intro i hi
        rw [h, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left (mem_range.mp hi)]
      rw [sum_congr rfl fun i hi ↦ by rw [e2 i hi], h, ite_eq_right (by norm_num),
        ite_eq_left rfl, ite_eq_right (lt_irrefl 300), abs_zero, add_zero]
  · rw [h]
    refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
    unfold evXpEx
    rw [h, ite_eq_left rfl]

end Field

/-! ### The rows of a checked node -/

/-- The exact padded field rows of the component `k` at the scale of the products. -/
def evNodeXex (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (k : ℕ) : ℕ → ℕ → ℝ := fun p i ↦
  evXpEx H κ p (!Nat.beq k 2) i / 2 ^ 16

/-- The exact even field-only rows at the scale of the products. -/
def evNodeFex (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) : ℕ → ℕ → ℝ := fun p i ↦ evSeriesEx H κ p i / 2 ^ 16

/-- The `ℓ¹` bound of an even residual row from the `ℓ¹` errors `sL1` and sizes `xA` of the
field series and the `ℓ¹` errors `cL1` and sizes `cA` of the combinations. -/
def evRowL1 (k : ℕ) (sL1 xA cL1 cA : ℕ → ℝ) : ℝ :=
  evRLen k / 2 ^ 49 + (((prodTerms k).map fun t ↦
      (evFLen t.1 / 2 + sL1 t.1 / 2 ^ 60) * (2 ^ 55 * cA t.2 + cL1 t.2) +
        2 ^ 40 * xA t.1 * cL1 t.2).sum +
    ((onlyTerms k).map fun p ↦ sL1 p).sum) / 2 ^ 116

/-- Placing a nonnegative field-only series at its component-dependent offset cannot increase its
sum over any output range. -/
theorem sum_evOnlyAt_le (F : ℕ → ℕ → ℝ) (hF : ∀ p i, 0 ≤ F p i) (k p n : ℕ) :
    ∑ q ∈ range n, evOnlyAt F k q p ≤ ∑ i ∈ range (evFLen p), F p i := by
  have h := sum_range_shift_le n (evOnlyOff k) (evFLen p) (F p) (hF p)
  refine le_trans (le_of_eq (sum_congr rfl fun q _ ↦ ?_)) h
  unfold evOnlyAt
  by_cases h1 : evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

/-- Every even residual compact row has at most 602 coefficients, supplying the common
convolution-output bound. -/
theorem evRLen_le_602 (k : ℕ) : evRLen k ≤ 602 := by
  rcases evRLen_cases k with h | h <;> omega

section Node

variable {st : ℕ → ℕ} {j lit lit' : ℕ}
  (hc : evNodeCheck evenRows (evStAt j) (evPstAt j) j lit = true)
  (hres : residualRows.nodeCheck st (pstAt j) j lit' = true) {a : ℕ} (ha : a < 19)
include hc hres ha

variable {H δ HA δA : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- **The decoded even row at a coefficient**, with the actual errors of the rounded inputs. -/
theorem abs_evNodeXi_sub_evResEx {k : ℕ} (hk : k < 3) {t : ℕ} (ht : t < evRLen k) :
    |(evNodeXi (evStAt j) (evPstAt j) j a k t : ℝ) / 2 ^ 48 -
        evResEx (evNodeXex H κ k) (nodeGex HA κ) (evNodeFex H κ) k t| ≤
      1 / 2 ^ 49 + evResErr (fun g q ↦ |(nodeGv j g q : ℝ)|) (evNodeXex H κ k)
        (fun p i ↦ |(evNodeXv j a k p i : ℝ) - 2 ^ 56 * evNodeXex H κ k p i|)
        (fun g q ↦ |(nodeGv j g q : ℝ) - 2 ^ 60 * nodeGex HA κ g q|)
        (fun p i ↦ |(evNodeFv j a p i : ℝ) - 2 ^ 116 * evNodeFex H κ p i|) k t / 2 ^ 116 := by
  have hq : t < 602 := lt_of_lt_of_le ht (evRLen_le_602 k)
  have e := evNodeXi_eq_xiVal hc hres ha hk ht
  have h1 := abs_xiVal_sub_le (evNodeT j a k) t
  have h2 := abs_evResTarget_sub_le (xv := evNodeXv j a k) (gv := nodeGv j) (Fv := evNodeFv j a)
    (X := evNodeXex H κ k) (G := nodeGex HA κ) (F := evNodeFex H κ)
    (ex := fun p i ↦ |(evNodeXv j a k p i : ℝ) - 2 ^ 56 * evNodeXex H κ k p i|)
    (eg := fun g q ↦ |(nodeGv j g q : ℝ) - 2 ^ 60 * nodeGex HA κ g q|)
    (eF := fun p i ↦ |(evNodeFv j a p i : ℝ) - 2 ^ 116 * evNodeFex H κ p i|) (k := k) hq
    (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl) (fun _ _ _ _ ↦ le_rfl)
  rw [e]
  set T : ℝ := (evNodeT j a k t : ℝ)
  set R := evResEx (evNodeXex H κ k) (nodeGex HA κ) (evNodeFex H κ) k t
  have e2 : (xiVal (evNodeT j a k) t : ℝ) / 2 ^ 48 - R =
      ((xiVal (evNodeT j a k) t : ℝ) - (T - 2 ^ 143) / 2 ^ 68) / 2 ^ 48 +
        (T - 2 ^ 143 - 2 ^ 116 * R) / 2 ^ 116 := by ring
  rw [e2]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 48)]
    calc _ ≤ (1 / 2) / 2 ^ 48 := div_le_div_of_nonneg_right h1 (by positivity)
      _ = 1 / 2 ^ 49 := by norm_num
  · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 116)]
    exact div_le_div_of_nonneg_right h2 (by positivity)

/-- The `ℓ¹` form, with the actual errors of the rounded inputs. -/
theorem sum_abs_evNodeXi_sub_evResEx {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (evRLen k), |(evNodeXi (evStAt j) (evPstAt j) j a k t : ℝ) / 2 ^ 48 -
        evResEx (evNodeXex H κ k) (nodeGex HA κ) (evNodeFex H κ) k t| ≤
      evRLen k / 2 ^ 49 + (((prodTerms k).map fun t ↦
          (∑ i ∈ range 301, |(evNodeXv j a k t.1 i : ℝ) - 2 ^ 56 * evNodeXex H κ k t.1 i|) *
            (∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ)|) +
          (∑ i ∈ range 301, 2 ^ 56 * |evNodeXex H κ k t.1 i|) *
            (∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ) - 2 ^ 60 * nodeGex HA κ t.2 q|)).sum +
        ((onlyTerms k).map fun p ↦ ∑ i ∈ range (evFLen p),
          |(evNodeFv j a p i : ℝ) - 2 ^ 116 * evNodeFex H κ p i|).sum) / 2 ^ 116 := by
  refine (sum_le_sum fun t ht ↦
    abs_evNodeXi_sub_evResEx hc hres ha hk (mem_range.mp ht)).trans ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_div]
  have hn : (evRLen k : ℝ) * (1 / 2 ^ 49) = evRLen k / 2 ^ 49 := by ring
  rw [hn]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  unfold evResErr
  rw [sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [sum_list_map_comm]
    refine List.sum_le_sum fun t _ ↦ ?_
    rw [sum_add_distrib]
    refine add_le_add ?_ ?_
    · exact sum_rconv_le (fun i _ ↦ abs_nonneg _) (fun q _ ↦ abs_nonneg _)
    · exact sum_rconv_le (fun i _ ↦ by positivity) (fun q _ ↦ abs_nonneg _)
  · rw [sum_list_map_comm]
    exact List.sum_le_sum fun p _ ↦ sum_evOnlyAt_le _ (fun _ _ ↦ abs_nonneg _) k p _

variable (hH : ∀ v < 17, ∀ l < 150,
    |(evStageVal evenKernel (evStAt j) a v l : ℝ) - 2 ^ 83 * H v l| ≤ δ v l)
  (hHA : ∀ v < 6, ∀ l < 150, |(residualKernel.pstageVal (pstAt j) v l : ℝ) - 2 ^ 194 * HA v l| ≤
    δA v l)
  (hκ : ∀ n < 14, |(evNodeConst evenKernel j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n)
include hH hHA hκ

/-- **The `ℓ¹` error of a decoded even residual row of a checked node.** -/
theorem sum_abs_evNodeXi_sub_evResEx_le {k : ℕ} (hk : k < 3) :
    ∑ t ∈ range (evRLen k), |(evNodeXi (evStAt j) (evPstAt j) j a k t : ℝ) / 2 ^ 48 -
        evResEx (evNodeXex H κ k) (nodeGex HA κ) (evNodeFex H κ) k t| ≤
      evRowL1 k (evSeriesErrL1 H δ κ ε) (evSeriesAbs H κ) (comboErrL1 HA δA κ ε)
        (fun g ↦ ∑ t ∈ range (gLen g), |comboEx HA κ g t|) := by
  have hκ' : ∀ n < 13, |(residualKernel.nodeConst j n : ℝ) - 2 ^ 48 * κ n| ≤ ε n :=
    fun n hn ↦ by rw [← evNodeConst_of_ne (by omega)]; exact hκ n (by omega)
  have hG : ∀ p < 11, residualKernel.PPassSpec (pstAt j) (residualKernel.profProgram j p)
      profStageMax := fun p hp ↦ residualKernel_pPassSpec (nodeCheck_coefs hres) hp
  refine (sum_abs_evNodeXi_sub_evResEx hc hres ha (H := H) (HA := HA) (κ := κ) hk).trans ?_
  unfold evRowL1
  refine add_le_add le_rfl (div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by positivity))
  · refine List.sum_le_sum fun t ht ↦ ?_
    obtain ⟨hp, hg⟩ := prodTerms_lt k t ht
    have hS := evNodeCheck_seriesSpec hc ha hp
    have hgd := evSeriesGuard_of_evFieldGuards (evNodeCheck_field hc ha) hp
    have hX := sum_abs_evXpVal_sub_le hS hp hgd hH hκ (!Nat.beq k 2)
    have hC := sum_abs_comboVal_sub_le hG hHA hκ' hg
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
      calc _ ≤ ∑ q ∈ range (gLen t.2), (|(residualRows.comboVal
            (residualRows.profSAt (pstAt j) j) t.2 q : ℝ) - 2 ^ 55 * comboEx HA κ t.2 q| +
            2 ^ 55 * |comboEx HA κ t.2 q|) := sum_le_sum fun q _ ↦ hpt q
        _ = _ + _ := by rw [sum_add_distrib, ← mul_sum]
        _ ≤ comboErrL1 HA δA κ ε t.2 + 2 ^ 55 * (∑ q ∈ range (gLen t.2), |comboEx HA κ t.2 q|) :=
            add_le_add hC le_rfl
        _ = _ := by ring
    have hXA : ∑ i ∈ range 301, 2 ^ 56 * |evNodeXex H κ k t.1 i| ≤
        2 ^ 40 * evSeriesAbs H κ t.1 := by
      have e : ∀ i, 2 ^ 56 * |evNodeXex H κ k t.1 i| = 2 ^ 40 * |evXpEx H κ t.1 (!Nat.beq k 2) i| :=
        fun i ↦ by
          unfold evNodeXex
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 16)]
          ring
      rw [sum_congr rfl fun i _ ↦ e i, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_abs_evXpEx_le H κ t.1 _) (by positivity)
    have hX' : ∑ i ∈ range 301, |(evNodeXv j a k t.1 i : ℝ) - 2 ^ 56 * evNodeXex H κ k t.1 i| ≤
        evFLen t.1 / 2 + evSeriesErrL1 H δ κ ε t.1 / 2 ^ 60 := by
      have e : ∀ x : ℝ, (2 : ℝ) ^ 56 * (x / 2 ^ 16) = 2 ^ 40 * x := fun x ↦ by ring
      refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_)) hX
      unfold evNodeXv evNodeXex
      rw [e]
    have h0 : 0 ≤ ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ)| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have h0' : 0 ≤ ∑ q ∈ range 302, |(nodeGv j t.2 q : ℝ) - 2 ^ 60 * nodeGex HA κ t.2 q| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have h0x : 0 ≤ ∑ i ∈ range 301,
        |(evNodeXv j a k t.1 i : ℝ) - 2 ^ 56 * evNodeXex H κ k t.1 i| :=
      sum_nonneg fun _ _ ↦ abs_nonneg _
    have hfl : (0 : ℝ) ≤ evFLen t.1 / 2 + evSeriesErrL1 H δ κ ε t.1 / 2 ^ 60 := h0x.trans hX'
    have hxa : (0 : ℝ) ≤ 2 ^ 40 * evSeriesAbs H κ t.1 := by
      unfold evSeriesAbs; positivity
    dsimp only
    rw [show 2 ^ 40 * evSeriesAbs H κ t.1 * comboErrL1 HA δA κ ε t.2 =
      (2 ^ 40 * evSeriesAbs H κ t.1) * comboErrL1 HA δA κ ε t.2 by ring]
    exact add_le_add (mul_le_mul hX' hA h0 hfl) (mul_le_mul hXA hE h0' hxa)
  · refine List.sum_le_sum fun p hp ↦ ?_
    have hp' := onlyTerms_lt k p hp
    refine le_trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
      (sum_abs_evFieldSeries_sub_le (evNodeCheck_seriesSpec hc ha hp') hp' hH hκ)
    have e : ∀ x : ℝ, (2 : ℝ) ^ 116 * (x / 2 ^ 16) = 2 ^ 100 * x := fun x ↦ by ring
    unfold evNodeFv evNodeFex
    rw [e]

end Node

end NavierStokes.Nonuniqueness.EvenResidual
