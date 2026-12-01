/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualNodeRows

/-!
# The exact rows of a node and the `ℓ¹` bound of a residual row

The exact padded field rows `nodeXex`, the exact profile combinations `nodeGex` and the exact
field-only rows `nodeFex` are the rows a decoded residual row of a node is compared with, and
`rowL1` bounds the `ℓ¹` error of a residual row from the `ℓ¹` errors and sizes of the field
series and of the profile combinations. The profile combinations vanish past their lengths
(`comboEx_eq_zero_of_le`, `nodeGv_eq_zero_of_le`, `gLen_le`, `sum_range_302_eq`), and the
field-only rows and padded field rows are bounded by their series (`sum_onlyAt_le`,
`sum_abs_xpEx_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics Finset ResidualRows

/-- The exact padded field rows of the component `k`. -/
def nodeXex (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) (k : ℕ) : ℕ → ℕ → ℝ := fun p i ↦
  xpEx H κ p (Nat.beq k 2) i

/-- The exact profile combinations at the scale `2^60` of the products. -/
def nodeGex (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) : ℕ → ℕ → ℝ := fun g t ↦ comboEx HA κ g t / 2 ^ 5

/-- The exact field-only rows. -/
def nodeFex (H : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) : ℕ → ℕ → ℝ := fun p i ↦ seriesEx H κ p i

/-- The `ℓ¹` bound of a residual row from the `ℓ¹` errors `sL1` and sizes `xA` of the field
series and the `ℓ¹` errors `cL1` and sizes `cA` of the combinations. -/
def rowL1 (k : ℕ) (sL1 xA cL1 cA : ℕ → ℝ) : ℝ :=
  rLen k / 2 ^ 49 + (((prodTerms k).map fun t ↦
      (fLen t.1 / 2 + sL1 t.1 / 2 ^ 44) * (2 ^ 55 * cA t.2 + cL1 t.2) +
        2 ^ 56 * xA t.1 * cL1 t.2).sum +
    2 ^ 16 * ((onlyTerms k).map fun p ↦ sL1 p).sum) / 2 ^ 116

/-- For nonnegative `F`, the field-only row `p` placed for the component `k` has at most
the sum of `F p` over its `fLen p` coefficients. -/
theorem sum_onlyAt_le (F : ℕ → ℕ → ℝ) (hF : ∀ p i, 0 ≤ F p i) (k p n : ℕ) :
    ∑ q ∈ range n, onlyAt F k q p ≤ ∑ i ∈ range (fLen p), F p i := by
  have h := sum_range_shift_le n (onlyOff k) (fLen p) (F p) (hF p)
  refine le_trans (le_of_eq (sum_congr rfl fun q _ ↦ ?_)) h
  unfold onlyAt
  by_cases h1 : onlyOff k ≤ q ∧ q - onlyOff k < fLen p
  · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, by omega⟩]
  · rw [ite_eq_right h1, ite_eq_right (by omega)]

section Node

variable {j : ℕ} {H δ HA δA : ℕ → ℕ → ℝ} {κ ε : ℕ → ℝ}

/-- The exact profile combination `g` vanishes at the coefficients `t ≥ gLen g`. -/
theorem comboEx_eq_zero_of_le (HA : ℕ → ℕ → ℝ) (κ : ℕ → ℝ) {g : ℕ} (hg : g < 14) {t : ℕ}
    (ht : gLen g ≤ t) : comboEx HA κ g t = 0 := by
  unfold comboEx
  refine List.sum_eq_zero fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have := (comboTerms_shape g hg x hx).2
  unfold pShiftEx
  rw [ite_eq_right (by omega), mul_zero]

/-- The rounded profile combination `g` of a node vanishes at the coefficients
`t ≥ gLen g`. -/
theorem nodeGv_eq_zero_of_le {g : ℕ} (hg : g < 14) {t : ℕ} (ht : gLen g ≤ t) :
    nodeGv j g t = 0 := by
  unfold nodeGv
  rw [comboVal_eq]
  have h0 : ((comboTerms g).map fun x ↦ x.1 * residualRows.pvShift
      (residualRows.profSAt (pstAt j) j) x.2.1 x.2.2 t).sum = 0 := by
    refine List.sum_eq_zero fun y hy ↦ ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have := (comboTerms_shape g hg x hx).2
    unfold ResidualRows.pvShift
    rw [ite_eq_right (by omega), mul_zero]
  rw [h0]
  unfold roundShift
  norm_num

/-- The profile combinations have `301` or `302` coefficients. -/
theorem gLen_le (g : ℕ) : 301 ≤ gLen g ∧ gLen g ≤ 302 := by
  unfold gLen
  cases (Nat.beq g 3 || Nat.beq g 9 || Nat.beq g 10 || Nat.beq g 11 || Nat.beq g 13) <;> simp

/-- A sum over `302` coefficients of a row that vanishes from `gLen g` on is its sum over
`gLen g` coefficients. -/
theorem sum_range_302_eq {f : ℕ → ℝ} {g : ℕ} (hf : ∀ t, gLen g ≤ t → f t = 0) :
    ∑ t ∈ range 302, f t = ∑ t ∈ range (gLen g), f t := by
  have h := gLen_le g
  rcases (show gLen g = 301 ∨ gLen g = 302 by omega) with e | e
  · rw [e, sum_range_succ, hf 301 (by omega), add_zero]
  · rw [e]

/-- The exact padded field row has at most the `ℓ¹` size of its series. -/
theorem sum_abs_xpEx_le (p : ℕ) (top : Bool) :
    ∑ i ∈ range 301, |xpEx H κ p top i| ≤ ∑ u ∈ range (fLen p), |seriesEx H κ p u| := by
  rcases fLen_cases p with h | h
  · rw [h]
    cases top
    · rw [sum_range_succ' _ 300]
      unfold xpEx
      simp only [h, show (300 : ℕ) ≠ 301 by norm_num, Bool.false_eq_true, ↓reduceIte,
        Nat.add_one_ne_zero, Nat.add_sub_cancel, abs_zero, add_zero, le_refl]
    · rw [sum_range_succ _ 300]
      unfold xpEx
      have e2 : ∀ i ∈ range 300, (if fLen p = 301 then seriesEx H κ p i else if true = true then
          (if i < 300 then seriesEx H κ p i else 0) else
          if i = 0 then 0 else seriesEx H κ p (i - 1)) = seriesEx H κ p i := by
        intro i hi
        rw [h, ite_eq_right (by norm_num), ite_eq_left rfl, ite_eq_left (mem_range.mp hi)]
      rw [sum_congr rfl fun i hi ↦ by rw [e2 i hi], h, ite_eq_right (by norm_num), ite_eq_left rfl,
        ite_eq_right (lt_irrefl 300), abs_zero, add_zero]
  · rw [h]
    refine le_of_eq (sum_congr rfl fun i _ ↦ ?_)
    unfold xpEx
    rw [h, ite_eq_left rfl]

end Node

end NavierStokes.Nonuniqueness.Determinant
