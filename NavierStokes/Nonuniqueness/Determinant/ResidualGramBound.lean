/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualGramError

/-!
# The split Gram entries from pointwise node errors

`abs_splitGram_sub_le` bounds the error of a rounded split Gram entry by the rank-one forms `Q⁺`
of the node errors and of the rounded values, the defect bounds and the wrong-parity part. With
pointwise bounds `|X - X̂| ≤ e_x(i)`, `|Y - Ŷ| ≤ e_y(i)`, `|Ẑ| ≤ e_x(i)`, `|Ẑ_y| ≤ e_y(i)` at
the `β` node `i`, weights summing to `1`, `|M_i| ≤ A τ_i` and `|d_i| ≤ d_R τ_i`, every term is
explicit in `S = ∑_i τ_i (e_x(i) + A e_y(i))²` and `S_y = ∑_i τ_i e_y(i)²`, except `Q⁺(X̂)`, which
is the kernel entry less the kernel defect sum plus `Q⁺(Ẑ)` (`qPlus_eq_kernel`), and the
weighted defect sums of the rounded pressure values (**`abs_splitForm_sub_kernel_le`**).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Finset

variable {ι κ ν α : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
variable (w : ν → ℝ) (τ C M : ι → ℝ)

/-- `Q⁺` from pointwise bounds of the two arguments. -/
theorem qPlus_le_of_abs (hw : ∀ n, 0 ≤ w n) (hτ : ∀ i, 0 < τ i) {A : ℝ}
    (hM : ∀ i, |M i| ≤ A * τ i) {ex ey : ι → ℝ} {x y : ν → ι → κ → ℝ}
    (hx : ∀ n i k, |x n i k| ≤ ex i) (hy : ∀ n i k, |y n i k| ≤ ey i) :
    qPlus w τ M x y ≤ (∑ n, w n) * Fintype.card κ * ∑ i, τ i * (ex i + A * ey i) ^ 2 := by
  unfold qPlus
  rw [mul_assoc, sum_mul]
  refine sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (hw n)
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  have hb : ∀ k, τ i * (x n i k + M i / τ i * y n i k) ^ 2 ≤ τ i * (ex i + A * ey i) ^ 2 := by
    intro k
    refine mul_le_mul_of_nonneg_left ?_ (hτ i).le
    have ha : |M i / τ i| ≤ A := by
      rw [abs_div, abs_of_pos (hτ i), div_le_iff₀ (hτ i)]; exact hM i
    have h1 : |x n i k + M i / τ i * y n i k| ≤ ex i + A * ey i := by
      calc |x n i k + M i / τ i * y n i k| ≤ |x n i k| + |M i / τ i| * |y n i k| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ex i + A * ey i := by
            gcongr
            · exact hx n i k
            · exact le_trans (abs_nonneg _) ha
            · exact hy n i k
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc ∑ k, τ i * (x n i k + M i / τ i * y n i k) ^ 2 ≤ ∑ _k : κ, τ i * (ex i + A * ey i) ^ 2 :=
        sum_le_sum fun k _ ↦ hb k
    _ = Fintype.card κ * (τ i * (ex i + A * ey i) ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]

/-- The defect bound from a pointwise bound of its first argument. -/
theorem defectBound_le_of_abs (hw : ∀ n, 0 ≤ w n) {dR : ℝ}
    (hd : ∀ i, |splitDefect τ C M i| ≤ dR * τ i) {ey : ι → ℝ} {y y' : ν → ι → κ → ℝ}
    (hy : ∀ n i k, |y n i k| ≤ ey i) {t' : ℝ} (ht' : 0 < t') :
    defectBound w τ C M y y' t' ≤
      t' * dR * (∑ n, w n) * Fintype.card κ * ∑ i, τ i * ey i ^ 2 +
        (∑ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * y' n i k ^ 2) / t' := by
  unfold defectBound
  have e : ∀ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * (t' * y n i k ^ 2 + y' n i k ^ 2 / t') =
      t' * (w n * ∑ i, ∑ k, |splitDefect τ C M i| * y n i k ^ 2) +
        (w n * ∑ i, ∑ k, |splitDefect τ C M i| * y' n i k ^ 2) / t' := by
    intro n
    simp only [mul_add, sum_add_distrib, mul_sum, sum_div]
    congr 1 <;> refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_ <;> ring
  rw [sum_congr rfl fun n _ ↦ e n, sum_add_distrib, ← mul_sum, ← sum_div]
  refine add_le_add ?_ le_rfl
  rw [show t' * dR * (∑ n, w n) * Fintype.card κ * ∑ i, τ i * ey i ^ 2 =
    t' * ∑ n, w n * (dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2) by rw [← sum_mul]; ring]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun n _ ↦ ?_) ht'.le
  refine mul_le_mul_of_nonneg_left ?_ (hw n)
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  calc ∑ k, |splitDefect τ C M i| * y n i k ^ 2 ≤ ∑ _k : κ, dR * τ i * ey i ^ 2 := by
        refine sum_le_sum fun k _ ↦ ?_
        have h1 : y n i k ^ 2 ≤ ey i ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy n i k) 2
        exact mul_le_mul (hd i) h1 (sq_nonneg _) (le_trans (abs_nonneg _) (hd i))
    _ = dR * Fintype.card κ * (τ i * ey i ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- The weighted defect sum of the squares of a pointwise bounded array. -/
theorem sum_defect_sq_le (hw : ∀ n, 0 ≤ w n) {dR : ℝ}
    (hd : ∀ i, |splitDefect τ C M i| ≤ dR * τ i) {ey : ι → ℝ} {y : ν → ι → κ → ℝ}
    (hy : ∀ n i k, |y n i k| ≤ ey i) :
    ∑ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * y n i k ^ 2 ≤
      (∑ n, w n) * (dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2) := by
  rw [sum_mul]
  refine sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (hw n)
  rw [mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  calc ∑ k, |splitDefect τ C M i| * y n i k ^ 2 ≤ ∑ _k : κ, dR * τ i * ey i ^ 2 := by
        refine sum_le_sum fun k _ ↦ ?_
        have h1 : y n i k ^ 2 ≤ ey i ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hy n i k) 2
        exact mul_le_mul (hd i) h1 (sq_nonneg _) (le_trans (abs_nonneg _) (hd i))
    _ = dR * Fintype.card κ * (τ i * ey i ^ 2) := by
        rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- With auxiliary parameter one, the symmetric defect allowance is exactly the sum of the two
absolute-defect-weighted pressure square sums. -/
theorem defectBound_one_eq (y y' : ν → ι → κ → ℝ) :
    defectBound w τ C M y y' 1 = ∑ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * y n i k ^ 2 +
      ∑ n, w n * ∑ i, ∑ k, |splitDefect τ C M i| * y' n i k ^ 2 := by
  unfold defectBound
  rw [← sum_add_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  ring

/-- `Q⁺` of the rounded values from the kernel entry and the kernel defect sum. -/
theorem qPlus_eq_kernel (hτ : ∀ i, τ i ≠ 0) (x y z zy : ν → ι → κ → ℝ) :
    qPlus w τ M x y = (splitForm w τ C M x y x y - splitForm w τ C M z zy z zy) -
      (defectForm w τ C M y y - defectForm w τ C M zy zy) + qPlus w τ M z zy := by
  rw [qPlus_eq w τ C M hτ, qPlus_eq w τ C M hτ]
  ring

variable (w' : ν → ℝ)

/-- **A split Gram entry from the rounded values with pointwise errors.** -/
theorem abs_splitForm_sub_kernel_le (X Y Xh Yh Zh Zyh : α → ν → ι → κ → ℝ) {η A dR t t' : ℝ}
    {ex ey : ι → ℝ} (hw' : ∀ n, 0 ≤ w' n) (hη : ∀ n, |w' n - w n| ≤ η * w n)
    (hsum : ∑ n, w' n = 1) (hτ : ∀ i, 0 < τ i) (hM : ∀ i, |M i| ≤ A * τ i)
    (hd : ∀ i, |splitDefect τ C M i| ≤ dR * τ i) (ht : 0 < t) (ht' : 0 < t') (a b : α)
    (hF : ∀ n, 2 * |splitInner τ C M (X a) (Y a) (X b) (Y b) n| ≤
      splitInner τ C M (X a) (Y a) (X a) (Y a) n + splitInner τ C M (X b) (Y b) (X b) (Y b) n)
    (hx : ∀ c ∈ ({a, b} : Set α), ∀ n i k, |X c n i k - Xh c n i k| ≤ ex i)
    (hy : ∀ c ∈ ({a, b} : Set α), ∀ n i k, |Y c n i k - Yh c n i k| ≤ ey i)
    (hz : ∀ c ∈ ({a, b} : Set α), ∀ n i k, |Zh c n i k| ≤ ex i)
    (hzy : ∀ c ∈ ({a, b} : Set α), ∀ n i k, |Zyh c n i k| ≤ ey i)
    {Qa Qb Pa Pb : ℝ} (hQa : qPlus w' τ M (Xh a) (Yh a) ≤ Qa)
    (hQb : qPlus w' τ M (Xh b) (Yh b) ≤ Qb)
    (hPa : ∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * Yh a n i k ^ 2 ≤ Pa)
    (hPb : ∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * Yh b n i k ^ 2 ≤ Pb) :
    |splitForm w τ C M (X a) (Y a) (X b) (Y b) -
        (splitForm w' τ C M (Xh a) (Yh a) (Xh b) (Yh b) -
          splitForm w' τ C M (Zh a) (Zyh a) (Zh b) (Zyh b))| ≤
      η / 2 * (splitForm w τ C M (X a) (Y a) (X a) (Y a) +
          splitForm w τ C M (X b) (Y b) (X b) (Y b)) +
        (t * (Fintype.card κ * ∑ i, τ i * (ex i + A * ey i) ^ 2) + Qb / t +
          (t' * dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2 + Pb / t')) / 2 +
        (t * (Fintype.card κ * ∑ i, τ i * (ex i + A * ey i) ^ 2) + Qa / t +
          (t' * dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2 + Pa / t')) / 2 +
        2 * (Fintype.card κ * ∑ i, τ i * (ex i + A * ey i) ^ 2 +
          dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2) := by
  have hma : a ∈ ({a, b} : Set α) := Or.inl rfl
  have hmb : b ∈ ({a, b} : Set α) := Or.inr rfl
  have hmain := abs_splitGram_sub_le w w' τ C M X Y Xh Yh Zh Zyh hw' hη hτ ht ht' a b hF
  set c : ℝ := (Fintype.card κ : ℝ)
  set S : ℝ := ∑ i, τ i * (ex i + A * ey i) ^ 2
  set SY : ℝ := ∑ i, τ i * ey i ^ 2
  have hD : ∀ u ∈ ({a, b} : Set α), qPlus w' τ M (X u - Xh u) (Y u - Yh u) ≤ c * S := by
    intro u hu
    have := qPlus_le_of_abs w' τ M hw' hτ hM (x := X u - Xh u) (y := Y u - Yh u)
      (fun n i k ↦ hx u hu n i k) (fun n i k ↦ hy u hu n i k)
    rwa [hsum, one_mul] at this
  have hZ : ∀ u ∈ ({a, b} : Set α), qPlus w' τ M (Zh u) (Zyh u) ≤ c * S := by
    intro u hu
    have := qPlus_le_of_abs w' τ M hw' hτ hM (x := Zh u) (y := Zyh u)
      (fun n i k ↦ hz u hu n i k) (fun n i k ↦ hzy u hu n i k)
    rwa [hsum, one_mul] at this
  have hDB : ∀ u ∈ ({a, b} : Set α), ∀ (y' : ν → ι → κ → ℝ) {s : ℝ}, 0 < s →
      defectBound w' τ C M (Y u - Yh u) y' s ≤
        s * dR * c * SY + (∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * y' n i k ^ 2) / s := by
    intro u hu y' s hs
    have := defectBound_le_of_abs w' τ C M hw' hd (y := Y u - Yh u) (y' := y')
      (fun n i k ↦ hy u hu n i k) hs
    rwa [hsum, mul_one] at this
  have hsq : ∀ (y : ν → ι → κ → ℝ), (∀ n i k, |y n i k| ≤ ey i) →
      (∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * y n i k ^ 2) ≤ dR * c * SY := by
    intro y hy'
    have := sum_defect_sq_le w' τ C M hw' hd hy'
    rwa [hsum, one_mul] at this
  have hDZ : defectBound w' τ C M (Zyh a) (Zyh b) 1 ≤ 2 * (dR * c * SY) := by
    rw [defectBound_one_eq]
    linarith [hsq (Zyh a) (hzy a hma), hsq (Zyh b) (hzy b hmb)]
  have hDD : defectBound w' τ C M (Y a - Yh a) (Y b - Yh b) 1 ≤ 2 * (dR * c * SY) := by
    rw [defectBound_one_eq]
    linarith [hsq (Y a - Yh a) (hy a hma), hsq (Y b - Yh b) (hy b hmb)]
  have hZab : 2 * |splitForm w' τ C M (Zh a) (Zyh a) (Zh b) (Zyh b)| ≤ 2 * (c * S) +
      2 * (dR * c * SY) := by
    have h := two_mul_abs_splitForm_le w' τ C M hw' hτ (Zh a) (Zyh a) (Zh b) (Zyh b) one_pos
      one_pos
    rw [one_mul, div_one] at h
    linarith [hZ a hma, hZ b hmb, hDZ]
  have hS0 : 0 ≤ c * S := le_trans (qPlus_nonneg w' τ M hw' (fun i ↦ (hτ i).le) _ _) (hD a hma)
  have hA1 := hDB a hma (Yh b) ht'
  have hA2 := hDB b hmb (Yh a) ht'
  have hQ1 : Qb / t ≥ qPlus w' τ M (Xh b) (Yh b) / t := div_le_div_of_nonneg_right hQb ht.le
  have hQ2 : Qa / t ≥ qPlus w' τ M (Xh a) (Yh a) / t := div_le_div_of_nonneg_right hQa ht.le
  have hP1 : Pb / t' ≥ (∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * Yh b n i k ^ 2) / t' :=
    div_le_div_of_nonneg_right hPb ht'.le
  have hP2 : Pa / t' ≥ (∑ n, w' n * ∑ i, ∑ k, |splitDefect τ C M i| * Yh a n i k ^ 2) / t' :=
    div_le_div_of_nonneg_right hPa ht'.le
  have hDa := hD a hma
  have hDb := hD b hmb
  have htD1 : t * qPlus w' τ M (X a - Xh a) (Y a - Yh a) ≤ t * (c * S) :=
    mul_le_mul_of_nonneg_left hDa ht.le
  have htD2 : t * qPlus w' τ M (X b - Xh b) (Y b - Yh b) ≤ t * (c * S) :=
    mul_le_mul_of_nonneg_left hDb ht.le
  have e1 : t' * dR * c * SY = t' * dR * Fintype.card κ * ∑ i, τ i * ey i ^ 2 := rfl
  refine hmain.trans ?_
  rw [← e1]
  nlinarith [abs_nonneg (splitForm w' τ C M (Zh a) (Zyh a) (Zh b) (Zyh b))]

end NavierStokes.Nonuniqueness.Determinant
