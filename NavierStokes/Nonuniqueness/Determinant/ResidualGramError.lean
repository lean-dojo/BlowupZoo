/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Determinant.ResidualSplitBound

/-!
# The error of a rounded split Gram matrix

The exact Gram entries are the split form `G_ab = Φ_w(X_a; X_b)` of the exact node values with the
exact weights `w` in `θ`; the kernel computes `K_ab = Φ_{w'}(X'_a; X'_b) - Φ_{w'}(Z_a; Z_b)` from
rounded rows (their values `X'` and the values `Z` of their parts of the other symmetry) with the
weights `w'` of the rounded moments. Three errors separate them (`abs_splitGram_sub_le`):

* the weights, `|w'_n - w_n| ≤ η w_n`: at most `η (G_aa + G_bb) / 2`, since every inner form
  `F_n(a, b)` (the split sum at the node `θ_n`) satisfies `2 |F_n(a, b)| ≤ F_n(a, a) + F_n(b, b)`;
* the rows, `Δ = X - X'`: `Φ_{w'}(Δ_a; X'_b) + Φ_{w'}(X'_a; Δ_b) + Φ_{w'}(Δ_a; Δ_b)`, each bounded
  by `two_mul_abs_splitForm_le`;
* the parts of the other symmetry, `Φ_{w'}(Z_a; Z_b)`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open Finset

variable {ι κ ν α : Type*} [Fintype ι] [Fintype κ] [Fintype ν]

/-- The inner form of the split form at the node `n`. -/
def splitInner (τ C M : ι → ℝ) (x y x' y' : ν → ι → κ → ℝ) (n : ν) : ℝ :=
  ∑ i, ∑ k, (τ i * (x n i k * x' n i k) + C i * (y n i k * y' n i k) +
    M i * (x n i k * y' n i k + x' n i k * y n i k))

/-- The split Gram form is the angular weighted sum of its radial/component inner forms, separating
angular weight perturbations from row errors. -/
theorem splitForm_eq_sum_inner (w : ν → ℝ) (τ C M : ι → ℝ) (x y x' y' : ν → ι → κ → ℝ) :
    splitForm w τ C M x y x' y' = ∑ n, w n * splitInner τ C M x y x' y' n := rfl

/-- The split Gram form is symmetric in its two velocity/pressure arguments, including its two mixed
cross terms. -/
theorem splitForm_symm (w : ν → ℝ) (τ C M : ι → ℝ) (x y x' y' : ν → ι → κ → ℝ) :
    splitForm w τ C M x y x' y' = splitForm w τ C M x' y' x y := by
  unfold splitForm
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

/-- The change of the weights: `|Φ_w - Φ_{w'}| ≤ η (Φ_w(a; a) + Φ_w(b; b)) / 2`. -/
theorem abs_splitForm_sub_weights_le (w w' : ν → ℝ) (τ C M : ι → ℝ)
    (x y x' y' : ν → ι → κ → ℝ) {η : ℝ} (hη : ∀ n, |w' n - w n| ≤ η * w n)
    (hF : ∀ n, 2 * |splitInner τ C M x y x' y' n| ≤
      splitInner τ C M x y x y n + splitInner τ C M x' y' x' y' n) :
    |splitForm w τ C M x y x' y' - splitForm w' τ C M x y x' y'| ≤
      η / 2 * (splitForm w τ C M x y x y + splitForm w τ C M x' y' x' y') := by
  simp only [splitForm_eq_sum_inner, ← sum_sub_distrib, ← sub_mul]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ ↦ ?_
  rw [abs_mul, abs_sub_comm]
  have h1 := hη n
  have h2 := hF n
  have h0 : 0 ≤ |splitInner τ C M x y x' y' n| := abs_nonneg _
  have hη0 : 0 ≤ η * w n := le_trans (abs_nonneg _) h1
  calc |w' n - w n| * |splitInner τ C M x y x' y' n|
      ≤ η * w n * |splitInner τ C M x y x' y' n| := mul_le_mul_of_nonneg_right h1 h0
    _ ≤ η * w n * ((splitInner τ C M x y x y n + splitInner τ C M x' y' x' y' n) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hη0
    _ = η / 2 * (w n * splitInner τ C M x y x y n) +
        η / 2 * (w n * splitInner τ C M x' y' x' y' n) := by ring

/-- The bilinear expansion of the rounding of both arguments. -/
theorem splitForm_sub_rounded (w : ν → ℝ) (τ C M : ι → ℝ) (x y x' y' u v u' v' : ν → ι → κ → ℝ) :
    splitForm w τ C M x y x' y' - splitForm w τ C M u v u' v' =
      splitForm w τ C M (x - u) (y - v) u' v' + splitForm w τ C M u v (x' - u') (y' - v') +
        splitForm w τ C M (x - u) (y - v) (x' - u') (y' - v') := by
  simp only [splitForm, Pi.sub_apply, ← sum_sub_distrib, ← sum_add_distrib, ← mul_sub,
    ← mul_add]
  refine sum_congr rfl fun n _ ↦ ?_
  congr 1
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun k _ ↦ ?_
  ring

/-- **The error of a rounded split Gram entry.** With nonnegative rounded weights `w'` within
`η w` of `w`, inner forms obeying the Cauchy-Schwarz bound, and `t, t' > 0`:
`|Φ_w(X_a; X_b) - (Φ_{w'}(X'_a; X'_b) - Φ_{w'}(Z_a; Z_b))|` is at most
`η (G_aa + G_bb)/2 + (t Q⁺(Δ_a) + Q⁺(X'_b)/t + D_{t'}(Δ_a, X'_b))/2
  + (t Q⁺(Δ_b) + Q⁺(X'_a)/t + D_{t'}(Δ_b, X'_a))/2 + (Q⁺(Δ_a) + Q⁺(Δ_b) + D_1(Δ_a, Δ_b))/2
  + |Φ_{w'}(Z_a; Z_b)|`, `Δ = X - X'`. -/
theorem abs_splitGram_sub_le (w w' : ν → ℝ) (τ C M : ι → ℝ) (X Y X' Y' Z Zy : α → ν → ι → κ → ℝ)
    {η t t' : ℝ} (hw' : ∀ n, 0 ≤ w' n) (hη : ∀ n, |w' n - w n| ≤ η * w n)
    (hτ : ∀ i, 0 < τ i) (ht : 0 < t) (ht' : 0 < t') (a b : α)
    (hF : ∀ n, 2 * |splitInner τ C M (X a) (Y a) (X b) (Y b) n| ≤
      splitInner τ C M (X a) (Y a) (X a) (Y a) n + splitInner τ C M (X b) (Y b) (X b) (Y b) n) :
    |splitForm w τ C M (X a) (Y a) (X b) (Y b) -
        (splitForm w' τ C M (X' a) (Y' a) (X' b) (Y' b) -
          splitForm w' τ C M (Z a) (Zy a) (Z b) (Zy b))| ≤
      η / 2 * (splitForm w τ C M (X a) (Y a) (X a) (Y a) +
          splitForm w τ C M (X b) (Y b) (X b) (Y b)) +
        (t * qPlus w' τ M (X a - X' a) (Y a - Y' a) + qPlus w' τ M (X' b) (Y' b) / t +
          defectBound w' τ C M (Y a - Y' a) (Y' b) t') / 2 +
        (t * qPlus w' τ M (X b - X' b) (Y b - Y' b) + qPlus w' τ M (X' a) (Y' a) / t +
          defectBound w' τ C M (Y b - Y' b) (Y' a) t') / 2 +
        (qPlus w' τ M (X a - X' a) (Y a - Y' a) + qPlus w' τ M (X b - X' b) (Y b - Y' b) +
          defectBound w' τ C M (Y a - Y' a) (Y b - Y' b) 1) / 2 +
        |splitForm w' τ C M (Z a) (Zy a) (Z b) (Zy b)| := by
  have h1 := abs_splitForm_sub_weights_le w w' τ C M (X a) (Y a) (X b) (Y b) hη hF
  have hexp := splitForm_sub_rounded w' τ C M (X a) (Y a) (X b) (Y b) (X' a) (Y' a) (X' b) (Y' b)
  have e1 := two_mul_abs_splitForm_le w' τ C M hw' hτ (X a - X' a) (Y a - Y' a) (X' b) (Y' b)
    ht ht'
  have e2 := two_mul_abs_splitForm_le w' τ C M hw' hτ (X b - X' b) (Y b - Y' b) (X' a) (Y' a)
    ht ht'
  have e3 := two_mul_abs_splitForm_le w' τ C M hw' hτ (X a - X' a) (Y a - Y' a) (X b - X' b)
    (Y b - Y' b) one_pos one_pos
  rw [splitForm_symm w' τ C M (X' a) (Y' a) (X b - X' b) (Y b - Y' b)] at hexp
  simp only [one_mul, div_one] at e3
  have habs : ∀ p q r : ℝ, |p + q + r| ≤ |p| + |q| + |r| := fun p q r ↦
    (abs_add_le _ _).trans (by linarith [abs_add_le p q])
  have hrows := habs (splitForm w' τ C M (X a - X' a) (Y a - Y' a) (X' b) (Y' b))
    (splitForm w' τ C M (X b - X' b) (Y b - Y' b) (X' a) (Y' a))
    (splitForm w' τ C M (X a - X' a) (Y a - Y' a) (X b - X' b) (Y b - Y' b))
  rw [← hexp] at hrows
  calc |splitForm w τ C M (X a) (Y a) (X b) (Y b) -
        (splitForm w' τ C M (X' a) (Y' a) (X' b) (Y' b) -
          splitForm w' τ C M (Z a) (Zy a) (Z b) (Zy b))|
      = |(splitForm w τ C M (X a) (Y a) (X b) (Y b) -
          splitForm w' τ C M (X a) (Y a) (X b) (Y b)) +
          (splitForm w' τ C M (X a) (Y a) (X b) (Y b) -
            splitForm w' τ C M (X' a) (Y' a) (X' b) (Y' b)) +
          splitForm w' τ C M (Z a) (Zy a) (Z b) (Zy b)| := by ring_nf
    _ ≤ _ := (habs _ _ _).trans (by linarith)

end NavierStokes.Nonuniqueness.Determinant
