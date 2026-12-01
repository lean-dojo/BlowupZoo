/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.Determinant.ResidualRowsSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualInstance
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# The products of the residual rows against exact rows

The integer residual row `resTarget xv gv Fv k` of the kernel (the products of the rounded field
rows `xv` with the profile combinations `gv` and the field-only values `Fv`) is `2^143` plus
`2^116` times the exact row `resEx X G F k` (the same products of real rows `X`, `G`, `F`) up to the
convolutions of the errors with the other factor (`abs_resTarget_sub_le`); summed over the
coefficients the convolutions are products of the row sums (`sum_rconv_le`). The rounding to the
pairing grid adds `1/2` (`abs_xiVal_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Determinant

open CAS.Numerics (zConv)
open Finset ResidualRows

/-- The convolution of two real rows. -/
def rconv (n m : ℕ) (a b : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ i ∈ range n, ∑ j ∈ range m, if i + j = q then a i * b j else 0

/-- The field-only value of the component `k` at the coefficient `q`. -/
def onlyAt (F : ℕ → ℕ → ℝ) (k q p : ℕ) : ℝ :=
  if onlyOff k ≤ q ∧ q - onlyOff k < fLen p then F p (q - onlyOff k) else 0

/-- The exact residual row: the products of the field rows `X` with the combinations `G`, and
the field-only rows `F` in their place. -/
def resEx (X G F : ℕ → ℕ → ℝ) (k q : ℕ) : ℝ :=
  ((prodTerms k).map fun t ↦ rconv 301 302 (X t.1) (G t.2) q).sum +
    ((onlyTerms k).map fun p ↦ onlyAt F k q p).sum

/-- The error bound of a residual row coefficient. -/
def resErr (gabs : ℕ → ℕ → ℝ) (X ex eg eF : ℕ → ℕ → ℝ) (k q : ℕ) : ℝ :=
  ((prodTerms k).map fun t ↦ rconv 301 302 (ex t.1) (gabs t.2) q +
      rconv 301 302 (fun i ↦ 2 ^ 56 * |X t.1 i|) (eg t.2) q).sum +
    2 ^ 16 * ((onlyTerms k).map fun p ↦ onlyAt eF k q p).sum

/-- Integer convolution casts to the corresponding convolution of real coefficient rows. -/
theorem cast_zconv (n m : ℕ) (a b : ℕ → ℤ) (q : ℕ) :
    ((zConv n m a b q : ℤ) : ℝ) = rconv n m (fun i ↦ (a i : ℝ)) (fun j ↦ (b j : ℝ)) q := by
  unfold zConv rconv
  push_cast
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

/-- The magnitude of a finite convolution coefficient is bounded by the convolution of the absolute
coefficient rows, isolating the nonnegative error propagation used by the residual products. -/
theorem abs_rconv_le_rconv_abs (n m : ℕ) (a b : ℕ → ℝ) (q : ℕ) :
    |rconv n m a b q| ≤ rconv n m (fun i ↦ |a i|) (fun j ↦ |b j|) q := by
  unfold rconv
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
  split_ifs <;> simp [abs_mul]

/-- Finite convolution is monotone in both rows when the original rows are nonnegative on their
respective windows. -/
theorem rconv_mono {n m : ℕ} {a a' b b' : ℕ → ℝ} (ha : ∀ i < n, a i ≤ a' i)
    (hb : ∀ j < m, b j ≤ b' j) (ha0 : ∀ i < n, 0 ≤ a i) (hb0 : ∀ j < m, 0 ≤ b j) (q : ℕ) :
    rconv n m a b q ≤ rconv n m a' b' q := by
  unfold rconv
  refine sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ ?_
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  split_ifs
  · exact mul_le_mul (ha i hi') (hb j hj') (hb0 j hj') ((ha0 i hi').trans (ha i hi'))
  · exact le_rfl

/-- The difference of two convolutions splits into the first-row error against the original second
row and the exact first row against the second-row error. -/
theorem rconv_sub (n m : ℕ) (a b c d : ℕ → ℝ) (q : ℕ) :
    rconv n m a b q - rconv n m c d q =
      rconv n m (fun i ↦ a i - c i) b q + rconv n m c (fun j ↦ b j - d j) q := by
  unfold rconv
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- A scalar multiplying the second coefficient row factors out of every finite convolution
coefficient. -/
theorem rconv_smul_right (n m : ℕ) (a b : ℕ → ℝ) (c : ℝ) (q : ℕ) :
    rconv n m a (fun j ↦ c * b j) q = c * rconv n m a b q := by
  unfold rconv
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- A scalar multiplying the first coefficient row factors out of every finite convolution
coefficient. -/
theorem rconv_smul_left (n m : ℕ) (a b : ℕ → ℝ) (c : ℝ) (q : ℕ) :
    rconv n m (fun i ↦ c * a i) b q = c * rconv n m a b q := by
  unfold rconv
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> ring

/-- Summed over the coefficients, a convolution of nonnegative rows is at most the product of
their sums. -/
theorem sum_rconv_le {n m Q : ℕ} {a b : ℕ → ℝ} (ha : ∀ i < n, 0 ≤ a i) (hb : ∀ j < m, 0 ≤ b j) :
    ∑ q ∈ range Q, rconv n m a b q ≤ (∑ i ∈ range n, a i) * ∑ j ∈ range m, b j := by
  unfold rconv
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun i hi ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hab := mul_nonneg (ha i (mem_range.mp hi)) (hb j (mem_range.mp hj))
  rw [sum_ite_eq]
  split_ifs <;> linarith

/-- Termwise absolute majorants on a real list sum bound the magnitude of the whole sum, preserving
repeated list terms. -/
theorem abs_list_sum_le {β : Type*} (L : List β) (f g : β → ℝ) (h : ∀ x ∈ L, |f x| ≤ g x) :
    |(L.map f).sum| ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add (h x List.mem_cons_self)
      (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)))

/-- Subtracting real sums over the same list equals summing the termwise differences, with
multiplicities unchanged. -/
theorem list_sum_sub {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map f).sum - (L.map g).sum = (L.map fun x ↦ f x - g x).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; ring

/-- Below output index 602, the residual target casts to the real 301-by-302 convolutions,
field-only terms multiplied by `2^16`, and bias `2^143`. -/
theorem cast_resTarget (xv gv Fv : ℕ → ℕ → ℤ) {k q : ℕ} (hq : q < 602) :
    (residualRows.resTarget xv gv Fv k q : ℝ) =
      ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ))
        (fun j ↦ (gv t.2 j : ℝ)) q).sum +
      2 ^ 16 * ((onlyTerms k).map fun p ↦ onlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum +
      2 ^ 143 := by
  have hsF : residualRows.sF = 16 := rfl
  have hwR : residualRows.wR = 144 := rfl
  unfold ResidualRows.resTarget
  rw [hsF, hwR, ite_eq_left hq]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_list_sum,
    List.map_map, Function.comp_def, cast_zconv, onlyAt, apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_zero]

/-- **A residual row coefficient of the kernel against the exact row.** -/
theorem abs_resTarget_sub_le {xv gv Fv : ℕ → ℕ → ℤ} {X G F ex eg eF : ℕ → ℕ → ℝ} {k q : ℕ}
    (hq : q < 602)
    (hx : ∀ t ∈ prodTerms k, ∀ i < 301, |(xv t.1 i : ℝ) - 2 ^ 56 * X t.1 i| ≤ ex t.1 i)
    (hg : ∀ t ∈ prodTerms k, ∀ j < 302, |(gv t.2 j : ℝ) - 2 ^ 60 * G t.2 j| ≤ eg t.2 j)
    (hF : ∀ p ∈ onlyTerms k, ∀ i < fLen p, |(Fv p i : ℝ) - 2 ^ 100 * F p i| ≤ eF p i) :
    |(residualRows.resTarget xv gv Fv k q : ℝ) - 2 ^ 143 - 2 ^ 116 * resEx X G F k q| ≤
      resErr (fun g j ↦ |(gv g j : ℝ)|) X ex eg eF k q := by
  rw [cast_resTarget xv gv Fv hq]
  unfold resEx resErr
  have h1 : ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ))
        (fun j ↦ (gv t.2 j : ℝ)) q).sum -
      2 ^ 116 * ((prodTerms k).map fun t ↦ rconv 301 302 (X t.1) (G t.2) q).sum =
      ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ) - 2 ^ 56 * X t.1 i)
        (fun j ↦ (gv t.2 j : ℝ)) q + rconv 301 302 (fun i ↦ 2 ^ 56 * X t.1 i)
        (fun j ↦ (gv t.2 j : ℝ) - 2 ^ 60 * G t.2 j) q).sum := by
    rw [← List.sum_map_mul_left, list_sum_sub]
    congr 1
    refine List.map_congr_left fun t _ ↦ ?_
    have := rconv_sub 301 302 (fun i ↦ (xv t.1 i : ℝ)) (fun j ↦ (gv t.2 j : ℝ))
      (fun i ↦ 2 ^ 56 * X t.1 i) (fun j ↦ 2 ^ 60 * G t.2 j) q
    rw [rconv_smul_left, rconv_smul_right] at this
    rw [show (2 : ℝ) ^ 116 * rconv 301 302 (X t.1) (G t.2) q =
      2 ^ 56 * (2 ^ 60 * rconv 301 302 (X t.1) (G t.2) q) by ring, this]
  have h2 : 2 ^ 16 * ((onlyTerms k).map fun p ↦ onlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum -
      2 ^ 116 * ((onlyTerms k).map fun p ↦ onlyAt F k q p).sum =
      2 ^ 16 * ((onlyTerms k).map fun p ↦
        onlyAt (fun p i ↦ (Fv p i : ℝ) - 2 ^ 100 * F p i) k q p).sum := by
    rw [show (2 : ℝ) ^ 116 = 2 ^ 16 * 2 ^ 100 by norm_num, mul_assoc, ← mul_sub,
      ← List.sum_map_mul_left (onlyTerms k) _ (2 ^ 100 : ℝ), list_sum_sub]
    congr 2
    refine List.map_congr_left fun p _ ↦ ?_
    unfold onlyAt
    split_ifs <;> ring
  have e : ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ))
        (fun j ↦ (gv t.2 j : ℝ)) q).sum +
      2 ^ 16 * ((onlyTerms k).map fun p ↦ onlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum +
      2 ^ 143 - 2 ^ 143 -
      2 ^ 116 * (((prodTerms k).map fun t ↦ rconv 301 302 (X t.1) (G t.2) q).sum +
        ((onlyTerms k).map fun p ↦ onlyAt F k q p).sum) =
      ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ) - 2 ^ 56 * X t.1 i)
          (fun j ↦ (gv t.2 j : ℝ)) q +
        rconv 301 302 (fun i ↦ 2 ^ 56 * X t.1 i)
          (fun j ↦ (gv t.2 j : ℝ) - 2 ^ 60 * G t.2 j) q).sum +
      2 ^ 16 * ((onlyTerms k).map fun p ↦
        onlyAt (fun p i ↦ (Fv p i : ℝ) - 2 ^ 100 * F p i) k q p).sum := by
    rw [← h1, ← h2]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_list_sum_le _ _ _ fun t ht ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_rconv_le_rconv_abs _ _ _ _ _).trans (rconv_mono (fun i hi ↦ hx t ht i hi)
        (fun j _ ↦ le_rfl) (fun i _ ↦ abs_nonneg _) (fun j _ ↦ abs_nonneg _) q)
    · refine (abs_rconv_le_rconv_abs _ _ _ _ _).trans (rconv_mono (fun i _ ↦ ?_)
        (fun j hj ↦ hg t ht j hj) (fun i _ ↦ abs_nonneg _) (fun j _ ↦ abs_nonneg _) q)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 16)]
    refine mul_le_mul_of_nonneg_left (abs_list_sum_le _ _ _ fun p hp ↦ ?_) (by positivity)
    unfold onlyAt
    split_ifs with h
    · exact hF p hp _ h.2
    · simp

/-- The rounding of a residual row to the pairing grid. -/
theorem abs_xiVal_sub_le (T : ℕ → ℤ) (q : ℕ) :
    |(xiVal T q : ℝ) - ((T q : ℝ) - 2 ^ 143) / 2 ^ 68| ≤ 1 / 2 := by
  unfold xiVal
  set x : ℤ := T q - 2 ^ 143 + 2 ^ 67
  have h1 := Int.ediv_mul_le x (by norm_num : (2 : ℤ) ^ 68 ≠ 0)
  have h2 := Int.lt_ediv_add_one_mul_self x (by norm_num : (0 : ℤ) < 2 ^ 68)
  have h1' : ((x / 2 ^ 68 : ℤ) : ℝ) * 2 ^ 68 ≤ (x : ℝ) := by exact_mod_cast h1
  have h2' : (x : ℝ) < (((x / 2 ^ 68 : ℤ) : ℝ) + 1) * 2 ^ 68 := by exact_mod_cast h2
  have hx : (x : ℝ) = (T q : ℝ) - 2 ^ 143 + 2 ^ 67 := by
    simp only [x, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith

end NavierStokes.Nonuniqueness.Determinant
