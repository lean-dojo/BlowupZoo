/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/
module

public import NavierStokes.Nonuniqueness.EvenResidual.InstanceSpec
public import NavierStokes.Nonuniqueness.Determinant.ResidualProductBounds

/-!
# The even residual rows of the kernel against exact rows

A coefficient of an even residual row of the kernel (`evResTarget`, the products of the rounded
field rows with the profile combinations and the field-only parts in their place, offset by
`2^143`) is within `evResErr` of `2^116` times the exact row `evResEx` of real field rows `X`
(scale `2^56`), combinations `G` (scale `2^60`) and field-only rows `F` (scale `2^116`)
(`abs_evResTarget_sub_le`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.EvenResidual

open Finset NavierStokes.Nonuniqueness.Determinant
open NavierStokes.Nonuniqueness.Determinant.ResidualRows (prodTerms onlyTerms)

/-- The field-only value of the component `k` at the coefficient `q` in the even layout. -/
def evOnlyAt (F : ℕ → ℕ → ℝ) (k q p : ℕ) : ℝ :=
  if evOnlyOff k ≤ q ∧ q - evOnlyOff k < evFLen p then F p (q - evOnlyOff k) else 0

/-- The exact even residual row: the products of the field rows `X` with the combinations `G`,
and the field-only rows `F` in their place. -/
def evResEx (X G F : ℕ → ℕ → ℝ) (k q : ℕ) : ℝ :=
  ((prodTerms k).map fun t ↦ rconv 301 302 (X t.1) (G t.2) q).sum +
    ((onlyTerms k).map fun p ↦ evOnlyAt F k q p).sum

/-- The error bound of an even residual row coefficient. -/
def evResErr (gabs : ℕ → ℕ → ℝ) (X ex eg eF : ℕ → ℕ → ℝ) (k q : ℕ) : ℝ :=
  ((prodTerms k).map fun t ↦ rconv 301 302 (ex t.1) (gabs t.2) q +
      rconv 301 302 (fun i ↦ 2 ^ 56 * |X t.1 i|) (eg t.2) q).sum +
    ((onlyTerms k).map fun p ↦ evOnlyAt eF k q p).sum

/-- Below output index 602, the real cast of the even residual target is the sum of the 301-by-302
integer convolution products and shifted field-only terms, with bias `2^143`. -/
theorem cast_evResTarget (xv gv Fv : ℕ → ℕ → ℤ) {k q : ℕ} (hq : q < 602) :
    (evResTarget evenRows xv gv Fv k q : ℝ) =
      ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ))
        (fun j ↦ (gv t.2 j : ℝ)) q).sum +
      ((onlyTerms k).map fun p ↦ evOnlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum + 2 ^ 143 := by
  have hsF : evenRows.sF = 0 := rfl
  have hwR : evenRows.wR = 144 := rfl
  unfold evResTarget
  rw [hsF, hwR, ite_eq_left hq]
  simp only [Int.cast_add, Int.cast_pow, Int.cast_ofNat, Int.cast_list_sum,
    List.map_map, Function.comp_def, cast_zconv, evOnlyAt, apply_ite (Int.cast : ℤ → ℝ),
    Int.cast_zero, pow_zero, one_mul]

/-- **An even residual row coefficient of the kernel against the exact row.** -/
theorem abs_evResTarget_sub_le {xv gv Fv : ℕ → ℕ → ℤ} {X G F ex eg eF : ℕ → ℕ → ℝ} {k q : ℕ}
    (hq : q < 602)
    (hx : ∀ t ∈ prodTerms k, ∀ i < 301, |(xv t.1 i : ℝ) - 2 ^ 56 * X t.1 i| ≤ ex t.1 i)
    (hg : ∀ t ∈ prodTerms k, ∀ j < 302, |(gv t.2 j : ℝ) - 2 ^ 60 * G t.2 j| ≤ eg t.2 j)
    (hF : ∀ p ∈ onlyTerms k, ∀ i < evFLen p, |(Fv p i : ℝ) - 2 ^ 116 * F p i| ≤ eF p i) :
    |(evResTarget evenRows xv gv Fv k q : ℝ) - 2 ^ 143 - 2 ^ 116 * evResEx X G F k q| ≤
      evResErr (fun g j ↦ |(gv g j : ℝ)|) X ex eg eF k q := by
  rw [cast_evResTarget xv gv Fv hq]
  unfold evResEx evResErr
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
  have h2 : ((onlyTerms k).map fun p ↦ evOnlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum -
      2 ^ 116 * ((onlyTerms k).map fun p ↦ evOnlyAt F k q p).sum =
      ((onlyTerms k).map fun p ↦
        evOnlyAt (fun p i ↦ (Fv p i : ℝ) - 2 ^ 116 * F p i) k q p).sum := by
    rw [← List.sum_map_mul_left (onlyTerms k) _ (2 ^ 116 : ℝ), list_sum_sub]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    unfold evOnlyAt
    split_ifs <;> ring
  have e : ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ))
        (fun j ↦ (gv t.2 j : ℝ)) q).sum +
      ((onlyTerms k).map fun p ↦ evOnlyAt (fun p i ↦ (Fv p i : ℝ)) k q p).sum +
      2 ^ 143 - 2 ^ 143 -
      2 ^ 116 * (((prodTerms k).map fun t ↦ rconv 301 302 (X t.1) (G t.2) q).sum +
        ((onlyTerms k).map fun p ↦ evOnlyAt F k q p).sum) =
      ((prodTerms k).map fun t ↦ rconv 301 302 (fun i ↦ (xv t.1 i : ℝ) - 2 ^ 56 * X t.1 i)
          (fun j ↦ (gv t.2 j : ℝ)) q +
        rconv 301 302 (fun i ↦ 2 ^ 56 * X t.1 i)
          (fun j ↦ (gv t.2 j : ℝ) - 2 ^ 60 * G t.2 j) q).sum +
      ((onlyTerms k).map fun p ↦
        evOnlyAt (fun p i ↦ (Fv p i : ℝ) - 2 ^ 116 * F p i) k q p).sum := by
    rw [← h1, ← h2]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine abs_list_sum_le _ _ _ fun t ht ↦ (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_rconv_le_rconv_abs _ _ _ _ _).trans (rconv_mono (fun i hi ↦ hx t ht i hi)
        (fun j _ ↦ le_rfl) (fun i _ ↦ abs_nonneg _) (fun j _ ↦ abs_nonneg _) q)
    · refine (abs_rconv_le_rconv_abs _ _ _ _ _).trans (rconv_mono (fun i _ ↦ ?_)
        (fun j hj ↦ hg t ht j hj) (fun i _ ↦ abs_nonneg _) (fun j _ ↦ abs_nonneg _) q)
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
  · refine abs_list_sum_le _ _ _ fun p hp ↦ ?_
    unfold evOnlyAt
    split_ifs with h
    · exact hF p hp _ h.2
    · simp

end NavierStokes.Nonuniqueness.EvenResidual
