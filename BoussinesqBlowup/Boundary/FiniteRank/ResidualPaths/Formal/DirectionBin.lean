module

public import BoussinesqBlowup.Boundary.Analysis.AnisotropicWeight

/-!
# The normalized displacement test of (D.14a)

## Motivation
Which endpoints of a direction bin pay the two legs of a rectangular path?

## The idea
The inverse square root in the gap cancels the square roots of both displacements.
On the normalized bin, the gap decreases and the lengths increase coordinatewise.

## Main results
* `anisotropicWeight_le_of_abs_le` (all): reverse coordinate monotonicity off the origin.
* `anisotropicWeight_sqrt_price_le_bin` (all): a bin price independent of scale.

## Relations
Uses `anisotropicWeight_smul`; the path budgets in `Budgets.residualPair_of_rectangle`
can be bounded using one such bin for both legs.

## What stays open
The directional coefficients must cover the physical leg on the selected path.
-/

@[expose] public noncomputable section

open Real

namespace Boussinesq.BoundaryBlowup

/-- The gap decreases coordinatewise away from the joint zero. -/
theorem anisotropicWeight_le_of_abs_le {q : Fin 3 → ℝ} (hq : ∀ k, 0 < q k)
    {lower u : ℝ^2} (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |u i|) :
    anisotropicWeight q u ≤ anisotropicWeight q lower := by
  have hnum : 0 < 1 + q 2 * √(q 1) := by positivity [hq 2]
  have hden := (div_pos_iff_of_pos_left hnum).1 (anisotropicWeight_pos hq hne)
  exact div_le_div_of_nonneg_left hnum.le hden (add_le_add
    (Real.sqrt_le_sqrt (add_le_add (hl 0) (mul_le_mul_of_nonneg_left (hl 1) (hq 0).le)))
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (add_le_add (hl 1) (mul_le_mul_of_nonneg_left (hl 0) (hq 1).le)))
      (hq 2).le))

/-- A normalized direction bin prices both legs at any positive displacement scale.
Use its lower corner for the gap and its upper corner for both square-root lengths. -/
theorem anisotropicWeight_sqrt_price_le_bin {q : Fin 3 → ℝ} (hq : ∀ k, 0 < q k)
    {s a b : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b) {lower u upper : ℝ^2}
    (hne : lower ≠ 0) (hl : ∀ i, |lower i| ≤ |u i|) (hu : ∀ i, |u i| ≤ |upper i|) :
    anisotropicWeight q (s • u) * (a * √|(s • u) 0| + b * √|(s • u) 1|) ≤
      anisotropicWeight q lower * (a * √|upper 0| + b * √|upper 1|) := by
  rw [anisotropicWeight_smul hs, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow]
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs, Real.sqrt_mul hs.le]
  have hroot := (Real.sqrt_pos.2 hs).ne'
  calc _ = anisotropicWeight q u * (a * √|u 0| + b * √|u 1|) := by field_simp
       _ ≤ _ := mul_le_mul (anisotropicWeight_le_of_abs_le hq hne hl)
         (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu 0)) ha)
           (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hu 1)) hb))
         (by positivity) (anisotropicWeight_nonneg hq _)

end Boussinesq.BoundaryBlowup
