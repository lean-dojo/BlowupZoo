module

public import PDE.Analysis.Approximation.CellQuadrature
import PDE.Analysis.Approximation.CellBounds
import PDE.Analysis.Approximation.FiniteSubdivision

/-!
# An absolute height from signed endpoint values

## Motivation
How large can a signed function be in a cell if its endpoints and curvature are bounded?

## The idea
The chord is a convex combination of the endpoint values. Add its uniform interpolation error.

## Main results
* `abs_le_of_curvature_cells`: an endpoint and curvature bound on each cell covers the interval.

## Relations
Applies `abs_le_of_abs_endpoint_le` with the larger of the two absolute endpoint values.

## What stays open
A verified bound on the second derivative on the open cell is required.
-/

@[expose] public noncomputable section

namespace PDE.Analysis.Approximation

open Set

/-- A maximum of cell prices covers the angular interval, including either endpoint. -/
theorem abs_le_of_curvature_cells {f f' f'' : ℝ → ℝ} {n : ℕ} {knots : Fin (n + 2) → ℝ}
    (sorted : StrictMono knots) (curv : Fin (n + 1) → ℝ) {bound : ℝ}
    (cont : ∀ i : Fin (n + 1), ContinuousOn f (Icc (knots i.castSucc) (knots i.succ)))
    (der : ∀ i : Fin (n + 1), ∀ y ∈ Ioo (knots i.castSucc) (knots i.succ),
      HasDerivAt f (f' y) y ∧ HasDerivAt f' (f'' y) y ∧ |f'' y| ≤ curv i)
    (cost : ∀ i : Fin (n + 1), max |f (knots i.castSucc)| |f (knots i.succ)| +
      curv i * (knots i.succ - knots i.castSucc) ^ 2 / 8 ≤ bound) {x : ℝ}
    (hx : x ∈ Icc (knots 0) (knots (Fin.last (n + 1)))) : |f x| ≤ bound := by
  obtain ⟨i, hi⟩ := sorted.monotone.exists_mem_Icc_adjacent hx
  exact (abs_le_of_abs_endpoint_le (cont i)
    (fun y hy ↦ (der i y hy).1) (fun y hy ↦ (der i y hy).2.1)
    (fun y hy ↦ (der i y hy).2.2) (le_max_left _ _) (le_max_right _ _) hi).trans (cost i)

/-- The signed secant and the curvature allowance enclose the derivative on the open cell. -/
theorem abs_deriv_le_signed_secant {f first second : ℝ → ℝ} {a b x cap : ℝ}
    (hab : a < b) (cont : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f (first y) y)
    (hdd : ∀ y ∈ Ioo a b, HasDerivAt first (second y) y)
    (bound : ∀ y ∈ Ioo a b, |second y| ≤ cap) (hx : x ∈ Ioo a b) :
    |first x| ≤ |(f b - f a) / (b - a)| + cap * (b - a) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f first hab cont hd
  have lip := (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y hy ↦ (hdd y hy).hasDerivWithinAt) (fun y hy ↦ by simpa using bound y hy) hc hx
  simp only [Real.norm_eq_abs] at lip
  have hlen : |x - c| ≤ b - a := abs_le.mpr ⟨by linarith [hc.2, hx.1], by linarith [hc.1, hx.2]⟩
  have diff := lip.trans (mul_le_mul_of_nonneg_left hlen ((abs_nonneg _).trans (bound x hx)))
  rw [← hslope]
  linarith only [abs_sub_abs_le_abs_sub (first x) (first c), diff]

/-- If the endpoints have the same sign, the secant of their magnitudes plus the cell's
curvature allowance bounds the slope in the open cell. Interior zeros need no special case. -/
theorem abs_deriv_le_magnitude_secant {f first second : ℝ → ℝ} {a b x cap : ℝ}
    (hab : a < b) (cont : ContinuousOn f (Icc a b))
    (hd : ∀ y ∈ Ioo a b, HasDerivAt f (first y) y)
    (hdd : ∀ y ∈ Ioo a b, HasDerivAt first (second y) y)
    (bound : ∀ y ∈ Ioo a b, |second y| ≤ cap) (hx : x ∈ Ioo a b)
    (sign : (0 ≤ f a ∧ 0 ≤ f b) ∨ (f a ≤ 0 ∧ f b ≤ 0)) :
    |first x| ≤ |(|f b| - |f a|) / (b - a)| + cap * (b - a) := by
  have h := abs_deriv_le_signed_secant hab cont hd hdd bound hx
  rw [abs_div] at h ⊢
  rcases sign with hs | hs
  · rwa [abs_of_nonneg hs.1, abs_of_nonneg hs.2]
  · rwa [abs_of_nonpos hs.1, abs_of_nonpos hs.2, neg_sub_neg, abs_sub_comm]

end PDE.Analysis.Approximation
