module

public import BoussinesqBlowup.Boundary.Stability.SignedGap.Formal.LocalCoupling
public import Mathlib.Algebra.Ring.GeomSum

/-!
# An exact local ratio price on a horizontal segment

## Motivation
How much does the printed weight ratio vary between two vorticity observations?

## The idea
Take the sixth root of each radius and clear the common negative power of both weights.
The resulting polynomials have divided differences given by finite geometric sums. Taking
the difference of the twelfth powers recovers the horizontal displacement without subtracting
the two root approximations.

## Main results
* `horizontal_holderRatio_price` (all): the normalized ratio increment at equal heights.
* `holderRatio_le_of_outer_roots` (all): the larger outer radius has the smaller ratio.

## Relations
Uses `holderWeightCoeff`, `holderWeightExponent` and `geom_sum₂_mul`; supplies the ratio
observation in `horizontalVorticityCoupling_le`.

## What stays open
The source must still pay the partner prices and the complete forcing at the same subtraction.
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

/-- The printed radial polynomial in the sixth root, applied to monomials or their secants.
Its exponents are `15 + 6e` for the exponents `e` of the original weight. -/
def holderRootPrice (component : Fin 3) (monomial : ℕ → ℝ) : ℝ :=
  ∑ term : Fin 4, (holderWeightCoeff component term : ℝ) *
    monomial ⌊15 + 6 * holderWeightExponent component term⌋.toNat

private theorem rootPrice_value (component : Fin 3) (point : ℝ^2) {root : ℝ} (hr : 0 < root)
    (radius : ‖point‖ = root ^ 6) :
    holderRootPrice component (root ^ ·) = holderWeight component point * root ^ 15 := by
  unfold holderRootPrice holderWeight
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun term _ ↦ ?_
  have degree : ((⌊15 + 6 * holderWeightExponent component term⌋.toNat : ℕ) : ℝ) =
      6 * (holderWeightExponent component term : ℝ) + 15 := by
    fin_cases component <;> fin_cases term <;> norm_num [holderWeightExponent]
  dsimp only
  rw [mul_assoc, radius, ← Real.rpow_natCast_mul hr.le, ← Real.rpow_natCast root 15,
    ← Real.rpow_add hr, ← Real.rpow_natCast, degree]
  norm_num

/-- On an ordered horizontal pair the exact Hölder price of `ψ₁/ψ₂` has the wall factor
`(x₁+z₁)√(z₁−x₁)`. The remaining quotient uses positive radial masses and geometric sums,
not a difference of close radii. The roots can be enclosed independently. -/
theorem horizontal_holderRatio_price {left right : ℝ^2} {lo hi : ℝ}
    (hl : 0 < lo) (hh : 0 < hi) (leftRadius : ‖left‖ = lo ^ 6) (rightRadius : ‖right‖ = hi ^ 6)
    (wall : 0 ≤ left 0) (ordered : left 0 < right 0) (level : left 1 = right 1) :
    let mass := fun (j : Fin 3) (root : ℝ) ↦ holderRootPrice j (root ^ ·)
    let geom := fun (degree : ℕ) ↦ ∑ i ∈ Finset.range degree, hi ^ i * lo ^ (degree - 1 - i)
    let bill := mass 1 lo * holderRootPrice 0 geom - mass 0 lo * holderRootPrice 1 geom
    let ratio := fun point ↦ holderWeight 0 point / holderWeight 1 point
    |ratio right - ratio left| / √(right 0 - left 0) =
      √(right 0 - left 0) * (right 0 + left 0) * |bill| / (mass 1 lo * mass 1 hi * geom 12) := by
  intro mass geom bill ratio
  have inc (j : Fin 3) : holderRootPrice j geom * (hi - lo) = mass j hi - mass j lo := by
    simp only [mass, holderRootPrice, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun term _ ↦ ?_
    rw [mul_assoc, ← mul_sub, geom_sum₂_mul]
  have points (point : ℝ^2) : ‖point‖ ^ 2 = point 0 ^ 2 + point 1 ^ 2 := by
    simpa only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using
      EuclideanSpace.real_norm_sq_eq point
  have delta : geom 12 * (hi - lo) = (right 0 - left 0) * (right 0 + left 0) := by
    rw [show geom 12 * (hi - lo) = hi ^ 12 - lo ^ 12 from geom_sum₂_mul ..]
    have rightSq := points right
    have leftSq := points left
    rw [rightRadius] at rightSq
    rw [leftRadius, level] at leftSq
    linear_combination rightSq - leftSq
  have gm : 0 < geom 12 := Finset.sum_pos (fun _ _ ↦ by positivity) (by decide)
  have identify (point : ℝ^2) (root : ℝ) (hroot : 0 < root) (radius : ‖point‖ = root ^ 6) :
      ratio point = mass 0 root / mass 1 root ∧ 0 < mass 1 root := by
    have nonzero : point ≠ 0 := norm_pos_iff.mp (radius ▸ pow_pos hroot 6)
    simp only [mass, rootPrice_value _ point hroot radius, ratio]
    exact ⟨(mul_div_mul_right _ _ (pow_ne_zero _ hroot.ne')).symm,
      mul_pos (holderWeight_pos 1 nonzero) (pow_pos hroot _)⟩
  obtain ⟨rLeft, dLeft⟩ := identify _ _ hl leftRadius
  obtain ⟨rRight, dRight⟩ := identify _ _ hh rightRadius
  have signed : (ratio right - ratio left) * (mass 1 lo * mass 1 hi * geom 12) =
      (right 0 - left 0) * (right 0 + left 0) * bill := by
    rw [rRight, rLeft, ← delta]
    field_simp [dLeft.ne', dRight.ne']
    dsimp only [bill]
    linear_combination -(mass 1 lo) * inc 0 + mass 0 lo * inc 1
  have width := sub_pos.mpr ordered
  have factors := congrArg abs signed
  simp only [abs_mul, abs_of_pos dLeft, abs_of_pos dRight, abs_of_pos gm, abs_of_pos width,
    abs_of_nonneg (add_nonneg (wall.trans ordered.le) wall)] at factors
  have denom := mul_pos (mul_pos dLeft dRight) gm
  rw [div_eq_div_iff (Real.sqrt_pos.mpr width).ne' denom.ne']
  calc
    _ = _ := factors
    _ = _ := by linear_combination (-(right 0 + left 0) * |bill|) * Real.sq_sqrt width.le

/-- Outside the core the partner ratio decreases with radius. Clearing the common power
and translating the sixth root by `3/2` makes every coefficient of the negative derivative
numerator nonnegative. The sign is checked from the registered weights, not a sign table. -/
theorem holderRatio_le_of_outer_roots {left right : ℝ^2} {lo hi : ℝ}
    (outer : 3 / 2 ≤ lo) (ordered : lo ≤ hi) (leftRadius : ‖left‖ = lo ^ 6)
    (rightRadius : ‖right‖ = hi ^ 6) :
    holderWeight 0 right / holderWeight 1 right ≤ holderWeight 0 left / holderWeight 1 left := by
  let mass := fun (j : Fin 3) (x : ℝ) ↦ holderRootPrice j (x ^ ·)
  let slope := fun (j : Fin 3) (x : ℝ) ↦ holderRootPrice j (fun n ↦ n * x ^ (n - 1))
  have gradient (j : Fin 3) (x : ℝ) : HasDerivAt (mass j) (slope j x) x :=
    HasDerivAt.fun_sum fun term _ ↦ (hasDerivAt_pow _ x).const_mul (holderWeightCoeff j term : ℝ)
  have positive {x : ℝ} (hx : 3 / 2 ≤ x) : 0 < mass 1 x := by
    have : 0 < x := by linarith
    norm_num [mass, holderRootPrice, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent]
    positivity
  have ratioGrad {x : ℝ} (hx : 3 / 2 ≤ x) := (gradient 0 x).div (gradient 1 x) (positive hx).ne'
  have anti : AntitoneOn (fun x ↦ mass 0 x / mass 1 x) (Set.Ici (3/2 : ℝ)) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
      (fun x hx ↦ (ratioGrad hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (ratioGrad (interior_subset hx)).hasDerivWithinAt)
    intro x hx
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    obtain ⟨v, hv, rfl⟩ := exists_nonneg_add_of_le (show 3 / 2 ≤ x from interior_subset hx)
    rw [sub_nonpos]
    norm_num [mass, slope, holderRootPrice, Fin.sum_univ_four, holderWeightCoeff,
      holderWeightExponent]
    rw [← sub_nonneg]
    ring_nf
    positivity
  have identify (point : ℝ^2) (x : ℝ) (hx : 3/2 ≤ x) (radius : ‖point‖ = x ^ 6) :
      mass 0 x / mass 1 x = holderWeight 0 point / holderWeight 1 point := by
    have hp : 0 < x := by linarith
    simp only [mass, rootPrice_value _ point hp radius,
      mul_div_mul_right _ _ (pow_ne_zero _ hp.ne')]
  simpa only [identify _ _ outer leftRadius, identify _ _ (outer.trans ordered) rightRadius]
    using anti outer (outer.trans ordered) ordered

end Boussinesq.BoundaryBlowup
