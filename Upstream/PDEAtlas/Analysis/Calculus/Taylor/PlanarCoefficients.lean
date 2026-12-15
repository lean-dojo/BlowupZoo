module

public import PDE.Analysis.Calculus.Taylor.Quadratic
import Upstream.PDEAtlas.Analysis.Calculus.Taylor.CoefficientBudget
public import PDE.FDeriv.Calculus.SecondDirectionalDerivative

/-!
# Five coordinate coefficients for a planar Taylor increment

## Motivation
Which monomials must a rectangular integral estimate after a quadratic Taylor expansion?

## The idea
Apply the integral remainder along the segment and expand the directional Hessian in the
coordinate basis. Symmetry identifies its mixed entries; each coefficient is integrable
by continuity along the compact segment.

## Main results
* `quadratic_taylor_planar_coefficients` (all): the two linear and three quadratic terms.

* `abs_sub_le_planar_taylor` (all): the five monomials priced by derivative bounds.
* `abs_derivative_commutator_le_planar_taylor` (all): the active linear moment stays combined.

## Relations
Uses `quadratic_taylor_integral`, `secondDirectionalDerivative_eq_sum` and
`PDE.partialDeriv_partialDeriv_comm_at`.

## What stays open
The derivative bounds on each swept segment must be supplied.
-/

public noncomputable section

open MeasureTheory Set PDE.Common

namespace PDE.Analysis

/-- The planar Taylor increment on a segment, with the two mixed Hessian entries collected.
Each quadratic coefficient is an ordinary weighted integral of a single Hessian entry. -/
theorem quadratic_taylor_planar_coefficients {f : ℝ^2 → ℝ} {x s : ℝ^2}
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • s)) :
    let H := fun i j : Fin 2 ↦ ∫ t in (0 : ℝ)..1,
      (1 - t) * (partialDeriv i (partialDeriv j f)) (x + t • s)
    f (x + s) - f x = (partialDeriv 0 f) x * s 0 + (partialDeriv 1 f) x * s 1 +
      (s 0 ^ 2 * H 0 0 + 2 * s 0 * s 1 * H 0 1 + s 1 ^ 2 * H 1 1) := by
  intro H
  let C := fun (i j : Fin 2) (t : ℝ) ↦ (1 - t) * partialDeriv i (partialDeriv j f) (x + t • s)
  have hi (i j : Fin 2) : IntervalIntegrable (C i j) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have hd := (((hf t ht).partialDeriv (k := 1) j (by norm_num)).partialDeriv
      (k := 0) i (by norm_num)).continuousAt
    exact ((continuousAt_const.sub continuousAt_id).mul
      (hd.comp (f := fun t : ℝ ↦ x + t • s) (by fun_prop))).continuousWithinAt
  have eqv : (∫ t in (0 : ℝ)..1, (1 - t) * fderiv ℝ (fderiv ℝ f) (x + t • s) s s) =
      ∫ t in (0 : ℝ)..1, s 0 ^ 2 * C 0 0 t + (2 * s 0 * s 1) * C 0 1 t + s 1 ^ 2 * C 1 1 t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hs := partialDeriv_partialDeriv_comm_at 1 0 (hf t ht)
    dsimp only
    rw [← secondDirectionalDerivative_eq_fderiv (hf t ht),
      secondDirectionalDerivative_eq_sum (hf t ht)]
    dsimp only [C]; simp only [Fin.sum_univ_two]
    change partialDeriv 1 (partialDeriv 0 f) _ = partialDeriv 0 (partialDeriv 1 f) _ at hs
    rw [hs]; ring
  rw [quadratic_taylor_integral hf, eqv, fderiv_apply_eq_sum_partialDeriv_mul,
    Fin.sum_univ_two, intervalIntegral.integral_add
      (((hi 0 0).const_mul _).add ((hi 0 1).const_mul _)) ((hi 1 1).const_mul _),
    intervalIntegral.integral_add ((hi 0 0).const_mul _) ((hi 0 1).const_mul _)]
  simp only [intervalIntegral.integral_const_mul]; dsimp [H, C]; ring

/-- The planar Taylor remainder costs half the diagonal Hessian bounds and one mixed bound. -/
theorem abs_sub_linear_le_planar_taylor {f : ℝ^2 → ℝ} {x s : ℝ^2}
    (H : Fin 2 → Fin 2 → ℝ) (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • s))
    (hH : ∀ i j, i ≤ j → ∀ t ∈ Icc (0 : ℝ) 1,
      |partialDeriv i (partialDeriv j f) (x + t • s)| ≤ H i j) :
    |f (x + s) - f x - (partialDeriv 0 f x * s 0 + partialDeriv 1 f x * s 1)| ≤
      s 0 ^ 2 * (H 0 0 / 2) + |s 0| * |s 1| * H 0 1 + s 1 ^ 2 * (H 1 1 / 2) := by
  let Q := fun i j : Fin 2 ↦ ∫ t in (0 : ℝ)..1,
    (1 - t) * partialDeriv i (partialDeriv j f) (x + t • s)
  have bound (i j : Fin 2) (hij : i ≤ j) : |Q i j| ≤ H i j / 2 :=
    abs_integral_one_sub_mul_le_half (hH i j hij)
  have ht := quadratic_taylor_planar_coefficients hf
  change _ = _ + _ + (s 0 ^ 2 * Q 0 0 + 2 * s 0 * s 1 * Q 0 1 + s 1 ^ 2 * Q 1 1) at ht
  rw [ht, add_sub_cancel_left]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; gcongr; exact bound 0 0 le_rfl
  · simp only [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    have hh := bound 0 1 (by decide)
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (mul_nonneg (abs_nonneg (s 0)) (abs_nonneg (s 1)))]
  · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; gcongr; exact bound 1 1 le_rfl

/-- Add the two linear costs to the second-order remainder. -/
theorem abs_sub_le_planar_taylor {f : ℝ^2 → ℝ} {x s : ℝ^2} (G : Fin 2 → ℝ)
    (H : Fin 2 → Fin 2 → ℝ) (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • s))
    (hG : ∀ i, |partialDeriv i f x| ≤ G i)
    (hH : ∀ i j, i ≤ j → ∀ t ∈ Icc (0 : ℝ) 1,
      |partialDeriv i (partialDeriv j f) (x + t • s)| ≤ H i j) :
    |f (x + s) - f x| ≤ G 0 * |s 0| + G 1 * |s 1| +
      (s 0 ^ 2 * (H 0 0 / 2) + |s 0| * |s 1| * H 0 1 + s 1 ^ 2 * (H 1 1 / 2)) := by
  have h := abs_sub_linear_le_planar_taylor H hf hH
  let L := partialDeriv 0 f x * s 0 + partialDeriv 1 f x * s 1
  calc |f (x + s) - f x| = |L + (f (x + s) - f x - L)| := by ring_nf
       _ ≤ |L| + |f (x + s) - f x - L| := abs_add_le ..
       _ ≤ _ := add_le_add ((abs_add_le ..).trans (by simp only [abs_mul]; gcongr <;> apply hG)) h

/-- Keep the derivative of the active linear kernel moment together, before bounding the
other linear moment and the quadratic remainder. -/
theorem abs_derivative_commutator_le_planar_taylor {f : ℝ^2 → ℝ} {x s : ℝ^2}
    (axis : Fin 2) (kernel derivKernel : ℝ) (G : Fin 2 → ℝ) (H : Fin 2 → Fin 2 → ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • s))
    (hG : ∀ i, |partialDeriv i f x| ≤ G i)
    (hH : ∀ i j, i ≤ j → ∀ t ∈ Icc (0 : ℝ) 1,
      |partialDeriv i (partialDeriv j f) (x + t • s)| ≤ H i j) :
    |derivKernel * (f x - f (x + s)) + kernel * partialDeriv axis f x| ≤
      ∑ i : Fin 2, G i * |(if i = axis then kernel else 0) - derivKernel * s i| +
      |derivKernel| * (s 0 ^ 2 * (H 0 0 / 2) + |s 0| * |s 1| * H 0 1 + s 1 ^ 2 * (H 1 1 / 2)) := by
  let R := f (x + s) - f x - (partialDeriv 0 f x * s 0 + partialDeriv 1 f x * s 1)
  let coef := fun i : Fin 2 ↦ (if i = axis then kernel else 0) - derivKernel * s i
  have he : derivKernel * (f x - f (x + s)) + kernel * partialDeriv axis f x =
      (∑ i : Fin 2, partialDeriv i f x * coef i) + -(derivKernel * R) := by
    fin_cases axis <;> simp [Fin.sum_univ_two, coef, R] <;> ring
  rw [he]
  apply (abs_add_le ..).trans (add_le_add ((Finset.abs_sum_le_sum_abs ..).trans ?_) ?_)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hG i) (abs_nonneg _)
  · rw [abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_sub_linear_le_planar_taylor H hf hH) (abs_nonneg _)

end PDE.Analysis
