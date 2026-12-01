/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# A bound for a bilinear map on `ℝ³` by its nine components

The second derivative of a time slice is assembled from nine component fields, and its norm at a
point has to be bounded by the square sum of the components. `Breakdown.Cert.norm_double_sum_le` is
that inequality, proved in full generality: for `v`, `w` in `ℝ³` and nine vectors `cᵢⱼ` of `ℝ³`,
`‖∑ᵢ ∑ⱼ (vᵢ wⱼ) cᵢⱼ‖ ≤ ‖v‖ ‖w‖ √(∑ᵢ ∑ⱼ ‖cᵢⱼ‖²)`. `NavierStokes.Unforced.Cert.SliceFields` uses it to
bound the norm of the bilinear field built from nine component fields.

## Motivation

The second derivative of a time slice is assembled from nine component fields. To bound its
operator norm in `L²`, the norm of the bilinear map at a point must be bounded by the square
sum of the components. This module is that inequality. It is a tool for the fields of a slice
in the fixed point of a certificate (question `unforced`), used in the chains certificate,
coercive, cell and fractional.

## The idea

Apply the inequality of Cauchy and Schwarz twice: once to the sum over the pairs `(i, j)`
with the coefficients `vᵢ wⱼ`, and once to see that `∑ᵢⱼ (vᵢ wⱼ)² = ‖v‖² ‖w‖²`.

## Main results

* **general lemma** `Breakdown.Cert.norm_double_sum_le`: for `v`, `w` in `ℝ³` and nine vectors `cᵢⱼ`
  of `ℝ³`, `‖∑ᵢ ∑ⱼ (vᵢ wⱼ) cᵢⱼ‖ ≤ ‖v‖ ‖w‖ √(∑ᵢ ∑ⱼ ‖cᵢⱼ‖²)`.

The module has this one declaration.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. The lemma is used by
`NavierStokes.Unforced.Cert.SliceFields`, for the bound of the norm of the second derivative
field in `Breakdown.Cert.slice_fields`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open Real

noncomputable section

namespace Breakdown.Cert

/-- For `v`, `w` in `ℝ³` and nine vectors `cᵢⱼ` of `ℝ³`,
`‖∑ᵢ ∑ⱼ (vᵢ wⱼ) cᵢⱼ‖ ≤ ‖v‖ ‖w‖ √(∑ᵢ ∑ⱼ ‖cᵢⱼ‖²)`. -/
theorem norm_double_sum_le (v w : Space) (c : Fin 3 → Fin 3 → Space) :
    ‖∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) • c i j‖ ≤
      ‖v‖ * ‖w‖ * Real.sqrt (∑ i : Fin 3, ∑ j : Fin 3, ‖c i j‖ ^ 2) := by
  have h1 : ‖∑ i : Fin 3, ∑ j : Fin 3, (v i * w j) • c i j‖ ≤
      ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (|v p.1| * |w p.2|) * ‖c p.1 p.2‖ := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => |v p.1| * |w p.2|) (fun p => ‖c p.1 p.2‖)
  have h3 : ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), (|v p.1| * |w p.2|) ^ 2 =
      ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
    simp_rw [mul_pow, sq_abs]
    rw [← Finset.sum_mul_sum, EuclideanSpace.norm_eq v, EuclideanSpace.norm_eq w,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp
  have h4 : ∑ p ∈ (Finset.univ : Finset (Fin 3 × Fin 3)), ‖c p.1 p.2‖ ^ 2 =
      ∑ i : Fin 3, ∑ j : Fin 3, ‖c i j‖ ^ 2 := by
    rw [← Finset.univ_product_univ, Finset.sum_product]
  rw [h3, h4, Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h2
  linarith

end Breakdown.Cert
