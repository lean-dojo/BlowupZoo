/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.Final
public import NavierStokes.Nonuniqueness.Exact.Candidates.RawSup
public import NavierStokes.Nonuniqueness.Exact.Odd.VelocitySup
public import NavierStokes.Nonuniqueness.Exact.Odd.GradientSup

/-!
# (4.68) and (4.69) from the row checks and pointwise bounds of the stored eigenfunction

## Motivation

(4.68) and (4.69) of arXiv:2509.25116v3 (p. 42) say `‖v̄‖_∞ ≤ 0.0319` and `‖∇v̄‖_∞ ≤ 0.0432` for
the normalized eigenfunction. With the row checks of the (4.66) certificate, what is left to
certify for the November eigenfunction?

## The idea

One pointwise bound of the stored field for each statement. The row checks give the lower bound
`m = 4π 22³ · eigenMassBound` of the mass of the stored field `v_raw`
(`le_integral_inner_rawVelocity_of_rowChecks`), about `0.9999998`, and
`v̄ = v_raw / ‖v_raw‖_{L²}`. So (4.68) holds if `|v_raw(x)| ≤ 0.0319 √m` at every point, and
(4.69) holds if the Frobenius norm of `∇v_raw(x)` is at most `0.0432 √m` away from the origin
(`November.norm_vbar_le_of_mass`, `November.norm_grad_vbar_le_of_mass`).

## Main results

All for one example, the November eigenfunction.

* `eigenMass`: the number `m = 4π 22³ · eigenMassBound`.
* `norm_vbar_le_of_raw`: (4.68) from the 2009 row checks and `|v_raw(x)| ≤ 0.0319 √m`.
* `norm_grad_vbar_le_of_raw`: (4.69) from the row checks and the bound `0.0432 √m` of the Frobenius
  norm of `∇v_raw(x)`, `x ≠ 0`.
* `norm_vbar_le_of_tables`: (4.68) from the row checks and one inequality for the three
  velocity tables `U_k` of the stored field, `cos² β ∑_k U_k(β, θ)² ≤ 0.0319² m` on the open
  rectangle `0 < β < π/2`, `0 < θ < π`.
* `norm_rawVelocity_le_of_grid`: `|v_raw(x)| ≤ 0.0319 √m` at every point, with no row check,
  from three tables `S_k` with the values `cos β · U_k`, two numbers `A`, `C` that are at least
  PDEAtlas's moment bounds of the second derivatives of `∑_k S_k²`, and that inequality less
  `(A h_β² + C h_θ²)/8` at the 2009 by 1411 nodes of the grid of the row checks,
  `h_β = π/4016`, `h_θ = π/2820`.
* `norm_grad_vbar_le_of_tables`: (4.69) from the row checks and one inequality for the nine
  gradient tables `G_ij` of the stored field, `∑_{i,j} G_ij(β, θ)² ≤ 0.0432² m` on the open
  rectangle.

## Relations

`le_integral_inner_rawVelocity_of_rowChecks` and `eigenBounds_compare` are those of
`EigenResidual.Final` and `EigenResidual.FinalBounds`; the two reductions are in
`Exact/Candidates/RawSup.lean`. `EigenResidual.Rows` states the row checks as kernel
computations. The passage from the tables to every point of `ℝ³` is
`Eigenpair.CandidateCoefficients.norm_cartesianVelocity_le_of_tables`, and from the nodes of a
grid `Eigenpair.CandidateCoefficients.norm_cartesianVelocity_le_of_grid`
(`Exact/Odd/VelocitySup.lean`), with `PDE.Analysis.TrigPoly2.sqSumβBound` and `sqSumθBound`.
`EigenResidual.SupBound` fills the hypotheses of `norm_rawVelocity_le_of_grid`
(`norm_rawVelocity_le`), and `norm_vbar_le_of_rows` is (4.68) from the row checks alone. For the
gradient the passage from the nine tables to every point but the origin is
`Eigenpair.CandidateCoefficients.sqrt_sum_norm_sq_fderiv_le_of_tables`
(`Exact/Odd/GradientSup.lean`). The paper bounds a maximum from the nodes of a grid by its
(7.2), p. 67: the cell estimate (7.1) with Bernstein's inequality for the second derivatives
(`PDE.Analysis.Approximation.abs_le_of_grid_of_mem_trigSums`, staged). The grid statement here
bounds the second derivatives by coefficient moments instead, as level 8 does for its even
fields; both bound the maximum from node values on a grid.

## What stays open

The row checks are a hypothesis of the theorems of (4.68) and (4.69) here: they give the lower
bound of the mass. For (4.68) nothing else is: the tables, the two moment bounds (`A = 605`,
`C = 195`) and the inequalities at the nodes are theorems of `EigenResidual.SupTables`,
`SupMoments`, `SupNode`, `SupRows`. For (4.69) nothing else is either: the bound of the nine
gradient tables is proved from the nodes of a grid by (7.2), in its form for several tables,
in `EigenResidual.GradBound`, with `Exact/Odd/GradientGrid.lean`, `EigenResidual.GradNode` and
`GradRows`; the statement `norm_grad_vbar_le_of_tables` here is kept as the reduction to
the tables and is not used by that proof. A float survey of the node values
(`Computation/Exact/check-eigen-sup.py`, not a proof) finds `|∇v_raw| ≤ 0.038317` at the
nodes of the grid of the row checks off the axis (`0 < β < π/2`,
`θ > 0`), 11.3 percent below the bound.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2
open scoped RealInnerProductSpace

/-- The lower bound of the mass of the stored November eigenfunction that the row checks give:
`4π 22³ · eigenMassBound`, about `0.9999998`. -/
def eigenMass : ℝ := 4 * Real.pi * November.rawEigenfunction.scale ^ 3 * eigenMassBound

/-- The lower bound of the mass is positive. -/
theorem eigenMass_pos : 0 < eigenMass :=
  mul_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos)
    (pow_pos November.rawEigenfunction_scale_pos 3)) eigenBounds_compare.1

/-- **(4.68) from the row checks and one pointwise bound.** If the 2009 row checks of the
(4.66) certificate pass and the stored eigenfunction satisfies `|v_raw(x)| ≤ 0.0319 √m` at
every point `x`, with `m = eigenMass`, then (4.68) of arXiv:2509.25116v3 holds for the
normalized November eigenfunction. -/
theorem norm_vbar_le_of_raw (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true)
    (hsup : ∀ x : ℝ^3,
      ‖November.rawEigenfunction.cartesianVelocity x‖ ≤ 319 / 10000 * √eigenMass) :
    November.NormVbarLe :=
  November.norm_vbar_le_of_mass eigenMass_pos (le_integral_inner_rawVelocity_of_rowChecks hrows)
      hsup

/-- **(4.69) from the row checks and one pointwise bound.** If the 2009 row checks of the
(4.66) certificate pass and the Frobenius norm of the gradient of the stored eigenfunction is
at most `0.0432 √m` at every point `x ≠ 0`, with `m = eigenMass`, then (4.69) of
arXiv:2509.25116v3 holds for the normalized November eigenfunction. -/
theorem norm_grad_vbar_le_of_raw (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true)
    (hsup : ∀ x : ℝ^3, x ≠ 0 → √(∑ i : Fin 3,
      ‖fderiv ℝ November.rawEigenfunction.cartesianVelocity x (EuclideanSpace.single i 1)‖ ^ 2) ≤
        432 / 10000 * √eigenMass) :
    November.NormGradVbarLe :=
  November.norm_grad_vbar_le_of_mass eigenMass_pos
      (le_integral_inner_rawVelocity_of_rowChecks hrows) hsup

/-- **(4.68) from the row checks and a bound of three tables.** If the 2009 row checks of the
(4.66) certificate pass and the velocity tables `U_k` of the stored eigenfunction (the table of
its first column plus the table of its later columns) satisfy
`cos² β ∑_k U_k(β, θ)² ≤ 0.0319² m` at every `0 < β < π/2` and `0 < θ < π`, with
`m = eigenMass`, then (4.68) of arXiv:2509.25116v3 holds for the normalized November
eigenfunction. The left side is `|v_raw|²` at the points `22 tan β · ω(θ, φ)`, which are the
points off the symmetry axis; the axis and the origin follow by continuity. -/
theorem norm_vbar_le_of_tables
    (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true)
    (htab : ∀ β ∈ Set.Ioo 0 (Real.pi / 2), ∀ θ ∈ Set.Ioo 0 Real.pi,
      Real.cos β ^ 2 * ∑ k : Fin 3,
          (November.rawEigenfunction.firstColumn.velocityTrig k +
            November.rawEigenfunction.laterVelocityTrig k).eval β θ ^ 2 ≤
        (319 / 10000) ^ 2 * eigenMass) :
    November.NormVbarLe := by
  refine norm_vbar_le_of_raw hrows
    (November.rawEigenfunction.norm_cartesianVelocity_le_of_tables
      November.rawEigenfunction_scale_pos (by positivity) fun β hβ θ hθ ↦ ?_)
  rw [mul_pow, Real.sq_sqrt eigenMass_pos.le]
  exact htab β hβ θ hθ

/-- **The stored eigenfunction at every point from two bounds of second derivatives and the
nodes of the grid.** Let `U_k` be the velocity tables of the stored eigenfunction and `S_k`
three tables of any degree with the values `cos β · U_k`. If `A` and `C` are at least
`sqSumβBound` and `sqSumθBound` of the tables `S_k` (PDEAtlas's moment bounds of the second
derivatives in `β` and in `θ` of `∑_k S_k²`), and
`cos² β ∑_k U_k² ≤ 0.0319² m - (A h_β² + C h_θ²)/8` at the nodes `(j h_β, n h_θ)`, `j ≤ 2008`,
`n ≤ 1410`, with `h_β = π/4016`, `h_θ = π/2820` and `m = eigenMass`, then
`|v_raw(x)| ≤ 0.0319 √m` at every point `x`. No row check enters: with the row checks this is
(4.68), by `norm_vbar_le_of_raw`. -/
theorem norm_rawVelocity_le_of_grid {A C : ℝ}
    {Mβ Mθ : ℕ} (S : Fin 3 → TrigPoly2 Mβ Mθ ℝ)
    (hS : ∀ (k : Fin 3) (β θ : ℝ), (S k).eval β θ = Real.cos β *
      (November.rawEigenfunction.firstColumn.velocityTrig k +
        November.rawEigenfunction.laterVelocityTrig k).eval β θ)
    (hA : sqSumβBound S ≤ A) (hC : sqSumθBound S ≤ C)
    (hv : ∀ j : ℕ, j ≤ 2008 → ∀ n : ℕ, n ≤ 1410 →
      Real.cos (j * (Real.pi / (2 * (2008 : ℕ)))) ^ 2 * ∑ k : Fin 3,
          (November.rawEigenfunction.firstColumn.velocityTrig k +
            November.rawEigenfunction.laterVelocityTrig k).eval
              (j * (Real.pi / (2 * (2008 : ℕ)))) (n * (Real.pi / (2 * (1410 : ℕ)))) ^ 2 ≤
        (319 / 10000) ^ 2 * eigenMass -
          (A * (Real.pi / (2 * (2008 : ℕ))) ^ 2 / 8 +
            C * (Real.pi / (2 * (1410 : ℕ))) ^ 2 / 8))
    (x : ℝ^3) :
    ‖November.rawEigenfunction.cartesianVelocity x‖ ≤ 319 / 10000 * √eigenMass := by
  have h := November.rawEigenfunction.norm_cartesianVelocity_le_of_grid
    November.rawEigenfunction_scale_pos (Nβ := 2008) (Nθ := 1410)
    (mul_nonneg (sq_nonneg _) eigenMass_pos.le) S hS hA hC (by norm_num) (by norm_num) hv x
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at h

/-- **(4.69) from the row checks and a bound of nine tables.** If the 2009 row checks of the
(4.66) certificate pass and the nine gradient tables `G_ij` of the stored eigenfunction satisfy
`∑_{i,j} G_ij(β, θ)² ≤ 0.0432² m` at every `0 < β < π/2` and `0 < θ < π`, with `m = eigenMass`,
then (4.69) of arXiv:2509.25116v3 holds for the normalized November eigenfunction. The left
side is the square of the Frobenius norm of `∇v_raw` at the points `22 tan β · ω(θ, φ)`, which
are the points off the symmetry axis; the points of the axis other than the origin follow by
continuity in `θ`. -/
theorem norm_grad_vbar_le_of_tables
    (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true)
    (htab : ∀ β ∈ Set.Ioo 0 (Real.pi / 2), ∀ θ ∈ Set.Ioo 0 Real.pi,
      ∑ i : Fin 3, ∑ j : Fin 3, (November.rawEigenfunction.gradientTrig i j).eval β θ ^ 2 ≤
        (432 / 10000) ^ 2 * eigenMass) :
    November.NormGradVbarLe := by
  refine norm_grad_vbar_le_of_raw hrows fun x hx ↦
    November.rawEigenfunction.sqrt_sum_norm_sq_fderiv_le_of_tables
      November.rawEigenfunction_scale_pos (by positivity) (fun β hβ θ hθ ↦ ?_) hx
  rw [mul_pow, Real.sq_sqrt eigenMass_pos.le]
  exact htab β hβ θ hθ

end NavierStokes.Nonuniqueness.Exact.EigenResidual
