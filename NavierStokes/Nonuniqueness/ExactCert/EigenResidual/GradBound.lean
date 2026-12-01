/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupBound
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradNode
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.GradRows
public import NavierStokes.Nonuniqueness.Exact.Odd.GradientGrid
import FloatLib.Tactic.Interval

/-!
# (4.69) for the November eigenfunction from the row checks of (4.66)

## Motivation

(4.69) of arXiv:2509.25116v3 (p. 42) says `‖∇v̄‖_∞ ≤ 0.0432` for the normalized eigenfunction.
`EigenResidual.SupNorms` reduces it to the row checks of (4.66), which bound the mass of the
stored field from below, and to the bound `|∇v_raw(x)| ≤ 0.0432 √m` of the Frobenius norm of
the gradient of the stored field at every point but the origin. Is that bound true?

## The idea

Yes, by the grid bound (7.2) of the paper, p. 67, in its form for the Euclidean norm of
several tables (the paper states (7.2) for one scalar function). In the spherical frame the
nine entries of the gradient are the values of nine trigonometric tables of the degree
`(606, 301)` in the compactified radius `β` and the polar angle `θ`. Bernstein's inequality
bounds the second derivatives of a trigonometric sum by the square of its degree times its
largest value, so the largest Frobenius norm on the plane is at most the largest one at the
nodes of a grid divided by `1 - a`, with `a = ((606 h_β)² + (301 h_θ)²)/8`. The tables of
column 0 are odd about `β = 0` and those of the later columns even, so the nodes with `β < 0`
are the nodes of the quadrant for the second combination of the two parts, and the kernel
tests both combinations at the nodes `(j π/4016, m π/1410)`, `j ≤ 2008`, `m ≤ 705`: the
Frobenius norm of the program values is at most `0.039` there (`gradRows_check`), and each
exact entry is within `10⁻¹⁴` of the program's. On this grid `1/(1 - a)` is `1.0921`, and
`0.039 · 1.0921 = 0.04259` is below `0.0432 √m`, which is at least `0.0431986`.

## Main results

All for one example, the November eigenfunction.

* `gradNodeBound_le_sq`: the bound of the nine squares at a node is at most
  `(0.03900000039)²`.
* `gradClosure_lt_one`, `gradNodeSup_div_le`: `a < 1`, and
  `0.03900000039 / (1 - a) ≤ 0.0432 √m` with `m = eigenMass`.
* `sqrt_sum_norm_sq_fderiv_rawVelocity_le`: the Frobenius norm of `∇v_raw(x)` is at most
  `0.0432 √m` at every `x ≠ 0`, with no hypothesis.
* `norm_grad_vbar_le_of_rows`: (4.69) from the 2009 row checks of (4.66).

## Relations

`gradRows_check` (`EigenResidual.GradRows`, the kernel), `sum_sq_gradientTrig_le_of_gradRowCheckAt`
(`EigenResidual.GradNode`, the soundness of the test),
`Eigenpair.CandidateCoefficients.sqrt_sum_norm_sq_fderiv_le_of_quadrant_nodes`
(`Exact/Odd/GradientGrid.lean`, the grid bound for every stored odd field), `le_eigenMassBound`
(`EigenResidual.SupBound`) and `norm_grad_vbar_le_of_raw` (`EigenResidual.SupNorms`).
`EigenResidual.Bound` applies `norm_grad_vbar_le_of_rows` to the row checks. The single inequality
between numbers and `π` is proved by FloatLib's `interval`. `EigenResidual.SupBound` is the twin for
(4.68), which uses a cover of the quadrant with moment bounds in the place of (7.2).

## What stays open

The row checks of (4.66) are a hypothesis of `norm_grad_vbar_le_of_rows`: they are the modules
`Rows*`, 17 hours of kernel time. The node threshold `0.039` and the stride two in `θ` are
choices: the largest node value is about `0.038317` (float survey, not a proof), and with
every node of the row the factor would be `1.0440`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open MeasureTheory PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics Finset
open NavierStokes.SpectralProfile
open scoped RealInnerProductSpace

/-- The bound of the sum of the nine squares at a node whose test passes is at most the square
of `0.03900000039`. -/
theorem gradNodeBound_le_sq : gradNodeBound ≤ (3900000039 / 10 ^ 11) ^ 2 := by
  unfold gradNodeBound
  norm_num

/-- The number `a = ((606 h_β)² + (301 h_θ)²)/8` of the grid bound (7.2) for the degree
`(2 · 300 + 6, 2 · 150 + 1)` on the grid with `h_β = π/4016`, `h_θ = π/1410` is below one. It
is about `0.0843`. -/
theorem gradClosure_lt_one :
    ((((2 * 300 + 6 : ℕ) : ℝ) * (Real.pi / (2 * (2008 : ℕ)))) ^ 2 +
      (((2 * 150 + 1 : ℕ) : ℝ) * (Real.pi / (2 * (705 : ℕ)))) ^ 2) / 8 < 1 := by
  push_cast
  interval

/-- **The node bound fits under `0.0432 √m` after the grid bound.** With
`a = ((606 π/4016)² + (301 π/1410)²)/8` and `m = eigenMass`:
`0.03900000039 / (1 - a) ≤ 0.0432 √m`. The left side is about `0.042591`, and the right side
is at least `0.0431986`, its value with the decimal bound `Q_m ≥ 7473/10⁹` of the mass that
the proof uses; with `m` about `0.9999998` it is about `0.043200`. -/
theorem gradNodeSup_div_le :
    3900000039 / 10 ^ 11 /
        (1 - ((((2 * 300 + 6 : ℕ) : ℝ) * (Real.pi / (2 * (2008 : ℕ)))) ^ 2 +
          (((2 * 150 + 1 : ℕ) : ℝ) * (Real.pi / (2 * (705 : ℕ)))) ^ 2) / 8) ≤
      432 / 10000 * √eigenMass := by
  -- the squared inequality with the decimal lower bound of the mass, between numbers and `π`
  have hnum : (3900000039 / 10 ^ 11 /
      (1 - ((606 * (Real.pi / (2 * 2008))) ^ 2 + (301 * (Real.pi / (2 * 705))) ^ 2) / 8)) ^ 2 ≤
      (432 / 10000) ^ 2 * (4 * Real.pi * (22 : ℝ) ^ 3 * (7473 / 10 ^ 9)) := by
    interval
  have hQ := le_eigenMassBound
  have hm : 4 * Real.pi * (22 : ℝ) ^ 3 * (7473 / 10 ^ 9) ≤ eigenMass := by
    unfold eigenMass
    rw [November.rawEigenfunction_scale]
    gcongr
  have h1 := (le_abs_self _).trans (Real.abs_le_sqrt hnum)
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num)] at h1
  push_cast
  exact h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm) (by norm_num))

/-- **The gradient of the stored November eigenfunction away from the origin.** The Frobenius
norm of `∇v_raw(x)` is at most `0.0432 √m` at every `x ≠ 0`, with `m = eigenMass`, about
`0.9999998`. No hypothesis: the kernel has run the node tests of the 2009 rows for both
combinations of the two parts of the gradient, and their soundness, the grid bound and the
comparison of the numbers are theorems. -/
theorem sqrt_sum_norm_sq_fderiv_rawVelocity_le {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3, ‖fderiv ℝ November.rawEigenfunction.cartesianVelocity x
      (EuclideanSpace.single i 1)‖ ^ 2) ≤ 432 / 10000 * √eigenMass :=
  (November.rawEigenfunction.sqrt_sum_norm_sq_fderiv_le_of_quadrant_nodes
    November.rawEigenfunction_scale_pos (Nβ := 2008) (Nθ := 705) (by norm_num) (by norm_num)
    (S := 3900000039 / 10 ^ 11) (by norm_num)
    (fun j hj _ hm ↦ (sum_sq_gradientTrig_le_of_gradRowCheckAt
      (gradRows_check ⟨j, Nat.lt_succ_of_le hj⟩) hm).1.trans gradNodeBound_le_sq)
    (fun j hj _ hm ↦ (sum_sq_gradientTrig_le_of_gradRowCheckAt
      (gradRows_check ⟨j, Nat.lt_succ_of_le hj⟩) hm).2.trans gradNodeBound_le_sq)
    gradClosure_lt_one hx).trans gradNodeSup_div_le

/-- **(4.69) from the row checks of (4.66).** If the 2009 row checks of the (4.66) certificate
pass, then (4.69) of arXiv:2509.25116v3 holds for the normalized November eigenfunction:
`‖∇v̄‖_∞ ≤ 0.0432` in the Frobenius norm, away from the origin. The row checks give the lower
bound `m` of the mass and are the only hypothesis; the bound
`sqrt_sum_norm_sq_fderiv_rawVelocity_le` of the stored field has none. -/
theorem norm_grad_vbar_le_of_rows (hrows : ∀ j : Fin (2008 + 1), eigenRowCheckAt j = true) :
    November.NormGradVbarLe :=
  norm_grad_vbar_le_of_raw hrows fun _ hx ↦ sqrt_sum_norm_sq_fderiv_rawVelocity_le hx

end NavierStokes.Nonuniqueness.Exact.EigenResidual
