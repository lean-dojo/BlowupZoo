/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Gradient.Nodes
public import NavierStokes.Nonuniqueness.Exact.FiniteRank.GradientFrobenius
public import NavierStokes.Nonuniqueness.Exact.Candidates.InverseEven
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# (4.86) for the November data, from the node tests

## Motivation

(4.86) of arXiv:2509.25116v3 (p. 43) says `(∑_j ‖∇φ_j^U‖²_{L^∞})^{1/2} ≤ 0.37` for the 18 even
inverse fields, with the Frobenius norm of the matrix. Which finite tests prove it?

## The idea

For each field `Φ_j` the kernel tests the nodes of a uniform grid on the quarter period
`[0, π/2]²`: the rows `β = stride j · a π / 2820` and all nodes `θ = b π / 1224`. A passing test
bounds the Frobenius norm of the gradient at the node by `nodeBound (sigma j)`. The gradient in
the spherical frame is a matrix of trigonometric polynomials of degree at most `605` in `β` and
`301` in `θ`, even or odd about `0` and `π/2` in each variable. So the form of (7.2) for the
Euclidean norm of several trigonometric polynomials applies
(`TrigPoly2.sum_sq_eval_le_of_quadrant_grid`, staged; not in the paper, whose (7.2) on p. 67
is for one function). The Frobenius norm is at most
`nodeBound (sigma j) / (1 - ((605 h_β)² + (301 h_θ)²) / 8)` at every point, with the mesh sizes
`h_β = stride j · π / 2820` and `h_θ = π / 1224`. With `π ≤ 3.1416` this is at most the rational
number `rho j`. The field of the paper is `φ_j^U = -Φ_j`, with the same norm. The kernel then
adds the 18 squares: their sum is at most `0.37²`.

The authors bound each of the nine entries of `∇Φ_j` by (7.2) and add the squares of the nine
suprema, which gives `0.369356` in their computation. Here the form of (7.2) for the Euclidean
norm bounds the Frobenius norm itself, whose supremum is smaller: the aggregate of the node
maxima, the root of the sum of their squares over the 18 fields, is `0.283014` (survey stage
of the generator, floating point). This room pays for a coarser grid: the bound is `0.364261`,
and the 12,238 rows pass in the kernel (260 modules, `Final.lean`).

## Main results

All for one example, the 18 even inverse fields of the November data.

* `closureQ`, `rho`: the constant of (7.2) with `π ≤ 3.1416`, and the bound of field `j`.
* `sum_sq_rho_le`: `∑_j rho j ^ 2 ≤ 0.37²`, a comparison of rationals in the kernel.
* `sqrt_sum_sq_fderiv_phiEven_le`: the Frobenius norm of `∇φ_j^U` is at most `rho j` away from
  the origin, if the node tests of field `j` pass.
* `aggregate_le_of_rowChecks`: (4.86) from the node tests of the 18 fields.

## Relations

The node bound is `sum_sq_gradientTrig_le_of_rowCheck` (`Nodes.lean`). The step from the nodes
to all points is `FiniteRank.DecayingCoefficients.sqrt_sum_sq_fderiv_cartesianVelocity_le_of_nodes`
(`Exact/FiniteRank/GradientFrobenius.lean`, with its form for `-Φ_j`), which rests on the staged
`PDE.Analysis.TrigPoly2.sum_sq_eval_le_of_quadrant_grid`, the form of (7.2) for the Euclidean
norm of finitely many tables. The statement is `November.GradAggregateLe` of
`Candidates/InverseEven.lean`. Level 8 bounds the operator norms of its own 19 fields by a cover
with bands and moments (`FiniteRank.EvenOp.even_operator_frozenEvenFields`); that route is not
used here. `Final.lean` applies `aggregate_le_of_rowChecks` to the tests of `Rows.lean`.

## What stays open

Nothing in this module. The node tests are the modules `Rows‹jj›x‹kk›.lean`: all 12,238 rows
pass in the kernel (260 modules), and `Final.lean` has (4.86) with the bound `0.364261`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.Gradient

open Finset NavierStokes.Nonuniqueness.FiniteRank

/-- The constant of (7.2) for the rows of stride `s`, with `π ≤ 3.1416`: an upper bound of
`((605 h_β)² + (301 h_θ)²) / 8` for `h_β = s π / 2820` and `h_θ = π / 1224`. -/
def closureQ (s : ℕ) : ℚ :=
  ((605 * (31416 / 10000 * s / 2820)) ^ 2 + (301 * (31416 / 10000 / 1224)) ^ 2) / 8

/-- The bound of the Frobenius norm of the gradient of the even inverse field `j`: the bound at
its tested nodes divided by `1 - closureQ (stride j)`, as (7.2) says. It is the `ρ_j` of
`November.GradAggregateLe`, not the constant `ρ` of (7.2), which is `closureQ` here. -/
def rho (j : ℕ) : ℚ := nodeBound (sigma j) / (1 - closureQ (stride j))

set_option maxRecDepth 100000 in
-- a comparison of 18 rational numbers with numerators of about 70 digits
/-- **The 18 bounds add up**: `∑_j rho j ^ 2 ≤ 0.37²`. The sum is about `0.132686`, and
`0.37² = 0.1369`. -/
theorem sum_sq_rho_le : ∑ j ∈ range 18, rho j ^ 2 ≤ (37 / 100) ^ 2 := by
  cega

set_option maxRecDepth 100000 in
-- eighteen evaluations of a short list and of a rational number
/-- The strides divide `1410`, and the grid of every field meets the condition of (7.2) on the
certification grid (p. 67): `closureQ (stride j) < 1`. -/
theorem stride_spec : ∀ j < 18, stride j ∣ 1410 ∧ 0 < stride j ∧ closureQ (stride j) < 1 := by
  cega

/-- **The gradient of one field.** If the node tests of the even inverse field `j` pass on its
tested rows `a ≤ 1410 / stride j`, then away from the origin the Frobenius norm of `∇φ_j^U` is
at most `rho j`. The tests bound the norm at the nodes of the grid with `1410 / stride j` cells
in `β` and `612` cells in `θ`, and the form of (7.2) for the Euclidean norm of several
trigonometric polynomials (`sum_sq_eval_le_of_quadrant_grid`, staged; not in the paper) bounds
it everywhere. -/
theorem sqrt_sum_sq_fderiv_phiEven_le (j : Fin 18)
    (h : ∀ a ≤ 1410 / stride j, fieldRowCheck j a = true) {x : ℝ^3} (hx : x ≠ 0) :
    √(∑ i : Fin 3, ‖fderiv ℝ (November.phiEven j) x (EuclideanSpace.single i 1)‖ ^ 2) ≤
      ((rho j : ℚ) : ℝ) := by
  obtain ⟨⟨k, hk⟩, hs0, hcl⟩ := stride_spec j j.2
  set s := stride j with hs
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.mul_zero] at hk
    exact absurd hk (by norm_num)
  have hN : 1410 / s = k := by rw [hk, Nat.mul_div_cancel_left k hs0]
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hsk : (s : ℝ) * k = 1410 := by exact_mod_cast hk.symm
  -- the mesh sizes of the grid of field `j`
  have hβ : Real.pi / 2 / (k : ℝ) = s * Real.pi / 2820 := by
    rw [div_div, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [hsk, Real.pi_pos]
  have hθ : Real.pi / 2 / ((612 : ℕ) : ℝ) = Real.pi / 1224 := by
    rw [div_div]
    norm_num
  -- the constant of (7.2) is at most its rational bound
  have hπ : Real.pi ≤ 31416 / 10000 := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    exact this.le
  have hclR : (((2 * 300 + 5 : ℕ) : ℝ) * (Real.pi / 2 / (k : ℝ))) ^ 2 +
      (((2 * 150 + 1 : ℕ) : ℝ) * (Real.pi / 2 / ((612 : ℕ) : ℝ))) ^ 2 ≤
        8 * ((closureQ s : ℚ) : ℝ) := by
    rw [hβ, hθ]
    simp only [closureQ]
    push_cast
    have h1 : 605 * (s * Real.pi / 2820) ≤ 605 * (31416 / 10000 * (s : ℝ) / 2820) := by
      have := mul_le_mul_of_nonneg_left hπ hsR.le
      linarith
    have h2 : 301 * (Real.pi / 1224) ≤ 301 * (31416 / 10000 / 1224 : ℝ) := by linarith
    have h1' := pow_le_pow_left₀ (by positivity) h1 2
    have h2' := pow_le_pow_left₀ (by positivity) h2 2
    norm_num at h1' h2' ⊢
    linarith
  have hclQ : ((closureQ s : ℚ) : ℝ) < 1 := by exact_mod_cast hcl
  have hS0 : (0 : ℝ) ≤ ((nodeBound (sigma j) : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ nodeBound (sigma j) := by
      unfold nodeBound etaQ vbQ
      positivity
    exact_mod_cast this
  -- the node tests, at the nodes of the grid of field `j`
  have hnodes : ∀ a ≤ k, ∀ b ≤ (612 : ℕ), ∑ p : Fin 3, ∑ r : Fin 3,
      ((November.rawInverseEven j).gradientTrig p r).eval ((a : ℝ) * (Real.pi / 2 / (k : ℝ)))
        ((b : ℝ) * (Real.pi / 2 / ((612 : ℕ) : ℝ))) ^ 2 ≤
          ((nodeBound (sigma j) : ℚ) : ℝ) ^ 2 := by
    intro a ha b hb
    have hrow := h a (by rw [hN]; exact ha)
    have hle : s * a ≤ 1410 := by rw [hk]; exact Nat.mul_le_mul_left s ha
    have hq := sum_sq_gradientTrig_le_of_rowCheck j hle hrow hb
    have e1 : (a : ℝ) * (Real.pi / 2 / (k : ℝ)) = ((s * a : ℕ) : ℝ) * Real.pi / (2 * 1410) := by
      rw [hβ]
      push_cast
      ring
    have e2 : (b : ℝ) * (Real.pi / 2 / ((612 : ℕ) : ℝ)) = (b : ℝ) * Real.pi / (2 * 612) := by
      rw [hθ]
      ring
    rw [e1, e2]
    exact hq
  have hden : ((((2 * 300 + 5 : ℕ) : ℝ) * (Real.pi / 2 / (k : ℝ))) ^ 2 +
      (((2 * 150 + 1 : ℕ) : ℝ) * (Real.pi / 2 / ((612 : ℕ) : ℝ))) ^ 2) / 8 < 1 := by linarith
  -- the field of the paper is minus the stored field, and `1 - closureQ` is the smaller divisor
  have hraw := (November.rawInverseEven j).sqrt_sum_sq_fderiv_neg_cartesianVelocity_le_of_nodes
    (by rw [November.rawInverseEven_scale]; norm_num) hk0 (by norm_num : 0 < 612) hS0 hnodes hden hx
  refine (show _ ≤ _ from hraw).trans ?_
  have e : ((rho j : ℚ) : ℝ) = ((nodeBound (sigma j) : ℚ) : ℝ) / (1 - ((closureQ s : ℚ) : ℝ)) := by
    simp only [rho, hs]
    push_cast
    ring
  rw [e]
  exact div_le_div_of_nonneg_left hS0 (by linarith) (by linarith)

/-- **(4.86) from the node tests** (arXiv:2509.25116v3, p. 43):
`(∑_j ‖∇φ_j^U‖²_{L^∞})^{1/2} ≤ 0.37` for the 18 even inverse fields of the November data, with
the Frobenius norm, if every field passes the node tests on its rows. The bounds are the
numbers `rho j`. -/
theorem aggregate_le_of_rowChecks
    (h : ∀ j : Fin 18, ∀ a ≤ 1410 / stride j, fieldRowCheck j a = true) :
        November.GradAggregateLe := by
  refine ⟨fun j ↦ ((rho j : ℚ) : ℝ), fun j x hx ↦ sqrt_sum_sq_fderiv_phiEven_le j (h j) hx, ?_⟩
  have hsum : ∑ j : Fin 18, ((rho j : ℚ) : ℝ) ^ 2 ≤ (37 / 100 : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ ((rho j : ℚ) : ℝ) ^ 2)]
    have := (Rat.cast_le (K := ℝ)).mpr sum_sq_rho_le
    push_cast at this
    exact this
  calc √(∑ j : Fin 18, ((rho j : ℚ) : ℝ) ^ 2) ≤ √((37 / 100 : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 37 / 100 := Real.sqrt_sq (by norm_num)

end NavierStokes.Nonuniqueness.Exact.Gradient
