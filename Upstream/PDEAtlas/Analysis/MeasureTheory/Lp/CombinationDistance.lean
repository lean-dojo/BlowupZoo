/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Analysis.MeasureTheory.Lp.InnerCombination
public import Upstream.PDEAtlas.Analysis.Scalar.WeightedSumEnclosure

/-!
# The squared distance of a function from a finite combination

## Motivation

A residual is often a function `T` that one can evaluate less a finite combination `∑ⱼ cⱼ φⱼ`
of functions whose Gram matrix is known. Which numbers give the squared `L²` distance, and
which bounds of them give a bound of it?

## The idea

Expand the square: `∫ |T - ∑ⱼ cⱼ φⱼ|² = ∫ |T|² - 2 ∑ⱼ cⱼ ∫ ⟨T, φⱼ⟩ + cᵀ D c` with
`D i j = ∫ ⟨φᵢ, φⱼ⟩`. The pairings enter through one number, the sum `∑ⱼ cⱼ ∫ ⟨T, φⱼ⟩`, and with
a minus sign. So an upper bound of `∫ |T|²`, a lower bound of that sum and an upper bound of
the form `cᵀ D c` are enough. Enclosures of the single pairings give such a lower bound. The
expansion loses digits when the distance is small against the three numbers, so it serves when
there is room.

## Main results

All for every measure space, every real inner product space of values, all `L²` functions and
all finite families (scope: all).

* `integral_norm_sq_sub_sum_smul`: the expansion.
* `integral_norm_sq_sub_sum_smul_le_of_le_sum`: if `∫ |T|² ≤ n`, `P ≤ ∑ⱼ cⱼ ∫ ⟨T, φⱼ⟩` and
  `cᵀ D c ≤ g`, then `∫ |T - ∑ⱼ cⱼ φⱼ|² ≤ n - 2 P + g`.
* `integral_norm_sq_sub_sum_smul_le`: its case for enclosures of the pairings. If
  `∫ |T|² ≤ n`, `|∫ ⟨T, φⱼ⟩ - xⱼ| ≤ δⱼ` and `cᵀ D c ≤ g`, then
  `∫ |T - ∑ⱼ cⱼ φⱼ|² ≤ n - 2 ∑ⱼ cⱼ xⱼ + 2 ∑ⱼ |cⱼ| δⱼ + g`.

## Relations

`integral_inner_sub_smul_sub_smul` and `integral_norm_sq_sum_smul` (`InnerCombination.lean`),
next to which the module belongs. The enclosures give the lower bound
`∑ⱼ cⱼ xⱼ - ∑ⱼ |cⱼ| δⱼ` of the pairing sum by `abs_sum_mul_sub_sum_mul_le_sum_abs_mul`
(`Upstream/PDEAtlas/Analysis/Scalar/WeightedSumEnclosure.lean`). BlowupZoo uses the bound with
the lower bound of the sum for the residual of the solve of the trial of (4.87) of Hou, Wang
and Yang (arXiv:2509.25116v3, p. 43): a field known through tables less a combination of 25
fields supported on a ball (`NavierStokes/Nonuniqueness/Exact/AuxSolve/Reduction.lean`).

## What stays open

Nothing.
-/

@[expose] public section

namespace PDE.Analysis

open MeasureTheory
open scoped RealInnerProductSpace Matrix

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E]

/-- **The squared distance of a function from a finite combination**, for all `L²` functions:
with `D i j = ∫ ⟨φᵢ, φⱼ⟩`,
`∫ |T - ∑ⱼ cⱼ φⱼ|² = ∫ |T|² - 2 ∑ⱼ cⱼ ∫ ⟨T, φⱼ⟩ + cᵀ D c`. The square is expanded by
`integral_inner_sub_smul_sub_smul`, the pairing with the combination is linear, and the last
term is `integral_norm_sq_sum_smul`. -/
theorem integral_norm_sq_sub_sum_smul {ι : Type*} [Fintype ι] {T : Ω → E} {φ : ι → Ω → E}
    (hT : MemLp T 2 μ) (hφ : ∀ j, MemLp (φ j) 2 μ) {D : Matrix ι ι ℝ}
    (hD : ∀ i j, D i j = ∫ x, ⟪φ i x, φ j x⟫ ∂μ) (c : ι → ℝ) :
    ∫ x, ‖T x - ∑ j, c j • φ j x‖ ^ 2 ∂μ =
      (∫ x, ‖T x‖ ^ 2 ∂μ) - 2 * ∑ j, c j * ∫ x, ⟪T x, φ j x⟫ ∂μ + c ⬝ᵥ D *ᵥ c := by
  have hS : MemLp (fun x ↦ ∑ j, c j • φ j x) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ (hφ j).const_smul (c j)
  -- the pairing of `T` with the combination
  have hTS : ∫ x, ⟪T x, ∑ j, c j • φ j x⟫ ∂μ = ∑ j, c j * ∫ x, ⟪T x, φ j x⟫ ∂μ := by
    simp only [inner_sum, real_inner_smul_right]
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_inner_of_memLp_two hT (hφ j)).const_mul (c j)]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have h := integral_inner_sub_smul_sub_smul hT hT hS hS 1 1
  simp only [one_smul, one_mul, real_inner_self_eq_norm_sq] at h
  rw [h, hTS, integral_norm_sq_sum_smul hφ hD c]
  ring

/-- **A bound of the squared distance from a lower bound of the pairing sum**, for all `L²`
functions: if `∫ |T|² ≤ n`, `P ≤ ∑ⱼ cⱼ ∫ ⟨T, φⱼ⟩` and `cᵀ D c ≤ g` with `D i j = ∫ ⟨φᵢ, φⱼ⟩`,
then `∫ |T - ∑ⱼ cⱼ φⱼ|² ≤ n - 2 P + g`. The pairing sum has a minus sign in the expansion
`integral_norm_sq_sub_sum_smul`, so a bound from below is what the distance needs. -/
theorem integral_norm_sq_sub_sum_smul_le_of_le_sum {ι : Type*} [Fintype ι] {T : Ω → E}
    {φ : ι → Ω → E} (hT : MemLp T 2 μ) (hφ : ∀ j, MemLp (φ j) 2 μ) {D : Matrix ι ι ℝ}
    (hD : ∀ i j, D i j = ∫ x, ⟪φ i x, φ j x⟫ ∂μ) (c : ι → ℝ) {n g P : ℝ}
    (hn : ∫ y, ‖T y‖ ^ 2 ∂μ ≤ n) (hP : P ≤ ∑ j, c j * ∫ y, ⟪T y, φ j y⟫ ∂μ)
    (hg : c ⬝ᵥ D *ᵥ c ≤ g) :
    ∫ y, ‖T y - ∑ j, c j • φ j y‖ ^ 2 ∂μ ≤ n - 2 * P + g := by
  rw [integral_norm_sq_sub_sum_smul hT hφ hD c]
  linarith

/-- **A bound of the squared distance from enclosures of the pairings**, for all `L²`
functions: if `∫ |T|² ≤ n`, every pairing `∫ ⟨T, φⱼ⟩` is within `δⱼ` of `xⱼ`, and
`cᵀ D c ≤ g` with `D i j = ∫ ⟨φᵢ, φⱼ⟩`, then
`∫ |T - ∑ⱼ cⱼ φⱼ|² ≤ n - 2 ∑ⱼ cⱼ xⱼ + 2 ∑ⱼ |cⱼ| δⱼ + g`. It is
`integral_norm_sq_sub_sum_smul_le_of_le_sum` at `P = ∑ⱼ cⱼ xⱼ - ∑ⱼ |cⱼ| δⱼ`, which is a lower
bound of the pairing sum by `abs_sum_mul_sub_sum_mul_le_sum_abs_mul`. -/
theorem integral_norm_sq_sub_sum_smul_le {ι : Type*} [Fintype ι] {T : Ω → E} {φ : ι → Ω → E}
    (hT : MemLp T 2 μ) (hφ : ∀ j, MemLp (φ j) 2 μ) {D : Matrix ι ι ℝ}
    (hD : ∀ i j, D i j = ∫ x, ⟪φ i x, φ j x⟫ ∂μ) (c : ι → ℝ) {n g : ℝ} {x δ : ι → ℝ}
    (hn : ∫ y, ‖T y‖ ^ 2 ∂μ ≤ n) (hx : ∀ j, |(∫ y, ⟪T y, φ j y⟫ ∂μ) - x j| ≤ δ j)
    (hg : c ⬝ᵥ D *ᵥ c ≤ g) :
    ∫ y, ‖T y - ∑ j, c j • φ j y‖ ^ 2 ∂μ ≤
      n - 2 * ∑ j, c j * x j + 2 * ∑ j, |c j| * δ j + g := by
  have h := abs_sum_mul_sub_sum_mul_le_sum_abs_mul Finset.univ (c := c) fun j _ ↦ hx j
  have hP : ∑ j, c j * x j - ∑ j, |c j| * δ j ≤ ∑ j, c j * ∫ y, ⟪T y, φ j y⟫ ∂μ := by
    linarith [(abs_le.mp h).1]
  have hle := integral_norm_sq_sub_sum_smul_le_of_le_sum hT hφ hD c hn hP hg
  linarith

end PDE.Analysis
