/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.Matrix.BilinearError

/-!
# Perturbation of a bilinear form on two windows

## Motivation

`PDE.Analysis.abs_bilinear_sub_le` bounds the change of a bilinear form `∑_{i,j<q} φ_i ψ_j ν_{ij}`
under perturbations of the two vectors and of the kernel, for two vectors on one window of `q`
slots. A form that pairs a row of `n` slots with a row of `m` slots (a velocity row with a
pressure row in the certificate of (4.77) of arXiv:2509.25116v3, p. 43) has two windows. Does
the same bound hold?

## The idea

Yes, with the same proof: the difference of two terms is
`(φ_i - φ'_i) ψ_j ν_{ij} + φ'_i (ψ_j - ψ'_j) ν_{ij} + φ'_i ψ'_j (ν_{ij} - ν'_{ij})`, the kernel
`ν` is at most `1` in absolute value, and the distance of the two kernels is used only at the
pairs where `φ'_i ψ'_j ≠ 0`. The two sums factor because every term is a product of a function
of `i` and a function of `j`. Nothing uses that the two windows are equal.

## Main results

* `abs_bilinear_rect_sub_le` (scope: all vectors, all kernels, all windows `n`, `m`):
  `|∑_{i<n} ∑_{j<m} φ_i ψ_j ν_{ij} - ∑_{i<n} ∑_{j<m} φ'_i ψ'_j ν'_{ij}| ≤
  ‖φ - φ'‖₁ ‖ψ‖₁ + ‖φ'‖₁ ‖ψ - ψ'‖₁ + ε ‖φ'‖₁ ‖ψ'‖₁`.

## Relations

`abs_bilinear_sub_le` (`PDE/Analysis/Matrix/BilinearError.lean`) is the case `n = m`; the
`example` below derives its statement from the statement here. The certificate of (4.77) uses
the form with two windows in `NavierStokes/Nonuniqueness/Exact/InverseResidual/
OperatorFormSound.lean`.

## What stays open

Nothing here. In PDEAtlas the statement here would replace the proof of `abs_bilinear_sub_le`.
-/

@[expose] public section

namespace PDE.Analysis

open Finset

/-- **Perturbation of a bilinear form on two windows.** For a kernel `ν` with `|ν i j| ≤ 1` on
the window `n × m`, and a second kernel `ν'` within `ε` of `ν` at the pairs with
`φ' i * ψ' j ≠ 0`, the forms `∑_{i<n} ∑_{j<m} φ_i ψ_j ν_{ij}` and
`∑_{i<n} ∑_{j<m} φ'_i ψ'_j ν'_{ij}` differ by at most
`‖φ - φ'‖₁ ‖ψ‖₁ + ‖φ'‖₁ ‖ψ - ψ'‖₁ + ε ‖φ'‖₁ ‖ψ'‖₁`, the norms taken on the two windows. -/
theorem abs_bilinear_rect_sub_le {n m : ℕ} (φ ψ φ' ψ' : ℕ → ℝ) (ν ν' : ℕ → ℕ → ℝ) {ε : ℝ}
    (hν : ∀ i < n, ∀ j < m, |ν i j| ≤ 1)
    (hνν : ∀ i < n, ∀ j < m, φ' i * ψ' j ≠ 0 → |ν i j - ν' i j| ≤ ε) (hε : 0 ≤ ε) :
    |∑ i ∈ range n, ∑ j ∈ range m, φ i * ψ j * ν i j -
        ∑ i ∈ range n, ∑ j ∈ range m, φ' i * ψ' j * ν' i j| ≤
      (∑ i ∈ range n, |φ i - φ' i|) * (∑ j ∈ range m, |ψ j|) +
        (∑ i ∈ range n, |φ' i|) * (∑ j ∈ range m, |ψ j - ψ' j|) +
        ε * ((∑ i ∈ range n, |φ' i|) * (∑ j ∈ range m, |ψ' j|)) := by
  have hpt : ∀ i < n, ∀ j < m, |φ i * ψ j * ν i j - φ' i * ψ' j * ν' i j| ≤
      |φ i - φ' i| * |ψ j| + |φ' i| * |ψ j - ψ' j| + ε * (|φ' i| * |ψ' j|) := by
    intro i hi j hj
    have e : φ i * ψ j * ν i j - φ' i * ψ' j * ν' i j =
        (φ i - φ' i) * ψ j * ν i j + φ' i * (ψ j - ψ' j) * ν i j +
          φ' i * ψ' j * (ν i j - ν' i j) := by ring
    rw [e]
    have h1 : |(φ i - φ' i) * ψ j * ν i j| ≤ |φ i - φ' i| * |ψ j| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hν i hi j hj)
    have h2 : |φ' i * (ψ j - ψ' j) * ν i j| ≤ |φ' i| * |ψ j - ψ' j| := by
      rw [abs_mul, abs_mul]
      exact mul_le_of_le_one_right (by positivity) (hν i hi j hj)
    have h3 : |φ' i * ψ' j * (ν i j - ν' i j)| ≤ ε * (|φ' i| * |ψ' j|) := by
      by_cases h0 : φ' i * ψ' j = 0
      · rw [h0, zero_mul, abs_zero]; positivity
      · rw [abs_mul, show ε * (|φ' i| * |ψ' j|) = |φ' i * ψ' j| * ε by rw [abs_mul]; ring]
        exact mul_le_mul_of_nonneg_left (hνν i hi j hj h0) (abs_nonneg _)
    exact (abs_add_three _ _ _).trans (by linarith)
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ range n, |∑ j ∈ range m, φ i * ψ j * ν i j - ∑ j ∈ range m, φ' i * ψ' j * ν' i j|
      ≤ ∑ i ∈ range n, ∑ j ∈ range m, (|φ i - φ' i| * |ψ j| + |φ' i| * |ψ j - ψ' j| +
          ε * (|φ' i| * |ψ' j|)) := sum_le_sum fun i hi ↦ by
        rw [← sum_sub_distrib]
        exact (abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun j hj ↦ hpt i (mem_range.mp hi) j (mem_range.mp hj))
    _ = _ := by
        simp only [sum_add_distrib, ← mul_sum, ← sum_mul]

/-- **`abs_bilinear_sub_le` from the form with two windows**: the statement for two vectors on
one window of `q` slots is the case `n = m = q`. The type is that of PDEAtlas's theorem. -/
example : type_of% @abs_bilinear_sub_le := by
  intro _ φ ψ φ' ψ' ν ν' _ hν hνν hε
  exact abs_bilinear_rect_sub_le φ ψ φ' ψ' ν ν' hν hνν hε

end PDE.Analysis
