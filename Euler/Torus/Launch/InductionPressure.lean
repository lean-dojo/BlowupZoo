/-
Authors: Levent Alpöge, Tristan Buckmaster, Matei P. Coiculescu

This file has been modified from its original form in EulerBlowupPublic
(https://github.com/mcoiculescu/EulerBlowupPublic), `formalization/lean/TorusEuler/InductionPressure.lean`,
and is included with the permission of the authors (20 November 2026).
-/
module

public import Euler.Torus.Endpoint.ResidualGradient
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The pressure budget of the induction: the sum of the inverse frequencies

If each term of a positive sequence is at least twice the one before, the inverses are dominated by
a geometric series. The lemma `TorusEuler.inductionPressure_sum_le` says: if `freq 0 > 0` and
`2 * freq n ≤ freq (n + 1)` for all `n`, then for every `j` the sum of `(freq i)⁻¹` over `i < j` is
at most `2 / freq 0`. `TorusEuler.inductionPressure_eulerianCoercivity` in
`Euler.Torus.Hierarchy.ParentGeometry` uses it to turn the bound that the induction keeps for the
Hessian of the pressure into `D²p - ∇R ≤ Id`.

## Motivation

How large is the bound for the pressure Hessian that the induction accumulates? Property (T3)
of Theorem 7.1 of the paper is `D²π_j ≤ (∑_{i=1}^{j} λ_{i-1}⁻¹) Id`. Item 1 of the proof
(Subsection 7.2) uses that this sum is at most `2/N`, because `λ₀ = N` and each frequency is at
least twice the one before. Together with the bound for the gradient of the residual this gives
the hypothesis (5.2), `D²p_U - ∇R_U ≤ Id`, of the endpoint problem at every step. This module
proves the bound for the sum.

## The idea

If each term of a positive sequence is at least twice the one before, then `λ_i ≥ 2^i λ₀`. So
the inverses are dominated by the geometric series `λ₀⁻¹ ∑ 2^(-i)`, whose partial sums are at
most `2 λ₀⁻¹`.

## Main results

* **lemma** `TorusEuler.inductionPressure_sum_le`: for every real sequence `freq` with
  `freq 0 > 0` and `2 freq n ≤ freq (n + 1)` for all `n`, and for every `j`, the sum of
  `(freq i)⁻¹` over `i < j` is at most `2 / freq 0`.

## Relations

The proof uses the bound `sum_geometric_two_le` of Mathlib for the partial sums of the geometric
series. The lemma is used by `inductionPressure_eulerianCoercivity`
(`Euler.Torus.Hierarchy.ParentGeometry`), which derives (5.2) at a point from the pressure bound
(T3) when `freq 0 ≥ 4` and the gradient of the residual has norm at most `1/2`.

## What stays open

The lemma is about an arbitrary sequence. That the frequencies of the schedule at least double
at each step, and the bound for the gradient of the residual, are supplied where the induction
applies `inductionPressure_eulerianCoercivity`, in `Euler.Torus.Induction.ParentGeometry`.
-/

@[expose] public section

open Set
open scoped BigOperators InnerProductSpace

namespace TorusEuler

/-- The sum of all pressure-Hessian budgets through a given step in Theorem 7.1. For every real
sequence `freq` with `freq 0 > 0` and `2 * freq n ≤ freq (n + 1)` for all `n`, and every `j`, the
sum of `(freq i)⁻¹` over `i < j` is at most `2 / freq 0`. With the frequencies of the schedule
this bounds the right side of (T3) by `2 / N`, uniformly in the step, which is what the
coercivity (5.2) of every endpoint problem needs. The proof: `freq i ≥ 2 ^ i * freq 0`, and the
partial sums of the geometric series with ratio `1/2` are at most `2`. -/
theorem inductionPressure_sum_le {freq : ℕ → ℝ} (h0 : 0 < freq 0)
    (hgrow : ∀ n, 2 * freq n ≤ freq (n + 1)) (j : ℕ) :
    (∑ i ∈ Finset.range j, (freq i)⁻¹) ≤ 2 / freq 0 := by
  have hFreq (i : ℕ) : freq 0 * 2 ^ i ≤ freq i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, ← mul_assoc, mul_comm (freq 0 * 2 ^ i)]
      exact (mul_le_mul_of_nonneg_left ih (by norm_num)).trans (hgrow i)
  have hInv (i : ℕ) : (freq i)⁻¹ ≤ (freq 0)⁻¹ * (1 / 2 : ℝ) ^ i := by
    rw [one_div, inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) (hFreq i)
  calc
    (∑ i ∈ Finset.range j, (freq i)⁻¹) ≤
        ∑ i ∈ Finset.range j, (freq 0)⁻¹ * (1 / 2 : ℝ) ^ i :=
      Finset.sum_le_sum fun i _ => hInv i
    _ = (freq 0)⁻¹ * ∑ i ∈ Finset.range j, (1 / 2 : ℝ) ^ i := by rw [Finset.mul_sum]
    _ ≤ (freq 0)⁻¹ * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le j) (inv_nonneg.mpr h0.le)
    _ = 2 / freq 0 := by rw [div_eq_mul_inv, mul_comm]

end TorusEuler
