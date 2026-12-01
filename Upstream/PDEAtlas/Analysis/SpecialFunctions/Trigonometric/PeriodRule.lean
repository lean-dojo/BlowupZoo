/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigSampling
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2QuotientParity
public import CAS.Analysis.SpecialFunctions.Trigonometric.CosineQuadrature
public import CAS.Analysis.SpecialFunctions.Trigonometric.EvenCosineSeries
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The exact quarter-period rule for tables of any parity

## Motivation

The exact rules for `∫₀^{π/2} ∫₀^{π/2} (∑_c p_c q_c) sin θ` need the product to be even in `β`
about `0`. Which exact rule integrates a product of tables with no parity in `β`?

## The idea

A trigonometric polynomial of degree `D < N` is determined by its values at the `2N` points
`j π / N` of the circle, and the sampled cosines and sines of frequencies below `N` are
orthogonal there. So every linear functional of such polynomials is a weighted sum of these
values: if `μ_k` and `ν_k` are the values of the functional at `cos (kx)` and `sin (kx)`, the
weights are `W_j = (1/N) ∑_{k ≤ N} h_k (μ_k cos (k j π/N) + ν_k sin (k j π/N))`, with `h_k = 1/2`
at `k = 0, N` and `1` in between. For the functional `∫₀^{π/2}` the moments are
`μ_k = sin (kπ/2)/k` and `ν_k = (1 - cos (kπ/2))/k`. Applied to the sections of a table in `β`,
with the sine rule in `θ`, this integrates a product of tables over the quarter domain from its
values on the full period in `β`. No parity in `β` is used.

## Main results

* `sum_range_cos_mul_cos_nodes`, `sum_range_sin_mul_cos_nodes`, `sum_range_sin_mul_sin_nodes`
  (all frequencies `k ≤ N`, `m < N`): discrete orthogonality at the points `j π / N`.
* `sum_periodRuleWeight_mul_trigSum` (all trigonometric polynomials of degree below `N`, all
  moments): the weights `periodRuleWeight N μ ν` reproduce the functional.
* `integral_trigSum_eq_quarterPeriodRule` (all trigonometric polynomials of degree below `N`):
  `∫₀^{π/2} f = ∑_{j < 2N} W_j f (j π / N)`.
* `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_periodRule` (all families of tables with equal
  parities in `θ`): the exact rule for `∫₀^{π/2} ∫₀^{π/2} (∑_c p_c q_c) sin θ` on `2N` nodes in
  `β` and `P + 1` nodes in `θ`, for `Mβ + Nβ < N` and `(Mθ + Nθ)/2 ≤ P`.
* `abs_periodRuleWeight_sub_le` (all moments, all tables of approximate cosines and sines) and
  `quarterMoments_eq` (all `k > 0`): the weights are enclosed from a table of the nodes' cosines
  and sines, and the quarter-period moments are the rational numbers `±1/k`, `2/k`, `0`.

## Relations

The rule uses `sum_range_cos_sub_samples` and its three companions of `TrigSampling`, the sine
rule `IsEvenCosineSeries.integral_mul_sin_eq_rule` and `integral_integral_eq_sum_sum`. For a
product that is even in `β` about `0` the two weights of the nodes `j π / N` and `-j π / N` add
up to the weight of `TrigPoly2.integral_integral_sum_mul_mul_sin_eq_cosineRule`
(`trapezoidFactor_mul_periodRuleWeight_add`), which then needs the nodes of `[0, π]` only. The
rule is the analytic evaluation of the inner products that Hou, Wang and Yang mention on p. 66 of
arXiv:2509.25116v3, for the fields of the odd sector, whose components mix parities at `β = 0`.

## What stays open

A packed kernel program for the weights, in the manner of
`CAS.Analysis.quarterSinWeightApprox`, is not written: `abs_periodRuleWeight_sub_le` is its
error bound.
-/

@[expose] public section

namespace PDE.Analysis

open CAS.Analysis
open Finset Real

/-! ### Discrete orthogonality at the points `j π / N` -/

/-- The point `j π / N` is the `j`-th of the `2N` equally spaced points of the circle. -/
private theorem node_eq {N : ℕ} (hN : 0 < N) (j : ℕ) :
    (j : ℝ) * π / N = 2 * π * j / ((2 * N : ℕ) : ℝ) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

/-- Over the `2N` points `x_j = j π / N`, the sum of `cos (k x_j) cos (m x_j)` for `k ≤ N` and
`m < N` is `2N` if `k = m = 0`, `N` if `k = m > 0`, and `0` otherwise. -/
theorem sum_range_cos_mul_cos_nodes {N k m : ℕ} (hN : 0 < N) (hk : k ≤ N) (hm : m < N) :
    ∑ j ∈ range (2 * N), Real.cos (k * (j * π / N)) * Real.cos (m * (j * π / N)) =
      if k = m then (if m = 0 then 2 * (N : ℝ) else N) else 0 := by
  have e : ∀ j : ℕ, Real.cos (k * (j * π / N)) * Real.cos (m * (j * π / N)) =
      (Real.cos (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) - m * (2 * π * j / ((2 * N : ℕ) : ℝ))) +
        Real.cos (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) +
          m * (2 * π * j / ((2 * N : ℕ) : ℝ)))) / 2 := fun j ↦ by
    rw [node_eq hN j, Real.cos_sub, Real.cos_add]
    ring
  simp only [e, ← sum_div, sum_add_distrib]
  rw [sum_range_cos_sub_samples (by omega) (by omega) (by omega)]
  by_cases h0 : k + m = 0
  · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
    simp
  · rw [sum_range_cos_add_samples (by omega) (by omega) (by omega)]
    by_cases hkm : k = m
    · have hm0 : m ≠ 0 := by omega
      simp only [hkm, hm0, ite_true, ite_false]
      push_cast
      ring
    · simp [hkm]

/-- Over the `2N` points `x_j = j π / N`, the sum of `sin (k x_j) cos (m x_j)` vanishes. -/
theorem sum_range_sin_mul_cos_nodes {N : ℕ} (hN : 0 < N) (k m : ℕ) :
    ∑ j ∈ range (2 * N), Real.sin (k * (j * π / N)) * Real.cos (m * (j * π / N)) = 0 := by
  have e : ∀ j : ℕ, Real.sin (k * (j * π / N)) * Real.cos (m * (j * π / N)) =
      (Real.sin (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) + m * (2 * π * j / ((2 * N : ℕ) : ℝ))) +
        Real.sin (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) -
          m * (2 * π * j / ((2 * N : ℕ) : ℝ)))) / 2 := fun j ↦ by
    rw [node_eq hN j, Real.sin_sub, Real.sin_add]
    ring
  simp only [e, ← sum_div, sum_add_distrib]
  rw [sum_range_sin_add_samples, sum_range_sin_sub_samples]
  simp

/-- Over the `2N` points `x_j = j π / N`, the sum of `sin (k x_j) sin (m x_j)` for `k ≤ N` and
`0 < m < N` is `N` if `k = m` and `0` otherwise. -/
theorem sum_range_sin_mul_sin_nodes {N k m : ℕ} (hN : 0 < N) (hk : k ≤ N) (hm0 : 0 < m)
    (hm : m < N) :
    ∑ j ∈ range (2 * N), Real.sin (k * (j * π / N)) * Real.sin (m * (j * π / N)) =
      if k = m then (N : ℝ) else 0 := by
  have e : ∀ j : ℕ, Real.sin (k * (j * π / N)) * Real.sin (m * (j * π / N)) =
      (Real.cos (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) - m * (2 * π * j / ((2 * N : ℕ) : ℝ))) -
        Real.cos (k * (2 * π * j / ((2 * N : ℕ) : ℝ)) +
          m * (2 * π * j / ((2 * N : ℕ) : ℝ)))) / 2 := fun j ↦ by
    rw [node_eq hN j, Real.cos_sub, Real.cos_add]
    ring
  simp only [e, ← sum_div, sum_sub_distrib]
  rw [sum_range_cos_sub_samples (by omega) (by omega) (by omega),
    sum_range_cos_add_samples (by omega) (by omega) (by omega)]
  by_cases hkm : k = m
  · simp only [hkm, ite_true]
    push_cast
    ring
  · simp [hkm]

/-! ### The interpolatory rule on the circle -/

/-- The weights of the interpolatory rule on the `2N` points `j π / N` of the circle for a linear
functional with the values `μ k` at `cos (kx)` and `ν k` at `sin (kx)`:
`W_j = (1/N) ∑_{k ≤ N} h_k (μ_k cos (k j π / N) + ν_k sin (k j π / N))`. -/
noncomputable def periodRuleWeight (N : ℕ) (μ ν : ℕ → ℝ) (j : ℕ) : ℝ :=
  1 / N * ∑ k ∈ range (N + 1), trapezoidFactor N k *
    (μ k * Real.cos (k * (j * π / N)) + ν k * Real.sin (k * (j * π / N)))

/-- A sum against the weights, with the sum over the nodes moved inside. -/
private theorem sum_periodRuleWeight_mul (N : ℕ) (μ ν : ℕ → ℝ) (g : ℕ → ℝ) :
    ∑ j ∈ range (2 * N), periodRuleWeight N μ ν j * g j =
      1 / N * ∑ k ∈ range (N + 1), trapezoidFactor N k *
        (μ k * ∑ j ∈ range (2 * N), Real.cos (k * (j * π / N)) * g j +
          ν k * ∑ j ∈ range (2 * N), Real.sin (k * (j * π / N)) * g j) := by
  have hL : ∀ j, periodRuleWeight N μ ν j * g j = ∑ k ∈ range (N + 1),
      1 / N * (trapezoidFactor N k * (μ k * (Real.cos (k * (j * π / N)) * g j) +
        ν k * (Real.sin (k * (j * π / N)) * g j))) := fun j ↦ by
    rw [periodRuleWeight, mul_assoc, sum_mul, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp only [hL]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum, mul_sum]

/-- The weights reproduce the cosine moments: `∑_j W_j cos (m j π / N) = μ_m` for `m < N`. -/
theorem sum_periodRuleWeight_mul_cos {N : ℕ} (μ ν : ℕ → ℝ) {m : ℕ} (hm : m < N) :
    ∑ j ∈ range (2 * N), periodRuleWeight N μ ν j * Real.cos (m * (j * π / N)) = μ m := by
  have hN : 0 < N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_periodRuleWeight_mul]
  have hk : ∀ k ∈ range (N + 1), trapezoidFactor N k *
      (μ k * ∑ j ∈ range (2 * N), Real.cos (k * (j * π / N)) * Real.cos (m * (j * π / N)) +
        ν k * ∑ j ∈ range (2 * N), Real.sin (k * (j * π / N)) * Real.cos (m * (j * π / N))) =
      if k = m then trapezoidFactor N k * (μ k * if m = 0 then 2 * (N : ℝ) else N) else 0 := by
    intro k hk
    rw [sum_range_cos_mul_cos_nodes hN (Nat.lt_succ_iff.mp (mem_range.mp hk)) hm,
      sum_range_sin_mul_cos_nodes hN]
    split_ifs <;> ring
  have hmem : m ∈ range (N + 1) := mem_range.mpr (by omega)
  rw [sum_congr rfl hk, sum_ite_eq' (range (N + 1)) m]
  simp only [hmem, ite_true]
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [trapezoidFactor_zero, show (if (0 : ℕ) = 0 then 2 * (N : ℝ) else N) = 2 * N from rfl]
    field_simp
  · rw [trapezoidFactor_of_pos_of_lt hm0 hm]
    simp only [hm0.ne', ite_false]
    field_simp

/-- The weights reproduce the sine moments: `∑_j W_j sin (m j π / N) = ν_m` for `0 < m < N`. -/
theorem sum_periodRuleWeight_mul_sin {N : ℕ} (μ ν : ℕ → ℝ) {m : ℕ} (hm0 : 0 < m)
    (hm : m < N) :
    ∑ j ∈ range (2 * N), periodRuleWeight N μ ν j * Real.sin (m * (j * π / N)) = ν m := by
  have hN : 0 < N := by omega
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [sum_periodRuleWeight_mul]
  have hk : ∀ k ∈ range (N + 1), trapezoidFactor N k *
      (μ k * ∑ j ∈ range (2 * N), Real.cos (k * (j * π / N)) * Real.sin (m * (j * π / N)) +
        ν k * ∑ j ∈ range (2 * N), Real.sin (k * (j * π / N)) * Real.sin (m * (j * π / N))) =
      if k = m then trapezoidFactor N k * (ν k * N) else 0 := by
    intro k hk
    have hc : ∑ j ∈ range (2 * N), Real.cos (k * (j * π / N)) * Real.sin (m * (j * π / N)) =
        0 := by
      rw [← sum_range_sin_mul_cos_nodes hN m k]
      exact sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hc, sum_range_sin_mul_sin_nodes hN (Nat.lt_succ_iff.mp (mem_range.mp hk)) hm0 hm]
    split_ifs <;> ring
  have hmem : m ∈ range (N + 1) := mem_range.mpr (by omega)
  rw [sum_congr rfl hk, sum_ite_eq' (range (N + 1)) m]
  simp only [hmem, ite_true]
  rw [trapezoidFactor_of_pos_of_lt hm0 hm]
  field_simp

/-- **The interpolatory rule on the circle.** For a trigonometric polynomial
`f = ∑_{k ≤ D} (a_k cos (kx) + b_k sin (kx))` of degree `D < N` and moments `μ`, `ν` with
`ν 0 = 0`, the weighted sum of the values of `f` at the `2N` points `j π / N` is
`∑_k (a_k μ_k + b_k ν_k)`, the value at `f` of the functional with these moments. -/
theorem sum_periodRuleWeight_mul_trigSum {D N : ℕ} (hDN : D < N) (μ ν : ℕ → ℝ) (hν : ν 0 = 0)
    (a b : ℕ → ℝ) :
    ∑ j ∈ range (2 * N), periodRuleWeight N μ ν j * trigSum (range (D + 1)) a b (j * π / N) =
      ∑ k ∈ range (D + 1), (a k * μ k + b k * ν k) := by
  simp only [trigSum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkN : k < N := by
    have := mem_range.mp hk
    omega
  have hsplit : ∀ j, periodRuleWeight N μ ν j *
      (a k * Real.cos (k * (j * π / N)) + b k * Real.sin (k * (j * π / N))) =
      a k * (periodRuleWeight N μ ν j * Real.cos (k * (j * π / N))) +
        b k * (periodRuleWeight N μ ν j * Real.sin (k * (j * π / N))) := fun j ↦ by ring
  simp only [hsplit, sum_add_distrib, ← mul_sum]
  rw [sum_periodRuleWeight_mul_cos μ ν hkN]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hν]
  · rw [sum_periodRuleWeight_mul_sin μ ν hk0 hkN]

/-- The two weights of the nodes `j π / N` and `(2N - j) π / N`, which a function even about `0`
does not tell apart, add up to the weight of the cosine rule on `[0, π]`. -/
theorem trapezoidFactor_mul_periodRuleWeight_add {N : ℕ} (hN : 0 < N) (μ ν : ℕ → ℝ) {j : ℕ}
    (hj : j ≤ N) :
    trapezoidFactor N j * (periodRuleWeight N μ ν j + periodRuleWeight N μ ν (2 * N - j)) =
      cosineRuleWeight N μ j := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnode : ∀ k : ℕ, (k : ℝ) * (((2 * N - j : ℕ) : ℝ) * π / N) =
      k * (2 * π) - k * (j * π / N) := fun k ↦ by
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
  simp only [periodRuleWeight, cosineRuleWeight, hnode, Real.cos_nat_mul_two_pi_sub,
    Real.sin_nat_mul_two_pi_sub]
  rw [← mul_add, ← sum_add_distrib, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [show (j : ℝ) * (k * π / N) = k * (j * π / N) by ring]
  ring

/-! ### The quarter period -/

/-- The moment `∫_0^{π/2} sin (kx) dx`: `0` for `k = 0` and `(1 - cos (kπ/2)) / k` otherwise. -/
noncomputable def quarterSineMoment (k : ℕ) : ℝ :=
  if k = 0 then 0 else (1 - Real.cos (k * π / 2)) / k

/-- For every natural `k`, `∫_0^{π/2} sin (k x) dx = quarterSineMoment k`. -/
theorem integral_sin_nat_mul_zero_to_pi_div_two (k : ℕ) :
    ∫ x in (0 : ℝ)..(π / 2), Real.sin (k * x) = quarterSineMoment k := by
  unfold quarterSineMoment
  split_ifs with hk
  · subst hk
    simp
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left Real.sin hk', integral_sin,
      show (k : ℝ) * (π / 2) = k * π / 2 by ring]
    simp only [mul_zero, Real.cos_zero, smul_eq_mul]
    field_simp

/-- The weight of the node `j π / N`, `j = 0, …, 2N - 1`, in the rule for `∫_0^{π/2} f` on the
full period: the interpolatory rule of the moments `quarterCosineMoment` and
`quarterSineMoment`. -/
noncomputable def quarterPeriodWeight (N j : ℕ) : ℝ :=
  periodRuleWeight N quarterCosineMoment quarterSineMoment j

/-- **The quarter-period integral from samples on the full period.** A trigonometric polynomial
`f = ∑_{k ≤ D} (a_k cos (kx) + b_k sin (kx))` of degree `D < N`, of any parity, is integrated
over `[0, π/2]` exactly by its values at the `2N` points `j π / N`. -/
theorem integral_trigSum_eq_quarterPeriodRule {D N : ℕ} (hDN : D < N) (a b : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..(π / 2), trigSum (range (D + 1)) a b x =
      ∑ j ∈ range (2 * N), quarterPeriodWeight N j * trigSum (range (D + 1)) a b (j * π / N) := by
  unfold quarterPeriodWeight
  rw [sum_periodRuleWeight_mul_trigSum hDN _ _ (by simp [quarterSineMoment])]
  simp only [trigSum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cos_nat_mul_zero_to_pi_div_two,
    integral_sin_nat_mul_zero_to_pi_div_two]

/-! ### The weights from a table of approximate cosines and sines -/

/-- **The weights from approximate cosines and sines.** If `c k` and `s k` are within `ε` of
`cos (k j π / N)` and `sin (k j π / N)` for every `k ≤ N`, the weight `periodRuleWeight N μ ν j`
is within `(ε / N) ∑_{k ≤ N} h_k (|μ_k| + |ν_k|)` of the same sum with `c`, `s` in place of the
cosines and sines. So the weights are enclosed from a table of the nodes' cosines and sines. -/
theorem abs_periodRuleWeight_sub_le {N : ℕ} (μ ν : ℕ → ℝ) (j : ℕ) (c s : ℕ → ℝ) {ε : ℝ}
    (hc : ∀ k ≤ N, |Real.cos (k * (j * π / N)) - c k| ≤ ε)
    (hs : ∀ k ≤ N, |Real.sin (k * (j * π / N)) - s k| ≤ ε) :
    |periodRuleWeight N μ ν j -
        1 / N * ∑ k ∈ range (N + 1), trapezoidFactor N k * (μ k * c k + ν k * s k)| ≤
      1 / N * ∑ k ∈ range (N + 1), trapezoidFactor N k * ((|μ k| + |ν k|) * ε) := by
  rw [periodRuleWeight, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)) (by positivity)
  have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hh := (trapezoidFactor_pos N k).le
  rw [← mul_sub, abs_mul, abs_of_nonneg hh]
  refine mul_le_mul_of_nonneg_left ?_ hh
  calc |μ k * Real.cos (k * (j * π / N)) + ν k * Real.sin (k * (j * π / N)) -
        (μ k * c k + ν k * s k)|
      = |μ k * (Real.cos (k * (j * π / N)) - c k) +
          ν k * (Real.sin (k * (j * π / N)) - s k)| := by
        congr 1
        ring
    _ ≤ |μ k| * |Real.cos (k * (j * π / N)) - c k| +
          |ν k| * |Real.sin (k * (j * π / N)) - s k| :=
        (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ |μ k| * ε + |ν k| * ε :=
        add_le_add (mul_le_mul_of_nonneg_left (hc k hk') (abs_nonneg _))
          (mul_le_mul_of_nonneg_left (hs k hk') (abs_nonneg _))
    _ = (|μ k| + |ν k|) * ε := by ring

/-- The cosine and the sine of `k π / 2` depend on `k` modulo `4` only. -/
private theorem cos_sin_nat_mul_pi_div_two (q r : ℕ) :
    Real.cos (((4 * q + r : ℕ) : ℝ) * π / 2) = Real.cos (r * π / 2) ∧
      Real.sin (((4 * q + r : ℕ) : ℝ) * π / 2) = Real.sin (r * π / 2) := by
  have e : ((4 * q + r : ℕ) : ℝ) * π / 2 = r * π / 2 + q * (2 * π) := by
    push_cast
    ring
  rw [e, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]
  exact ⟨rfl, rfl⟩

/-- **The quarter-period moments are rational.** For `k > 0`, `∫_0^{π/2} cos (kx) dx` is `1/k`,
`0`, `-1/k`, `0` and `∫_0^{π/2} sin (kx) dx` is `1/k`, `2/k`, `1/k`, `0` for `k ≡ 1, 2, 3, 0`
modulo `4`. So the weights `quarterPeriodWeight N j` are `π/(4N)` plus a rational combination
of the cosines and sines of the nodes. -/
theorem quarterMoments_eq {k : ℕ} (hk : 0 < k) :
    quarterCosineMoment k =
        (if k % 4 = 1 then 1 else if k % 4 = 3 then -1 else 0) / (k : ℝ) ∧
      quarterSineMoment k =
        (if k % 4 = 0 then 0 else if k % 4 = 2 then 2 else 1) / (k : ℝ) := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4 * q + r :=
    ⟨k / 4, k % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod k 4).symm⟩
  have hk0 : 4 * q + r ≠ 0 := hk.ne'
  obtain ⟨hcos, hsin⟩ := cos_sin_nat_mul_pi_div_two q r
  have hs3 : Real.sin (3 * π / 2) = -1 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, Real.sin_add_pi, Real.sin_pi_div_two]
  have hc3 : Real.cos (3 * π / 2) = 0 := by
    rw [show (3 : ℝ) * π / 2 = π / 2 + π by ring, Real.cos_add_pi, Real.cos_pi_div_two,
      neg_zero]
  rw [quarterCosineMoment, quarterSineMoment]
  simp only [hk0, ite_false]
  rw [hcos, hsin]
  interval_cases r
  · simp
  · have h : (4 * q + 1) % 4 = 1 := by omega
    simp [h]
  · have h : (4 * q + 2) % 4 = 2 := by omega
    simp [h]
    norm_num
  · have h : (4 * q + 3) % 4 = 3 := by omega
    simp [h, hs3, hc3]

namespace TrigPoly2

variable {Mβ Mθ Nβ Nθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- A section in `β` of a table of degree `Mβ < N`, of any parity, is integrated over `[0, π/2]`
exactly by its values at the `2N` points `j π / N`. -/
theorem integral_eval_β_eq_quarterPeriodRule (p : TrigPoly2 Mβ Mθ R) {N : ℕ} (hN : Mβ < N)
    (θ : ℝ) :
    ∫ β in (0 : ℝ)..(π / 2), p.eval β θ =
      ∑ j : Fin (2 * N), quarterPeriodWeight N j * p.eval (j * π / N) θ := by
  have h : ∀ β, p.eval β θ = trigSum (range (Mβ + 1)) (p.sectionβ θ 0) (p.sectionβ θ 1) β :=
    fun β ↦ p.eval_eq_sum_sectionβ θ β
  simp only [h]
  rw [integral_trigSum_eq_quarterPeriodRule hN,
    Fin.sum_univ_eq_sum_range (fun j ↦ quarterPeriodWeight N j *
      trigSum (range (Mβ + 1)) (p.sectionβ θ 0) (p.sectionβ θ 1) (j * π / N))]

/-- **Exact rule for products, any parity in `β`.** For families `p`, `q` of tables with
componentwise equal parities about `0` and `π/2` in `θ`, and no condition in `β`, the rule on the
`2N` points `j π / N` of the full period in `β` with `Mβ + Nβ < N` and the sine rule in `θ` with
`(Mθ + Nθ) / 2 ≤ P` integrate `(∑_c p_c q_c) sin θ` over `[0, π/2]²`. This is the analytic
evaluation of an inner product of fields whose components mix parities at `β = 0`. -/
theorem integral_integral_sum_mul_mul_sin_eq_periodRule {ι : Type*} (s : Finset ι)
    (p : ι → TrigPoly2 Mβ Mθ R) (q : ι → TrigPoly2 Nβ Nθ R) {N P : ℕ} (hN : Mβ + Nβ < N)
    (hP : 0 < P) (hMP : (Mθ + Nθ) / 2 ≤ P)
    (hθ0 : ∀ c ∈ s, ∃ e, ParityAtθ 0 e (p c) ∧ ParityAtθ 0 e (q c))
    (hθπ : ∀ c ∈ s, ∃ e, ParityAtθ (π / 2) e (p c) ∧ ParityAtθ (π / 2) e (q c)) :
    ∫ β in (0 : ℝ)..(π / 2), ∫ θ in (0 : ℝ)..(π / 2),
        (∑ c ∈ s, (p c).eval β θ * (q c).eval β θ) * Real.sin θ =
      ∑ j : Fin (2 * N), ∑ m : Fin (P + 1), quarterPeriodWeight N j * quarterSinWeight P m *
        ∑ c ∈ s, (p c).eval (j * π / N) (m * π / (2 * P)) *
          (q c).eval (j * π / N) (m * π / (2 * P)) := by
  set T : TrigPoly2 (Mβ + Nβ) (Mθ + Nθ) R := ∑ c ∈ s, (p c).mul (q c) with hT
  have hf : ∀ β θ, ∑ c ∈ s, (p c).eval β θ * (q c).eval β θ = T.eval β θ := fun β θ ↦ by
    simp only [hT, eval_sum, eval_mul]
  simp only [hf]
  refine integral_integral_eq_sum_sum univ univ (fun j : Fin (2 * N) ↦ (j : ℝ) * π / N)
    (fun m : Fin (P + 1) ↦ (m : ℝ) * π / (2 * P)) (fun j ↦ quarterPeriodWeight N j)
    (fun m ↦ quarterSinWeight P m) (fun β ↦ ?_) (fun m _ ↦ ?_) (fun m _ ↦ ?_)
  · have hser : IsEvenCosineSeries ((Mθ + Nθ) / 2) (T.eval β) :=
      (IsEvenCosineSeries.sum s fun c hc ↦ isEvenCosineSeries_θ
        (isEvenAtθ_mul_of_parity (hθ0 c hc)) (isEvenAtθ_mul_of_parity (hθπ c hc)) β).congr
        fun θ ↦ by simp only [hT, eval_sum]
    exact hser.integral_mul_sin_eq_rule hP hMP
  · exact T.integral_eval_β_eq_quarterPeriodRule hN _
  · exact (T.continuous_eval_β _).intervalIntegrable _ _

end TrigPoly2

end PDE.Analysis
