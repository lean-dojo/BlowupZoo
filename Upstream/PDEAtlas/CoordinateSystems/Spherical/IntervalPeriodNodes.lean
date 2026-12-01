/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.CoordinateSystems.Spherical.TableFieldExterior
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Tactic.LinearCombination

/-!
# The weights of the period rule for an interval between two nodes

## Motivation

The rule on the `2N` points `j π / N` for `∫_{x₀}^{x₁}` has the weights
`intervalPeriodWeight N x₀ x₁`, sums of the moments of the interval against the cosines and
sines of the nodes. Which sums of sines alone give these weights, and what do they need when
both ends of the interval are nodes?

## The idea

For `k ≥ 1` the moments of `[x₀, x₁]` are `(sin (k x₁) - sin (k x₀)) / k` and
`(cos (k x₀) - cos (k x₁)) / k`. Against `cos (k b)` and `sin (k b)` at the node `b = j π / N`
the addition formula of the sine joins them to `(sin (k (x₁ - b)) - sin (k (x₀ - b))) / k`. So
the weight of the node is `(1/N) ((x₁ - x₀)/2 + S(x₁ - b) - S(x₀ - b))` with the truncated
sawtooth sum `S(x) = ∑_{1 ≤ k ≤ N} h_k sin (k x) / k`, where `h_k = 1` for `k < N` and
`h_N = 1/2`. The sum has the period `2π`. If `x₀ = a₁ π / N` and `x₁ = a₂ π / N` are nodes, the
two arguments are multiples of `π / N` again, and only their residues modulo `2N` count: the
weight needs the values `sin (k m π / N)` of the mesh and nothing else. With sines that are
known within `ε`, the sum is known within `ε ∑ h_k / k`.

## Main results

* `integral_cos_const_mul`, `integral_sin_const_mul` (scope: all real `c ≠ 0`, all real `x₀`,
  `x₁`) and their cases `integral_cos_nat_mul`, `integral_sin_nat_mul` (all natural `k ≠ 0`):
  the moments of an interval.
* `sawtoothSum`, `sawtoothSum_add_int_mul_two_pi` (all `N`, all real `x`, all integers `c`): the
  truncated sawtooth sum and its period.
* `abs_sawtoothSum_sub_le` (all `N`, all real `x`, all tables of approximate sines): the
  sawtooth sum from approximate sines.
* `intervalPeriodWeight_eq_sawtoothSum` (all `N`, all real `x₀`, `x₁`, all `j`): the weight of
  an interval as a difference of two sawtooth sums.
* `sawtoothSum_node_sub`, `intervalPeriodWeight_nodes` (all `N > 0`, all natural `a₁`, `a₂`,
  `j`, and all natural `m₁`, `m₂` with `m_i + j ≡ a_i` modulo `2N`): the weight of an interval
  between two nodes from the sawtooth sums at two points of the mesh.

## Relations

Uses `PDE.Analysis.intervalPeriodWeight` (`TableFieldExterior.lean`), `periodRuleWeight`
(`PeriodRule.lean`), SymLean's `trapezoidFactor`, and Mathlib's
`intervalIntegral.integral_comp_mul_left`, `integral_cos`, `integral_sin`, `Real.sin_sub`,
`Real.sin_add_int_mul_two_pi`, `Nat.modEq_iff_dvd`. Mathlib has the moment of the complex cosine
(`integral_cos_mul_complex`), not those of the real functions. The moments of `[0, π/2]`, SymLean's
`integral_cos_nat_mul_zero_to_pi_div_two` and `integral_sin_nat_mul_zero_to_pi_div_two` of
`PeriodRule.lean`, are for `k ≠ 0` the case `x₀ = 0`, `x₁ = π/2` of the moments here (two
`example`s). `abs_sawtoothSum_sub_le` is for the sawtooth sum what
`abs_periodRuleWeight_sub_le` is for the weights. BlowupZoo uses the weights between two nodes
for integrals off a ball whose radius is a node of the compactified radius
(`NavierStokes/Nonuniqueness/ExactCert/OddPairing/SawtoothWeights.lean`).

## What stays open

The limit of `S(x)` for `N → ∞`, the sawtooth `(π - x)/2` on `(0, 2π)`, is not proved and not
used. For an interval whose ends are not nodes the weights need `sin (k x)` at points off the
mesh; nothing here encloses those.
-/

@[expose] public noncomputable section

namespace PDE.Analysis

open CAS.Analysis
open Finset Real

/-! ### The moments of an interval -/

/-- For every real `c ≠ 0` and all real `x₀`, `x₁`,
`∫_{x₀}^{x₁} cos (c x) dx = (sin (c x₁) - sin (c x₀)) / c`. Mathlib's `integral_cos_mul_complex`
is the statement for the complex cosine. -/
theorem integral_cos_const_mul {c : ℝ} (hc : c ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, Real.cos (c * x) = (Real.sin (c * x₁) - Real.sin (c * x₀)) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.cos hc, integral_cos, smul_eq_mul,
    inv_mul_eq_div]

/-- For every real `c ≠ 0` and all real `x₀`, `x₁`,
`∫_{x₀}^{x₁} sin (c x) dx = (cos (c x₀) - cos (c x₁)) / c`. -/
theorem integral_sin_const_mul {c : ℝ} (hc : c ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, Real.sin (c * x) = (Real.cos (c * x₀) - Real.cos (c * x₁)) / c := by
  rw [intervalIntegral.integral_comp_mul_left Real.sin hc, integral_sin, smul_eq_mul,
    inv_mul_eq_div]

/-- For every natural `k ≠ 0` and all real `x₀`, `x₁`,
`∫_{x₀}^{x₁} cos (k x) dx = (sin (k x₁) - sin (k x₀)) / k`: the case `c = k` of
`integral_cos_const_mul`. -/
theorem integral_cos_nat_mul {k : ℕ} (hk : k ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, Real.cos (k * x) = (Real.sin (k * x₁) - Real.sin (k * x₀)) / k :=
  integral_cos_const_mul (Nat.cast_ne_zero.mpr hk) x₀ x₁

/-- For every natural `k ≠ 0` and all real `x₀`, `x₁`,
`∫_{x₀}^{x₁} sin (k x) dx = (cos (k x₀) - cos (k x₁)) / k`: the case `c = k` of
`integral_sin_const_mul`. -/
theorem integral_sin_nat_mul {k : ℕ} (hk : k ≠ 0) (x₀ x₁ : ℝ) :
    ∫ x in x₀..x₁, Real.sin (k * x) = (Real.cos (k * x₀) - Real.cos (k * x₁)) / k :=
  integral_sin_const_mul (Nat.cast_ne_zero.mpr hk) x₀ x₁

/-- The cosine moment of the quarter period, SymLean's `integral_cos_nat_mul_zero_to_pi_div_two`,
is for `k ≠ 0` the case `x₀ = 0`, `x₁ = π/2` of `integral_cos_nat_mul`. -/
example {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(π / 2), Real.cos (k * x) = quarterCosineMoment k := by
  rw [integral_cos_nat_mul hk, quarterCosineMoment, ite_eq_right hk, mul_zero, Real.sin_zero,
    sub_zero, show (k : ℝ) * (π / 2) = k * π / 2 by ring]

/-- The sine moment of the quarter period, `integral_sin_nat_mul_zero_to_pi_div_two`, is for
`k ≠ 0` the case `x₀ = 0`, `x₁ = π/2` of `integral_sin_nat_mul`. -/
example {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(π / 2), Real.sin (k * x) = quarterSineMoment k := by
  rw [integral_sin_nat_mul hk, quarterSineMoment, ite_eq_right hk, mul_zero, Real.cos_zero,
    show (k : ℝ) * (π / 2) = k * π / 2 by ring]

/-! ### The truncated sawtooth sum -/

/-- The truncated sawtooth sum `S_N(x) = ∑_{1 ≤ k ≤ N} h_k sin (k x) / k`, with the trapezoid
factors `h_k = 1` for `k < N` and `h_N = 1/2`. The index of the sum is `k - 1`. -/
noncomputable def sawtoothSum (N : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ range N, trapezoidFactor N (k + 1) *
    (Real.sin (((k + 1 : ℕ) : ℝ) * x) / ((k + 1 : ℕ) : ℝ))

/-- **The sawtooth sum has the period `2π`.** For every `N`, every real `x` and every integer
`c`, `S_N(x + c · 2π) = S_N(x)`. -/
theorem sawtoothSum_add_int_mul_two_pi (N : ℕ) (x : ℝ) (c : ℤ) :
    sawtoothSum N (x + c * (2 * π)) = sawtoothSum N x := by
  unfold sawtoothSum
  refine sum_congr rfl fun k _ ↦ ?_
  have e : ((k + 1 : ℕ) : ℝ) * (x + c * (2 * π)) =
      ((k + 1 : ℕ) : ℝ) * x + ((((k + 1 : ℕ) : ℤ) * c : ℤ) : ℝ) * (2 * π) := by
    push_cast
    ring
  rw [e, Real.sin_add_int_mul_two_pi]

/-- **The sawtooth sum from approximate sines.** If `s k` is within `ε` of `sin (k x)` for every
`k ≤ N`, the sum `S_N(x)` is within `∑_{1 ≤ k ≤ N} h_k ε / k` of the same sum with `s k` in
place of the sines. For every `N`, every real `x` and every table `s`. -/
theorem abs_sawtoothSum_sub_le (N : ℕ) (x : ℝ) (s : ℕ → ℝ) {ε : ℝ}
    (hs : ∀ k ≤ N, |Real.sin (k * x) - s k| ≤ ε) :
    |sawtoothSum N x -
        ∑ k ∈ range N, trapezoidFactor N (k + 1) * (s (k + 1) / ((k + 1 : ℕ) : ℝ))| ≤
      ∑ k ∈ range N, trapezoidFactor N (k + 1) * (ε / ((k + 1 : ℕ) : ℝ)) := by
  rw [sawtoothSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk ↦ ?_)
  have hk' : k + 1 ≤ N := Nat.succ_le_of_lt (mem_range.mp hk)
  have hh := (trapezoidFactor_pos N (k + 1)).le
  have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [← mul_sub, ← sub_div, abs_mul, abs_of_nonneg hh, abs_div, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hs (k + 1) hk') hpos.le) hh

/-! ### The weight of an interval -/

/-- **The weight of an interval as a difference of two sawtooth sums.** For every `N`, all real
`x₀`, `x₁` and every `j`, the weight of the node `b = j π / N` in the rule for `∫_{x₀}^{x₁}` is
`(1/N) ((x₁ - x₀)/2 + S_N(x₁ - b) - S_N(x₀ - b))`: the term `k = 0` of the weight gives
`(x₁ - x₀)/2`, and for `k ≥ 1` the two moments against `cos (k b)` and `sin (k b)` join to
`(sin (k (x₁ - b)) - sin (k (x₀ - b))) / k`. -/
theorem intervalPeriodWeight_eq_sawtoothSum (N : ℕ) (x₀ x₁ : ℝ) (j : ℕ) :
    intervalPeriodWeight N x₀ x₁ j =
      1 / N * ((x₁ - x₀) / 2 + sawtoothSum N (x₁ - j * π / N) -
        sawtoothSum N (x₀ - j * π / N)) := by
  have hsin : ∀ κ x b : ℝ, Real.sin (κ * (x - b)) =
      Real.sin (κ * x) * Real.cos (κ * b) - Real.cos (κ * x) * Real.sin (κ * b) :=
    fun κ x b ↦ by rw [mul_sub, Real.sin_sub]
  have hc0 : ∫ x in x₀..x₁, Real.cos (((0 : ℕ) : ℝ) * x) = x₁ - x₀ := by simp
  have hs0 : ∫ x in x₀..x₁, Real.sin (((0 : ℕ) : ℝ) * x) = 0 := by simp
  -- the term `k = 0`
  have h0 : trapezoidFactor N 0 *
      ((∫ x in x₀..x₁, Real.cos (((0 : ℕ) : ℝ) * x)) *
          Real.cos (((0 : ℕ) : ℝ) * (j * π / N)) +
        (∫ x in x₀..x₁, Real.sin (((0 : ℕ) : ℝ) * x)) *
          Real.sin (((0 : ℕ) : ℝ) * (j * π / N))) = (x₁ - x₀) / 2 := by
    rw [trapezoidFactor_zero, hc0, hs0]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero]
    ring
  -- the terms `k ≥ 1`
  have hk : ∀ k ∈ range N, trapezoidFactor N (k + 1) *
      ((∫ x in x₀..x₁, Real.cos (((k + 1 : ℕ) : ℝ) * x)) *
          Real.cos (((k + 1 : ℕ) : ℝ) * (j * π / N)) +
        (∫ x in x₀..x₁, Real.sin (((k + 1 : ℕ) : ℝ) * x)) *
          Real.sin (((k + 1 : ℕ) : ℝ) * (j * π / N))) =
      trapezoidFactor N (k + 1) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * (x₁ - j * π / N)) / ((k + 1 : ℕ) : ℝ)) -
        trapezoidFactor N (k + 1) *
          (Real.sin (((k + 1 : ℕ) : ℝ) * (x₀ - j * π / N)) / ((k + 1 : ℕ) : ℝ)) := fun k _ ↦ by
    have hk1 : k + 1 ≠ 0 := Nat.succ_ne_zero k
    rw [integral_cos_nat_mul hk1, integral_sin_nat_mul hk1, hsin, hsin]
    ring
  have hsum : ∑ k ∈ range (N + 1), trapezoidFactor N k *
      ((∫ x in x₀..x₁, Real.cos ((k : ℝ) * x)) * Real.cos ((k : ℝ) * (j * π / N)) +
        (∫ x in x₀..x₁, Real.sin ((k : ℝ) * x)) * Real.sin ((k : ℝ) * (j * π / N))) =
      (x₁ - x₀) / 2 + sawtoothSum N (x₁ - j * π / N) - sawtoothSum N (x₀ - j * π / N) := by
    rw [sum_range_succ', sum_congr rfl hk, h0, sum_sub_distrib, sawtoothSum, sawtoothSum]
    ring
  calc intervalPeriodWeight N x₀ x₁ j
      = 1 / (N : ℝ) * ∑ k ∈ range (N + 1), trapezoidFactor N k *
          ((∫ x in x₀..x₁, Real.cos ((k : ℝ) * x)) * Real.cos ((k : ℝ) * (j * π / N)) +
            (∫ x in x₀..x₁, Real.sin ((k : ℝ) * x)) * Real.sin ((k : ℝ) * (j * π / N))) :=
        rfl
    _ = 1 / (N : ℝ) * ((x₁ - x₀) / 2 + sawtoothSum N (x₁ - j * π / N) -
          sawtoothSum N (x₀ - j * π / N)) := by rw [hsum]

/-! ### An interval between two nodes -/

/-- **The sawtooth sum at a difference of two nodes.** For `N > 0` and natural `a`, `j`, `m`
with `m + j ≡ a` modulo `2N`, `S_N(a π / N - j π / N) = S_N(m π / N)`: the two points differ by
a multiple of `2π`. -/
theorem sawtoothSum_node_sub {N : ℕ} (hN : 0 < N) {a j m : ℕ}
    (h : (m + j) % (2 * N) = a % (2 * N)) :
    sawtoothSum N (a * π / N - j * π / N) = sawtoothSum N (m * π / N) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNu : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNr
  have hmod : Nat.ModEq (2 * N) (m + j) a := h
  obtain ⟨c, hc⟩ := Nat.modEq_iff_dvd.mp hmod
  -- `hc : (a : ℤ) - ((m + j : ℕ) : ℤ) = ((2 * N : ℕ) : ℤ) * c`
  have hcr := congrArg (Int.cast : ℤ → ℝ) hc
  push_cast at hcr
  -- `hcr : (a : ℝ) - ((m : ℝ) + j) = 2 * (N : ℝ) * c`
  have e : (a : ℝ) * π / N - j * π / N = m * π / N + c * (2 * π) := by
    linear_combination (π / (N : ℝ)) * hcr + (2 * (c : ℝ) * π) * hNu
  rw [e, sawtoothSum_add_int_mul_two_pi]

/-- **The weight of an interval between two nodes.** For `N > 0`, natural `a₁`, `a₂`, `j` and
natural `m₁`, `m₂` with `m₁ + j ≡ a₁` and `m₂ + j ≡ a₂` modulo `2N`, the weight of the node
`j π / N` in the rule for the integral from `a₁ π / N` to `a₂ π / N` is
`(1/N) ((a₂ - a₁) π / (2N) + S_N(m₂ π / N) - S_N(m₁ π / N))`. So the weights of an interval
between two nodes need the sines `sin (k m π / N)` of the mesh only. Nothing is assumed about
the order or the size of `a₁`, `a₂`, `j`, `m₁`, `m₂`. -/
theorem intervalPeriodWeight_nodes {N : ℕ} (hN : 0 < N) {a₁ a₂ j m₁ m₂ : ℕ}
    (h₁ : (m₁ + j) % (2 * N) = a₁ % (2 * N)) (h₂ : (m₂ + j) % (2 * N) = a₂ % (2 * N)) :
    intervalPeriodWeight N (a₁ * π / N) (a₂ * π / N) j =
      1 / N * (((a₂ : ℝ) - a₁) * π / (2 * N) + sawtoothSum N (m₂ * π / N) -
        sawtoothSum N (m₁ * π / N)) := by
  rw [intervalPeriodWeight_eq_sawtoothSum, sawtoothSum_node_sub hN h₁,
    sawtoothSum_node_sub hN h₂]
  ring

end PDE.Analysis
