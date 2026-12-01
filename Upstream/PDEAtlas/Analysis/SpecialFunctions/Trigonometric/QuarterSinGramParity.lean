/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.QuarterSinGram
public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigLaurent

/-!
# The sine rule on two coefficient rows with parities and no symmetry

## Motivation

`sum_quarterSinWeight_mul_cosSum_mul_cosSum` and its twin for sines
(`PDE/Analysis/SpecialFunctions/Trigonometric/QuarterSinGram.lean`) give the node sum of the
product of two cosine (or two sine) series on one window as the double sum of the coefficients
against the moments `ν (i + j - 2T)`, for rows that are symmetric (or antisymmetric). A row of
rounded integers has neither symmetry. What is the double sum against the moments for two rows
that only have a parity, on two windows?

## The idea

`cos (a θ) cos (b θ) - sin (a θ) sin (b θ) = cos ((a + b) θ)`. So the product of the two cosine
series less the product of the two sine series is the series `∑_{i,j} φ_i ψ_j cos ((i + j - T -
S) θ)`, with no term in `i - j`: no symmetry is used. If the two rows have entries at slots of
fixed parities with `i + j - T - S` even, the sine rule is exact for every term with
`φ_i ψ_j ≠ 0`.

## Main results

* `laurentCos_mul_sub_laurentSin_mul` (scope: all rows, all windows, all `θ`): the identity of
  the two products and the series of the sums of the frequencies.
* `sum_quarterSinWeight_mul_cos_sub_sin` (scope: all rows with parities `r`, `s`, all windows
  `T`, `S` with `r + s + T + S` even and `T + S ≤ 2P`): the node sum of
  `C_φ C_ψ - S_φ S_ψ` with the weights of the sine rule is
  `∑_{i ≤ 2T} ∑_{j ≤ 2S} φ_i ψ_j ν (i + j - (T + S))`.

## Relations

Uses `sum_quarterSinWeight_mul_cos_int` and `quarterSinLaurentMoment` (`QuarterSinGram.lean`),
`laurentCos`, `laurentSin`, `HasLaurentParity` (`TrigLaurent.lean`). For a symmetric second row
the sine series vanishes and the statement is `sum_quarterSinWeight_mul_cosSum_mul_cosSum`; for
an antisymmetric one the cosine series vanishes and it is the twin for sines. The certificate
of (4.77) of arXiv:2509.25116v3 (p. 43) uses it for the rows of its integer program.

## What stays open

Nothing here.
-/

@[expose] public section

namespace PDE.Analysis

open CAS.Analysis Finset

/-- **Two series on two windows: cosine times cosine less sine times sine.** For all rows `φ`
on the window `T` and `ψ` on the window `S`, at every `θ`:
`C_φ (θ) C_ψ (θ) - S_φ (θ) S_ψ (θ) = ∑_{i ≤ 2T} ∑_{j ≤ 2S} φ_i ψ_j cos ((i + j - (T + S)) θ)`. -/
theorem laurentCos_mul_sub_laurentSin_mul (T S : ℕ) (φ ψ : ℕ → ℝ) (θ : ℝ) :
    laurentCos T φ θ * laurentCos S ψ θ - laurentSin T φ θ * laurentSin S ψ θ =
      ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * S + 1),
        φ i * ψ j * Real.cos (((((i + j : ℕ) : ℤ) - ((T : ℤ) + S) : ℤ) : ℝ) * θ) := by
  unfold laurentCos laurentSin
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have e : ((((i + j : ℕ) : ℤ) - ((T : ℤ) + S) : ℤ) : ℝ) * θ =
      ((i : ℝ) - T) * θ + ((j : ℝ) - S) * θ := by
    push_cast
    ring
  rw [e, Real.cos_add]
  ring

/-- **The sine rule on two rows with parities, without symmetry.** Let `φ` have entries at the
slots of parity `r` only and `ψ` at the slots of parity `s` only, on the windows `T` and `S`
with `r + s + T + S` even and `T + S ≤ 2P`. Then the sum over the nodes `θ_n = nπ/(2P)` with the
weights of the sine rule of `C_φ C_ψ - S_φ S_ψ` is
`∑_{i ≤ 2T} ∑_{j ≤ 2S} φ_i ψ_j ν (i + j - (T + S))`. -/
theorem sum_quarterSinWeight_mul_cos_sub_sin {P T S r s : ℕ} (hP : 0 < P) (hTS : T + S ≤ 2 * P)
    {φ ψ : ℕ → ℝ} (hφ : HasLaurentParity r φ) (hψ : HasLaurentParity s ψ)
    (hpar : (r + s + T + S) % 2 = 0) :
    ∑ n : Fin (P + 1), quarterSinWeight P n *
        (laurentCos T φ (n * Real.pi / (2 * P)) * laurentCos S ψ (n * Real.pi / (2 * P)) -
          laurentSin T φ (n * Real.pi / (2 * P)) * laurentSin S ψ (n * Real.pi / (2 * P))) =
      ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * S + 1),
        φ i * ψ j * quarterSinLaurentMoment (((i + j : ℕ) : ℤ) - ((T : ℤ) + S)) := by
  have hexp : ∀ n : Fin (P + 1), quarterSinWeight P n *
      (laurentCos T φ (n * Real.pi / (2 * P)) * laurentCos S ψ (n * Real.pi / (2 * P)) -
        laurentSin T φ (n * Real.pi / (2 * P)) * laurentSin S ψ (n * Real.pi / (2 * P))) =
      ∑ i ∈ range (2 * T + 1), ∑ j ∈ range (2 * S + 1), φ i * ψ j * (quarterSinWeight P n *
        Real.cos (((((i + j : ℕ) : ℤ) - ((T : ℤ) + S) : ℤ) : ℝ) * (n * Real.pi / (2 * P)))) := by
    intro n
    rw [laurentCos_mul_sub_laurentSin_mul, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    ring
  rw [sum_congr rfl fun n _ ↦ hexp n, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [← mul_sum]
  by_cases h0 : φ i * ψ j = 0
  · rw [h0, zero_mul, zero_mul]
  · have hi' := mem_range.mp hi
    have hj' := mem_range.mp hj
    have hri : i % 2 = r := hφ i (left_ne_zero_of_mul h0)
    have hsj : j % 2 = s := hψ j (right_ne_zero_of_mul h0)
    have heven : Even (((i + j : ℕ) : ℤ) - ((T : ℤ) + S)) := by
      refine ⟨(((i + j : ℕ) : ℤ) - ((T : ℤ) + S)) / 2, ?_⟩
      omega
    rw [sum_quarterSinWeight_mul_cos_int hP heven (by omega)]

end PDE.Analysis
