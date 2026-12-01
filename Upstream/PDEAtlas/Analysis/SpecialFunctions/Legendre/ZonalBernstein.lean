/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Legendre.CosineExpansion
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.Bernstein
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Legendre.ZonalCalculus

/-!
# Bernstein's inequality for the zonal harmonics

## Motivation

How large are the derivatives in `θ` of the zonal harmonic `S_l(θ) = P_l(cos θ)`?

## The idea

`S_l` is a cosine polynomial of degree `l` with nonnegative coefficients that add up to
`S_l(0) = 1`. So `|S_l| ≤ 1`, and `S_l` is a trigonometric sum of frequency at most `l`.
Bernstein's inequality then gives `|S_l⁽ᵏ⁾| ≤ lᵏ`.

## Main results

All for every degree `l`, every order `k` and every angle `θ`.

* `abs_zonalHarmonic_le_one`: `|S_l(θ)| ≤ 1`.
* `zonalHarmonic_mem_trigSums`: `S_l` is in `trigSums l ℝ`.
* `abs_iteratedDeriv_zonalHarmonic_le`: `|S_l⁽ᵏ⁾(θ)| ≤ lᵏ`. This is the bound
  `‖dᵏS_l/dθᵏ‖∞ ≤ lᵏ` of Hou, Wang and Yang (arXiv:2509.25116v3, Section 7.5, p. 69).
* `abs_iteratedDeriv_zonalHarmonicDeriv_le`: `|(S_l')⁽ᵏ⁾(θ)| ≤ l^(k+1)` for the polar derivative
  `S_l'`, the angular factor of the vector harmonics `X_l` and `Z_l`.

## Relations

The cosine expansions are `zonalHarmonic_even_eq` and `zonalHarmonic_odd_eq` of
`CosineExpansion`, and the inequality is `norm_iteratedDeriv_le_of_mem_trigSums` of `Bernstein`.
The bound of `S_l'` uses `deriv_zonalHarmonic` of `ZonalCalculus`. The authors' code has it as
the column `m + 2` of `Uθ_bound` (`src/My_Bessel.jl`), for `H_l = -S_l'`.

## What stays open

The bound uses only the size of `S_l` and its degree. The sharper bounds of the derivatives of
Legendre functions near the poles are not here.
-/

@[expose] public section

open Real

namespace PDE.Analysis.SpecialFunctions

/-- A cosine sum with nonnegative coefficients, divided by the sum of its coefficients, is at
most `1` in absolute value and is a trigonometric sum of frequency at most the largest
frequency. -/
private theorem normalized_cosine_sum {s : Finset ℕ} {c : ℕ → ℝ} {k : ℕ → ℕ} {σ : ℝ}
    (hc : ∀ j ∈ s, 0 ≤ c j) (hpos : 0 < ∑ j ∈ s, c j) (hk : ∀ j ∈ s, (k j : ℝ) ≤ σ) :
    (∀ θ : ℝ, |(∑ j ∈ s, c j * cos ((k j : ℕ) * θ)) / ∑ j ∈ s, c j| ≤ 1) ∧
      (fun θ : ℝ ↦ (∑ j ∈ s, c j * cos ((k j : ℕ) * θ)) / ∑ j ∈ s, c j) ∈ trigSums σ ℝ := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hc j hj)]
    exact mul_le_of_le_one_right (hc j hj) (abs_cos_le_one _)
  · have h : (fun θ : ℝ ↦ (∑ j ∈ s, c j * cos ((k j : ℕ) * θ)) / ∑ j ∈ s, c j) =
        ∑ j ∈ s, fun θ : ℝ ↦ cos ((k j : ℕ) * θ) • (c j / ∑ i ∈ s, c i) := by
      funext θ
      rw [Finset.sum_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [smul_eq_mul]; ring
    rw [h]
    exact Submodule.sum_mem _ fun j hj ↦
      cos_smul_mem_trigSums (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact hk j hj) _

/-- The cosine coefficients of `P_{2N}(cos θ)` are nonnegative. -/
private theorem evenCosineCoefficient_nonneg (N j : ℕ) :
    (0 : ℝ) ≤ PDE.Analysis.evenCosineCoefficient N j := by
  unfold PDE.Analysis.evenCosineCoefficient
  split_ifs with h1 h2
  · exact_mod_cast (mul_pos (mul_pos one_pos (halfCentralBinomial_pos' _))
      (halfCentralBinomial_pos' _)).le
  · exact_mod_cast (mul_pos (mul_pos two_pos (halfCentralBinomial_pos' _))
      (halfCentralBinomial_pos' _)).le
  · simp

/-- The cosine coefficients of `P_{2N+1}(cos θ)` are nonnegative. -/
private theorem oddCosineCoefficient_nonneg (N j : ℕ) :
    (0 : ℝ) ≤ PDE.Analysis.oddCosineCoefficient N j := by
  unfold PDE.Analysis.oddCosineCoefficient
  split_ifs with h1
  · exact_mod_cast (mul_pos (mul_pos two_pos (halfCentralBinomial_pos' _))
      (halfCentralBinomial_pos' _)).le
  · simp

/-- The zonal harmonic is bounded by `1` and is a trigonometric sum of frequency at most its
degree. -/
private theorem zonalHarmonic_bound_and_mem (l : ℕ) :
    (∀ θ : ℝ, |zonalHarmonic l θ| ≤ 1) ∧ zonalHarmonic l ∈ trigSums (l : ℝ) ℝ := by
  obtain ⟨N, rfl | rfl⟩ := Nat.even_or_odd' l
  · have h := normalized_cosine_sum (s := Finset.range (N + 1))
      (c := fun j ↦ (PDE.Analysis.evenCosineCoefficient N j : ℝ)) (k := fun j ↦ 2 * j)
      (σ := ((2 * N : ℕ) : ℝ)) (fun j _ ↦ evenCosineCoefficient_nonneg N j)
      (sum_evenCosineCoefficient_pos N)
      (fun j hj ↦ by exact_mod_cast Nat.mul_le_mul_left 2 (Finset.mem_range_succ_iff.mp hj))
    rw [show zonalHarmonic (2 * N) = _ from funext (zonalHarmonic_even_eq N)]
    exact h
  · have h := normalized_cosine_sum (s := Finset.range (N + 1))
      (c := fun j ↦ (PDE.Analysis.oddCosineCoefficient N j : ℝ)) (k := fun j ↦ 2 * j + 1)
      (σ := ((2 * N + 1 : ℕ) : ℝ)) (fun j _ ↦ oddCosineCoefficient_nonneg N j)
      (sum_oddCosineCoefficient_pos N)
      (fun j hj ↦ by
        exact_mod_cast Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Finset.mem_range_succ_iff.mp hj)) 1)
    rw [show zonalHarmonic (2 * N + 1) = _ from funext (zonalHarmonic_odd_eq N)]
    exact h

/-- `|S_l(θ)| ≤ 1`: the zonal harmonic is a cosine polynomial with nonnegative coefficients of
sum `1`. -/
theorem abs_zonalHarmonic_le_one (l : ℕ) (θ : ℝ) : |zonalHarmonic l θ| ≤ 1 :=
  (zonalHarmonic_bound_and_mem l).1 θ

/-- The zonal harmonic `S_l` is a trigonometric sum of frequency at most `l`. -/
theorem zonalHarmonic_mem_trigSums (l : ℕ) : zonalHarmonic l ∈ trigSums (l : ℝ) ℝ :=
  (zonalHarmonic_bound_and_mem l).2

/-- **Bernstein's inequality for the zonal harmonics.** `|S_l⁽ᵏ⁾(θ)| ≤ lᵏ` for every degree
`l`, every order `k` and every angle `θ`. -/
theorem abs_iteratedDeriv_zonalHarmonic_le (l k : ℕ) (θ : ℝ) :
    |iteratedDeriv k (zonalHarmonic l) θ| ≤ (l : ℝ) ^ k := by
  have h := norm_iteratedDeriv_le_of_mem_trigSums (Nat.cast_nonneg l)
    (zonalHarmonic_mem_trigSums l)
    (fun y ↦ (Real.norm_eq_abs _).trans_le (abs_zonalHarmonic_le_one l y)) k θ
  rwa [Real.norm_eq_abs, mul_one] at h

/-- **Bernstein's inequality for the polar derivative of the zonal harmonics.**
`|(S_l')⁽ᵏ⁾(θ)| ≤ l^(k+1)` for every degree `l`, every order `k` and every angle `θ`. The `k`-th
derivative of `S_l'` is the derivative of order `k + 1` of `S_l`. -/
theorem abs_iteratedDeriv_zonalHarmonicDeriv_le (l k : ℕ) (θ : ℝ) :
    |iteratedDeriv k (zonalHarmonicDeriv l) θ| ≤ (l : ℝ) ^ (k + 1) := by
  rw [← deriv_zonalHarmonic, ← iteratedDeriv_succ']
  exact abs_iteratedDeriv_zonalHarmonic_le l (k + 1) θ

end PDE.Analysis.SpecialFunctions
