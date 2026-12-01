/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Analysis.SpecialFunctions.Trigonometric.TrigPoly2Bounds
public import Upstream.PDEAtlas.Analysis.Approximation.FrequencyClosure
public import Upstream.PDEAtlas.Analysis.SpecialFunctions.Trigonometric.Reflection

/-!
# Bernstein's inequality and the grid bound for tables

## Motivation

A table `TrigPoly2 Mβ Mθ` is known at the nodes of a grid on the quarter period `[0, π/2]²`. How
large can it be anywhere?

## The idea

The sections of a table of degree `(Mβ, Mθ)` are trigonometric sums of frequency at most `Mβ` and
`Mθ`, so Bernstein's inequality and the grid bound of `FrequencyClosure` apply to it. A table
with a parity about `0` and about `π/2` in each variable takes every absolute value on
`[0, π/2]²` (`Reflection`), so a grid on the quarter period is enough.

## Main results

* `TrigPoly2.eval_mem_trigSums_β`, `TrigPoly2.eval_mem_trigSums_θ` (all tables): the sections
  are in `trigSums Mβ ℝ` and `trigSums Mθ ℝ`.
* `TrigPoly2.abs_eval_le_div_of_quadrant_grid` (all tables with parities at `0` and `π/2`): if
  `|p| ≤ S` at the nodes `(i π/(2Nβ), j π/(2Nθ))`, `i ≤ Nβ`, `j ≤ Nθ`, then
  `|p| ≤ S/(1 - ((Mβ hβ)² + (Mθ hθ)²)/8)` at every point, with `hβ = π/(2Nβ)`,
  `hθ = π/(2Nθ)`. This is (7.2) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 67) as they use
  it: the maximum over the nodes of the quarter period.

## Relations

`abs_eval_le_div_of_quadrant_grid` is `Approximation.abs_le_of_grid_of_mem_trigSums` with the
domain condition from `TrigPoly2.exists_quadrant_abs_eval_eq`, and the first bound of the table
is `TrigPoly2.abs_eval_le_l1Norm`. The derivative tables `dβ p`, `dθ p` are tables of the same
degree, so the theorem applies to them with their own parities.

## What stays open

Tables with mixed parities at `π/2` need the half period or the full period
(`Approximation.exists_mem_Icc_half_abs_eq`); the corresponding grid statement is not written.
-/

@[expose] public section

open Set Real

namespace PDE.Analysis.TrigPoly2

variable {Mβ Mθ : ℕ} {R : Type} [Field R] [Algebra R ℝ]

/-- A mode `trigMode i (k x)` times a constant is a trigonometric sum of frequency at most `σ`
when `k ≤ σ`. -/
private theorem trigMode_mul_mem_trigSums {σ : ℝ} (i : Fin 2) {k : ℕ} (hk : (k : ℝ) ≤ σ)
    (c : ℝ) : (fun x ↦ c * trigMode i (k * x)) ∈ trigSums σ ℝ := by
  have hk' : |(k : ℝ)| ≤ σ := by rwa [abs_of_nonneg (Nat.cast_nonneg k)]
  fin_cases i
  · simpa [mul_comm] using cos_smul_mem_trigSums hk' c
  · simpa [mul_comm] using sin_smul_mem_trigSums hk' c

/-- The sections `β ↦ p.eval β θ` of a table of degree `(Mβ, Mθ)` are trigonometric sums of
frequency at most `Mβ`. -/
theorem eval_mem_trigSums_β (p : TrigPoly2 Mβ Mθ R) (θ : ℝ) :
    (fun β ↦ p.eval β θ) ∈ trigSums (Mβ : ℝ) ℝ := by
  have h : (fun β ↦ p.eval β θ) = ∑ i, ∑ j, ∑ k : Fin (Mβ + 1), ∑ l : Fin (Mθ + 1),
      fun β ↦ (algebraMap R ℝ (p.coeff i j k l) * trigMode j ((l : ℕ) * θ)) *
        trigMode i ((k : ℕ) * β) := by
    funext β
    simp only [eval, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _
    fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ trigMode_mul_mem_trigSums i
      (by exact_mod_cast Nat.lt_succ_iff.mp k.2) _

/-- The sections `θ ↦ p.eval β θ` of a table of degree `(Mβ, Mθ)` are trigonometric sums of
frequency at most `Mθ`. -/
theorem eval_mem_trigSums_θ (p : TrigPoly2 Mβ Mθ R) (β : ℝ) :
    p.eval β ∈ trigSums (Mθ : ℝ) ℝ := by
  have h : p.eval β = ∑ i, ∑ j, ∑ k : Fin (Mβ + 1), ∑ l : Fin (Mθ + 1),
      fun θ ↦ (algebraMap R ℝ (p.coeff i j k l) * trigMode i ((k : ℕ) * β)) *
        trigMode j ((l : ℕ) * θ) := by
    funext θ
    simp only [eval, Finset.sum_apply]
  rw [h]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.sum_mem _
    fun k _ ↦ Submodule.sum_mem _ fun l _ ↦ trigMode_mul_mem_trigSums j
      (by exact_mod_cast Nat.lt_succ_iff.mp l.2) _

/-- **(7.2) for a table on the quarter period.** Let `p` be a table of degree `(Mβ, Mθ)` with a
parity about `0` and about `π/2` in each variable, and let `|p| ≤ S` at the nodes
`(i hβ, j hθ)`, `i ≤ Nβ`, `j ≤ Nθ`, of the grid on `[0, π/2]²` with `hβ = π/(2Nβ)` and
`hθ = π/(2Nθ)`. If `ρ = ((Mβ hβ)² + (Mθ hθ)²)/8 < 1`, then `|p| ≤ S/(1 - ρ)` at every point.
The quarter period carries every absolute value of `p` by the reflections, and on it the grid
bound with Bernstein's inequality applies. -/
theorem abs_eval_le_div_of_quadrant_grid (p : TrigPoly2 Mβ Mθ R) {e₀ e₁ e₂ e₃ : Bool}
    (hβ0 : p.ParityAtβ 0 e₀) (hβπ : p.ParityAtβ (π / 2) e₁)
    (hθ0 : p.ParityAtθ 0 e₂) (hθπ : p.ParityAtθ (π / 2) e₃)
    {Nβ Nθ : ℕ} (hNβ : 0 < Nβ) (hNθ : 0 < Nθ) {S : ℝ}
    (hS : ∀ i ≤ Nβ, ∀ j ≤ Nθ, |p.eval (i * (π / 2 / Nβ)) (j * (π / 2 / Nθ))| ≤ S)
    (hden : ((Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2) / 8 < 1) (β θ : ℝ) :
    |p.eval β θ| ≤ S / (1 - ((Mβ * (π / 2 / Nβ)) ^ 2 + (Mθ * (π / 2 / Nθ)) ^ 2) / 8) := by
  have hNβ' : (0 : ℝ) < Nβ := Nat.cast_pos.mpr hNβ
  have hNθ' : (0 : ℝ) < Nθ := Nat.cast_pos.mpr hNθ
  have eβ : (0 : ℝ) + Nβ * (π / 2 / Nβ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNβ'.ne']
  have eθ : (0 : ℝ) + Nθ * (π / 2 / Nθ) = π / 2 := by
    rw [zero_add, mul_div_cancel₀ _ hNθ'.ne']
  refine Approximation.abs_le_of_grid_of_mem_trigSums (β₀ := 0) (θ₀ := 0) (Nat.cast_nonneg Mβ)
    (Nat.cast_nonneg Mθ) (by positivity) (by positivity) hNβ hNθ p.eval_mem_trigSums_β
    p.eval_mem_trigSums_θ ⟨p.l1Norm, p.abs_eval_le_l1Norm⟩ (fun β θ ↦ ?_)
    (fun i hi j hj ↦ by simpa only [zero_add] using hS i hi j hj) hden β θ
  obtain ⟨β', hβ', θ', hθ', h⟩ := exists_quadrant_abs_eval_eq hβ0 hβπ hθ0 hθπ β θ
  exact ⟨β', by rwa [eβ], θ', by rwa [eθ], h.le⟩

end PDE.Analysis.TrigPoly2
