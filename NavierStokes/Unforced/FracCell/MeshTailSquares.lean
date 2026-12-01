/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.MeshTailSt
public import PDE.Analysis.Scalar.Sums

/-!
# Two inequalities for sums of squares: Bessel with a weight, and a weighted Cauchy bound

## Motivation

The tail bound at a fixed angle uses two inequalities of Hilbert space type in a form
adapted to its sums. This module proves them. It serves the analogue with fractional
dissipation (question `unforced`), in the cell calculus.

## The idea

The first is the Bessel inequality: for a finite family of real functions that is
orthonormal for a nonnegative weight `ρ`, the sum of the squared weighted pairings of `g`
with the family is at most `∫ ρ ‖g‖²`. It follows from the nonnegativity of the weighted
integral of the square of `g` minus its projection. The second treats a sum over an index
`k` of vectors whose weighted squared norms are at most `δ_k² U_k`: the weighted squared norm
of the sum is at most `(Σ δ_k)(Σ δ_k U_k)`. It follows from the inequality of Cauchy and
Schwarz for finite sums.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.MeshTailSquares.weighted_sum_sq_le`: for
  nonnegative weights `ω_o` and numbers `δ_k`, `U_k ≥ 0`, if
  `Σ_o ω_o Σ_j ‖v o k j‖² ≤ δ_k² U_k` for each `k`, then
  `Σ_o ω_o Σ_j ‖Σ_k v o k j‖² ≤ (Σ_k δ_k)(Σ_k δ_k U_k)`.

## Relations

The statements do not mention the objects of the cell calculus. `proj_sq_sum_le` and
`weighted_sum_sq_le` are used by `NavierStokes.Unforced.FracCell.MeshTailRadial` and
`NavierStokes.Unforced.FracCell.MeshTailHeight`. The inequality of Cauchy and Schwarz for
finite real sums is `Real.sum_mul_le_sqrt_mul_sqrt` of Mathlib.

The module uses the shared lemmas `PDE.Analysis.sum_norm_sq_integral_le_of_orthonormal` of
`PDE.Analysis.MeasureTheory.Integral`, and `PDE.Analysis.sum_sum_comm_sum_sum_real` of
`PDE.Analysis.Scalar.Sums`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

open PDE.Analysis

@[expose] public section

open MeasureTheory

noncomputable section

namespace Breakdown

namespace CellCert

namespace CellAnalysis

open SteadyCert Assembly

namespace MeshTailSquares

theorem weighted_sum_sq_le {O κ J : Type*} [Fintype O] (ks : Finset κ) (js : Finset J) (ω : O → ℝ) (hω : ∀ o, 0 ≤ ω o)
    (v : O → κ → J → ℂ) (δ U : κ → ℝ) (hδ : ∀ k, 0 ≤ δ k) (hU : ∀ k, 0 ≤ U k)
    (h : ∀ k ∈ ks, ∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ ^ 2 ≤ δ k ^ 2 * U k) :
    ∑ o, ω o * ∑ j ∈ js, ‖∑ k ∈ ks, v o k j‖ ^ 2 ≤ (∑ k ∈ ks, δ k) * ∑ k ∈ ks, δ k * U k := by
  set N : κ → ℝ := fun k => Real.sqrt (∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ ^ 2) with hN
  have hpair : ∀ k k', ∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ * ‖v o k' j‖ ≤ N k * N k' := by
    intro k k'
    have e : ∀ k'' : κ, ∑ o, ω o * ∑ j ∈ js, ‖v o k'' j‖ ^ 2
        = ∑ q ∈ (Finset.univ : Finset O) ×ˢ js, (Real.sqrt (ω q.1) * ‖v q.1 k'' q.2‖) ^ 2 := by
      intro k''
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [mul_pow, Real.sq_sqrt (hω o)]
    have e2 : ∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ * ‖v o k' j‖
        = ∑ q ∈ (Finset.univ : Finset O) ×ˢ js,
            (Real.sqrt (ω q.1) * ‖v q.1 k q.2‖) * (Real.sqrt (ω q.1) * ‖v q.1 k' q.2‖) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := Real.mul_self_sqrt (hω o)
      calc ω o * (‖v o k j‖ * ‖v o k' j‖)
          = (Real.sqrt (ω o) * Real.sqrt (ω o)) * (‖v o k j‖ * ‖v o k' j‖) := by rw [this]
        _ = _ := by ring
    rw [e2, hN]
    dsimp only
    rw [e k, e k']
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  have hNle : ∀ k ∈ ks, N k ≤ δ k * Real.sqrt (U k) := by
    intro k hk
    rw [hN]; dsimp only
    calc Real.sqrt (∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ ^ 2) ≤ Real.sqrt (δ k ^ 2 * U k) := Real.sqrt_le_sqrt (h k hk)
      _ = δ k * Real.sqrt (U k) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hδ k)]
  calc ∑ o, ω o * ∑ j ∈ js, ‖∑ k ∈ ks, v o k j‖ ^ 2
      ≤ ∑ o, ω o * ∑ j ∈ js, (∑ k ∈ ks, ‖v o k j‖) ^ 2 := by
        refine Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (hω o)
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = ∑ k ∈ ks, ∑ k' ∈ ks, ∑ o, ω o * ∑ j ∈ js, ‖v o k j‖ * ‖v o k' j‖ := by
        have hsq : ∀ o j, (∑ k ∈ ks, ‖v o k j‖) ^ 2 = ∑ k ∈ ks, ∑ k' ∈ ks, ‖v o k j‖ * ‖v o k' j‖ :=
          fun o j => by rw [sq, Finset.sum_mul_sum]
        simp only [hsq, Finset.mul_sum]
        exact sum_sum_comm_sum_sum_real Finset.univ js ks (fun o j k k' => ω o * (‖v o k j‖ * ‖v o k' j‖))
    _ ≤ ∑ k ∈ ks, ∑ k' ∈ ks, N k * N k' :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun k' _ => hpair k k'
    _ = (∑ k ∈ ks, N k) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ (∑ k ∈ ks, δ k * Real.sqrt (U k)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => Real.sqrt_nonneg _) (Finset.sum_le_sum hNle) 2
    _ = (∑ k ∈ ks, Real.sqrt (δ k) * (Real.sqrt (δ k) * Real.sqrt (U k))) ^ 2 := by
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← mul_assoc, Real.mul_self_sqrt (hδ k)]
    _ ≤ (∑ k ∈ ks, Real.sqrt (δ k) ^ 2) * ∑ k ∈ ks, (Real.sqrt (δ k) * Real.sqrt (U k)) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ k ∈ ks, δ k) * ∑ k ∈ ks, δ k * U k := by
        congr 1
        · exact Finset.sum_congr rfl fun k _ => Real.sq_sqrt (hδ k)
        · exact Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (hδ k), Real.sq_sqrt (hU k)]

end MeshTailSquares

end CellAnalysis

end CellCert

end Breakdown
