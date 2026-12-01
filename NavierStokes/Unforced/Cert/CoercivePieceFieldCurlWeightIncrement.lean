/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.Defs

/-!
# Finite sums of Lipschitz weights: a Lipschitz constant and a bound of the gradient

A finite combination `Σ_β c_β f_β` of Lipschitz functions on `ℝ³` is Lipschitz, and by Rademacher's
theorem it is differentiable almost everywhere.
`Breakdown.Coercive.CurlWeight.Internal.ae_lineDeriv_sq_le` says: if the derivative of the sum has
norm at most `A'` wherever all `f_β` are differentiable, then almost everywhere the squares of its
three line derivatives add up to at most `A'²`.
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof` in
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight` uses this lemma and the Lipschitz constant
of `increment_weightSum`.

## Motivation

The curl weight bound needs a weight that is Lipschitz, with a bound of its gradient almost
everywhere. The weights of the coercive theorems are finite sums `Σ_β c_β f_β` of Lipschitz
functions, and their gradient is bounded only at the points where every `f_β` is
differentiable. This module brings such a sum into the form that the bound uses. It serves the
coercive estimate of a certificate (question `unforced`). The chains certificate, coercive and
cell reach it.

## The idea

A finite combination of Lipschitz functions is Lipschitz, with the constant `Σ_β |c_β| K_β`. By
the theorem of Rademacher each `f_β` is differentiable almost everywhere. At such a point the
sum is differentiable, its line derivatives in the three coordinate directions are the values
of its derivative on the unit vectors, and the sum of their squares is at most the square of
the norm of the derivative.

## Main results

* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.increment_weightSum`: if every `f_β` is
  Lipschitz, then `y ↦ Σ_β c_β f_β(y)` is Lipschitz.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.sum_sq_apply_unitVector_le`: for a
  linear functional `L` on `ℝ³`, `Σ_j L(e_j)² ≤ ‖L‖²`.
* **general lemma** `Breakdown.Coercive.CurlWeight.Internal.ae_lineDeriv_sq_le`: if every `f_β` is
  Lipschitz and the derivative of the sum has norm at most `A'` at every point where all `f_β`
  are differentiable, then almost everywhere the squares of the three line derivatives of the
  sum add up to at most `A'²`, and `0 ≤ A'`.

## Relations

The module imports only `NavierStokes.Unforced.Defs`. Its lemmas are used by
`Breakdown.Coercive.CurlWeight.Internal.curlWeightSlice_abs_le_proof` of
`NavierStokes.Unforced.Cert.CoercivePieceFieldCurlWeight`.

## What stays open

Nothing: the lemmas are proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Filter

noncomputable section

namespace Breakdown

namespace Coercive

namespace CurlWeight.Internal

/-- If every `f_β` is Lipschitz, then `y ↦ Σ_β c_β f_β(y)` is Lipschitz. -/
theorem increment_weightSum {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Space → ℝ) (hf : ∀ β, ∃ K, LipschitzWith K (f β)) :
    ∃ K : NNReal, LipschitzWith K (fun y => ∑ β, c β * f β y) := by
  choose K hK using hf
  refine ⟨∑ β, ‖c β‖₊ * K β, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, ← Finset.sum_sub_distrib]
  push_cast
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  have h := (hK β).dist_le_mul x y
  rw [Real.dist_eq] at h
  rw [← mul_sub, abs_mul, mul_assoc, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- For a linear functional `L` on `ℝ³`, `Σ_j L(e_j)² ≤ ‖L‖²`. -/
theorem sum_sq_apply_unitVector_le (L : Space →L[ℝ] ℝ) :
    ∑ j : Fin 3, (L (unitVector j)) ^ 2 ≤ ‖L‖ ^ 2 := by
  set q : Space := ∑ j : Fin 3, L (unitVector j) • unitVector j with hq
  have hLq : L q = ∑ j : Fin 3, (L (unitVector j)) ^ 2 := by
    rw [hq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, sq]
  have hqc : ∀ i, q i = L (unitVector i) := by
    intro i
    rw [hq]
    simp [unitVector, Pi.single_apply]
  have hnq : ‖q‖ ^ 2 = ∑ j : Fin 3, (L (unitVector j)) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, hqc]
  have hle : ‖q‖ ^ 2 ≤ ‖L‖ * ‖q‖ := by
    rw [hnq, ← hLq]
    exact (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact L.le_opNorm q)
  rw [← hnq]
  rcases (norm_nonneg q).eq_or_lt with h0 | hpos
  · rw [← h0]
    nlinarith [sq_nonneg ‖L‖]
  · have : ‖q‖ ≤ ‖L‖ := by
      rw [sq] at hle
      exact le_of_mul_le_mul_right hle hpos
    exact pow_le_pow_left₀ (norm_nonneg q) this 2

/-- If every `f_β` is Lipschitz, the squares of the three line derivatives of `Σ_β c_β f_β` add up
to at most `A'²` almost everywhere, and `0 ≤ A'`. Here `A'` bounds the norm of the derivative of the
sum at every point where all `f_β` are differentiable. -/
theorem ae_lineDeriv_sq_le {n : ℕ} (c : Fin n → ℝ) (f : Fin n → Space → ℝ) (hf : ∀ β, ∃ K, LipschitzWith K (f β)) {A' : ℝ}
    (hA' : ∀ y, (∀ β, DifferentiableAt ℝ (f β) y) → ‖fderiv ℝ (fun x => ∑ β, c β * f β x) y‖ ≤ A') :
    ∀ᵐ y, ∑ j : Fin 3, (lineDeriv ℝ (fun x => ∑ β, c β * f β x) y (unitVector j)) ^ 2 ≤ A' ^ 2 ∧ 0 ≤ A' := by
  have hd : ∀ᵐ y, ∀ β, DifferentiableAt ℝ (f β) y := by
    rw [ae_all_iff]
    intro β
    obtain ⟨K, hK⟩ := hf β
    exact hK.ae_differentiableAt
  filter_upwards [hd] with y hy
  have hs : DifferentiableAt ℝ (fun x => ∑ β, c β * f β x) y := by
    have : DifferentiableAt ℝ (∑ β, fun x => c β * f β x) y :=
      DifferentiableAt.sum fun β _ => (hy β).const_mul (c β)
    convert this using 1
    funext x
    simp
  have hb := hA' y hy
  have h0 : 0 ≤ A' := (norm_nonneg _).trans hb
  refine ⟨?_, h0⟩
  have e : ∀ j, lineDeriv ℝ (fun x => ∑ β, c β * f β x) y (unitVector j) =
      fderiv ℝ (fun x => ∑ β, c β * f β x) y (unitVector j) := fun j => hs.lineDeriv_eq_fderiv
  simp only [e]
  exact (sum_sq_apply_unitVector_le _).trans (pow_le_pow_left₀ (norm_nonneg _) hb 2)

end CurlWeight.Internal

end Coercive

end Breakdown
