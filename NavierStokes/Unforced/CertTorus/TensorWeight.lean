/-
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419).
It is included here with the permission of the authors (20 November 2026).
-/
module

public import NavierStokes.Unforced.CertTorus.DecayStatements

/-!
# Weighted bounds multiply under the tensor product

If `(1 + |y|)^γ |a(s, y)| ≤ A` and `(1 + |y|)^{γ'} |b(s, y)| ≤ B` for all `s`, `y`, then the tensor
`a ⊗ b` satisfies `(1 + |y|)^{γ + γ'} |(a ⊗ b)(s, y)| ≤ A B`: the weights add and the constants
multiply. This is `Breakdown.FarField.tensorWeight_holds`, the proposition `TensorWeight`, for
`γ ≥ 0` and `γ' ≥ 0`. `Breakdown.FarField.farFieldDecay_holds` of
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed` uses it with `a = b = W`: a decay rate of `W`
gives a better rate of `W ⊗ W`.

## Motivation

The decay of a profile is proved by iterating the integral equation `W = profileOp 1 (W ⊗ W)`:
a decay rate of `W` gives a better rate of `W ⊗ W`, and the integral operator turns it into a
better rate of `W`. This module proves the first half of one such step. It serves
`Breakdown.FarField.FarFieldDecay`, a step of the proof that a weak profile is a profile, for
the torus statement of the cell layer (question `unforced`).

## The idea

`WeightedBound a γ A` says `(1 + |y|)^γ |a(s, y)| ≤ A` for all `s` and `y`. The tensor of two
vectors has norm at most the product of their norms, and
`(1 + |y|)^{γ+γ'} = (1 + |y|)^γ (1 + |y|)^{γ'}`. So the weights add and the constants multiply.

## Main results

* **general lemma** `Breakdown.FarField.tensorWeight_holds`: the proposition `TensorWeight`. If
  `0 ≤ γ`, `0 ≤ γ'`, `WeightedBound a γ A` and `WeightedBound b γ' B`, then
  `WeightedBound (pairTensor a b) (γ + γ') (A * B)`.
* **general lemma** `Breakdown.FarField.TensorWeightInternal.norm_tensorField_le`: for two vectors
  `u`, `v`, the tensor with entries `uⱼ vₖ` has norm at most `‖u‖ ‖v‖`.

## Relations

`Breakdown.FarField.TensorWeight` is defined in `NavierStokes.Unforced.CertTorus.DecayStatements`.
The theorem is used by `Breakdown.FarField.farFieldDecay_holds` in
`NavierStokes.Unforced.CertTorus.FarFieldDecayClosed`.

## What stays open

Nothing: the lemma is proved in full generality as stated.
-/

@[expose] public section

open MeasureTheory Set Real

noncomputable section

namespace Breakdown.FarField

namespace TensorWeightInternal

/-- For two vectors `u`, `v`, the tensor with entries `uⱼ vₖ` has norm at most `‖u‖ ‖v‖`. -/
theorem norm_tensorField_le (u v : Space) :
    ‖tensorField (fun _ => u) (fun _ => v) 0‖ ≤ ‖u‖ * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  simp only [tensorField, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le u j) (PiLp.norm_apply_le v k) (abs_nonneg _)
    (norm_nonneg _)

end TensorWeightInternal

open TensorWeightInternal in
/-- The proposition `TensorWeight`. If `0 ≤ γ`, `0 ≤ γ'`, `WeightedBound a γ A` and
`WeightedBound b γ' B`, then `WeightedBound (pairTensor a b) (γ + γ') (A * B)`. -/
theorem tensorWeight_holds : TensorWeight := by
  intro a b γ γ' A B _ _ hA hB s y
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have h1 := hA s y
  have h2 := hB s y
  have hX : 0 ≤ (1 + ‖y‖) ^ γ * ‖a s y‖ := mul_nonneg (rpow_nonneg hpos.le _) (norm_nonneg _)
  have hY : 0 ≤ (1 + ‖y‖) ^ γ' * ‖b s y‖ := mul_nonneg (rpow_nonneg hpos.le _) (norm_nonneg _)
  have hT : ‖pairTensor a b s y‖ ≤ ‖a s y‖ * ‖b s y‖ := norm_tensorField_le (a s y) (b s y)
  calc (1 + ‖y‖) ^ (γ + γ') * ‖pairTensor a b s y‖
      ≤ (1 + ‖y‖) ^ (γ + γ') * (‖a s y‖ * ‖b s y‖) :=
        mul_le_mul_of_nonneg_left hT (rpow_nonneg hpos.le _)
    _ = ((1 + ‖y‖) ^ γ * ‖a s y‖) * ((1 + ‖y‖) ^ γ' * ‖b s y‖) := by
        rw [rpow_add hpos]; ring
    _ ≤ A * B := mul_le_mul h1 h2 hY (hX.trans h1)

end Breakdown.FarField
