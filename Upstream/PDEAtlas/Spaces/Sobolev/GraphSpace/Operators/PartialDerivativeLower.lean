/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeCoordinates
public import PDE.Spaces.Sobolev.GraphSpace.Operators.PartialDerivativeEnergy

/-!
# First derivatives of a function of order two, after lowering the order

## Motivation

A function `U` of order two has first derivatives in two forms: the first-derivative coordinate
of its restriction to order one, and the function `∂ᵢU` of order one. Are they the same `Lᵖ`
function?

## The idea

Lowering the order commutes with the weak partial derivative, and the base coordinate of a weak
partial derivative of a function of order one is its first-derivative coordinate.

## Main results

* `wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM` (**all** domains, exponents and
  directions): the first-derivative coordinate of the restriction to order one is the base
  coordinate of `∂ᵢU`.

## Relations

Uses `wkpBaseCoordinateCLM_partialDeriv`, `wkpBaseCoordinateCLM_lowerOrderCLM` and
`lowerOrderCLM_partialDerivCLM`. Used for the transport on `H²` fields
(`NavierStokes.BoundedTransport.scalarTransport_vectorLower`) and for the drift of the domain
of the free self-similar evolution.

## What stays open

Nothing in this file.
-/

@[expose] public section

open scoped ENNReal Sobolev

namespace SobolevSpace.GraphSpace

variable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Set ℝ^n}

/-- **The first derivatives of a function of order two.** For `U` of order two, the
first-derivative coordinate in direction `i` of its restriction to order one is the base
coordinate of the function `∂ᵢU` of order one. -/
theorem wkpCoordinateCLM_singleDerivIndex_lowerOrderCLM (i : Fin n) (U : W^{2,p}(Ω)) :
    wkpCoordinateCLM (singleDerivIndex n i) (lowerOrderCLM (Nat.le_succ 1) U) =
      wkpBaseCoordinateCLM (partialDerivCLM i U) := by
  rw [← wkpBaseCoordinateCLM_partialDeriv,
    ← wkpBaseCoordinateCLM_lowerOrderCLM (Nat.zero_le 1) (partialDerivCLM i U),
    lowerOrderCLM_partialDerivCLM]

end SobolevSpace.GraphSpace
