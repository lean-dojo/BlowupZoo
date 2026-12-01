/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Weights
public import PDE.Numerics.Certificates.AxialWeight

/-!
# The Hölder weights as lists of power terms

## Motivation

Which coefficients and exponents does the Hölder weight `ψᵢ` have, in a form that general
lemmas on sums of powers can use? The estimate of 3D Euler differentiates `ψᵢ` through this
list (step 4 of the outline of 3D Euler, the bootstrap; question `bb-euler`).

## The idea

The Hölder weight `ψᵢ` of `Interfaces/Weights.lean` is a sum `∑ c_k |x|^{b_k}` with `c_k > 0`.
This module records it as an `AxialWeight`: a list of `AxialTerm`s `c_k |x₀|^{a_k} |x|^{b_k}`
with the normalizing minima of the axial exponents `a_k` and of the degrees `a_k + b_k`. For the
Hölder weights all axial exponents are zero. The module proves that the value of the list is the
weight. The coefficients and exponents are read from `Interfaces/Parameters.lean`, so that the
parameters have one source; the terms with a zero coefficient are left out (`ψ₁` has three
terms, `ψ₂ = ψ₃` has four). The parameters are the decimals of the papers, Part I (C.1a).

## Main results

* `Weights.holderTerms`: the terms of `ψ₁` (three) and of `ψ₂ = ψ₃` (four) (definition).
* `Weights.holder`: `ψᵢ` as an `AxialWeight`, with nonnegative coefficients and the two
  comonotonicity conditions of the structure (construction, for the three weights).
* `Weights.holderWeight_eq`: `holderWeight i` is the value of `Weights.holder i` (the three
  weights).

## Relations

The weights are `holderWeight` (`Interfaces/Weights.lean`) with `holderWeightCoeff` and
`holderWeightExponent` (`Interfaces/Parameters.lean`). The structures `CAS.Numerics.AxialWeight`
and `CAS.Numerics.AxialTerm` are of PDEAtlas.

`Analysis/HolderWeightRates.lean` uses the list to write `ψⱼ` as a radial moment and
`∂ₗψⱼ/ψⱼ` in closed form, and `EulerBlowup/Boundary/Stability/WeightTransport.lean` uses it to
bound the mean degree and the degree variance of `ψⱼ`. No module of the Boussinesq theorem uses
this module.

## What stays open

Nothing in this module. The other weights of the energy are not recorded as lists here.
-/

@[expose] public section

namespace Boussinesq.BoundaryBlowup.Weights

open CAS.Numerics PDE.Analysis

/-! ### The term lists -/

/-- The terms of `ψ₁` (three) and `ψ₂ = ψ₃` (four), Part I (C.1a). -/
def holderTerms : Fin 3 → List AxialTerm
  | 0 => [⟨holderWeightCoeff 0 0, 0, holderWeightExponent 0 0⟩,
      ⟨holderWeightCoeff 0 1, 0, holderWeightExponent 0 1⟩,
      ⟨holderWeightCoeff 0 2, 0, holderWeightExponent 0 2⟩]
  | i => [⟨holderWeightCoeff i 0, 0, holderWeightExponent i 0⟩,
      ⟨holderWeightCoeff i 1, 0, holderWeightExponent i 1⟩,
      ⟨holderWeightCoeff i 2, 0, holderWeightExponent i 2⟩,
      ⟨holderWeightCoeff i 3, 0, holderWeightExponent i 3⟩]

/-! ### The weights -/

/-- `ψᵢ` as an axial weight. -/
def holder (i : Fin 3) : AxialWeight where
  terms := holderTerms i
  axialMin := 0
  degreeMin := holderWeightExponent i 0
  nonneg := by fin_cases i <;> decide +kernel
  axialMin_le := by fin_cases i <;> decide +kernel
  degreeMin_le := by fin_cases i <;> decide +kernel
  degree_comonotone := by fin_cases i <;> decide +kernel
  axial_comonotone := by fin_cases i <;> decide +kernel

/-! ### The values are the weights -/

/-- The Hölder weight `ψᵢ` is the value of its terms. So every lemma on axial weights applies to
`ψᵢ`. Proof: by cases on `i`, both sides are the same sum of powers of `|x|`. -/
theorem holderWeight_eq (i : Fin 3) : holderWeight i = (holder i).value := by
  funext x
  fin_cases i <;>
    simp [holderWeight, holder, holderTerms, AxialWeight.value, axialTermsValue, AxialTerm.value,
      axialPower, Fin.sum_univ_four, holderWeightCoeff, holderWeightExponent, neg_div] <;>
    ring

end Boussinesq.BoundaryBlowup.Weights
