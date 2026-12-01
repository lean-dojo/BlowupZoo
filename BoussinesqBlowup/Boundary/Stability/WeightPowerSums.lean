/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.GrowingWeights
public import PDE.Analysis.Calculus.AxialPowers

/-!
# The decaying and growing weights as sums of power terms

## Motivation

In which form do the far-field bounds read the weights of the energy? This module writes the
decaying weights `φᵢ` and the growing weights `φ_{g,i}` as sums of homogeneous power terms (step
4 of the outline, the bootstrap: the far-field forms of the final inequalities read the degrees
and exponents of these terms; question `bb-steps`).

## The idea

The mechanism is homogeneity. Every weight of Part I (C.3)-(C.4) is a sum
`w = ∑ c_k |x₁|^{a_k} |x|^{b_k}` of terms that are homogeneous of degree `a_k + b_k`. Along a ray
the term of the largest degree `d` dominates: `x·∇w/w → d` by Euler's identity, and
`|∇w| = O(w/|x|)`. So the damping of a weight, its transport by a velocity and the ratio of two
weights are controlled at every point by the coefficients, the degrees and the exponents of the
terms. The decaying weight `φᵢ` has five terms, three of them inside the factor `|x₁|^{-1/2}`.
The growing weight `φ_{g,i}` has these five terms and two growing ones.

Chen and Hou, Part I, Appendix D.1, footnote to (D.11), use this form when they let `x → ∞` in
the stability condition (D.10): the damping `d^num_{3,L}(φ_{g,3})` tends to
`c̄_l α_{g,n} + 2 c̄_ω^N`, because the velocity `ū^N` is sublinear, its gradient decays, and
`x·∇φ_{g,3}/φ_{g,3} → α_{g,n}`.

## Main results

* `decayWeight_eq_axialPowerSum`, `growWeight_eq_axialPowerSum`: the weights of (C.3)-(C.4) are
  sums `∑ c_k |x₁|^{a_k} |x|^{b_k}`, in the form `PDE.Analysis.axialPowerSum` of PDEAtlas (family:
  the three decaying weights `φᵢ` and the three growing weights `φ_{g,i}`).
* `decayAxialExponent`, `growTermCoeff`, `growTermAxial`, `growTermExponent`: the exponents of
  `|x₁|` in the five terms of the decaying weights, and the coefficients and exponents of the
  seven terms of the growing weights (definitions).
* `growTermCoeff_nonneg`: the coefficients of the growing weights are nonnegative (family: the
  three growing weights).

## Relations

The weights `decayWeight` and `growWeight` are defined in `Interfaces/Weights.lean`, with the
coefficients and exponents `decayCoeff`, `decayExponent`, `growCoeff` and `growWeightExponent` of
`Interfaces/Parameters.lean`.

`Stability/FarFieldWeights.lean` and `Stability/FarFieldRatios.lean` use the two identities, with
the definitions of the terms, to bound the damping, the transport of the weights and the ratios
of the weights at the points of the quadrant. `Stability/FarFieldInequalities.lean` applies these
bounds beyond the box of the mesh, and through `Stability/FarFieldGlue.lean` they give the final
inequalities on the whole quadrant (`Certificates.inequality`), which the bootstrap uses.

## What stays open

The limit of the damping along a ray and the derivation of the far-field inequality (D.11) from
(D.10) by this limit are not in this module. `FarFieldCertificates.farField_grow`
(`Stability/FarFieldInequalities.lean`) proves the inequality of (D.11) for the growing weights
from the far-field certificate at one point beyond the box, without a limit.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Appendix C.1, (C.3)-(C.4), and
  Appendix D.1, (D.8)-(D.11).
-/

@[expose] public noncomputable section

open PDE (partialDeriv_neg)

open PDE (secondPartialDeriv_eq_iteratedFDeriv_apply)

namespace Boussinesq.BoundaryBlowup

open Set Filter Topology PDE.Analysis

set_option linter.missingDocs true

/-! ### The weights as sums of power terms -/

/-- The exponents of `|x₁|` in the five terms of the decaying weights: `-1/2` for the three terms
inside the factor `|x₁|^{-1/2}`, `0` for the two outside it. -/
def decayAxialExponent : Fin 5 → ℝ :=
  ![-(1 / 2), -(1 / 2), -(1 / 2), 0, 0]

/-- The decaying weight `φᵢ` of (C.3) as a sum of axial-radial powers: its five terms
`c_k |x₁|^{a_k} |x|^{b_k}`, with the coefficients `decayCoeff`, the exponents
`decayAxialExponent` of `|x₁|` and the exponents `decayExponent` of `|x|`. The far-field bounds
of the damping, of the weight transport and of the ratios of the weights read the degrees of the
terms from this form. Proof: both sides are the same five terms. -/
theorem decayWeight_eq_axialPowerSum (i : Fin 3) :
    decayWeight i = axialPowerSum 0 (fun k ↦ (decayCoeff i k : ℝ)) decayAxialExponent
      (fun k ↦ (decayExponent i k : ℝ)) := by
  funext x
  simp only [decayWeight, axialPowerSum, axialPower, decayAxialExponent, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  simp
  ring

/-- The coefficients of the seven terms of the growing weight `φ_{g,i}` of (C.4): the five of `φᵢ`
and the two growing ones. -/
def growTermCoeff (i : Fin 3) : Fin 5 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun k ↦ (decayCoeff i k : ℝ)) fun k ↦ (growCoeff i k : ℝ)

/-- The exponents of `|x₁|` in the seven terms of `φ_{g,i}`. -/
def growTermAxial : Fin 5 ⊕ Fin 2 → ℝ :=
  Sum.elim decayAxialExponent fun _ ↦ 0

/-- The exponents of `|x|` in the seven terms of `φ_{g,i}`. -/
def growTermExponent (i : Fin 3) : Fin 5 ⊕ Fin 2 → ℝ :=
  Sum.elim (fun k ↦ (decayExponent i k : ℝ)) fun k ↦ (growWeightExponent i k : ℝ)

/-- The growing weight `φ_{g,i}` of (C.4) as a sum of axial-radial powers: the five terms of
`φᵢ` and the two growing terms, indexed by `Fin 5 ⊕ Fin 2`. The far-field bounds of the growing
weights use this form. Proof: the form of `φᵢ`
(`decayWeight_eq_axialPowerSum`) and the definition of the growing part. -/
theorem growWeight_eq_axialPowerSum (i : Fin 3) :
    growWeight i = axialPowerSum 0 (growTermCoeff i) growTermAxial (growTermExponent i) := by
  funext x
  rw [growWeight, decayWeight_eq_axialPowerSum, axialPowerSum, axialPowerSum,
    Fintype.sum_sum_type]
  simp [growTermCoeff, growTermAxial, growTermExponent, axialPower]

/-- The coefficients of the growing weights are nonnegative. -/
theorem growTermCoeff_nonneg (i : Fin 3) (k : Fin 5 ⊕ Fin 2) : 0 ≤ growTermCoeff i k := by
  rcases k with k | k <;> fin_cases i <;> fin_cases k <;>
    norm_num [growTermCoeff, decayCoeff, growCoeff]



end Boussinesq.BoundaryBlowup
