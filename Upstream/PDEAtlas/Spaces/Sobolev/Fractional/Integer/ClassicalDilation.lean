/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import PDE.Spaces.Sobolev.Calculus.Pullback.Dilation.HigherOrder
public import PDE.Spaces.Sobolev.Fractional.Integer.ClassicalRepresentation

/-!
# The classical representative of a dilated Sobolev function

## Motivation

A function `u ∈ Hᵏ(ℝⁿ)` with `n < 2(k - 1)` has a bounded continuous representative
(`classicalRepresentativeCLM`). What is the representative of the dilation `u(a ·)`?

## The idea

It is the dilation of the representative. Both sides are continuous, and they agree almost
everywhere, because the base function of the dilation is the dilation of the base function and
a dilation by `a ≠ 0` maps null sets to null sets. Two continuous functions on `ℝⁿ` that agree
almost everywhere are equal.

## Main results

* `classicalRepresentativeCLM_dilationWkpCLM` (**all** `u ∈ Hᵏ(ℝⁿ)`, `n < 2(k - 1)`, `a ≠ 0`):
  the representative of `u(a ·)` at `x` is the representative of `u` at `a x`.

## Relations

Uses PDEAtlas's `dilationWkpCLM_base_ae`, `classicalRepresentativeCLM_ae` and
`eq_classicalRepresentativeCLM_of_ae_eq`. PDEAtlas's
`NavierStokes.Nonuniqueness.classicalRepresentativeCLM_physicalCorrection` proves this for one
path inside its proof. Used by `NavierStokes.Nonuniqueness.Exact.hasDerivAt_correctionField`.

## What stays open

Nothing in this file.
-/

@[expose] public noncomputable section

open MeasureTheory Set SobolevSpace
open scoped Sobolev BoundedContinuousFunction

namespace SobolevSpace.GraphSpace

variable {n k : ℕ}

/-- **The classical representative commutes with dilations.** For `u ∈ Hᵏ(ℝⁿ)` with
`n < 2(k - 1)` and `a ≠ 0`, the bounded continuous representative of the dilation `u(a ·)` at
`x` is the representative of `u` at `a x`. -/
theorem classicalRepresentativeCLM_dilationWkpCLM (hk : (n : ℝ) < 2 * ((k : ℝ) - 1)) (a : ℝ)
    (ha : a ≠ 0) (u : W^{k,2}(ℝ^n)) (x : ℝ^n) :
    classicalRepresentativeCLM hk (dilationWkpCLM (by norm_num) a ha u) x =
      classicalRepresentativeCLM hk u (a • x) := by
  have h : (fun x ↦ classicalRepresentativeCLM hk u (a • x)) =
      classicalRepresentativeCLM hk (dilationWkpCLM (by norm_num) a ha u) := by
    refine eq_classicalRepresentativeCLM_of_ae_eq hk _
      ((classicalRepresentativeCLM hk u).continuous.comp (continuous_const_smul a)) ?_
    have h₁ := (Measure.quasiMeasurePreserving_smul volume ha).ae_eq_comp
      (classicalRepresentativeCLM_ae hk u)
    have h₂ := dilationWkpCLM_base_ae (by norm_num) a ha u
    simp only [domainMeasure, Measure.restrict_univ] at h₂
    exact h₁.trans h₂.symm
  exact (congrFun h x).symm

end SobolevSpace.GraphSpace
