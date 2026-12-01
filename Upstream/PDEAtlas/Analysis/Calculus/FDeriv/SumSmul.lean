/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The derivative of a finite combination with constant coefficients

## Motivation

A finite-rank map sends `f` to `∑ⱼ cⱼ(f) φⱼ` with numbers `cⱼ(f)` and fixed fields `φⱼ`. What is
the derivative of the image at a point where the fields are differentiable?

## The idea

The derivative is linear on functions that are differentiable at the point. Mathlib has the two
rules, for a finite sum and for a constant multiple. They are combined once here, so that no
user repeats the two steps.

## Main results

* `PDE.Analysis.fderiv_fun_sum_smul` (all nontrivially normed fields, all normed spaces, all
  finite sets of indices, all functions differentiable at the point):
  `D(∑ⱼ cⱼ φⱼ)(x) = ∑ⱼ cⱼ Dφⱼ(x)`.

## Relations

Uses Mathlib's `fderiv_fun_sum` and `fderiv_const_smul`. The module belongs in
`PDE/Analysis/Calculus/`. Two levels of BlowupZoo have this step for their own fields:
`fderiv_finset_sum_smul` (`NavierStokes/Unforced/FracCell/GivenToolkit.lean`) and
`fderiv_sum_smul_apply` (`BoussinesqBlowup/Boundary/FiniteRank/Operator.lean`).

## What stays open

Nothing.
-/

public section

namespace PDE.Analysis

variable {𝕜 ι E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of a finite combination with constant coefficients** is the combination of
the derivatives, at a point where every function of the family is differentiable. -/
theorem fderiv_fun_sum_smul (s : Finset ι) (c : ι → 𝕜) {φ : ι → E → F} {x : E}
    (hφ : ∀ j ∈ s, DifferentiableAt 𝕜 (φ j) x) :
    fderiv 𝕜 (fun y ↦ ∑ j ∈ s, c j • φ j y) x = ∑ j ∈ s, c j • fderiv 𝕜 (φ j) x := by
  change fderiv 𝕜 (fun y ↦ ∑ j ∈ s, (c j • φ j) y) x = _
  rw [fderiv_fun_sum fun j hj ↦ (hφ j hj).const_smul (c j)]
  exact Finset.sum_congr rfl fun j hj ↦ fderiv_const_smul (hφ j hj) (c j)

end PDE.Analysis
