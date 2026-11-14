/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Levent Alpöge, Tristan Buckmaster

This file has been modified from its original form in fluid_lean
(https://github.com/tristanbuckmaster/fluid_lean).
-/
module

public import BoussinesqBlowup.Analysis.Kit

/-!
# Linear maps and fundamental matrices

`linMap Z` is the planar linear map of a `2 × 2` matrix, and `IsFundamental A t₁ Z W` says that `Z`
is the fundamental matrix of the linear system `Z' = A Z` on `W`, normalised by `Z t₁ = 1`. The
bounds on transported polynomials conjugate by such a matrix.
-/

public section

open Set Filter Topology
open scoped ENNReal NNReal

noncomputable section

namespace BoussinesqBlowup.Analysis

/-- The linear map of the plane given by the matrix `Z`, `x ↦ Z x`. -/
@[expose] def linMap (Z : Matrix (Fin 2) (Fin 2) ℝ) (x : ℝ^2) : ℝ^2 :=
  !₂[Z 0 0 * x 0 + Z 0 1 * x 1, Z 1 0 * x 0 + Z 1 1 * x 1]

/-- `Z` is the fundamental matrix of `Z' = A Z` on `W` normalised at `t₁`: `Z t₁ = 1` and every
entry of `Z` has the derivative of the matching entry of `A t * Z t` within `W`. -/
@[expose]
def IsFundamental (Am : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (t₁ : ℝ) (Z : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (W : Set ℝ) : Prop :=
  Z t₁ = 1 ∧ ∀ t ∈ W, ∀ i j : Fin 2, HasDerivWithinAt (fun s ↦ Z s i j) ((Am t * Z t) i j) W t

end BoussinesqBlowup.Analysis
