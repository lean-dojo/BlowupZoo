/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Profile
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The flow of the jet equations

## Motivation

Part II defines the amplitudes of the second correction as the exact solutions of the jet
equations (3.21), `ȧ = M a - F`, by Duhamel's formula (3.33). What is the flow `e^{tM}` of that
formula (question `bb-assumed`)?

## The idea

The matrix `M` of the jet equations (`FrozenProfile.jetMatrix`) is linear, so it is a continuous
linear map `FrozenProfile.jetMatrixCLM` of the jets, and its flow is the exponential
`FrozenProfile.jetFlow t = exp (t M)`. Part II writes (3.33) after diagonalizing `M` by (3.32),
which uses `λ₁ - λ₂ = -c̄_l/2 ≠ 0`; the exponential is the same function and needs no condition on
the rates. The flow satisfies `e^{tM} e^{-tM} = 1`, and it is differentiable with derivative
`M e^{tM}`.

## Main results

* `FrozenProfile.jetMatrixCLM`, `FrozenProfile.jetFlow`: the matrix `M` as a continuous linear map
  and its flow `e^{tM}` (definitions).
* `FrozenProfile.jetFlow_zero`, `FrozenProfile.jetFlow_mul_neg`: `e^{0M} = 1` and
  `e^{tM} e^{-tM} = 1`.
* `FrozenProfile.hasDerivAt_jetFlow`, `FrozenProfile.continuous_jetFlow`: the derivative
  `M e^{tM}` and the continuity of the flow.
-/

@[expose] public noncomputable section

open NormedSpace

namespace Boussinesq.BoundaryBlowup

/-- Rational scalars on the operators of the jets, used by the exponential series. -/
local instance normedAlgebraRatJetOperator : NormedAlgebra ℚ ((Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  NormedAlgebra.restrictScalars ℚ ℝ _

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The matrix `M` of the jet equations, Part II (3.21), as a continuous linear map of the jets
`(ω_xy(0), η_xy(0), ξ_xx(0))`. -/
def jetMatrixCLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := P.jetMatrix
      map_add' := fun J K ↦ by
        funext j; fin_cases j <;> simp [jetMatrix] <;> ring
      map_smul' := fun c J ↦ by
        funext j; fin_cases j <;> simp [jetMatrix] <;> ring }

/-- `jetMatrixCLM` acts as `jetMatrix`. Proof: by definition. -/
@[simp] theorem jetMatrixCLM_apply (J : Fin 3 → ℝ) : P.jetMatrixCLM J = P.jetMatrix J := rfl

/-- The flow `e^{tM}` of the jet equations, the exponential of `t M`, Part II (3.33). -/
def jetFlow (t : ℝ) : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  exp (t • P.jetMatrixCLM)

/-- The flow at time zero is the identity. Proof: `exp 0 = 1`. -/
theorem jetFlow_zero : P.jetFlow 0 = 1 := by
  simp [jetFlow]

/-- `e^{tM} e^{-tM} = 1`. Proof: `t M` and `-t M` commute, so the product is `exp 0`. -/
theorem jetFlow_mul_neg (t : ℝ) : P.jetFlow t * P.jetFlow (-t) = 1 := by
  rw [jetFlow, jetFlow, ← exp_add_of_commute ((Commute.refl _).smul_left _ |>.smul_right _),
    ← add_smul, add_neg_cancel, zero_smul, exp_zero]

/-- The derivative of the flow is `M e^{tM}`. Proof: `hasDerivAt_exp_smul_const'`. -/
theorem hasDerivAt_jetFlow (t : ℝ) :
    HasDerivAt P.jetFlow (P.jetMatrixCLM * P.jetFlow t) t :=
  hasDerivAt_exp_smul_const' (𝕂 := ℝ) P.jetMatrixCLM t

/-- The flow is continuous. Proof: it is differentiable (`hasDerivAt_jetFlow`). -/
theorem continuous_jetFlow : Continuous P.jetFlow :=
  continuous_iff_continuousAt.2 fun t ↦ (P.hasDerivAt_jetFlow t).continuousAt

end FrozenProfile

end Boussinesq.BoundaryBlowup
