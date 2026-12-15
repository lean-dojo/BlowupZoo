/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.NonlinearSupBounds
public import BoussinesqBlowup.Boundary.FiniteRank.JetEvolution
public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets

/-!
# The coefficients of the nonlinear modes

## Motivation

Why are the coefficients of the two nonlinear modes below their budgets `γ_k E_*` while the
energy is below `E_*`? This module proves the bound (5.84) from the scalar components of the
energy and the scalar inequalities (step 4 of the outline, the bootstrap: it is the part of the
coefficient bounds (5.89) for the nonlinear modes; question `bb-steps`).

## The idea

The two nonlinear modes of the finite-rank part, Part I, Appendix C.2.1, carry the coefficients
`a_{nl,1}(W) = c_ω ω_xy(0) + ∂_xy F̄₁(0)` and `a_{nl,2}(W) = c_ω η_xy(0) + ∂_xy F̄₂(0)`
(Part I (4.17)-(4.18), `FrozenProfile.nonlinearFunctional`). Each is a product of two scalars
that the energy controls, plus a jet of the residual of the profile. Under the bootstrap
`|c_ω(ω)| ≤ μ₆ E_*`, `|η_xy(0)| ≤ μ₇ E_*` and `|ω_xy(0)| ≤ μ₈ E_*`, so the sharp product bound is
`|c_ω(ω) ω_xy(0)| ≤ μ₆ μ₈ E_*²`, and the bound `|a_nl,k| < γ_k E_*` of (5.83) follows from the
scalar inequalities, which compare `μ_k μ₆ E_*² + |∂_xy F̄_k(0)|` with `γ_k E_*` as (5.84) does;
Part I prints (5.84) with `400 E_*²` and `800 E_*²` on the right, in Section 5.6 and in Appendix
D.1.3, the comparison for `γ = (400 E_*, 800 E_*)`, which implies the one for every larger `γ`,
the `(5 μ₆, 10 μ₆)` of (5.83) included.

## Main results

* `FrozenProfile.nonlinearModeProduct`: the sharp bound `μ_k μ₆ E_*² + |∂_xy F̄_k(0)|` of the
  coefficients of the nonlinear modes (definition).
* `abs_nonlinearFunctional_le_of_scalar`: `|a_nl,k(W)|` is at most the sharp bound, from the three
  scalar bounds (all profiles and states).
* `ScalarCertificates.nonlinearModeProduct_lt`: the sharp bound is below `γ_k E_*` (all profiles
  and budgets with the scalar inequalities).
* `abs_nonlinearFunctional_lt`: (5.84) for any state with `E₄ ≤ E ≤ E_*` (all such states);
  `abs_nonlinearFunctional_lt_of_scalar` is the form from the three scalar bounds.

## Relations

The scalar components of the energy are read with `abs_scalarFunctional_le`
(`Stability/NonlinearSupBounds.lean`). The jets of the residual are the limits
`FrozenProfile.Spec.tendsto_mixedDeriv_residual_eta` (`FiniteRank/ProfileJets.lean`). The
inequalities for the sharp bound are the fields `nonlinearMode_omega` and `nonlinearMode_theta`
of `ScalarInequalities` (`Interfaces/Certificates.lean`). Each statement with `γ_k` is a corollary
of `abs_nonlinearFunctional_le_of_scalar` and `ScalarCertificates.nonlinearModeProduct_lt`.

`Stability/FiniteRankStability.lean` and `Stability/SplitNonlinearBounds.lean` use
`abs_nonlinearFunctional_lt` for the coefficient bounds of a split. For 3D Euler,
`EulerBlowup/Boundary/Stability/FiniteRankBounds.lean` and
`EulerBlowup/Boundary/Stability/NonlinearStability.lean` use the sharp bound.

## What stays open

The two inequalities between the sharp bound and `γ_k E_*` are hypotheses (fields of the scalar
inequalities, `NumericalBounds.scalar` in the bundle). The jets of the residual are not computed.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (4.17)-(4.18), (5.84).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter
open scoped ENNReal Topology

set_option linter.missingDocs true

/-! ### The nonlinear modes, Part I (5.84) -/

/-- The sharp bound `μ_k μ₆ E_*² + |∂_xy F̄_k(0)|` of the coefficients of the two nonlinear modes
in (5.84), `μ_k = μ₈, μ₇` (`scalarScale 5, 4`) and the jets `∂_xy F̄₁(0)`, `∂_xy F̄₂(0)` of the
residual; the scalar inequalities compare it with `γ_k E_*`. -/
def FrozenProfile.nonlinearModeProduct (P : FrozenProfile) (k : Fin 2) : ℝ :=
  ![scalarScale 5, scalarScale 4] k * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
    |![mixedDerivAtOrigin P.residual.omega, mixedDerivAtOrigin P.residual.eta] k|

/-- The scalar inequalities put the sharp product bound below `γ_k E_*`. With
`abs_nonlinearFunctional_le_of_scalar` this is the bound (5.84). Proof: the two fields
`nonlinearMode_omega` and `nonlinearMode_theta`. -/
theorem ScalarCertificates.nonlinearModeProduct_lt {P : FrozenProfile} {rate damp : ℝ}
    {b : ScalarBudget} (hcert : ScalarCertificates P rate damp b) (k : Fin 2) :
    P.nonlinearModeProduct k < b.nonlinearMode k * energyThreshold := by
  fin_cases k
  · exact hcert.nonlinearMode_omega
  · exact hcert.nonlinearMode_theta

/-- **The nonlinear-mode bound (5.84)** from the scalar bounds `|c_ω(ω)| ≤ μ₆ E`,
`|η_xy(0)| ≤ μ₇ E`, `|ω_xy(0)| ≤ μ₈ E` with `E ≤ E_*` (components of `E₄`, and of `E_{4,m}` for
3D Euler): the coefficients `a_{nl,1}(W) = c_ω ω_xy(0) + ∂_xy F̄₁(0)` and
`a_{nl,2}(W) = c_ω η_xy(0) + ∂_xy F̄₂(0)` of the two nonlinear modes are at most the sharp
products `μ_k μ₆ E_*² + |∂_xy F̄_k(0)|` (`FrozenProfile.nonlinearModeProduct`), from
`|c_ω(ω) ω_xy(0)| ≤ μ₆ E · μ₈ E ≤ μ₆ μ₈ E_*²`. The bootstrap of 3D Euler uses this form with its
own energy. Proof: the product of the two scalar bounds and the triangle inequality with the jet
of the residual. -/
theorem abs_nonlinearFunctional_le_of_scalar {P : FrozenProfile} {W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hEs : E ≤ energyThreshold)
    (h2 : |strainAtOrigin W.omega| ≤ scalarScale 2 * E)
    (h4 : |mixedDerivAtOrigin W.eta| ≤ scalarScale 4 * E)
    (h5 : |mixedDerivAtOrigin W.omega| ≤ scalarScale 5 * E) (k : Fin 2) :
    |P.nonlinearFunctional W k.castSucc| ≤ P.nonlinearModeProduct k := by
  have hμ₂ : (0 : ℝ) ≤ scalarScale 2 := by norm_num [scalarScale]
  have hμ₄ : (0 : ℝ) ≤ scalarScale 4 := by norm_num [scalarScale]
  have hμ₅ : (0 : ℝ) ≤ scalarScale 5 := by norm_num [scalarScale]
  -- `|c_ω(ω) J| ≤ μ₆ E · μ E ≤ μ μ₆ E_*²`
  have prod : ∀ {J μ : ℝ}, 0 ≤ μ → |J| ≤ μ * E →
      |strainAtOrigin W.omega * J| ≤ μ * scalarScale 2 * (energyThreshold : ℝ) ^ 2 :=
    fun {J μ} hμ hJ ↦ by
      rw [abs_mul]
      calc |strainAtOrigin W.omega| * |J| ≤ (scalarScale 2 * E) * (μ * E) :=
            mul_le_mul h2 hJ (abs_nonneg _) (mul_nonneg hμ₂ hE0)
        _ = μ * scalarScale 2 * (E * E) := by ring
        _ ≤ μ * scalarScale 2 * (energyThreshold : ℝ) ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (mul_le_mul hEs hEs hE0 (hE0.trans hEs))
              (mul_nonneg hμ hμ₂)
  fin_cases k
  · change |strainAtOrigin W.omega * mixedDerivAtOrigin W.omega +
      mixedDerivAtOrigin P.residual.omega| ≤ P.nonlinearModeProduct 0
    have := prod hμ₅ h5
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.omega| +
          |mixedDerivAtOrigin P.residual.omega| := abs_add_le _ _
      _ ≤ _ := by simp only [FrozenProfile.nonlinearModeProduct]; simpa using this
  · change |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta +
      mixedDerivAtOrigin P.residual.eta| ≤ P.nonlinearModeProduct 1
    have := prod hμ₄ h4
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta| +
          |mixedDerivAtOrigin P.residual.eta| := abs_add_le _ _
      _ ≤ _ := by simp only [FrozenProfile.nonlinearModeProduct]; simpa using this

/-- **The nonlinear-mode bound (5.84) with the coefficients `γ_k`**: under the hypotheses of
`abs_nonlinearFunctional_le_of_scalar`, `|a_nl,k(W)| < γ_k E_*` with the coefficients `γ_k` of the
scalar budget. -/
theorem abs_nonlinearFunctional_lt_of_scalar {P : FrozenProfile} {rate damp : ℝ}
    {b : ScalarBudget} (hcert : ScalarCertificates P rate damp b) {W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hEs : E ≤ energyThreshold)
    (h2 : |strainAtOrigin W.omega| ≤ scalarScale 2 * E)
    (h4 : |mixedDerivAtOrigin W.eta| ≤ scalarScale 4 * E)
    (h5 : |mixedDerivAtOrigin W.omega| ≤ scalarScale 5 * E) (k : Fin 2) :
    |P.nonlinearFunctional W k.castSucc| < b.nonlinearMode k * energyThreshold :=
  (abs_nonlinearFunctional_le_of_scalar hE0 hEs h2 h4 h5 k).trans_lt
    (hcert.nonlinearModeProduct_lt k)

/-- **The nonlinear-mode bound (5.84) under the bootstrap `E₄ ≤ E ≤ E_*`**: the scalar components
`|c_ω(ω)| ≤ μ₆ E`, `|η_xy(0)| ≤ μ₇ E`, `|ω_xy(0)| ≤ μ₈ E` of `E₄` give
`|a_{nl,k}(W)| < γ_k E_*` (`abs_nonlinearFunctional_lt_of_scalar`). This is the part of the
coefficient bounds (5.89) for the nonlinear modes. -/
theorem abs_nonlinearFunctional_lt {P : FrozenProfile} {rate damp : ℝ} {b : ScalarBudget}
    (hcert : ScalarCertificates P rate damp b) {W₁ W : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hEs : E ≤ energyThreshold) (hE : energy₄ W₁ W ≤ ENNReal.ofReal E) (k : Fin 2) :
    |P.nonlinearFunctional W k.castSucc| < b.nonlinearMode k * energyThreshold := by
  have h2 := abs_scalarFunctional_le hE0 hE 2
  have h4 := abs_scalarFunctional_le hE0 hE 4
  have h5 := abs_scalarFunctional_le hE0 hE 5
  simp only [scalarFunctional, Matrix.cons_val] at h2 h4 h5
  exact abs_nonlinearFunctional_lt_of_scalar hcert hE0 hEs h2 h4 h5 k

end Boussinesq.BoundaryBlowup
