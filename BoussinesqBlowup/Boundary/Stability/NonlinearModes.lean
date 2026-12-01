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

Why are the coefficients of the three nonlinear modes below their budgets `γ_k E_*` while the
energy is below `E_*`? This module proves the bound (5.83) from the scalar components of the
energy and the scalar inequalities (step 4 of the outline, the bootstrap: it is the part of the
coefficient bounds (5.88) for the nonlinear modes; question `bb-steps`).

## The idea

The nonlinear modes of the finite-rank part carry the coefficients
`a_nl(W) = (c_ω ω_xy(0) + ∂_xy F̄₁(0), c_ω η_xy(0) + ∂_xy F̄₂(0), c_ω ξ_xx(0) + ∂_xx F̄₃(0))`
(Part I (4.17)-(4.18), `FrozenProfile.nonlinearFunctional`). Each is a product of two scalars
that the energy controls, plus a jet of the residual of the profile. Under the bootstrap
`|c_ω(ω)| ≤ μ₆ E_*`, `|η_xy(0)| ≤ μ₇ E_*` and `|ω_xy(0)| ≤ μ₈ E_*`, so the sharp product bound is
`|c_ω(ω) ω_xy(0)| ≤ μ₆ μ₈ E_*²`, and the bound (5.83) `|a_nl,k| < γ_k E_*` follows from the scalar
inequalities, which compare `μ_k μ₆ E_*² + |∂²F̄_k(0)|` with `γ_k E_*`. Part I uses the lossy form
`μ₆ μ₈ E_*² ≤ μ₆ μ₈ E_*` and the text coefficients `(5, 10, 10) μ₆`.

The third coefficient contains `ξ_xx(0)`, which the energy does not control directly. For a
state `W = (ω, θ_x, θ_y)` it equals `η_xy(0)`, by the symmetry of second derivatives; the same
identity `∂_xx F̄₃(0) = ∂_xy F̄₂(0)` holds for the residual of the profile.

## Main results

* `FrozenProfile.nonlinearModeProduct`: the sharp bound `μ_k μ₆ E_*² + |∂²F̄_k(0)|` of the
  coefficients of the nonlinear modes (definition).
* `abs_nonlinearFunctional_le_of_scalar`: `|a_nl,k(W)|` is at most the sharp bound, from the three
  scalar bounds (all profiles, all states with `ξ_xx(0) = η_xy(0)`).
* `ScalarCertificates.nonlinearModeProduct_lt`: the sharp bound is below `γ_k E_*` (all profiles
  and budgets with the scalar inequalities).
* `abs_nonlinearFunctional_lt`: (5.83) for any state with `E₄ ≤ E ≤ E_*` and
  `ξ_xx(0) = η_xy(0)` (all such states); `abs_nonlinearFunctional_lt_of_scalar` is the form from
  the three scalar bounds.
* `FrozenProfile.Spec.xxDerivAtOrigin_residual_xi`: `∂_xx F̄₃(0) = ∂_xy F̄₂(0)` (all profiles with
  `P.Spec`).
* `FrozenProfile.Spec.abs_nonlinearFunctional_perturbation_lt`: (5.83) for the perturbation of a
  solution with `C³` vorticity and `C⁴` temperature slices (all such solutions).

## Relations

The scalar components of the energy are read with `abs_scalarFunctional_le`
(`Stability/NonlinearSupBounds.lean`). The jets of the residual are the limits
`FrozenProfile.Spec.tendsto_mixedDeriv_residual_eta` and
`FrozenProfile.Spec.tendsto_xxDeriv_residual_xi` (`FiniteRank/ProfileJets.lean`), and
`ξ_xx(0) = η_xy(0)` for the perturbation is `FrozenProfile.Spec.xxDerivAtOrigin_perturbation_xi`
(`FiniteRank/JetEvolution.lean`). The inequalities for the sharp bound are the fields
`nonlinearMode_omega`, `nonlinearMode_theta` and `nonlinearMode_xi` of `ScalarInequalities`
(`Interfaces/Certificates.lean`). Each statement with `γ_k` is a corollary of
`abs_nonlinearFunctional_le_of_scalar` and `ScalarCertificates.nonlinearModeProduct_lt`.

`Stability/FiniteRankStability.lean` and `Stability/SplitNonlinearBounds.lean` use
`FrozenProfile.Spec.abs_nonlinearFunctional_perturbation_lt` for the coefficient bounds of a
split. For 3D Euler, `EulerBlowup/Boundary/Stability/FiniteRankBounds.lean` and
`EulerBlowup/Boundary/Stability/NonlinearStability.lean` use the sharp bound.

## What stays open

The three inequalities between the sharp bound and `γ_k E_*` are hypotheses (fields of the scalar
inequalities, `NumericalBounds.scalar` in the bundle). The jets of the residual are not computed.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (4.17)-(4.18), (5.83).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter
open scoped ENNReal Topology

set_option linter.missingDocs true

/-! ### The nonlinear modes, Part I (5.83) -/

/-- The sharp bound `μ_k μ₆ E_*² + |∂²F̄_k(0)|` of the coefficients of the nonlinear modes in
(5.83), `μ_k = μ₈, μ₇, μ₇` (`scalarScale 5, 4, 4`) and the jets `∂_xy F̄₁(0)`, `∂_xy F̄₂(0)`,
`∂_xx F̄₃(0)` of the residual; the scalar inequalities compare it with `γ_k E_*`. -/
def FrozenProfile.nonlinearModeProduct (P : FrozenProfile) (k : Fin 3) : ℝ :=
  ![scalarScale 5, scalarScale 4, scalarScale 4] k * scalarScale 2 * (energyThreshold : ℝ) ^ 2 +
    |![mixedDerivAtOrigin P.residual.omega, mixedDerivAtOrigin P.residual.eta,
      xxDerivAtOrigin P.residual.xi] k|

/-- The scalar inequalities put the sharp product bound below `γ_k E_*`. With
`abs_nonlinearFunctional_le_of_scalar` this is the bound (5.83). Proof: the three fields
`nonlinearMode_omega`, `nonlinearMode_theta` and `nonlinearMode_xi`. -/
theorem ScalarCertificates.nonlinearModeProduct_lt {P : FrozenProfile} {rate damp : ℝ}
    {b : ScalarBudget} (hcert : ScalarCertificates P rate damp b) (k : Fin 3) :
    P.nonlinearModeProduct k < b.nonlinearMode k * energyThreshold := by
  fin_cases k
  · exact hcert.nonlinearMode_omega
  · exact hcert.nonlinearMode_theta
  · exact hcert.nonlinearMode_xi

/-- **The nonlinear-mode bound (5.83)** from the scalar bounds `|c_ω(ω)| ≤ μ₆ E`,
`|η_xy(0)| ≤ μ₇ E`, `|ω_xy(0)| ≤ μ₈ E` with `E ≤ E_*` (components of `E₄`, and of `E_{4,m}` for
3D Euler): the coefficients
`a_{nl}(W) = (c_ω ω_xy(0) + ∂_xy F̄₁(0), c_ω η_xy(0) + ∂_xy F̄₂(0), c_ω ξ_xx(0) + ∂_xx F̄₃(0))` of
the nonlinear modes are at most the sharp products `μ_k μ₆ E_*² + |∂²F̄_k(0)|`
(`FrozenProfile.nonlinearModeProduct`), from `|c_ω(ω) ω_xy(0)| ≤ μ₆ E · μ₈ E ≤ μ₆ μ₈ E_*²`. The
third coefficient needs `ξ_xx(0) = η_xy(0)` (for `W = (ω, θ_x, θ_y)`), which `PerturbationState`
does not record. The bootstrap of 3D Euler uses this form with its own energy. Proof: the
product of the two scalar bounds and the triangle inequality with the jet of the residual. -/
theorem abs_nonlinearFunctional_le_of_scalar {P : FrozenProfile} {W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hEs : E ≤ energyThreshold)
    (h2 : |strainAtOrigin W.omega| ≤ scalarScale 2 * E)
    (h4 : |mixedDerivAtOrigin W.eta| ≤ scalarScale 4 * E)
    (h5 : |mixedDerivAtOrigin W.omega| ≤ scalarScale 5 * E)
    (hξ : xxDerivAtOrigin W.xi = mixedDerivAtOrigin W.eta) (k : Fin 3) :
    |P.nonlinearFunctional W k| ≤ P.nonlinearModeProduct k := by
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
  · change |strainAtOrigin W.omega * xxDerivAtOrigin W.xi +
      xxDerivAtOrigin P.residual.xi| ≤ P.nonlinearModeProduct 2
    rw [hξ]
    have := prod hμ₄ h4
    calc _ ≤ |strainAtOrigin W.omega * mixedDerivAtOrigin W.eta| +
          |xxDerivAtOrigin P.residual.xi| := abs_add_le _ _
      _ ≤ _ := by simp only [FrozenProfile.nonlinearModeProduct]; simpa using this

/-- **The nonlinear-mode bound (5.83) with the coefficients `γ_k`**: under the hypotheses of
`abs_nonlinearFunctional_le_of_scalar`, `|a_nl,k(W)| < γ_k E_*` with the coefficients `γ_k` of the
scalar budget. -/
theorem abs_nonlinearFunctional_lt_of_scalar {P : FrozenProfile} {rate damp : ℝ}
    {b : ScalarBudget} (hcert : ScalarCertificates P rate damp b) {W : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hEs : E ≤ energyThreshold)
    (h2 : |strainAtOrigin W.omega| ≤ scalarScale 2 * E)
    (h4 : |mixedDerivAtOrigin W.eta| ≤ scalarScale 4 * E)
    (h5 : |mixedDerivAtOrigin W.omega| ≤ scalarScale 5 * E)
    (hξ : xxDerivAtOrigin W.xi = mixedDerivAtOrigin W.eta) (k : Fin 3) :
    |P.nonlinearFunctional W k| < b.nonlinearMode k * energyThreshold :=
  (abs_nonlinearFunctional_le_of_scalar hE0 hEs h2 h4 h5 hξ k).trans_lt
    (hcert.nonlinearModeProduct_lt k)

/-- **The nonlinear-mode bound (5.83) under the bootstrap `E₄ ≤ E ≤ E_*`**: the scalar components
`|c_ω(ω)| ≤ μ₆ E`, `|η_xy(0)| ≤ μ₇ E`, `|ω_xy(0)| ≤ μ₈ E` of `E₄` give
`|a_{nl,k}(W)| < γ_k E_*` (`abs_nonlinearFunctional_lt_of_scalar`). -/
theorem abs_nonlinearFunctional_lt {P : FrozenProfile} {rate damp : ℝ} {b : ScalarBudget}
    (hcert : ScalarCertificates P rate damp b) {W₁ W : PerturbationState} {E : ℝ} (hE0 : 0 ≤ E)
    (hEs : E ≤ energyThreshold) (hE : energy₄ W₁ W ≤ ENNReal.ofReal E)
    (hξ : xxDerivAtOrigin W.xi = mixedDerivAtOrigin W.eta) (k : Fin 3) :
    |P.nonlinearFunctional W k| < b.nonlinearMode k * energyThreshold := by
  have h2 := abs_scalarFunctional_le hE0 hE 2
  have h4 := abs_scalarFunctional_le hE0 hE 4
  have h5 := abs_scalarFunctional_le hE0 hE 5
  simp only [scalarFunctional, Matrix.cons_val] at h2 h4 h5
  exact abs_nonlinearFunctional_lt_of_scalar hcert hE0 hEs h2 h4 h5 hξ k

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- `∂_xx F̄₃(0) = ∂_xy F̄₂(0)` for the frozen profile: both residual jets have the limit
`(2 c̄_ω - 2 c̄_l - ū_x(0)) θ̄_xyx(0) - 2 ω̄_x(0) θ̄_xx(0)` (`tendsto_mixedDeriv_residual_eta`,
`tendsto_xxDeriv_residual_xi`). -/
theorem xxDerivAtOrigin_residual_xi :
    xxDerivAtOrigin P.residual.xi = mixedDerivAtOrigin P.residual.eta := by
  have hne : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, Boussinesq.closure_upperHalfPlane]
    simp
  unfold xxDerivAtOrigin mixedDerivAtOrigin originLimit
  rw [hP.tendsto_xxDeriv_residual_xi.limUnder_eq, hP.tendsto_mixedDeriv_residual_eta.limUnder_eq]

/-- **(5.83) for the perturbation**: for a solution whose vorticity and temperature slices at time
`s` are `C³` and `C⁴`, and an energy component `W₁` with `E₄(W₁, W(s)) ≤ E ≤ E_*`, the
coefficients of the nonlinear modes of the perturbation `W(s)` satisfy `|a_nl,k(W(s))| < γ_k E_*`
with the coefficients of the scalar budget. This is the part of the coefficient bounds (5.88) for
the nonlinear modes. Proof: `abs_nonlinearFunctional_lt`, with `ξ_xx(0) = η_xy(0)` for the
perturbation from the regularity of the slices. -/
theorem abs_nonlinearFunctional_perturbation_lt {rate damp : ℝ} {b : ScalarBudget}
    (hcert : ScalarCertificates P rate damp b) {sol : VorticityStreamFields} {s : ℝ}
    (hωs : ContDiff ℝ 3 fun y ↦ sol.vorticity y s)
    (hθs : ContDiff ℝ 4 fun y ↦ sol.temperature y s) {W₁ : PerturbationState} {E : ℝ}
    (hE0 : 0 ≤ E) (hEs : E ≤ energyThreshold)
    (hE : energy₄ W₁ (perturbation P sol s) ≤ ENNReal.ofReal E) (k : Fin 3) :
    |P.nonlinearFunctional (perturbation P sol s) k| < b.nonlinearMode k * energyThreshold :=
  abs_nonlinearFunctional_lt hcert hE0 hEs hE (hP.xxDerivAtOrigin_perturbation_xi hωs hθs) k

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
