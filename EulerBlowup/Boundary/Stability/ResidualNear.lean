/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.ResidualNearTemperature
public import EulerBlowup.Boundary.Stability.ResidualNearRanges
public import EulerBlowup.Boundary.Stability.ResidualFarTerms
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The jet-corrected lower order part of the residual near the origin

## Motivation

Near the origin the weights of the energy are singular, and the lower order part of the
residual difference vanishes there only after its jets are removed. Is the corrected part
small in every norm `Xᵢ` near the origin, with a constant that is the size of the expansion of
the profile velocity? (step 4 of the Euler outline, the comparison of Part I, Section 6.4.5;
question `bb-euler`)

## The idea

Near the origin the jet-corrected lower order part `R' = F̄_R - Σₖ jₖ F̄_{χ,k}` of the residual
difference (`residualLowerCorrected`) is, with the strain difference `d = u_x(Ψ)(0) - c_ω(ω̄)` and
the profile velocity difference without its strain part `δũ = u(Ψ) - ∇^⊥ψ̄ - d (x₀, -x₁)`
(`correctedVelocityDifference`), a sum of products (`residualLowerCorrected_omega_near`,
`residualLowerCorrected_eta_near`, `residualLowerCorrected_xi_near`):

* `R'_ω = d (ω̄ - x₀ ∂ₓω̄ + x₁ (∂ᵧω̄ - ω̄_xy(0) x₀) - ω̄_xy(0) (F̄_{χ,1} - x₀x₁))
  - δũ₀ ∂ₓω̄ - δũ₁ ∂ᵧω̄` plus the wall terms `(r⁻⁴ - 1 - 4c x₁) ∂ₓθ̄ + 4c x₁ (∂ₓθ̄ - θ̄_xx(0) x₀)
  - 4c θ̄_xx(0) (F̄_{χ,1} - x₀x₁)`;
* `R'_η`, `R'_ξ`: `d` times the temperature brackets minus the jet range terms, minus
  `∂ₘδũ₀ ∂ₓθ̄ + δũ₀ ∂ₘ∂ₓθ̄ + ∂ₘδũ₁ ∂ᵧθ̄ + δũ₁ ∂ₘ∂ᵧθ̄`.

With the second-order expansion of the profile velocity `IsProfileVelocityExpansion P c Ψ A`
(`δũ₀`, `δũ₁`, `∂δũ₀`, `∂δũ₁` of orders `5/2`, `3/2`, `3/2`, `1/2`) every product has order at least
`5/2`, and the near part `ζ R'ᵢ`, `ζ = radialCutoff (1/2)`, vanishes for `|x| ≥ 1` and on the
vertical axis, so it is `C A`-bounded in `Xᵢ`
(`exists_isComponentBounded_residualNear_of_expansion`).

## Main results

* `exists_isComponentBounded_residualNear_of_expansion`: for `ν ≥ 2`, a scale `c > 0` with
  `2 c ν ≤ 1/512`, the stream `Ψ` of the truncated profile and `A ≥ |d|, c` with
  `IsProfileVelocityExpansion P c Ψ A`, the near part `ζ R'ᵢ` of every component is
  `C A`-bounded in `Xᵢ`, with `C` depending only on the profile (all profiles with `P.Spec`,
  all truncation cutoffs).
* `residualLowerCorrected_omega_near`, `residualLowerCorrected_eta_near`,
  `residualLowerCorrected_xi_near`: the three components of `R'` near the origin as sums of
  products, on `|x| < ν` (the same scope, `C²` streams).
* `temperatureResidualLower_eventuallyEq_near`: the temperature part of the lower order part
  near the origin; `truncatedProfile_eventuallyEq`: on `|x| < ν` the truncated profile is
  `(ω̄, m_ν + θ̄)`; `profileVorticityRate_sub_eq`: the rate difference is the strain difference.
* `correctedVelocityDifference_zero`, `correctedVelocityDifference_one`,
  `differentiableAt_correctedVelocityDifference`, `correctedVelocityDifference_zero_axis`: the
  two parts of `δũ` as functions, their differentiability, and `δũ₀ = 0` on the vertical axis
  for odd streams.

## Relations

The near bounds, their product rule and the passage to `Xᵢ` are `IsNearBound`,
`IsNearBound.mul` and `IsNearBound.isComponentBounded` (`NearBounds.lean`). The near bounds of
the profile factors are in `ResidualNearProfile.lean` and `ResidualNearTemperature.lean`, those
of the ranges of the nonlinear modes in `ResidualNearRanges.lean`. The lower order part is
defined in `ResidualComparison.lean`.

`exists_residualComparison` (`ResidualEstimate.lean`) applies the result with the expansion
`exists_isProfileVelocityExpansion`. `FiniteRankLocalNear.lean`, `FiniteRankLocalFar.lean` and
`FiniteRankNonlocalNear.lean` use the identities of `δũ`, of the rate and of the truncated
profile.

## What stays open

`IsProfileVelocityExpansion P c Ψ A` is a hypothesis here; `ProfileVelocityExpansion.lean`
proves it at the comparison times. The constant `C` is not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, (6.81), (6.87), Section 6.4.5.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_congr_nhds)

open PDE (partialDeriv_add partialDeriv_const partialDeriv_coord partialDeriv_mul partialDeriv_sub)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The jet-corrected lower order part near the origin -/

section NearIdentities

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- The horizontal part of `δũ` as a function. -/
theorem correctedVelocityDifference_zero (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) :
    correctedVelocityDifference P c Ψ 0 = fun x ↦ rescaledVelocity c Ψ x 0 -
      planarStreamVelocity P.streamFunction x 0 -
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * x 0 := by
  funext x; simp [correctedVelocityDifference]

/-- The vertical part of `δũ` as a function. -/
theorem correctedVelocityDifference_one (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) :
    correctedVelocityDifference P c Ψ 1 = fun x ↦ rescaledVelocity c Ψ x 1 -
      planarStreamVelocity P.streamFunction x 1 +
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * x 1 := by
  funext x; simp [correctedVelocityDifference]

/-- `δũ` is differentiable on the open upper half-plane where `r ≠ 0`, for a `C²` stream. -/
theorem differentiableAt_correctedVelocityDifference (hP : P.Spec) {c : ℝ} {Ψ : ℝ^2 → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hr : radius c x ≠ 0)
    (j : Fin 2) : DifferentiableAt ℝ (correctedVelocityDifference P c Ψ j) x := by
  have hu := differentiableAt_rescaledVelocity_apply hΨ hr j
  have hv := (hP.contDiffAt_velocity_apply hx j).differentiableAt (by norm_num)
  have c0 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 0) x :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have c1 : DifferentiableAt ℝ (fun y : ℝ^2 ↦ y 1) x :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  fin_cases j
  · rw [show ((⟨0, by norm_num⟩ : Fin 2)) = 0 from rfl, correctedVelocityDifference_zero]
    exact (hu.sub hv).sub (c0.const_mul _)
  · rw [show ((⟨1, by norm_num⟩ : Fin 2)) = 1 from rfl, correctedVelocityDifference_one]
    exact (hu.sub hv).add (c1.const_mul _)

/-- `δũ₀` vanishes on the vertical axis for odd streams. -/
theorem correctedVelocityDifference_zero_axis (hP : P.Spec) {c : ℝ} {Ψ : ℝ^2 → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (hodd : IsTangentiallyOdd Ψ) {x : ℝ^2} (hx0 : x 0 = 0)
    (hx1 : 0 < x 1) : correctedVelocityDifference P c Ψ 0 x = 0 := by
  have hdΨ : DifferentiableAt ℝ Ψ x := (hΨ.differentiable (by norm_num)) x
  have hψ : DifferentiableAt ℝ P.streamFunction x :=
    (hP.contDiffAt_streamFunction hx1).differentiableAt (by norm_num)
  rw [correctedVelocityDifference_zero]
  simp only [rescaledVelocity, planarStreamVelocity, Matrix.cons_val_zero, PiLp.toLp_apply]
  rw [IsTangentiallyOdd.partialDeriv_one_eq_zero hodd hx0 hx1.le hdΨ,
    IsTangentiallyOdd.apply_eq_zero hodd hx0 hx1.le,
    IsTangentiallyOdd.partialDeriv_one_eq_zero hP.stream.odd hx0 hx1.le hψ, hx0]
  ring

/-- On the disc `|x| < ν` the truncated profile is the profile up to the constant `m_ν`, near
every point: `ω̄₀ = ω̄` and `θ̄₀ = m_ν + θ̄` there. -/
theorem truncatedProfile_eventuallyEq (hχ : IsTruncationCutoff χ) {ν : ℝ} (hν : 0 < ν)
    {y : ℝ^2} (hy : ‖y‖ < ν) :
    (truncatedProfile P χ ν).1 =ᶠ[𝓝 y] P.vorticity ∧
      (truncatedProfile P χ ν).2 =ᶠ[𝓝 y] fun z ↦ truncationLevel P ν + P.temperature z := by
  have hU : Metric.ball (0 : ℝ^2) ν ∈ 𝓝 y := Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)
  exact ⟨Filter.eventuallyEq_of_mem hU fun z hz ↦
      truncatedProfile_fst_eq hχ hν (mem_ball_zero_iff.1 hz).le,
    Filter.eventuallyEq_of_mem hU fun z hz ↦
      truncatedProfile_snd_eq hχ hν (mem_ball_zero_iff.1 hz).le⟩

/-- The rate difference is the strain difference. -/
theorem profileVorticityRate_sub_eq (hP : P.Spec) (c : ℝ) (Ψ : ℝ^2 → ℝ) :
    profileVorticityRate P c Ψ - P.vorticityRate =
      rescaledStrain c Ψ - strainAtOrigin P.vorticity := by
  rw [profileVorticityRate, FrozenProfile.vorticityRate, hP.strain_eq]; ring

/-- **The vorticity component of the jet-corrected lower order part near the origin**: with
`d = u_x(Ψ)(0) - c_ω(ω̄)`, `L₀ = ω̄_xy(0)` and `F₀ = F̄_{χ,1} - x₀x₁`,
`R'_ω = d (ω̄ - x₀ ∂ₓω̄ + x₁ (∂ᵧω̄ - L₀ x₀) - L₀ F₀) - δũ₀ ∂ₓω̄ - δũ₁ ∂ᵧω̄ +
  ((r⁻⁴ - 1 - 4c x₁) ∂ₓθ̄ + 4c x₁ (∂ₓθ̄ - θ̄_xx(0) x₀) - 4c θ̄_xx(0) F₀)` on `|x| < ν`. -/
theorem residualLowerCorrected_omega_near (hP : P.Spec) (hχ : IsTruncationCutoff χ) {ν c : ℝ}
    {Ψ : ℝ^2 → ℝ} (hν : 0 < ν) {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < ν) :
    (residualLowerCorrected P χ ν c Ψ).component 0 y =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          ((P.vorticity y - y 0 * (∂[0] P.vorticity) y) +
            y 1 * ((∂[1] P.vorticity) y - y 0 * mixedDerivAtOrigin P.vorticity) -
            mixedDerivAtOrigin P.vorticity * ((nonlinearRange 0).component 0 y - y 0 * y 1)) -
        correctedVelocityDifference P c Ψ 0 y * (∂[0] P.vorticity) y -
        correctedVelocityDifference P c Ψ 1 y * (∂[1] P.vorticity) y +
        ((1 / radius c y ^ 4 - 1 - 4 * c * y 1) * (∂[0] P.temperature) y +
          4 * c * (y 1 * ((∂[0] P.temperature) y - y 0 * xxDerivAtOrigin P.temperature)) -
          4 * c * xxDerivAtOrigin P.temperature *
            ((nonlinearRange 0).component 0 y - y 0 * y 1)) := by
  obtain ⟨h1, h2⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν hy
  have hθ : DifferentiableAt ℝ P.temperature y :=
    ((hP.contDiffOn_upperHalfPlane.2).contDiffAt
      (isOpen_upperHalfPlane.mem_nhds hy1)).differentiableAt (by norm_num)
  have e0 : (∂[0] (truncatedProfile P χ ν).1) y = (∂[0] P.vorticity) y :=
    partialDeriv_congr_nhds 0 h1
  have e1 : (∂[1] (truncatedProfile P χ ν).1) y = (∂[1] P.vorticity) y :=
    partialDeriv_congr_nhds 1 h1
  have e2 : (∂[0] (truncatedProfile P χ ν).2) y = (∂[0] P.temperature) y := by
    rw [partialDeriv_congr_nhds 0 h2, partialDeriv_add (differentiableAt_const _) hθ,
      partialDeriv_const, zero_add]
  have e3 : (truncatedProfile P χ ν).1 y = P.vorticity y := h1.self_of_nhds
  have hd0 := congrFun (correctedVelocityDifference_zero P c Ψ) y
  have hd1 := congrFun (correctedVelocityDifference_one P c Ψ) y
  rw [residualLowerCorrected_omega_eq, e0, e1, e2, e3, profileVorticityRate_sub_eq hP]
  simp only [residualDifferenceJet, ite_true]
  change _ = _ * ((P.vorticity y - y 0 * (∂[0] P.vorticity) y) + _ -
    mixedDerivAtOrigin P.state.omega * _) - _ - _ + _
  rw [hd0, hd1]
  simp only [FrozenProfile.state, PerturbationState.ofScalars, PerturbationState.originJet,
    Matrix.cons_val_zero]
  ring

/-- **The temperature part of the lower order part near the origin**: on `|x| < ν` in the open
upper half-plane, near every point,
`Θ_R = d (2 (m_ν + θ̄) - x₀ ∂ₓθ̄ + x₁ ∂ᵧθ̄) - (δũ₀ ∂ₓθ̄ + δũ₁ ∂ᵧθ̄)`. -/
theorem temperatureResidualLower_eventuallyEq_near (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    {ν c : ℝ} {Ψ : ℝ^2 → ℝ} (hν : 0 < ν) {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < ν) :
    temperatureResidualLower P χ ν c Ψ =ᶠ[𝓝 y] fun z ↦
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (2 * (truncationLevel P ν + P.temperature z) - z 0 * (∂[0] P.temperature) z +
            z 1 * (∂[1] P.temperature) z) -
        (correctedVelocityDifference P c Ψ 0 z * (∂[0] P.temperature) z +
          correctedVelocityDifference P c Ψ 1 z * (∂[1] P.temperature) z) := by
  set U : Set (ℝ^2) := upperHalfPlane ∩ Metric.ball 0 ν with hU
  have hUo : IsOpen U := isOpen_upperHalfPlane.inter Metric.isOpen_ball
  have hyU : y ∈ U := ⟨hy1, mem_ball_zero_iff.2 hy⟩
  refine Filter.eventuallyEq_of_mem (hUo.mem_nhds hyU) fun z hz ↦ ?_
  obtain ⟨-, h2⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν (mem_ball_zero_iff.1 hz.2)
  have hθ : DifferentiableAt ℝ P.temperature z :=
    ((hP.contDiffOn_upperHalfPlane.2).contDiffAt
      (isOpen_upperHalfPlane.mem_nhds hz.1)).differentiableAt (by norm_num)
  have e : ∀ i : Fin 2, (∂[i] (truncatedProfile P χ ν).2) z = (∂[i] P.temperature) z := fun i ↦ by
    rw [partialDeriv_congr_nhds i h2, partialDeriv_add (differentiableAt_const _) hθ,
      partialDeriv_const, zero_add]
  have hd0 := congrFun (correctedVelocityDifference_zero P c Ψ) z
  have hd1 := congrFun (correctedVelocityDifference_one P c Ψ) z
  simp only [temperatureResidualLower, advectiveDerivative_eq_sum_mul_partialDeriv,
    Fin.sum_univ_two, PiLp.sub_apply, e 0, e 1, h2.self_of_nhds, profileVorticityRate_sub_eq hP,
    hd0, hd1]
  ring

/-- **The `η` component of the jet-corrected lower order part near the origin**, with
`L = θ̄_xxy(0)`: `R'_η = d (∂ₓθ̄ - x₀ ∂ₓ∂ₓθ̄ + x₁ ∂ₓ∂ᵧθ̄ - L x₀x₁) - d L (F̄_{χ,2} - x₀x₁) -
(∂ₓδũ₀ ∂ₓθ̄ + δũ₀ ∂ₓ∂ₓθ̄ + ∂ₓδũ₁ ∂ᵧθ̄ + δũ₁ ∂ₓ∂ᵧθ̄)` on `|x| < ν`, `r ≠ 0`. -/
theorem residualLowerCorrected_eta_near (hP : P.Spec) (hχ : IsTruncationCutoff χ) {ν c : ℝ}
    {Ψ : ℝ^2 → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hν : 0 < ν) {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < ν)
    (hr : radius c y ≠ 0) :
    (residualLowerCorrected P χ ν c Ψ).component 1 y =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          ((∂[0] P.temperature) y - y 0 * (∂[0] (∂[0] P.temperature)) y +
            y 1 * (∂[0] (∂[1] P.temperature)) y - y 0 * (y 1 * mixedDerivAtOrigin P.state.eta)) -
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * mixedDerivAtOrigin P.state.eta *
          ((nonlinearRange 1).component 1 y - y 0 * y 1) -
        ((∂[0] (correctedVelocityDifference P c Ψ 0)) y * (∂[0] P.temperature) y +
          correctedVelocityDifference P c Ψ 0 y * (∂[0] (∂[0] P.temperature)) y +
          (∂[0] (correctedVelocityDifference P c Ψ 1)) y * (∂[1] P.temperature) y +
          correctedVelocityDifference P c Ψ 1 y * (∂[0] (∂[1] P.temperature)) y) := by
  have hyH : y ∈ upperHalfPlane := hy1
  have hdu0 := differentiableAt_correctedVelocityDifference hP hΨ hyH hr 0
  have hdu1 := differentiableAt_correctedVelocityDifference hP hΨ hyH hr 1
  have dθ : DifferentiableAt ℝ P.temperature y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [] (by simp)).2
  have dθ0 : DifferentiableAt ℝ (∂[0] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [0] (by simp)).2
  have dθ1 : DifferentiableAt ℝ (∂[1] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [1] (by simp)).2
  have c0 : DifferentiableAt ℝ (fun z : ℝ^2 ↦ z 0) y :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have c1 : DifferentiableAt ℝ (fun z : ℝ^2 ↦ z 1) y :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have e1 : (residualLowerCorrected P χ ν c Ψ).component 1 y =
      (∂[0] (temperatureResidualLower P χ ν c Ψ)) y -
        residualDifferenceJet P c Ψ 1 * (nonlinearRange 1).component 1 y := by
    rw [residualLowerCorrected, PerturbationState.sub_component, Pi.sub_apply,
      sum_smul_nonlinearRange_component]
    rfl
  rw [e1, partialDeriv_congr_nhds 0 (temperatureResidualLower_eventuallyEq_near hP hχ hν hy1 hy)]
  simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
    partialDeriv_coord, partialDeriv_const]
  simp [residualDifferenceJet, PerturbationState.originJet]
  ring

/-- **The `ξ` component of the jet-corrected lower order part near the origin**, with
`L = θ̄_xxy(0)`: `R'_ξ = d (3 ∂ᵧθ̄ - x₀ ∂ᵧ∂ₓθ̄ + x₁ ∂ᵧ∂ᵧθ̄ - (L/2) x₀²) - d L (F̄_{χ,3} - x₀²/2) -
(∂ᵧδũ₀ ∂ₓθ̄ + δũ₀ ∂ᵧ∂ₓθ̄ + ∂ᵧδũ₁ ∂ᵧθ̄ + δũ₁ ∂ᵧ∂ᵧθ̄)` on `|x| < ν`, `r ≠ 0`. -/
theorem residualLowerCorrected_xi_near (hP : P.Spec) (hχ : IsTruncationCutoff χ) {ν c : ℝ}
    {Ψ : ℝ^2 → ℝ} (hΨ : ContDiff ℝ 2 Ψ) (hν : 0 < ν) {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < ν)
    (hr : radius c y ≠ 0) :
    (residualLowerCorrected P χ ν c Ψ).component 2 y =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) *
          (3 * (∂[1] P.temperature) y - y 0 * (∂[1] (∂[0] P.temperature)) y +
            y 1 * (∂[1] (∂[1] P.temperature)) y -
            y 0 * (y 0 * (mixedDerivAtOrigin P.state.eta / 2))) -
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * mixedDerivAtOrigin P.state.eta *
          ((nonlinearRange 2).component 2 y - y 0 * y 0 / 2) -
        ((∂[1] (correctedVelocityDifference P c Ψ 0)) y * (∂[0] P.temperature) y +
          correctedVelocityDifference P c Ψ 0 y * (∂[1] (∂[0] P.temperature)) y +
          (∂[1] (correctedVelocityDifference P c Ψ 1)) y * (∂[1] P.temperature) y +
          correctedVelocityDifference P c Ψ 1 y * (∂[1] (∂[1] P.temperature)) y) := by
  have hyH : y ∈ upperHalfPlane := hy1
  have hdu0 := differentiableAt_correctedVelocityDifference hP hΨ hyH hr 0
  have hdu1 := differentiableAt_correctedVelocityDifference hP hΨ hyH hr 1
  have dθ : DifferentiableAt ℝ P.temperature y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [] (by simp)).2
  have dθ0 : DifferentiableAt ℝ (∂[0] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [0] (by simp)).2
  have dθ1 : DifferentiableAt ℝ (∂[1] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [1] (by simp)).2
  have c0 : DifferentiableAt ℝ (fun z : ℝ^2 ↦ z 0) y :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have c1 : DifferentiableAt ℝ (fun z : ℝ^2 ↦ z 1) y :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have e1 : (residualLowerCorrected P χ ν c Ψ).component 2 y =
      (∂[1] (temperatureResidualLower P χ ν c Ψ)) y -
        residualDifferenceJet P c Ψ 2 * (nonlinearRange 2).component 2 y := by
    rw [residualLowerCorrected, PerturbationState.sub_component, Pi.sub_apply,
      sum_smul_nonlinearRange_component]
    rfl
  have hj : residualDifferenceJet P c Ψ 2 =
      (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * mixedDerivAtOrigin P.state.eta := by
    simp only [residualDifferenceJet]
    rw [show P.state.originJet 2 = xxDerivAtOrigin P.state.xi from rfl,
      hP.xxDerivAtOrigin_state_xi]
    simp
  rw [e1, hj,
    partialDeriv_congr_nhds 1 (temperatureResidualLower_eventuallyEq_near hP hχ hν hy1 hy)]
  simp (disch := fun_prop) only [partialDeriv_sub, partialDeriv_add, partialDeriv_mul,
    partialDeriv_coord, partialDeriv_const]
  simp
  ring

end NearIdentities

/-! ### The near part of the residual comparison -/

section NearPart

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-- **The near part of the residual comparison, from the profile velocity expansion**: for
`ν ≥ 2`, a scale `c > 0` with `2 c ν ≤ 1/512`, the stream `Ψ` of the truncated profile, and
`A ≥ |d|, c` with the second-order expansion `IsProfileVelocityExpansion P c Ψ A`, the near part
`ζ R'ᵢ`, `ζ = radialCutoff (1/2)`, of every component of the jet-corrected lower order part is
`C A`-bounded in `Xᵢ`, with `C` depending only on the profile. This is the near half of the
residual comparison. Proof: by the three identities near the origin every term is a product of
factors with near bounds whose orders add up to at least `5/2`; the product vanishes for
`|x| ≥ 1` and on the vertical axis, so `IsNearBound.isComponentBounded` applies. -/
theorem exists_isComponentBounded_residualNear_of_expansion (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ C ν₀, 0 ≤ C ∧ 2 ≤ ν₀ ∧ ∀ ⦃ν c A : ℝ⦄ ⦃Ψ : ℝ^2 → ℝ⦄, ν₀ ≤ ν → 0 < c →
      c * (2 * ν) ≤ 1 / 512 → IsRescaledStream c (truncatedProfile P χ ν).1 Ψ →
      |rescaledStrain c Ψ - strainAtOrigin P.vorticity| ≤ A → c ≤ A →
      IsProfileVelocityExpansion P c Ψ A → ∀ i,
        IsComponentBounded ν i (fun x ↦ SobolevSpace.Approximation.radialCutoff (1 / 2) x *
          (residualLowerCorrected P χ ν c Ψ).component i x) (C * A) := by
  obtain ⟨Cf, hCf, fωx, fωy, fθx, fθxx, fθy, fθxy, fθyx, fθyy⟩ := hP.exists_isNearBound_factors
  obtain ⟨Cv, hCv, bg1, bh⟩ := hP.exists_isNearBound_vorticityBrackets
  obtain ⟨Ct, hCt, bη, bξ, bW3⟩ := hP.exists_isNearBound_temperatureBrackets
  obtain ⟨Cr, hCr, bF0, bF1, bF2⟩ := exists_isNearBound_nonlinearRange_sub
  obtain ⟨Cζ, hζ⟩ := exists_isNearBound_radialCutoff
  obtain ⟨Cn, -, hn⟩ := exists_hasPointBounds_nonlinearRange
  set L₀ := mixedDerivAtOrigin P.vorticity with hL₀
  set L₁ := mixedDerivAtOrigin P.state.eta with hL₁
  set L₂ := xxDerivAtOrigin P.temperature with hL₂
  set Kω := Cv + 9 * 1 * Cv + |L₀| * Cr + 9 * Cf + 9 * Cf + 9 * 1280 * Cf + 36 * Ct +
    4 * |L₂| * Cr with hKω
  set Kη := Ct + |L₁| * Cr + 36 * Cf with hKη
  set Kξ := Ct + |L₁| * Cr + 54 * Cf with hKξ
  set G := holderGapBound 0 + holderGapBound 1 + holderGapBound 2 with hG
  have hζ0 := hζ.nonneg
  have hG0 : 0 ≤ G := by
    have := holderGapBound_nonneg 0; have := holderGapBound_nonneg 1
    have := holderGapBound_nonneg 2; linarith
  have p0 := mul_nonneg (abs_nonneg L₀) hCr
  have p1 := mul_nonneg (abs_nonneg L₁) hCr
  have p2 := mul_nonneg (abs_nonneg L₂) hCr
  have hKω0 : 0 ≤ Kω := by linarith
  have hKη0 : 0 ≤ Kη := by linarith
  have hKξ0 : 0 ≤ Kξ := by linarith
  refine ⟨(12 + 7000 * G) * (9 * Cζ * (Kω + Kη + Kξ)), 2,
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)), le_rfl,
    fun ν c A Ψ hν hc hcν hΨ hd hcA hE i ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hc1 : c ≤ 1 / 3 := by nlinarith
  have hA : 0 ≤ A := by linarith
  have hc2 : c ^ 2 ≤ A := by nlinarith
  have hΨ2 := hΨ.contDiff
  set d := rescaledStrain c Ψ - strainAtOrigin P.vorticity with hddef
  have hnear : ∀ y : ℝ^2, ‖y‖ ≤ 3 / 2 → ‖y‖ < ν := fun y hy ↦ by linarith
  have hr : ∀ y : ℝ^2, ‖y‖ ≤ 3 / 2 → radius c y ≠ 0 := fun y hy ↦ by
    have h1 := (le_abs_self (y 1)).trans ((abs_apply_le_norm y 1).trans hy)
    unfold radius
    nlinarith
  have cc1 := isNearBound_coord 1
  -- the three components of `R'` near the origin
  have hR : ∀ j : Fin 3, ∃ K, 0 ≤ K ∧ K ≤ Kω + Kη + Kξ ∧
      IsNearBound (5 / 2) (K * A) ((residualLowerCorrected P χ ν c Ψ).component j) := by
    intro j
    fin_cases j
    · -- the vorticity component
      have B := ((bg1.add (cc1.mul_of_order_le (r := 5 / 2) bh (by norm_num) (by norm_num)
        (by norm_num))).sub
        (bF0.const_mul L₀)).const_mul d
      have t4 := hE.horizontal.mul_of_order_le (r := 5 / 2) fωx (by norm_num) (by norm_num)
        (by norm_num)
      have t5 := hE.vertical.mul_of_order_le (r := 5 / 2) fωy (by norm_num) (by norm_num)
        (by norm_num)
      have t6 := (isNearBound_wallFactor hc hc1).mul_of_order_le (r := 5 / 2) fθx (by norm_num)
        (by norm_num)
        (by norm_num)
      have t7 := (cc1.mul_of_order_le (r := 5 / 2) bW3 (by norm_num) (by norm_num)
        (by norm_num)).const_mul (4 * c)
      have t8 := bF0.const_mul (4 * c * L₂)
      have hall := (((B.sub t4).sub t5).add ((t6.add t7).sub t8)).congr_near
        (g := (residualLowerCorrected P χ ν c Ψ).component 0) fun y _ hy1 hy ↦ by
          beta_reduce
          rw [residualLowerCorrected_omega_near hP hχ hν0 hy1 (hnear y hy)]
      refine ⟨Kω, hKω0, by linarith, hall.mono ?_⟩
      have e1 : |d| * (Cv + 9 * 1 * Cv + |L₀| * Cr) ≤ A * (Cv + 9 * 1 * Cv + |L₀| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      have e2 : 9 * (1280 * c ^ 2) * Cf ≤ 9 * 1280 * Cf * A := by nlinarith
      have e3 : |4 * c| * (9 * 1 * Ct) ≤ 36 * Ct * A := by
        rw [abs_of_pos (by positivity)]; nlinarith
      have e4 : |4 * c * L₂| * Cr ≤ 4 * |L₂| * Cr * A := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * c)]
        nlinarith [mul_le_mul_of_nonneg_right hcA p2]
      rw [hKω]
      linarith
    · -- the `η` component
      have B := (bη.sub (bF1.const_mul L₁)).const_mul d
      have u1 := (hE.horizontal_deriv 0).mul_of_order_le (r := 5 / 2) fθx (by norm_num)
        (by norm_num)
        (by norm_num)
      have u2 := hE.horizontal.mul_of_order_le (r := 5 / 2) fθxx (by norm_num) (by norm_num)
        (by norm_num)
      have u3 := (hE.vertical_deriv 0).mul_of_order_le (r := 5 / 2) fθy (by norm_num) (by norm_num)
        (by norm_num)
      have u4 := hE.vertical.mul_of_order_le (r := 5 / 2) fθxy (by norm_num) (by norm_num)
        (by norm_num)
      have hall := (B.sub (((u1.add u2).add u3).add u4)).congr_near
        (g := (residualLowerCorrected P χ ν c Ψ).component 1) fun y _ hy1 hy ↦ by
          beta_reduce
          rw [residualLowerCorrected_eta_near hP hχ hΨ2 hν0 hy1 (hnear y hy) (hr y hy)]
          ring
      refine ⟨Kη, hKη0, by linarith, hall.mono ?_⟩
      have e1 : |d| * (Ct + |L₁| * Cr) ≤ A * (Ct + |L₁| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      rw [hKη]
      linarith
    · -- the `ξ` component
      have B := (bξ.sub (bF2.const_mul L₁)).const_mul d
      have v1 := (hE.horizontal_deriv 1).mul_of_order_le (r := 5 / 2) fθx (by norm_num)
        (by norm_num)
        (by norm_num)
      have v2 := (hE.horizontal.mul_of_order_le fθyx (by norm_num) (by norm_num)
        (by norm_num : (5 / 2 : ℝ) + 1 / 2 + 1 / 2 = 7 / 2)).of_le_order (p := 5 / 2)
        (by norm_num)
      have v3 := (hE.vertical_deriv 1).mul_of_order_le (r := 5 / 2) fθy (by norm_num) (by norm_num)
        (by norm_num)
      have v4 := hE.vertical.mul_of_order_le (r := 5 / 2) fθyy (by norm_num) (by norm_num)
        (by norm_num)
      have hall := (B.sub (((v1.add v2).add v3).add v4)).congr_near
        (g := (residualLowerCorrected P χ ν c Ψ).component 2) fun y _ hy1 hy ↦ by
          beta_reduce
          rw [residualLowerCorrected_xi_near hP hχ hΨ2 hν0 hy1 (hnear y hy) (hr y hy)]
          ring
      refine ⟨Kξ, hKξ0, by linarith, hall.mono ?_⟩
      have e1 : |d| * (Ct + |L₁| * Cr) ≤ A * (Ct + |L₁| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      have e3 : (3 : ℝ) ^ ((7 / 2 : ℝ) - 5 / 2) = 3 := by norm_num
      rw [hKξ, e3]
      linarith
  -- the axis
  have hax : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ < 1 →
      (residualLowerCorrected P χ ν c Ψ).component i x = 0 := by
    intro x hx0 hx1 hx
    have hxν : ‖x‖ < ν := by linarith
    have zω : P.vorticity x = 0 := (hP.iteratedPartialDeriv_axis [] (by simp) hx0 hx1).1
      (by decide)
    have zωy : (∂[1] P.vorticity) x = 0 :=
      (hP.iteratedPartialDeriv_axis [1] (by simp) hx0 hx1).1 (by decide)
    have zθx : (∂[0] P.temperature) x = 0 :=
      (hP.iteratedPartialDeriv_axis [0] (by simp) hx0 hx1).2 (by decide)
    have zθ01 : (∂[0] (∂[1] P.temperature)) x = 0 :=
      (hP.iteratedPartialDeriv_axis [0, 1] (by simp) hx0 hx1).2 (by decide)
    have zθ10 : (∂[1] (∂[0] P.temperature)) x = 0 :=
      (hP.iteratedPartialDeriv_axis [1, 0] (by simp) hx0 hx1).2 (by decide)
    have zθy : (∂[1] P.temperature) x = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 1 (by norm_num) hx0 hx1
    have zθyy : (∂[1] (∂[1] P.temperature)) x = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) hx0 hx1
    have zu0 := correctedVelocityDifference_zero_axis (P := P) hP hΨ2 hΨ.odd (c := c) hx0 hx1
    have zF : ∀ k : Fin 3, (nonlinearRange k).component k x = 0 := fun k ↦ (hn k).2.2 x hx0
    fin_cases i
    · change (residualLowerCorrected P χ ν c Ψ).component 0 x = 0
      rw [residualLowerCorrected_omega_near hP hχ hν0 hx1 hxν]
      simp only [zω, zωy, zθx, zF 0, zu0, hx0]
      ring
    · change (residualLowerCorrected P χ ν c Ψ).component 1 x = 0
      rw [residualLowerCorrected_eta_near hP hχ hΨ2 hν0 hx1 hxν (hr x (by linarith))]
      simp only [zθx, zθ01, zθy, zF 1, zu0, hx0]
      ring
    · change (residualLowerCorrected P χ ν c Ψ).component 2 x = 0
      rw [residualLowerCorrected_xi_near hP hχ hΨ2 hν0 hx1 hxν (hr x (by linarith))]
      simp only [zθx, zθ10, zθy, zθyy, zF 2, zu0, hx0]
      ring
  obtain ⟨K, hK0, hKle, hRi⟩ := hR i
  have hZ := hζ.mul_of_order_le (r := 5 / 2) hRi (by norm_num) le_rfl (by norm_num)
  have h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → SobolevSpace.Approximation.radialCutoff (1 / 2) x *
      (residualLowerCorrected P χ ν c Ψ).component i x = 0 := fun x hx ↦ by
    rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num) (by linarith),
      zero_mul]
  have hc := hZ.isComponentBounded h0 (fun x hx0 hx1 ↦ by
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · exact h0 x h1
    · rw [hax x hx0 hx1 h1, mul_zero]) hν i
  refine hc.mono ?_
  have hGi : holderGapBound i ≤ G := by
    have h := Finset.single_le_sum (f := fun j : Fin 3 ↦ holderGapBound j)
      (fun j _ ↦ holderGapBound_nonneg j) (Finset.mem_univ i)
    rwa [Fin.sum_univ_three] at h
  have hGi0 := holderGapBound_nonneg i
  have k1 : 12 + 7000 * holderGapBound i ≤ 12 + 7000 * G := by linarith
  have h9 : 0 ≤ 9 * Cζ := by linarith
  have k2 : 9 * Cζ * (K * A) ≤ 9 * Cζ * ((Kω + Kη + Kξ) * A) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hKle hA) h9
  calc (12 + 7000 * holderGapBound i) * (9 * Cζ * (K * A))
      ≤ (12 + 7000 * G) * (9 * Cζ * ((Kω + Kη + Kξ) * A)) :=
        mul_le_mul k1 k2 (mul_nonneg h9 (mul_nonneg hK0 hA)) (by linarith)
    _ = (12 + 7000 * G) * (9 * Cζ * (Kω + Kη + Kξ)) * A := by ring
end NearPart

end Euler.BoundaryBlowup
