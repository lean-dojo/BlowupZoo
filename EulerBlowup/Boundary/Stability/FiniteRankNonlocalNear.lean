/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.FiniteRankNonlocalVelocity
public import EulerBlowup.Boundary.Stability.ResidualNear
import PDE.Analysis.InnerProductSpace.Euclidean.Coordinates

/-!
# The corrected nonlocal part of the finite-rank comparison near the origin

## Motivation

The weights of the energy are singular at the origin, and the nonlocal part of the operator
difference on `Ŵ₂` is not zero there. Why is it small in the norms of the energy near the origin,
once its jets are corrected? (step 4 of the Euler outline, the operators of `Ŵ₂` in Part I,
Section 6.4.9; questions `bb-steps` and `bb-euler`)

## The idea

Near the origin the truncated profile is the profile up to the constant `m_ν`, and the corrected
nonlocal part with the streams `φ₂` (3D) and `ψ₂` (planar) of `ω̂₂` is the transport of the
profile by the difference `Δũ = u(φ₂) - ∇^⊥ψ₂ - s (x₀, -x₁)` centred at the difference `s` of the
strains, plus `s` times the corrected strain ranges of the profile:
`N_ω = s (L₁ω̄ - D²₀W̄(0) F₀) - Δũ·∇ω̄`,
`N_η = s (L₁∂ₓθ̄ - D²₁W̄(0) F₁) - ∂ₓ(Δũ·∇θ̄)`,
`N_ξ = s (L₃∂ᵧθ̄ - D²₂W̄(0) F₂) - ∂ᵧ(Δũ·∇θ̄)`, `Lₖ = k - x₀∂₀ + x₁∂₁`. These are the expressions
of the near part of the residual comparison (`ResidualNear.lean`) with `δũ`, `d` replaced by
`Δũ`, `s`. With the near bounds of `Δũ` (`IsVelocityExpansion`) every product vanishes at the
origin to the order `5/2` at least, and the corrected nonlocal part vanishes on the vertical
axis, so the near part `ζ Nᵢ`, `ζ = radialCutoff (1/2)`, is bounded in every `Xᵢ`.

## Main results

* `correctedNonlocalDifference_omega_near`, `correctedNonlocalDifference_eta_near`,
  `correctedNonlocalDifference_xi_near`: the three components at the points of the open upper
  half-plane with `|x| < ν` (all profiles, truncation cutoffs and streams with the stated
  regularity; for `η` and `ξ` at the points with `r ≠ 0`).
* `exists_isComponentBounded_correctedNonlocalNear`: there is `C ≥ 0`, depending only on the
  profile, such that for `ν ≥ 2`, a scale `0 < c ≤ 1/3`, odd streams and a velocity expansion
  with the constant `A ≥ |s|`, the near part `ζ Nᵢ` is `C A`-bounded in every `Xᵢ` (all profiles
  with `P.Spec`, all truncation cutoffs, all such streams).
* `SplitHistory.exists_isComponentBounded_finiteRankNonlocalNear`: the near part on `Ŵ₂` at the
  times of the bootstrap premise is `K δ`-bounded in every `Xᵢ` (all profiles with `P.Spec`, all
  data and budgets with the bundle and the vorticity budgets of the modes; `K` and the threshold
  are chosen before `ν`, `δ`, the history and the time).
* `correctedNonlocalDifference_component`: the jet correction of the corrected nonlocal part in
  one component (an identity).

## Relations

The corrected nonlocal part is `correctedNonlocalDifference` (`FiniteRankComparison.lean`). The
centred difference `centredVelocityDifference`, the near bounds `IsVelocityExpansion` and their
proof for the finite-rank part, `SplitHistory.exists_isVelocityExpansion_finiteRankPart`, are in
`FiniteRankNonlocalVelocity.lean`. The orders of vanishing are the bounds `IsNearBound` of
`NearBounds.lean`, with the factors of the profile from `ResidualNear.lean` and the modules it
imports; `truncatedProfile_eventuallyEq` (`ResidualNear.lean`) says that the truncated profile
is the profile near the origin.

`SplitHistory.exists_isComponentBounded_correctedNonlocalDifference` (`FiniteRankEstimate.lean`)
adds the near part of this module to the far part of `FiniteRankNonlocalFar.lean` and to the
tails. `FiniteRankNonlocal.lean` uses `correctedNonlocalDifference_component`.

## What stays open

The near bounds of the centred velocity difference are the hypothesis `IsVelocityExpansion` of
`exists_isComponentBounded_correctedNonlocalNear`; for the finite-rank part they are proved in
`FiniteRankNonlocalVelocity.lean`. The constants are not computed.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191v4, Section 6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv partialDeriv_congr_nhds)

open PDE (partialDeriv_add partialDeriv_mul)

open PDE (partialDeriv_const)

open EuclideanSpace (abs_apply_le_norm)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative)
open scoped Topology

set_option linter.missingDocs true

variable {P : FrozenProfile} {χ : ℝ → ℝ}

/-! ### The centred difference of a 3D and a planar velocity -/

section Centred

variable {c s : ℝ} {φ ψ : ℝ^2 → ℝ}

/-- The components of `u(φ)` and `∇^⊥ψ` are differentiable at the points of the open upper
half-plane where `r ≠ 0`, for a `C²` stream `φ` and a stream `ψ` that is `C²` on the closed upper
half-plane. -/
theorem differentiableAt_rescaledVelocity_planarStreamVelocity (hφ : ContDiff ℝ 2 φ)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {y : ℝ^2} (hy1 : 0 < y 1) (hr : radius c y ≠ 0) :
    (∀ j, DifferentiableAt ℝ (fun z ↦ rescaledVelocity c φ z j) y) ∧
      ∀ j, DifferentiableAt ℝ (fun z ↦ planarStreamVelocity ψ z j) y := by
  have hψc : ContDiffAt ℝ 2 ψ y :=
    hψ.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy1)
  refine ⟨differentiableAt_rescaledVelocity_apply hφ hr, fun j ↦ ?_⟩
  fin_cases j
  · have e : (fun z ↦ planarStreamVelocity ψ z 0) = fun z ↦ -(∂[(1 : Fin 2)] ψ) z :=
      funext fun z ↦ planarStreamVelocity_apply_zero _ z
    simp only [Fin.zero_eta]
    rw [e]
    exact ((hψc.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)).neg
  · have e : (fun z ↦ planarStreamVelocity ψ z 1) = ∂[(0 : Fin 2)] ψ :=
      funext fun z ↦ planarStreamVelocity_apply_one _ z
    simp only [Fin.mk_one]
    rw [e]
    exact (hψc.partialDeriv 0 (k := 1) (by norm_num)).differentiableAt (by norm_num)

/-- The horizontal part of the centred difference vanishes on the vertical axis for odd
streams. -/
theorem centredVelocityDifference_zero_axis (hφ : ContDiff ℝ 2 φ) (hφo : IsTangentiallyOdd φ)
    (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) (hψo : IsTangentiallyOdd ψ) {x : ℝ^2} (hx0 : x 0 = 0)
    (hx1 : 0 < x 1) :
    centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ) s 0 x = 0 := by
  have hdφ : DifferentiableAt ℝ φ x := (hφ.differentiable (by norm_num)) x
  have hdψ : DifferentiableAt ℝ ψ x :=
    (hψ.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx1)).differentiableAt
      (by norm_num)
  rw [centredVelocityDifference_zero]
  simp only [rescaledVelocity, planarStreamVelocity, Matrix.cons_val_zero, PiLp.toLp_apply]
  rw [IsTangentiallyOdd.partialDeriv_one_eq_zero hφo hx0 hx1.le hdφ,
    IsTangentiallyOdd.apply_eq_zero hφo hx0 hx1.le,
    IsTangentiallyOdd.partialDeriv_one_eq_zero hψo hx0 hx1.le hdψ, hx0]
  ring

end Centred

/-! ### The components near the origin -/

section NearIdentities

variable {ν c : ℝ} {φ ψ : ℝ^2 → ℝ}

/-- The jet correction of the corrected nonlocal part in a component. -/
theorem correctedNonlocalDifference_component (Q : (ℝ^2 → ℝ) × (ℝ^2 → ℝ)) (j : Fin 3)
    (y : ℝ^2) :
    (correctedNonlocalDifference P Q c φ ψ).component j y =
      (nonlocalDifference P Q c φ ψ).component j y -
        (rescaledStrain c φ - streamStrain ψ) * P.state.originJet j *
          (nonlinearRange j).component j y := by
  rw [correctedNonlocalDifference, PerturbationState.sub_component, Pi.sub_apply,
    sum_smul_nonlinearRange_component]

/-- **The vorticity component of the corrected nonlocal part near the origin**: on `|x| < ν` in
the open upper half-plane, with `s = u_x(φ)(0) - c_ω(ψ)`, `L₀ = ω̄_xy(0)` and the centred
difference `Δũ`, `N_ω = s (ω̄ - x₀ ∂ₓω̄ + x₁ (∂ᵧω̄ - L₀ x₀) - L₀ (F̄_{χ,1} - x₀x₁)) -
Δũ₀ ∂ₓω̄ - Δũ₁ ∂ᵧω̄`. -/
theorem correctedNonlocalDifference_omega_near (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    {y : ℝ^2} (hy : ‖y‖ < ν) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 0 y =
      (rescaledStrain c φ - streamStrain ψ) *
          ((P.vorticity y - y 0 * (∂[0] P.vorticity) y) +
            y 1 * ((∂[1] P.vorticity) y - y 0 * mixedDerivAtOrigin P.vorticity) -
            mixedDerivAtOrigin P.vorticity * ((nonlinearRange 0).component 0 y - y 0 * y 1)) -
        centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
            (rescaledStrain c φ - streamStrain ψ) 0 y * (∂[0] P.vorticity) y -
        centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
            (rescaledStrain c φ - streamStrain ψ) 1 y * (∂[1] P.vorticity) y := by
  obtain ⟨h1, -⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν hy
  have e0 : (∂[0] (truncatedProfile P χ ν).1) y = (∂[0] P.vorticity) y :=
    partialDeriv_congr_nhds 0 h1
  have e1 : (∂[1] (truncatedProfile P χ ν).1) y = (∂[1] P.vorticity) y :=
    partialDeriv_congr_nhds 1 h1
  have e3 : (truncatedProfile P χ ν).1 y = P.vorticity y := h1.self_of_nhds
  have hj : P.state.originJet 0 = mixedDerivAtOrigin P.vorticity := rfl
  rw [correctedNonlocalDifference_component, hj]
  simp only [PerturbationState.component_zero, nonlocalDifference,
    advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, e0, e1, e3,
    centredVelocityDifference_zero, centredVelocityDifference_one]
  rw [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  ring

/-- The transport of the temperature of the truncated profile near the origin: on `|x| < ν` in
the open upper half-plane, `u·∇θ̄₀ = u·∇θ̄` near every point. -/
private theorem advectiveDerivative_truncatedProfile_eventuallyEq (hχ : IsTruncationCutoff χ)
    (hP : P.Spec) (hν : 0 < ν) (V : ℝ^2 → ℝ^2) {y : ℝ^2} (hy1 : 0 < y 1) (hy : ‖y‖ < ν) :
    advectiveDerivative V (truncatedProfile P χ ν).2 =ᶠ[𝓝 y]
      fun z ↦ V z 0 * (∂[0] P.temperature) z + V z 1 * (∂[1] P.temperature) z := by
  set U : Set (ℝ^2) := upperHalfPlane ∩ Metric.ball 0 ν with hU
  have hUo : IsOpen U := isOpen_upperHalfPlane.inter Metric.isOpen_ball
  have hyU : y ∈ U := ⟨hy1, mem_ball_zero_iff.2 hy⟩
  refine Filter.eventuallyEq_of_mem (hUo.mem_nhds hyU) fun z hz ↦ ?_
  obtain ⟨-, h2⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν (mem_ball_zero_iff.1 hz.2)
  have hθ : DifferentiableAt ℝ P.temperature z :=
    (hP.differentiableAt_iteratedPartialDeriv hz.1 [] (by simp)).2
  have e : ∀ i : Fin 2, (∂[i] (truncatedProfile P χ ν).2) z = (∂[i] P.temperature) z := fun i ↦ by
    rw [partialDeriv_congr_nhds i h2, partialDeriv_add (differentiableAt_const _) hθ,
      partialDeriv_const, zero_add]
  simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, e 0, e 1]

/-- **The `η` component of the corrected nonlocal part near the origin**, with
`L = θ̄_xxy(0)`: `N_η = s (∂ₓθ̄ - x₀ ∂ₓ∂ₓθ̄ + x₁ ∂ₓ∂ᵧθ̄ - L x₀x₁) - s L (F̄_{χ,2} - x₀x₁) -
(∂ₓΔũ₀ ∂ₓθ̄ + Δũ₀ ∂ₓ∂ₓθ̄ + ∂ₓΔũ₁ ∂ᵧθ̄ + Δũ₁ ∂ₓ∂ᵧθ̄)` on `|x| < ν`, `r ≠ 0`. -/
theorem correctedNonlocalDifference_eta_near (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {y : ℝ^2}
    (hy1 : 0 < y 1) (hy : ‖y‖ < ν) (hr : radius c y ≠ 0) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 1 y =
      (rescaledStrain c φ - streamStrain ψ) *
          ((∂[0] P.temperature) y - y 0 * (∂[0] (∂[0] P.temperature)) y +
            y 1 * (∂[0] (∂[1] P.temperature)) y - y 0 * (y 1 * mixedDerivAtOrigin P.state.eta)) -
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.state.eta *
          ((nonlinearRange 1).component 1 y - y 0 * y 1) -
        ((∂[0] (centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 0)) y * (∂[0] P.temperature) y +
          centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 0 y * (∂[0] (∂[0] P.temperature)) y +
          (∂[0] (centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 1)) y * (∂[1] P.temperature) y +
          centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 1 y * (∂[0] (∂[1] P.temperature)) y) := by
  have hyH : y ∈ upperHalfPlane := hy1
  obtain ⟨hu, hw⟩ := differentiableAt_rescaledVelocity_planarStreamVelocity hφ hψ hy1 hr
  have hu0 := hu 0
  have hu1 := hu 1
  have hw0 := hw 0
  have hw1 := hw 1
  have dθ0 : DifferentiableAt ℝ (∂[0] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [0] (by simp)).2
  have dθ1 : DifferentiableAt ℝ (∂[1] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [1] (by simp)).2
  have hθ : DifferentiableAt ℝ P.temperature y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [] (by simp)).2
  obtain ⟨-, h2⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν hy
  have eQ : (∂[0] (truncatedProfile P χ ν).2) y = (∂[0] P.temperature) y := by
    rw [partialDeriv_congr_nhds 0 h2, partialDeriv_add (differentiableAt_const _) hθ,
      partialDeriv_const, zero_add]
  have eu := partialDeriv_congr_nhds 0
    (advectiveDerivative_truncatedProfile_eventuallyEq hχ hP hν (rescaledVelocity c φ) hy1 hy)
  have ew : advectiveDerivative (planarStreamVelocity ψ) P.temperature = fun z ↦
      planarStreamVelocity ψ z 0 * (∂[0] P.temperature) z +
        planarStreamVelocity ψ z 1 * (∂[1] P.temperature) z := by
    funext z; simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  have hj : P.state.originJet 1 = mixedDerivAtOrigin P.state.eta := rfl
  obtain ⟨d00, d01⟩ := partialDeriv_centredVelocityDifference
    (s := rescaledStrain c φ - streamStrain ψ) hu hw 0
  rw [correctedNonlocalDifference_component, hj, d00, d01]
  simp only [PerturbationState.component_one, nonlocalDifference, eu, eQ, ew,
    centredVelocityDifference_zero, centredVelocityDifference_one]
  simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_mul]
  simp
  ring

/-- **The `ξ` component of the corrected nonlocal part near the origin**, with
`L = θ̄_xxy(0)`: `N_ξ = s (3 ∂ᵧθ̄ - x₀ ∂ᵧ∂ₓθ̄ + x₁ ∂ᵧ∂ᵧθ̄ - (L/2) x₀²) - s L (F̄_{χ,3} - x₀²/2) -
(∂ᵧΔũ₀ ∂ₓθ̄ + Δũ₀ ∂ᵧ∂ₓθ̄ + ∂ᵧΔũ₁ ∂ᵧθ̄ + Δũ₁ ∂ᵧ∂ᵧθ̄)` on `|x| < ν`, `r ≠ 0`. -/
theorem correctedNonlocalDifference_xi_near (hP : P.Spec) (hχ : IsTruncationCutoff χ)
    (hν : 0 < ν) (hφ : ContDiff ℝ 2 φ) (hψ : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1}) {y : ℝ^2}
    (hy1 : 0 < y 1) (hy : ‖y‖ < ν) (hr : radius c y ≠ 0) :
    (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 2 y =
      (rescaledStrain c φ - streamStrain ψ) *
          (3 * (∂[1] P.temperature) y - y 0 * (∂[1] (∂[0] P.temperature)) y +
            y 1 * (∂[1] (∂[1] P.temperature)) y -
            y 0 * (y 0 * (mixedDerivAtOrigin P.state.eta / 2))) -
        (rescaledStrain c φ - streamStrain ψ) * mixedDerivAtOrigin P.state.eta *
          ((nonlinearRange 2).component 2 y - y 0 * y 0 / 2) -
        ((∂[1] (centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 0)) y * (∂[0] P.temperature) y +
          centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 0 y * (∂[1] (∂[0] P.temperature)) y +
          (∂[1] (centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 1)) y * (∂[1] P.temperature) y +
          centredVelocityDifference (rescaledVelocity c φ) (planarStreamVelocity ψ)
              (rescaledStrain c φ - streamStrain ψ) 1 y * (∂[1] (∂[1] P.temperature)) y) := by
  have hyH : y ∈ upperHalfPlane := hy1
  obtain ⟨hu, hw⟩ := differentiableAt_rescaledVelocity_planarStreamVelocity hφ hψ hy1 hr
  have hu0 := hu 0
  have hu1 := hu 1
  have hw0 := hw 0
  have hw1 := hw 1
  have dθ0 : DifferentiableAt ℝ (∂[0] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [0] (by simp)).2
  have dθ1 : DifferentiableAt ℝ (∂[1] P.temperature) y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [1] (by simp)).2
  have hθ : DifferentiableAt ℝ P.temperature y :=
    (hP.differentiableAt_iteratedPartialDeriv hyH [] (by simp)).2
  obtain ⟨-, h2⟩ := truncatedProfile_eventuallyEq (P := P) hχ hν hy
  have eQ : (∂[1] (truncatedProfile P χ ν).2) y = (∂[1] P.temperature) y := by
    rw [partialDeriv_congr_nhds 1 h2, partialDeriv_add (differentiableAt_const _) hθ,
      partialDeriv_const, zero_add]
  have eu := partialDeriv_congr_nhds 1
    (advectiveDerivative_truncatedProfile_eventuallyEq hχ hP hν (rescaledVelocity c φ) hy1 hy)
  have ew : advectiveDerivative (planarStreamVelocity ψ) P.temperature = fun z ↦
      planarStreamVelocity ψ z 0 * (∂[0] P.temperature) z +
        planarStreamVelocity ψ z 1 * (∂[1] P.temperature) z := by
    funext z; simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  have hj : P.state.originJet 2 = mixedDerivAtOrigin P.state.eta := by
    rw [show P.state.originJet 2 = xxDerivAtOrigin P.state.xi from rfl,
      hP.xxDerivAtOrigin_state_xi]
  obtain ⟨d10, d11⟩ := partialDeriv_centredVelocityDifference
    (s := rescaledStrain c φ - streamStrain ψ) hu hw 1
  rw [correctedNonlocalDifference_component, hj, d10, d11]
  simp only [PerturbationState.component_two, nonlocalDifference, eu, eQ, ew,
    centredVelocityDifference_zero, centredVelocityDifference_one]
  simp (disch := fun_prop) only [partialDeriv_add, partialDeriv_mul]
  simp
  ring

end NearIdentities


/-! ### The near part -/

section NearPart

/-- **The near part of the corrected nonlocal part, from a velocity expansion**: for `ν ≥ 2`, a
scale `0 < c ≤ 1/3`, a `C²` odd stream `φ`, a stream `ψ` that is `C²` and odd on the closed upper
half-plane, and `A ≥ |s|` with the near bounds `IsVelocityExpansion (u(φ)) (∇^⊥ψ) s A` of the
centred difference, `s = u_x(φ)(0) - c_ω(ψ)`, the near part `ζ Nᵢ`, `ζ = radialCutoff (1/2)`, of
every component of the corrected nonlocal part is `C A`-bounded in `Xᵢ`, with `C` depending only
on the profile. It is the general form of the bound of the near part on `Ŵ₂`. Proof: by the
three identities near the origin each component is a sum of products of a factor of `Δũ` or `s`
with a factor of the profile; every product vanishes to the order `5/2`, the component vanishes
on the vertical axis, and the criterion for near bounds gives the bound in `Xᵢ`. -/
theorem exists_isComponentBounded_correctedNonlocalNear (hP : P.Spec)
    (hχ : IsTruncationCutoff χ) :
    ∃ C, 0 ≤ C ∧ ∀ ⦃ν c A : ℝ⦄ ⦃φ ψ : ℝ^2 → ℝ⦄, 2 ≤ ν → 0 < c → c ≤ 1 / 3 →
      ContDiff ℝ 2 φ → IsTangentiallyOdd φ → ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1} →
      IsTangentiallyOdd ψ → |rescaledStrain c φ - streamStrain ψ| ≤ A →
      IsVelocityExpansion (rescaledVelocity c φ) (planarStreamVelocity ψ)
        (rescaledStrain c φ - streamStrain ψ) A → ∀ i,
        IsComponentBounded ν i (fun x ↦ SobolevSpace.Approximation.radialCutoff (1 / 2) x *
          (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component i x)
          (C * A) := by
  obtain ⟨Cf, hCf, fωx, fωy, fθx, fθxx, fθy, fθxy, fθyx, fθyy⟩ := hP.exists_isNearBound_factors
  obtain ⟨Cv, hCv, bg1, bh⟩ := hP.exists_isNearBound_vorticityBrackets
  obtain ⟨Ct, hCt, bη, bξ, -⟩ := hP.exists_isNearBound_temperatureBrackets
  obtain ⟨Cr, hCr, bF0, bF1, bF2⟩ := exists_isNearBound_nonlinearRange_sub
  obtain ⟨Cζ, hζ⟩ := exists_isNearBound_radialCutoff
  obtain ⟨Cn, -, hn⟩ := exists_hasPointBounds_nonlinearRange
  set L₀ := mixedDerivAtOrigin P.vorticity with hL₀
  set L₁ := mixedDerivAtOrigin P.state.eta with hL₁
  set Kω := Cv + 9 * 1 * Cv + |L₀| * Cr + 9 * Cf + 9 * Cf with hKω
  set Kη := Ct + |L₁| * Cr + 36 * Cf with hKη
  set Kξ := Ct + |L₁| * Cr + 54 * Cf with hKξ
  set G := holderGapBound 0 + holderGapBound 1 + holderGapBound 2 with hG
  have hζ0 := hζ.nonneg
  have hG0 : 0 ≤ G := by
    have := holderGapBound_nonneg 0; have := holderGapBound_nonneg 1
    have := holderGapBound_nonneg 2; linarith
  have p0 := mul_nonneg (abs_nonneg L₀) hCr
  have p1 := mul_nonneg (abs_nonneg L₁) hCr
  have hKω0 : 0 ≤ Kω := by linarith
  have hKη0 : 0 ≤ Kη := by linarith
  have hKξ0 : 0 ≤ Kξ := by linarith
  refine ⟨(12 + 7000 * G) * (9 * Cζ * (Kω + Kη + Kξ)),
    mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)),
    fun ν c A φ ψ hν hc hc1 hφ hφo hψ hψo hd hE i ↦ ?_⟩
  have hν0 : 0 < ν := by linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans hd
  set s := rescaledStrain c φ - streamStrain ψ with hsdef
  have hnear : ∀ y : ℝ^2, ‖y‖ ≤ 3 / 2 → ‖y‖ < ν := fun y hy ↦ by linarith
  have hr : ∀ y : ℝ^2, ‖y‖ ≤ 3 / 2 → radius c y ≠ 0 := fun y hy ↦ by
    have h1 := (le_abs_self (y 1)).trans ((abs_apply_le_norm y 1).trans hy)
    unfold radius
    nlinarith
  have cc1 := isNearBound_coord 1
  -- the three components near the origin
  have hR : ∀ j : Fin 3, ∃ K, 0 ≤ K ∧ K ≤ Kω + Kη + Kξ ∧
      IsNearBound (5 / 2) (K * A)
        ((correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component j) := by
    intro j
    fin_cases j
    · -- the vorticity component
      have B := ((bg1.add (cc1.mul_of_order_le (r := 5 / 2) bh (by norm_num) (by norm_num)
        (by norm_num))).sub (bF0.const_mul L₀)).const_mul s
      have t4 := hE.horizontal.mul_of_order_le (r := 5 / 2) fωx (by norm_num) (by norm_num)
        (by norm_num)
      have t5 := hE.vertical.mul_of_order_le (r := 5 / 2) fωy (by norm_num) (by norm_num)
        (by norm_num)
      have hall := ((B.sub t4).sub t5).congr_near
        (g := (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 0)
        fun y _ _ hy ↦ by
          beta_reduce
          rw [correctedNonlocalDifference_omega_near hχ hν0 (hnear y hy)]
      refine ⟨Kω, hKω0, by linarith, hall.mono ?_⟩
      have e1 : |s| * (Cv + 9 * 1 * Cv + |L₀| * Cr) ≤ A * (Cv + 9 * 1 * Cv + |L₀| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      rw [hKω]
      nlinarith
    · -- the `η` component
      have B := (bη.sub (bF1.const_mul L₁)).const_mul s
      have u1 := (hE.horizontal_deriv 0).mul_of_order_le (r := 5 / 2) fθx (by norm_num)
        (by norm_num) (by norm_num)
      have u2 := hE.horizontal.mul_of_order_le (r := 5 / 2) fθxx (by norm_num) (by norm_num)
        (by norm_num)
      have u3 := (hE.vertical_deriv 0).mul_of_order_le (r := 5 / 2) fθy (by norm_num) (by norm_num)
        (by norm_num)
      have u4 := hE.vertical.mul_of_order_le (r := 5 / 2) fθxy (by norm_num) (by norm_num)
        (by norm_num)
      have hall := (B.sub (((u1.add u2).add u3).add u4)).congr_near
        (g := (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 1)
        fun y _ hy1 hy ↦ by
          beta_reduce
          rw [correctedNonlocalDifference_eta_near hP hχ hν0 hφ hψ hy1 (hnear y hy) (hr y hy)]
          ring
      refine ⟨Kη, hKη0, by linarith, hall.mono ?_⟩
      have e1 : |s| * (Ct + |L₁| * Cr) ≤ A * (Ct + |L₁| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      rw [hKη]
      nlinarith
    · -- the `ξ` component
      have B := (bξ.sub (bF2.const_mul L₁)).const_mul s
      have v1 := (hE.horizontal_deriv 1).mul_of_order_le (r := 5 / 2) fθx (by norm_num)
        (by norm_num) (by norm_num)
      have v2 := (hE.horizontal.mul_of_order_le fθyx (by norm_num) (by norm_num)
        (by norm_num : (5 / 2 : ℝ) + 1 / 2 + 1 / 2 = 7 / 2)).of_le_order (p := 5 / 2)
        (by norm_num)
      have v3 := (hE.vertical_deriv 1).mul_of_order_le (r := 5 / 2) fθy (by norm_num) (by norm_num)
        (by norm_num)
      have v4 := hE.vertical.mul_of_order_le (r := 5 / 2) fθyy (by norm_num) (by norm_num)
        (by norm_num)
      have hall := (B.sub (((v1.add v2).add v3).add v4)).congr_near
        (g := (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 2)
        fun y _ hy1 hy ↦ by
          beta_reduce
          rw [correctedNonlocalDifference_xi_near hP hχ hν0 hφ hψ hy1 (hnear y hy) (hr y hy)]
          ring
      refine ⟨Kξ, hKξ0, by linarith, hall.mono ?_⟩
      have e1 : |s| * (Ct + |L₁| * Cr) ≤ A * (Ct + |L₁| * Cr) :=
        mul_le_mul_of_nonneg_right hd (by linarith)
      have e3 : (3 : ℝ) ^ ((7 / 2 : ℝ) - 5 / 2) = 3 := by norm_num
      rw [hKξ, e3]
      nlinarith
  -- the axis
  have hax : ∀ x : ℝ^2, x 0 = 0 → 0 < x 1 → ‖x‖ < 1 →
      (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component i x = 0 := by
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
    have zθy : (∂[1] P.temperature) x = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 1 (by norm_num) hx0 hx1
    have zθyy : (∂[1] (∂[1] P.temperature)) x = 0 :=
      hP.iteratedPartialDeriv_temperature_axis 2 (by norm_num) hx0 hx1
    have zu0 := centredVelocityDifference_zero_axis (c := c)
      (s := rescaledStrain c φ - streamStrain ψ) hφ hφo hψ hψo hx0 hx1
    have zF : ∀ k : Fin 3, (nonlinearRange k).component k x = 0 := fun k ↦ (hn k).2.2 x hx0
    fin_cases i
    · change (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 0 x = 0
      rw [correctedNonlocalDifference_omega_near hχ hν0 hxν]
      simp only [zω, zωy, zF 0, zu0, hx0]
      ring
    · change (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 1 x = 0
      rw [correctedNonlocalDifference_eta_near hP hχ hν0 hφ hψ hx1 hxν (hr x (by linarith))]
      simp only [zθx, zθ01, zθy, zF 1, zu0, hx0]
      ring
    · change (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component 2 x = 0
      rw [correctedNonlocalDifference_xi_near hP hχ hν0 hφ hψ hx1 hxν (hr x (by linarith))]
      simp only [zθx, zθy, zθyy, zF 2, zu0, hx0]
      ring
  -- the cutoff keeps the order of vanishing, and the product vanishes beyond the unit disc
  obtain ⟨K, hK0, hKle, hRi⟩ := hR i
  have hZ := hζ.mul_of_order_le (r := 5 / 2) hRi (by norm_num) le_rfl (by norm_num)
  have h0 : ∀ x : ℝ^2, 1 ≤ ‖x‖ → SobolevSpace.Approximation.radialCutoff (1 / 2) x *
      (correctedNonlocalDifference P (truncatedProfile P χ ν) c φ ψ).component i x = 0 :=
    fun x hx ↦ by
      rw [SobolevSpace.Approximation.radialCutoff_eq_zero_of_le_norm (by norm_num)
        (by linarith), zero_mul]
  have hc' := hZ.isComponentBounded h0 (fun x hx0 hx1 ↦ by
    rcases le_or_gt 1 ‖x‖ with h1 | h1
    · exact h0 x h1
    · rw [hax x hx0 hx1 h1, mul_zero]) hν i
  refine hc'.mono ?_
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


/-- **The near part of the corrected nonlocal part on `Ŵ₂`** at the times of the bootstrap premise
(Part I, Section 6.4.9): from `P.Spec`, the certificate bundle and the vorticity budgets of the
modes, uniformly, the near part `ζ Nᵢ`, `ζ = radialCutoff (1/2)`, of every component of the
corrected nonlocal part with the streams `φ₂ = φ - φ₁` and `ψ₂` is `K δ`-bounded in `Xᵢ`. It is
one of the three parts of the corrected nonlocal part in `FiniteRankEstimate.lean`. Proof: the
velocity expansion of the finite-rank part with the constant `K_e δ`, and
`exists_isComponentBounded_correctedNonlocalNear`. -/
theorem SplitHistory.exists_isComponentBounded_finiteRankNonlocalNear {D : FiniteRankData}
    {B : Budgets D} (hP : P.Spec) (C : Certificates P D B) {b : D.Mode → ℝ}
    (hV : ModeVorticityCertificates D b) {ν₂ : ℝ} :
    ∃ K ν₁, 0 ≤ K ∧ 1 ≤ ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsBootstrapTime P D χ ν B ν₂ δ t → ∀ i,
        IsComponentBounded ν i (fun x ↦ SobolevSpace.Approximation.radialCutoff (1 / 2) x *
          (correctedNonlocalDifference P (truncatedProfile P χ ν) (S.scale t)
            (fun y ↦ S.stream t y - S.remainderStream t y) (S.modeStream t)).component i x)
          (K * δ) := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨0, 1, le_rfl, le_rfl, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨Cn, hCn, hnear⟩ := exists_isComponentBounded_correctedNonlocalNear hP hχ
  obtain ⟨Ke, νe, hKe, hνe, hexp⟩ :=
    SplitHistory.exists_isVelocityExpansion_finiteRankPart (χ := χ) (ν₂ := ν₂) hP C hV
  refine ⟨Cn * Ke, max νe 1024, by positivity, le_max_of_le_left hνe,
    fun ν hν δ hδ S t ht i ↦ ?_⟩
  have hνe' : νe ≤ ν := (le_max_left _ _).trans hν
  have hν1024 : (1024 : ℝ) ≤ ν := (le_max_right _ _).trans hν
  have hδe : δ ≤ νe⁻¹ := hδ.trans (inv_anti₀ (by linarith) (le_max_left _ _))
  have hδ1 : δ ≤ 1 / 1024 := by
    have := hδ.trans (inv_anti₀ (by norm_num) (le_max_right _ _ : (1024 : ℝ) ≤ max νe 1024))
    simpa using this
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨hφ, hψ, -⟩ := hS.finiteRankStreams C ht.mem
  obtain ⟨hc0, hcδ⟩ := ht.scale_lt hP (by linarith)
  obtain ⟨hs, hE⟩ := hexp ν hνe' δ hδe S t ht
  refine (hnear (by linarith) hc0 (by linarith) hφ.contDiff hφ.odd hψ.contDiffOn hψ.odd hs hE
    i).mono (le_of_eq (by ring))

end Euler.BoundaryBlowup
