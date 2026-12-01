/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.ProfileJets
public import BoussinesqBlowup.Boundary.Stream.QuadraticVanishing
public import PDE.Fluid.Boussinesq.VorticityStream.OriginJetEvolution
import PDE.FDeriv.Calculus
import PDE.Analysis.Calculus.HalfSpaceGluing

/-!
# The jets of the linearized operator on states vanishing to second order

## Motivation

What are the second-order jets at the origin of `𝓛G` for a state `G` that vanishes to second
order there, such as an approximate solution of a mode? They are the jets of the local part of
`𝓛`, and this gives the linear equation of the second-order jets of the modes (step 2 of the
outline, the finite-rank split; the rates defined here also enter the equations of two scalar
components of the energy, step 3; question `bb-steps`).

## The idea

For a state `G = (ω, η, ξ)` with the symmetry of Part I (4.22a) (`ω`, `η` odd in `x₁`, `ξ` even and
zero on the vertical axis) that vanishes to second order at the origin, and a half-plane stream
function `ψ` of `ω`, the linearized operator of Part I (4.10) splits on the open upper half-plane
into a local part and velocity terms. The local part is the rescaled tendencies `R_ω(ω, η)`,
`R_η(η, ξ)`, `R_ξ(η, ξ)` with the profile stream, plus `c_ω(ψ) f̄_{c_ω}`. The velocity terms, such
as `ũ·∇ω̄`, vanish to third order: the velocity of `ψ` without its linear part satisfies
`ũ = O(|x|³)` and `∇ũ = O(|x|²)` (Part I (4.59b)), the derivatives of the profile are bounded
near the origin and `∇θ̄ = O(|x|)`. A function that is `C²` up to the boundary and `O(|x|³)` has
no second-order jet at the origin, by its Taylor expansion there. Hence the second-order jets of
`𝓛G` are those of the local part (Part II, Section 3.5):

`∂ₓ∂ᵧ(𝓛G)_ω(0) = λ₁ ω_xy(0) + η_xy(0) + c_ω ω̄_xy(0)`,
`∂ₓ∂ᵧ(𝓛G)_η(0) = λ₂ η_xy(0) + c_ω θ̄_xyx(0)`, `∂ₓ²(𝓛G)_ξ(0) = λ₂ ξ_xx(0) + c_ω θ̄_xyx(0)`,

with `λ₁ = c̄_ω - 2 c̄_l` and `λ₂ = 2 c̄_ω - 2 c̄_l - ū_x(0)`. The jets of the tendencies come from
the product rule on the open half-plane and the symmetry; the first derivatives of `G` vanish at
the origin, so no first-order jet of `G` appears. The jets of the strain range `f̄_{c_ω}` are
`ω̄_xy(0)`, `θ̄_xyx(0)`, `θ̄_xyx(0)`.

The jets are identified for any state `g` that is `C²` on the plane with `g - 𝓛G = O(|x|³)`, as
derivatives of `g` at the origin. This is the form of the hypothesis on the approximate
solutions of the modes, `(∂_t - 𝓛) F̂_m = O(|x|³)` (`SpaceTimeSpec.residual_vanishes`), with
`g = ∂_t F̂_m`.

## Main results

* `FrozenProfile.jetRateOmega`, `FrozenProfile.jetRateTheta`: the rates `λ₁ = c̄_ω - 2 c̄_l` and
  `λ₂ = λ₃ = 2 c̄_ω - 2 c̄_l - ū_x(0)` of Part II (3.28) (definitions).
* `FrozenProfile.linearizedOperator_omega_eq`, `FrozenProfile.linearizedOperator_eta_eq`,
  `FrozenProfile.linearizedOperator_xi_eq`: on the open upper half-plane each component of
  `𝓛(G, ψ)` is the rescaled tendency with the profile stream, plus `c_ω(ψ)` times the strain
  range, minus the velocity terms (all profiles, states and stream functions; the third identity
  for profiles with `P.Spec`).
* `FrozenProfile.Spec.velocityTerms_isBigO`: the velocity terms of the three components are
  `O(|x|³)` at the origin when `ũ, ṽ = O(|x|³)` and `ũ_x, ũ_y, ṽ_x = O(|x|²)` (all profiles with
  `P.Spec`, all stream functions with these vanishing orders).
* `FrozenProfile.Spec.jets_of_linearizedOperator`: the three jet identities above (all profiles
  with `P.Spec`; all states `G` with `C³` components, the symmetry, vanishing to second order, a
  decaying vorticity and a half-plane stream; all states `g` with `C²` components and
  `g - 𝓛G = O(|x|³)`).

## Relations

The operator is `FrozenProfile.linearizedOperator`, with its form on the open half-plane
`FrozenProfile.linearizedOperator_eqOn`, and the strain range is `FrozenProfile.strainRange`
(`Interfaces/FiniteRank.lean`). The vanishing orders of the velocity are
`IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_of_quadratic`
(`Stream/QuadraticVanishing.lean`). The jets of the strain range and the limits of `ψ̄_xy` and
`ψ̄_xyy` are from `FiniteRank/ProfileJets.lean`
(`FrozenProfile.Spec.tendsto_mixedDeriv_strainRange_omega` and its two companions,
`FrozenProfile.Spec.tendsto_strain`, `FrozenProfile.Spec.tendsto_uxy`). The jets of the
tendencies are `Boussinesq.tendsto_mixedDeriv_vorticityTendency`,
`Boussinesq.tendsto_mixedDeriv_etaTendency` and
`Boussinesq.tendsto_partialDeriv_partialDeriv_xiTendency` of PDEAtlas, and the step from a cubic
bound to equal jets is `Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO` of
PDEAtlas.

Later modules use the results as follows. `FiniteRank/KernelJets.lean` applies
`FrozenProfile.Spec.jets_of_linearizedOperator` to the approximate solutions of the modes and
gets the equation of their jet kernels
(`FiniteRankData.SeparatedSolution.exists_jetKernelDeriv_eq`), which
`FiniteRank/JetEvolution.lean` uses for the jets of `W₁`. The rates appear in the jet equations
of `FiniteRank/JetEvolution.lean` and in the equations of the scalar components `ω_xy(0)` and
`θ_xxy(0)` in `Stability/ScalarComponents.lean`. `Stability/JetDefect.lean` uses
`FrozenProfile.Spec.velocityTerms_isBigO` for the velocity remainder of the Poisson error. For
3D Euler, `EulerBlowup/Boundary/Stability/PlanarJets.lean` uses the three decompositions of `𝓛`
to get the same jets as limits of the operator, and `FiniteRankComparison.lean`,
`JetIdentity.lean` and `RemainderJets.lean` in `EulerBlowup/Boundary/Stability/` use the rates.
`FrozenProfile.velocityDeriv_zero_one` is also used in
`EulerBlowup/Boundary/Stability/FarXiProfileComparison.lean`.

## What stays open

`FrozenProfile.Spec` is a hypothesis: it is not proved here for any profile, and the values of
the rates `λ₁`, `λ₂` are not computed. The hypotheses on `G` and `g` are not proved here for the
approximate solutions of the modes: there they are fields of `SpaceTimeSpec` (`vanishes`, `odd`,
`even`, `regular`, `support`, `stream`, `residual_vanishes`), a hypothesis of the bundle
(`FiniteRankData.Spec.spaceTimeSpec`).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Filter Set PDE PDE.Common Asymptotics IncompressibleFlow
open Boussinesq (IsSmoothToBoundary IsOddJetField IsEvenAxisJetField IsJetStream
  rescaledVorticityTendency rescaledEtaTendency rescaledXiTendency)
open scoped Topology

set_option linter.missingDocs true

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The decay rate `λ₁ = c̄_ω - 2 c̄_l` of the jet `ω_xy(0)`, Part II (3.28). -/
def jetRateOmega : ℝ := P.vorticityRate - 2 * P.spatialRate

/-- The decay rate `λ₂ = λ₃ = 2 c̄_ω - 2 c̄_l - ū_x(0)` of the jets `η_xy(0)`, `ξ_xx(0)`, Part II
(3.28). -/
def jetRateTheta : ℝ := 2 * P.vorticityRate - 2 * P.spatialRate - originLimit (P.velocityDeriv 0 0)

/-- `v̄_x = ψ̄_xx`. -/
theorem velocityDeriv_zero_one :
    EqOn (P.velocityDeriv 0 1) (fun x ↦ (∂[0] (∂[0] P.streamFunction)) x) upperHalfPlane := by
  have : (fun y ↦ planarStreamVelocity P.streamFunction y 1) =
      fun y ↦ (∂[0] P.streamFunction) y := by
    funext y
    simp [planarStreamVelocity]
  intro x hx
  rw [P.velocityDeriv_eqOn 0 1 hx, this]

/-- `ū_y = -ψ̄_yy`. -/
theorem velocityDeriv_one_zero :
    EqOn (P.velocityDeriv 1 0) (fun x ↦ -(∂[1] (∂[1] P.streamFunction)) x) upperHalfPlane := by
  have : (fun y ↦ planarStreamVelocity P.streamFunction y 0) =
      fun y ↦ -(∂[1] P.streamFunction) y := by
    funext y
    simp [planarStreamVelocity]
  intro x hx
  rw [P.velocityDeriv_eqOn 1 0 hx, this, partialDeriv_neg_fun]

/-- The vorticity component of `𝓛` as local part minus velocity terms, on the open upper
half-plane: `(𝓛G)_ω = R_ω(G_ω, G_η) + c_ω(ψ) f̄_{c_ω,1} - ũ·∇ω̄`, with the rescaled tendency `R_ω`
of the profile stream and the velocity `ũ` of `ψ` without its linear part. The jets of the first
two terms at the origin are known, and the last term is `O(|x|³)` there for the states of this
module. Proof: the formula of `𝓛` with ordinary derivatives (`linearizedOperator_eqOn`), in
which the transport field is `c̄_l x + ∇^⊥ψ̄`. -/
theorem linearizedOperator_omega_eq (G : PerturbationState) (ψ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    (P.linearizedOperator G ψ).omega x =
      rescaledVorticityTendency P.spatialRate P.vorticityRate G.omega G.eta P.streamFunction x +
        streamStrain ψ * P.strainRange.omega x -
        (strainFreeVelocity ψ .u x * (∂[0] P.vorticity) x +
          strainFreeVelocity ψ .v x * (∂[1] P.vorticity) x) := by
  rw [(P.linearizedOperator_eqOn G ψ).1 hx]
  simp only [rescaledVorticityTendency, advectiveDerivative, P.transport_eqOn hx]
  ring

/-- The `η` component of `𝓛` as local part minus velocity terms, on the open upper
half-plane: `(𝓛G)_η = R_η(G_η, G_ξ) + c_ω(ψ) f̄_{c_ω,2} - ũ_x·∇θ̄ - ũ·∇θ̄_x`, with the rescaled
tendency `R_η` of the profile stream. It is used like the vorticity component. Proof: as for the
vorticity, with `ū_x = -ψ̄_xy` and `v̄_x = ψ̄_xx` in the coefficients of `η` and `ξ`. -/
theorem linearizedOperator_eta_eq (G : PerturbationState) (ψ : ℝ^2 → ℝ) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) :
    (P.linearizedOperator G ψ).eta x =
      rescaledEtaTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction x +
        streamStrain ψ * P.strainRange.eta x -
        ((strainFreeVelocity ψ .ux x * (∂[0] P.temperature) x +
            strainFreeVelocity ψ .vx x * (∂[1] P.temperature) x) +
          (strainFreeVelocity ψ .u x * (∂[0] (∂[0] P.temperature)) x +
            strainFreeVelocity ψ .v x * (∂[1] (∂[0] P.temperature)) x)) := by
  rw [(P.linearizedOperator_eqOn G ψ).2.1 hx]
  simp only [rescaledEtaTendency, temperatureRate, advectiveDerivative, P.transport_eqOn hx]
  rw [FrozenProfile.Spec.velocityDeriv_zero_zero hx, velocityDeriv_zero_one P hx]
  ring

/-- The `ξ` component of `𝓛` as local part minus velocity terms, on the open upper half-plane:
`(𝓛G)_ξ = R_ξ(G_η, G_ξ) + c_ω(ψ) f̄_{c_ω,3} - ũ_y·∇θ̄ - ũ·∇θ̄_y`, with the rescaled tendency `R_ξ`
of the profile stream, for a profile with `P.Spec`. It is used like the vorticity component.
Proof: as for the vorticity, with `ū_x = -ψ̄_xy`, `ū_y = -ψ̄_yy` and the equality of the mixed
second derivatives of `ψ̄`, which is `C⁴` up to the boundary. -/
theorem linearizedOperator_xi_eq {P : FrozenProfile} (hP : P.Spec) (G : PerturbationState)
    (ψ : ℝ^2 → ℝ) {x : ℝ^2} (hx : x ∈ upperHalfPlane) :
    (P.linearizedOperator G ψ).xi x =
      rescaledXiTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction x +
        streamStrain ψ * P.strainRange.xi x -
        ((strainFreeVelocity ψ .uy x * (∂[0] P.temperature) x -
            strainFreeVelocity ψ .ux x * (∂[1] P.temperature) x) +
          (strainFreeVelocity ψ .u x * (∂[0] (∂[1] P.temperature)) x +
            strainFreeVelocity ψ .v x * (∂[1] (∂[1] P.temperature)) x)) := by
  have hcomm := Boussinesq.eqOn_partialDeriv_comm
    (hP.isJetStream.smooth.contDiffOn.of_le (by norm_num)) hx
  rw [(P.linearizedOperator_eqOn G ψ).2.2 hx]
  simp only [rescaledXiTendency, temperatureRate, advectiveDerivative, P.transport_eqOn hx]
  rw [FrozenProfile.Spec.velocityDeriv_zero_zero hx, velocityDeriv_one_zero P hx, hcomm]
  ring

end FrozenProfile

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-- `∇θ̄ = O(|x|)` at the origin from the upper half-plane. -/
theorem isBigO_partialDeriv_temperature (i : Fin 2) :
    (∂[i] P.temperature) =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ := by
  have hs : IsSmoothToBoundary 1 (∂[i] P.temperature) :=
    (hP.evenTemperature.smooth.partialDeriv i).mono (by norm_num)
  refine hs.isBigO_of_tendsto_zero ?_
  fin_cases i
  · exact hP.evenTemperature.smooth.tendsto_zero_of_parity [0] (by norm_num)
      hP.evenTemperature.even (by norm_num)
  · exact (hP.evenTemperature.smooth.mono (m := 1) (by norm_num)).tendsto_zero_of_axis
      hP.evenTemperature.axis

omit hP in
/-- The derivatives of order at most `k` of a field `C^k` up to the boundary are bounded near the
origin. -/
theorem isBigO_one_of_smooth {f : ℝ^2 → ℝ} {k : ℕ} (hf : IsSmoothToBoundary k f)
    (l : List (Fin 2)) (hl : l.length ≤ k) :
    iteratedPartialDeriv l f =O[𝓝[upperHalfPlane] 0] fun _ ↦ (1 : ℝ) := by
  obtain ⟨L, hL⟩ := hf.exists_tendsto l hl
  exact hL.isBigO_one ℝ

omit hP in
private theorem isBigO_mono {f : ℝ^2 → ℝ} {n : ℕ} (h : VanishesToOrder n f) :
    f =O[𝓝[upperHalfPlane] 0] fun x ↦ ‖x‖ ^ n :=
  h.mono (nhdsWithin_mono _ fun x (hx : 0 < x 1) ↦ (le_of_lt hx : 0 ≤ x 1))

omit hP in
private theorem pow_three_eq (x : ℝ^2) : ‖x‖ ^ 2 * ‖x‖ = ‖x‖ ^ 3 := by ring

omit hP in
private theorem pow_three_eq' (x : ℝ^2) : ‖x‖ ^ 3 * 1 = ‖x‖ ^ 3 := by ring

/-- **The velocity terms of `𝓛` vanish to third order** on the upper half-plane: if the velocity
of `ψ` without its linear part satisfies `ũ, ṽ = O(|x|³)` and `ũ_x, ũ_y, ṽ_x = O(|x|²)` at the
origin, then `ũ·∇ω̄`, `ũ_x·∇θ̄ + ũ·∇θ̄_x` and `ũ_y·∇θ̄ + ũ·∇θ̄_y` are `O(|x|³)`. So these terms do
not contribute to the second-order jets of `𝓛G`; `Stability/JetDefect.lean` uses the same bound
for the velocity remainder of the Poisson error. Proof: the derivatives of `ω̄` and the second
derivatives of `θ̄` are bounded near the origin, and `∇θ̄ = O(|x|)` since `θ̄` is even in `x₁`
and zero on the vertical axis. -/
theorem velocityTerms_isBigO {ψ : ℝ^2 → ℝ}
    (hu : VanishesToOrder 3 (strainFreeVelocity ψ .u))
    (hv : VanishesToOrder 3 (strainFreeVelocity ψ .v))
    (hux : VanishesToOrder 2 (strainFreeVelocity ψ .ux))
    (huy : VanishesToOrder 2 (strainFreeVelocity ψ .uy))
    (hvx : VanishesToOrder 2 (strainFreeVelocity ψ .vx)) :
    (fun x ↦ strainFreeVelocity ψ .u x * (∂[0] P.vorticity) x +
        strainFreeVelocity ψ .v x * (∂[1] P.vorticity) x) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) ∧
      (fun x ↦ (strainFreeVelocity ψ .ux x * (∂[0] P.temperature) x +
          strainFreeVelocity ψ .vx x * (∂[1] P.temperature) x) +
        (strainFreeVelocity ψ .u x * (∂[0] (∂[0] P.temperature)) x +
          strainFreeVelocity ψ .v x * (∂[1] (∂[0] P.temperature)) x)) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) ∧
      (fun x ↦ (strainFreeVelocity ψ .uy x * (∂[0] P.temperature) x -
          strainFreeVelocity ψ .ux x * (∂[1] P.temperature) x) +
        (strainFreeVelocity ψ .u x * (∂[0] (∂[1] P.temperature)) x +
          strainFreeVelocity ψ .v x * (∂[1] (∂[1] P.temperature)) x)) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) := by
  have hω := hP.oddVorticity.smooth
  have hθ := hP.evenTemperature.smooth
  -- the derivatives of the profile are bounded near the origin, and `∇θ̄ = O(|x|)`
  have bω0 := isBigO_one_of_smooth hω [0] (by norm_num)
  have bω1 := isBigO_one_of_smooth hω [1] (by norm_num)
  have bθ00 := isBigO_one_of_smooth hθ [0, 0] (by norm_num)
  have bθ10 := isBigO_one_of_smooth hθ [1, 0] (by norm_num)
  have bθ01 := isBigO_one_of_smooth hθ [0, 1] (by norm_num)
  have bθ11 := isBigO_one_of_smooth hθ [1, 1] (by norm_num)
  have lθ0 := hP.isBigO_partialDeriv_temperature 0
  have lθ1 := hP.isBigO_partialDeriv_temperature 1
  have cu := isBigO_mono hu
  have cv := isBigO_mono hv
  have cux := isBigO_mono hux
  have cuy := isBigO_mono huy
  have cvx := isBigO_mono hvx
  -- the products `O(|x|³)·O(1)` and `O(|x|²)·O(|x|)` are `O(|x|³)`
  have m31 : ∀ {f g : ℝ^2 → ℝ}, f =O[𝓝[upperHalfPlane] 0] (fun x ↦ ‖x‖ ^ 3) →
      g =O[𝓝[upperHalfPlane] 0] (fun _ ↦ (1 : ℝ)) →
      (fun x ↦ f x * g x) =O[𝓝[upperHalfPlane] 0] (fun x ↦ ‖x‖ ^ 3) := fun hf hg ↦ by
    simpa only [pow_three_eq'] using hf.mul hg
  have m21 : ∀ {f g : ℝ^2 → ℝ}, f =O[𝓝[upperHalfPlane] 0] (fun x ↦ ‖x‖ ^ 2) →
      g =O[𝓝[upperHalfPlane] 0] (fun x ↦ ‖x‖) →
      (fun x ↦ f x * g x) =O[𝓝[upperHalfPlane] 0] (fun x ↦ ‖x‖ ^ 3) := fun hf hg ↦ by
    simpa only [pow_three_eq] using hf.mul hg
  exact ⟨(m31 cu bω0).add (m31 cv bω1), ((m21 cux lθ0).add (m21 cvx lθ1)).add
    ((m31 cu bθ00).add (m31 cv bθ10)), ((m21 cuy lθ0).sub (m21 cux lθ1)).add
    ((m31 cu bθ01).add (m31 cv bθ11))⟩

omit hP in
private theorem oddJet {f : ℝ^2 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f) (hodd : IsTangentiallyOdd f) :
    IsOddJetField k f :=
  ⟨IsSmoothToBoundary.of_contDiff hf, fun x hx ↦ by
    rw [hodd x (le_of_lt (show 0 < x 1 from hx)), neg_one_mul]⟩

omit hP in
private theorem evenAxisJet {f : ℝ^2 → ℝ} {k : ℕ} (hf : ContDiff ℝ k f)
    (heven : IsTangentiallyEven f) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → f x = 0) :
    IsEvenAxisJetField k f :=
  ⟨IsSmoothToBoundary.of_contDiff hf, fun x hx ↦ by
    rw [heven x (le_of_lt (show 0 < x 1 from hx)), one_mul],
    fun x hx hx0 ↦ haxis x hx0 (le_of_lt (show 0 < x 1 from hx))⟩

/-- **The jets of the linearized operator on a state vanishing to second order.** Let `G` have
`C³` components with the symmetry of Part I (4.22a), vanish to second order at the origin and
have a decaying vorticity with half-plane stream function `ψ`, and let `g` have `C²` components
with `g - 𝓛(G, ψ) = O(|x|³)` at the origin. Then
`∂ₓ∂ᵧg_ω(0) = λ₁ ∂ₓ∂ᵧG_ω(0) + ∂ₓ∂ᵧG_η(0) + c_ω(ψ) ω̄_xy(0)`,
`∂ₓ∂ᵧg_η(0) = λ₂ ∂ₓ∂ᵧG_η(0) + c_ω(ψ) θ̄_xyx(0)` and
`∂ₓ²g_ξ(0) = λ₂ ∂ₓ²G_ξ(0) + c_ω(ψ) θ̄_xyx(0)`. With `G = F̂_m(τ)` and `g = ∂_τF̂_m(τ)` this is the
equation of the second-order jets of a mode (`FiniteRank/KernelJets.lean`). Proof: on the open
upper half-plane `𝓛G` is the local part minus velocity terms that are `O(|x|³)`
(`velocityTerms_isBigO`); `g` and the local part are `C²` up to the boundary and differ by
`O(|x|³)`, so their second-order jets agree; the jets of the local part are those of the
rescaled tendencies, by the jet lemmas of PDEAtlas, plus `c_ω(ψ)` times those of the strain
range. -/
theorem jets_of_linearizedOperator {G g : PerturbationState} {ψ : ℝ^2 → ℝ}
    (hG : ∀ j, ContDiff ℝ 3 (G.component j))
    (hoddω : IsTangentiallyOdd G.omega) (hoddη : IsTangentiallyOdd G.eta)
    (hevenξ : IsTangentiallyEven G.xi) (haxis : ∀ x : ℝ^2, x 0 = 0 → 0 ≤ x 1 → G.xi x = 0)
    (h2 : ∀ j, VanishesToOrder 2 (G.component j))
    {C β : ℝ} (hβ : 0 < β) (hdecay : ∀ x : ℝ^2, 0 < x 1 → |G.omega x| ≤ C * (1 + ‖x‖) ^ (-β))
    (hψ : IsHalfPlaneStream G.omega ψ) (hg : ∀ j, ContDiff ℝ 2 (g.component j))
    (hres : ∀ j, VanishesToOrder 3
      (fun x ↦ g.component j x - (P.linearizedOperator G ψ).component j x)) :
    (∂[0] (∂[1] g.omega)) 0 = P.jetRateOmega * (∂[0] (∂[1] G.omega)) 0 +
        (∂[0] (∂[1] G.eta)) 0 + streamStrain ψ * mixedDerivAtOrigin P.vorticity ∧
      (∂[0] (∂[1] g.eta)) 0 = P.jetRateTheta * (∂[0] (∂[1] G.eta)) 0 +
        streamStrain ψ * mixedDerivAtOrigin P.state.eta ∧
      (∂[0] (∂[0] g.xi)) 0 = P.jetRateTheta * (∂[0] (∂[0] G.xi)) 0 +
        streamStrain ψ * mixedDerivAtOrigin P.state.eta := by
  have hGω : ContDiff ℝ 3 G.omega := hG 0
  have hGη : ContDiff ℝ 3 G.eta := hG 1
  have hGξ : ContDiff ℝ 3 G.xi := hG 2
  -- Part I (4.59b): `ũ = O(|x|³)` and `∇ũ = O(|x|²)`, so the velocity terms are `O(|x|³)`
  obtain ⟨vu, vv, vux, vuy, vvx⟩ :=
    hψ.vanishesToOrder_strainFreeVelocity_of_quadratic hGω hoddω hβ hdecay (h2 0)
  obtain ⟨Vω, Vη, Vξ⟩ := hP.velocityTerms_isBigO vu vv vux vuy vvx
  have jω := oddJet hGω hoddω
  have jη := oddJet hGη hoddη
  have jξ := evenAxisJet hGξ hevenξ haxis
  -- the first derivatives of `G_ω` and `G_η` vanish at the origin
  obtain ⟨-, hω1⟩ := (h2 0).eq_zero_of_two ((hGω.differentiable (by norm_num)) 0)
  obtain ⟨-, hη1⟩ := (h2 1).eq_zero_of_two ((hGη.differentiable (by norm_num)) 0)
  have tωx : Tendsto (∂[0] G.omega) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have := tendsto_iteratedPartialDeriv_of_contDiff hGω [0] (by norm_num)
    rwa [show iteratedPartialDeriv [0] G.omega 0 = 0 from hω1 0] at this
  have tηx : Tendsto (∂[0] G.eta) (𝓝[upperHalfPlane] 0) (𝓝 0) := by
    have := tendsto_iteratedPartialDeriv_of_contDiff hGη [0] (by norm_num)
    rwa [show iteratedPartialDeriv [0] G.eta 0 = 0 from hη1 0] at this
  -- the fields that enter the local part are `C²` up to the boundary
  have hPs := hP.isJetStream
  have sψ : ∀ l : List (Fin 2), l.length ≤ 2 →
      IsSmoothToBoundary 2 (iteratedPartialDeriv l P.streamFunction) := fun l hl ↦ by
    obtain ⟨F, hF, hEq⟩ := hPs.smooth
    have h := eqOn_iteratedPartialDeriv isOpen_upperHalfPlane
      Boussinesq.upperHalfPlane_subset_closed (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1) l
      (m := 2) (f := F)
      (hF.of_le (by exact_mod_cast (by omega : l.length + 2 ≤ 4)))
    refine ⟨_, h.2, fun x hx ↦ ?_⟩
    rw [← h.1 hx]
    exact ((eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hEq).iteratedPartialDeriv
      l).eq_of_nhds
  have sG : ∀ (f : ℝ^2 → ℝ), ContDiff ℝ 3 f → ∀ i : Fin 2, IsSmoothToBoundary 2 (∂[i] f) :=
    fun f hf i ↦ IsSmoothToBoundary.of_contDiff (contDiff_partialDeriv_of_succ (m := 2) hf)
  have sc := fun i : Fin 2 ↦ (IsSmoothToBoundary.coord (k := 2) i)
  have sω := (hP.oddVorticity.smooth.mono (m := 2) (by norm_num))
  have sω' := fun i : Fin 2 ↦ ((hP.oddVorticity.smooth.partialDeriv (k := 3) i).mono
    (m := 2) (by norm_num))
  have sθ' := fun i : Fin 2 ↦ ((hP.evenTemperature.smooth.partialDeriv (k := 3) i).mono
    (m := 2) (by norm_num))
  have sθ'' := fun i j : Fin 2 ↦ (((hP.evenTemperature.smooth.partialDeriv (k := 3) j).partialDeriv
    (k := 2) i))
  set c := streamStrain ψ
  -- the three components follow the same steps; the comments are in the first one
  refine ⟨?_, ?_, ?_⟩
  · -- the vorticity component
    set R := rescaledVorticityTendency P.spatialRate P.vorticityRate G.omega G.eta
      P.streamFunction with hR
    -- the local part `R_ω + c_ω(ψ) f̄_{c_ω,1}` is `C²` up to the boundary
    have hRs : IsSmoothToBoundary 2 R := by
      have : R = fun x ↦ P.vorticityRate * G.omega x + G.eta x -
          ((P.spatialRate * x 0 - (∂[1] P.streamFunction) x) * (∂[0] G.omega) x +
            (P.spatialRate * x 1 + (∂[0] P.streamFunction) x) * (∂[1] G.omega) x) := by
        funext x
        rw [hR, rescaledVorticityTendency, Boussinesq.advectiveDerivative_rescaled_eq]
      rw [this]
      exact (((IsSmoothToBoundary.of_contDiff (hGω.of_le (by norm_num))).const_mul _).add
        (IsSmoothToBoundary.of_contDiff (hGη.of_le (by norm_num)))).sub
        ((((sc 0).const_mul _).sub (sψ [1] (by norm_num))).mul (sG _ hGω 0) |>.add
          ((((sc 1).const_mul _).add (sψ [0] (by norm_num))).mul (sG _ hGω 1)))
    have hFs : IsSmoothToBoundary 2 P.strainRange.omega :=
      ((sω.sub ((sc 0).mul (sω' 0))).add ((sc 1).mul (sω' 1))).congr
        (P.strainRange_eqOn.1).symm
    have hLs : IsSmoothToBoundary 2 (fun x ↦ R x + c * P.strainRange.omega x) :=
      hRs.add (hFs.const_mul c)
    -- `g_ω` differs from the local part by `O(|x|³)`: the hypothesis on `g` and the velocity term
    have ho : (fun x ↦ g.omega x - (R x + c * P.strainRange.omega x)) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) := by
      refine ((isBigO_mono (hres 0)).sub Vω).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [PerturbationState.component_zero]
      rw [linearizedOperator_omega_eq P G ψ hx]
      ring
    -- the jet of the tendency, then of the local part with the jet of the strain range
    have hJ := Boussinesq.tendsto_mixedDeriv_vorticityTendency P.spatialRate P.vorticityRate
      jω (jη.smooth.mono (by norm_num)) hPs tωx
      (tendsto_iteratedPartialDeriv_of_contDiff hGω [0, 1] (by norm_num))
      (tendsto_iteratedPartialDeriv_of_contDiff hGη [0, 1] (by norm_num)) hP.tendsto_strain
      hP.tendsto_uxy
    have hsum := eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane hRs.contDiffOn
      (hFs.const_mul c).contDiffOn 0 1
    have hlim : Tendsto (∂[0] (∂[1] (fun x ↦ R x + c * P.strainRange.omega x)))
        (𝓝[upperHalfPlane] 0) (𝓝 ((P.vorticityRate - 2 * P.spatialRate) *
          iteratedPartialDeriv [0, 1] G.omega 0 - xDerivAtOrigin P.vorticity * 0 +
          iteratedPartialDeriv [0, 1] G.eta 0 + c * mixedDerivAtOrigin P.vorticity)) := by
      refine (hJ.add ?_).congr' (eventuallyEq_nhdsWithin_of_eqOn hsum.symm)
      rw [partialDeriv_partialDeriv_const_mul]
      exact hP.tendsto_mixedDeriv_strainRange_omega.const_mul c
    -- two functions `C²` up to the boundary that differ by `O(|x|³)` have the same jets
    have := Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO
      (show ContDiff ℝ 2 g.omega from hg 0) hLs ho 1 0 hlim
    rw [this, jetRateOmega]
    change _ = _ * (∂[0] (∂[1] G.omega)) 0 + (∂[0] (∂[1] G.eta)) 0 + _
    simp only [iteratedPartialDeriv, mul_zero, sub_zero]
  · -- the η component
    set R := rescaledEtaTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction
      with hR
    have hRs : IsSmoothToBoundary 2 R := by
      rw [hR, Boussinesq.rescaledEtaTendency_eq]
      exact ((((IsSmoothToBoundary.const _).add (sψ [0, 1] (by norm_num))).mul
        (IsSmoothToBoundary.of_contDiff (hGη.of_le (by norm_num)))).sub
        ((sψ [0, 0] (by norm_num)).mul
          (IsSmoothToBoundary.of_contDiff (hGξ.of_le (by norm_num))))).sub
        ((((sc 0).const_mul _).sub (sψ [1] (by norm_num))).mul (sG _ hGη 0) |>.add
          ((((sc 1).const_mul _).add (sψ [0] (by norm_num))).mul (sG _ hGη 1)))
    have hFs : IsSmoothToBoundary 2 P.strainRange.eta :=
      (((sθ' 0).sub ((sc 0).mul (sθ'' 0 0))).add ((sc 1).mul (sθ'' 1 0))).congr
        (P.strainRange_eqOn.2.1).symm
    have hLs : IsSmoothToBoundary 2 (fun x ↦ R x + c * P.strainRange.eta x) :=
      hRs.add (hFs.const_mul c)
    have ho : (fun x ↦ g.eta x - (R x + c * P.strainRange.eta x)) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) := by
      refine ((isBigO_mono (hres 1)).sub Vη).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [PerturbationState.component_one]
      rw [linearizedOperator_eta_eq P G ψ hx]
      ring
    have hJ := Boussinesq.tendsto_mixedDeriv_etaTendency P.spatialRate P.temperatureRate jη
      (evenAxisJet (hGξ.of_le (by norm_num)) hevenξ haxis) hPs tηx
      (tendsto_iteratedPartialDeriv_of_contDiff hGη [0, 1] (by norm_num)) hP.tendsto_strain
      hP.tendsto_uxy
    have hsum := eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane hRs.contDiffOn
      (hFs.const_mul c).contDiffOn 0 1
    have hlim : Tendsto (∂[0] (∂[1] (fun x ↦ R x + c * P.strainRange.eta x)))
        (𝓝[upperHalfPlane] 0) (𝓝 ((P.temperatureRate - 3 * P.spatialRate -
          originLimit (P.velocityDeriv 0 0)) * iteratedPartialDeriv [0, 1] G.eta 0 -
          2 * xDerivAtOrigin P.vorticity * 0 + c * mixedDerivAtOrigin P.state.eta)) := by
      refine (hJ.add ?_).congr' (eventuallyEq_nhdsWithin_of_eqOn hsum.symm)
      rw [partialDeriv_partialDeriv_const_mul]
      exact hP.tendsto_mixedDeriv_strainRange_eta.const_mul c
    have := Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO
      (show ContDiff ℝ 2 g.eta from hg 1) hLs ho 1 0 hlim
    rw [this, temperatureRate_sub, jetRateTheta]
    change _ = _ * (∂[0] (∂[1] G.eta)) 0 + _
    simp only [iteratedPartialDeriv, mul_zero, sub_zero]
  · -- the ξ component
    set R := rescaledXiTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction
      with hR
    have hRs : IsSmoothToBoundary 2 R := by
      rw [hR, Boussinesq.rescaledXiTendency_eq]
      exact ((((IsSmoothToBoundary.const _).sub (sψ [1, 0] (by norm_num))).mul
        (IsSmoothToBoundary.of_contDiff (hGξ.of_le (by norm_num)))).add
        ((sψ [1, 1] (by norm_num)).mul
          (IsSmoothToBoundary.of_contDiff (hGη.of_le (by norm_num))))).sub
        ((((sc 0).const_mul _).sub (sψ [1] (by norm_num))).mul (sG _ hGξ 0) |>.add
          ((((sc 1).const_mul _).add (sψ [0] (by norm_num))).mul (sG _ hGξ 1)))
    have hFs : IsSmoothToBoundary 2 P.strainRange.xi :=
      ((((sθ' 1).const_mul 3).sub ((sc 0).mul (sθ'' 0 1))).add ((sc 1).mul (sθ'' 1 1))).congr
        (P.strainRange_eqOn.2.2).symm
    have hLs : IsSmoothToBoundary 2 (fun x ↦ R x + c * P.strainRange.xi x) :=
      hRs.add (hFs.const_mul c)
    have ho : (fun x ↦ g.xi x - (R x + c * P.strainRange.xi x)) =O[𝓝[upperHalfPlane] 0]
        (fun x ↦ ‖x‖ ^ 3) := by
      refine ((isBigO_mono (hres 2)).sub Vξ).congr' ?_ EventuallyEq.rfl
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [PerturbationState.component_two]
      rw [linearizedOperator_xi_eq hP G ψ hx]
      ring
    have hJ := Boussinesq.tendsto_partialDeriv_partialDeriv_xiTendency P.spatialRate
      P.temperatureRate (oddJet (hGη.of_le (by norm_num)) hoddη) jξ hPs tηx
      (tendsto_iteratedPartialDeriv_of_contDiff hGξ [0, 0] (by norm_num)) hP.tendsto_strain
      hP.tendsto_uxy
    have hsum := eqOn_partialDeriv_partialDeriv_add isOpen_upperHalfPlane hRs.contDiffOn
      (hFs.const_mul c).contDiffOn 0 0
    have hlim : Tendsto (∂[0] (∂[0] (fun x ↦ R x + c * P.strainRange.xi x)))
        (𝓝[upperHalfPlane] 0) (𝓝 ((P.temperatureRate - 3 * P.spatialRate -
          originLimit (P.velocityDeriv 0 0)) * iteratedPartialDeriv [0, 0] G.xi 0 -
          2 * xDerivAtOrigin P.vorticity * 0 + c * mixedDerivAtOrigin P.state.eta)) := by
      refine (hJ.add ?_).congr' (eventuallyEq_nhdsWithin_of_eqOn hsum.symm)
      rw [partialDeriv_partialDeriv_const_mul]
      exact hP.tendsto_xxDeriv_strainRange_xi.const_mul c
    have := Boussinesq.IsSmoothToBoundary.partialDeriv_partialDeriv_eq_of_isBigO
      (show ContDiff ℝ 2 g.xi from hg 2) hLs ho 0 0 hlim
    rw [this, temperatureRate_sub, jetRateTheta]
    change _ = _ * (∂[0] (∂[0] G.xi)) 0 + _
    simp only [iteratedPartialDeriv, mul_zero, sub_zero]

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
