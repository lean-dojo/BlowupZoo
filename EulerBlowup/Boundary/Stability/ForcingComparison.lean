/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.FiniteRank.DuhamelVanishing
public import EulerBlowup.Boundary.Stability.InnerComparisons
public import EulerBlowup.Boundary.Stability.RemainderTendency
public import EulerBlowup.Boundary.Stability.NonlinearModes
public import EulerBlowup.Boundary.Stability.JetIdentity
public import EulerBlowup.Boundary.LocalTheory.WallLawVelocity
public import BoussinesqBlowup.Boundary.Stability.SplitState
public import BoussinesqBlowup.Boundary.Stream.DecayingStream
import PDE.Analysis.Calculus.HolderInterpolation
import PDE.FDeriv.PartialDeriv.WithinVanishing
import PDE.Fluid.Incompressible.HalfPlane.VelocityBoundary
import BoussinesqBlowup.Boundary.Stability.VelocityModes

/-!
# The one-point forcing of the Euler split as a Boussinesq forcing plus comparisons

## Motivation

The Boussinesq estimates bound the forcing of each component of the energy by a budget. The
forcing of the same component along the Euler flow is a different expression. Is it the
Boussinesq forcing of the same state plus terms that are each a difference of an Euler term and
its Boussinesq counterpart? This module proves the identity (step 4 of the Euler outline, the
comparison of Part I, Sections 6.4.4-6.4.9; questions `bb-steps` and `bb-euler`).

## The idea

Along a split history of the rescaled Euler system, the one-point component `W₁ᵢ ρ` of `E_{4,m}`
solves its equation along the particle field with the Boussinesq damping and the Euler forcing
`SplitHistory.weightedForcing` (`OnePointComponents.lean`). This module writes that forcing at a
fixed time and point as the Boussinesq forcing `FrozenProfile.weightedForcing` of the same state,
with half-plane streams `ψ` of `ω`, `ψ₂` of `ω̂₂` and `ψ₁ = ψ - ψ₂` of `ω₁` and the residual
operator of the Euler coefficients, plus `ρ` times the comparison forcing and the transport of
the weight by the velocity difference (Chen and Hou, Part I, Sections 6.4.4-6.4.9):

`F^E(ρ) = F^B(ρ) + ρ Comp + W₁ᵢ Dρ(Δv)`.

The comparison forcing `Comp` collects the Euler terms minus the Boussinesq terms: the
jet-corrected residual difference `F̄ - F̄_2D` (the Boussinesq profile is a numerical
approximation, so `F̄_2D` is a forcing on both sides), the jet-corrected difference of the
linearizations on `Ŵ₂`, the difference of the diagonal rates, the coupling difference on `W₁`, the
difference of the stretchings of `W₁`, the jet-corrected difference of the velocity terms on `Ŵ₂`,
and the differences of the coefficients of the linear modes. `Δv` is the profile velocity
difference plus the perturbation velocity difference. The identity is algebraic at the fixed
time: it uses the normalization of the rescaled solution, the split, the derivatives of the
streams at the point, and the modified system of the Boussinesq estimates
(`FrozenProfile.Spec.modifiedSystem_eq`); no evolution equation enters.

## Main results

* `rescaledStretch c φ G`, `rateDifference P c Ψ G`, `velocityTermDifference c φ ψ G`
  (definitions): the stretching of a state `G` by the rescaled velocity of `φ`, the difference of
  the diagonal rates of the Euler and the Boussinesq linearizations on `G`, and the jet-corrected
  difference of the Euler and the planar velocity terms on `G`.
* `SplitHistory.comparisonForcing`, `SplitHistory.velocityDifference` (definitions): `Comp` and
  `Δv` at a time, for a half-plane stream `ψ` of `ω`.
* `SplitHistory.IsComparisonPoint` (a structure): the facts at one time and point that the
  identity uses.
* `SplitHistory.IsComparisonPoint.weightedForcing_eq`: the identity
  `F^E(ρ) = F^B(ρ) + ρ Comp + W₁ᵢ Dρ(Δv)` at a comparison point where `ρ` does not vanish (all
  profiles with `P.Spec`, all split histories, weights and components).
* `SplitHistory.IsComparisonPoint.remainderTendency_omega`, `..._eta`, `..._xi` and
  `SplitHistory.IsComparisonPoint.remainderTendency_component`: the material tendency of `W₁` as
  the Boussinesq right side plus the comparison forcing, in each component (the same scope).
* `SplitHistory.IsSupportedHistory.isComparisonPoint`: at every time of the horizon of a
  supported history with finite `E_{4,m}`, every point of the open upper half-plane off the axis
  `C_l x₁ = 1` is a comparison point (all supported histories, with `P.Spec` and the bundle).
* `Certificates.vanishesToOrder_duhamelSum_component`: a Duhamel sum of the modes vanishes to
  second order at the origin (all data with the bundle).

## Relations

The compared objects are those of `InnerComparisons.lean`; the Euler forcing and the tendency of
`W₁` are in `RemainderTendency.lean`; the coefficients of the nonlinear modes in
`NonlinearModes.lean` and their jets in `JetIdentity.lean`; the Boussinesq forcing and the
modified system in `BoussinesqBlowup/Boundary/Stability/SplitState.lean` and the modules it
imports.

The identity is the starting point of the forcing bounds: `OnePointBounds.lean` bounds the three
terms of the right side for the one-point components, `TwoPointBounds.lean`,
`TwoPointTendency.lean` and `ComparisonForcingHolder.lean` for the Hölder components, and
`StrainForcingIdentity.lean`, `StrainForcingComparison.lean` and `StrainForcingEstimate.lean` for
the scalars. `velocityTermDifference` is the object of the finite-rank velocity comparison
(`FiniteRankVelocityComparison.lean` and the modules `FiniteRankVelocity*`).

## What stays open

Nothing is estimated in this module: the size of `Comp` and of `Δv` is the subject of the
comparisons `InnerComparisons`, `OnePointComparisons` and `TwoPointComparisons`. The identity
needs the weight `ρ` to be nonzero at the point.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.73), (6.89)-(6.90) and
  Sections 6.4.4-6.4.9.
-/

@[expose] public noncomputable section

open IncompressibleFlow (uniqueDiffOn_closedUpper)
open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup PDE IncompressibleFlow
open scoped Topology

set_option linter.missingDocs true

/-! ### The compared terms -/

/-- The stretching of a state `G` by the rescaled velocity `u = (u, v)` of the stream `φ` at the
scale `c`, with the rate `c_ω = u_x(0)`: `(c_ω G₁, (2c_ω - u_x) G₂ - v_x G₃,
(2c_ω - v_y) G₃ - u_y G₂)`, the terms of the Euler nonlinearity other than the transport. The
rescaled velocity is not divergence free, so `v_y` is not `-u_x`. -/
def rescaledStretch (c : ℝ) (φ : ℝ^2 → ℝ) (G : PerturbationState) : PerturbationState where
  omega x := rescaledStrain c φ * G.omega x
  eta x := (2 * rescaledStrain c φ - (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x) *
      G.eta x - (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x * G.xi x
  xi x := (2 * rescaledStrain c φ - (∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 1) x) *
      G.xi x - (∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c φ y 0) x * G.eta x

/-- The difference of the diagonal rates of the Euler linearization (6.73) around the truncated
profile with the stream `Ψ` at the scale `c` and of the Boussinesq linearization, on a state `G`:
`(c̄_ω,E - c̄_ω) G₁`, `(2(c̄_ω,E - c̄_ω) - (ū_E,x - ū_x)) G₂` and
`(2(c̄_ω,E - c̄_ω) - (v̄_E,y + ū_x)) G₃`; for the Boussinesq profile `v̄_y = -ū_x`. -/
def rateDifference (P : FrozenProfile) (c : ℝ) (Ψ : ℝ^2 → ℝ) (G : PerturbationState) :
    PerturbationState where
  omega x := (profileVorticityRate P c Ψ - P.vorticityRate) * G.omega x
  eta x := (2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
      ((∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 0 0 x)) * G.eta x
  xi x := (2 * (profileVorticityRate P c Ψ - P.vorticityRate) -
      ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x + P.velocityDeriv 0 0 x)) * G.xi x

/-- **The jet-corrected difference of the velocity terms on a state `G`**: the Euler velocity term
of the rescaled velocity of `φ` (transport and `rescaledStretch`) minus the planar velocity term
`B_op(∇^⊥ψ, G)` of the half-plane stream `ψ`, minus the strain difference times the jets
`D²G(0) F̄_χ` that the nonlinear modes remove. On the finite-rank part this is the nonlinear
finite-rank comparison of Part I, Section 6.4.9. -/
def velocityTermDifference (c : ℝ) (φ ψ : ℝ^2 → ℝ) (G : PerturbationState) :
    PerturbationState :=
  ({ omega x := -(advectiveDerivative (rescaledVelocity c φ) G.omega x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v) G.omega x)
     eta x := -(advectiveDerivative (rescaledVelocity c φ) G.eta x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v) G.eta x)
     xi x := -(advectiveDerivative (rescaledVelocity c φ) G.xi x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v) G.xi x) } : PerturbationState) +
    (rescaledStretch c φ G - stretchTerm (streamVelocity ψ) (streamStrain ψ) G) -
    ∑ k, ((rescaledStrain c φ - streamStrain ψ) * G.originJet k) • nonlinearRange k

namespace SplitHistory

variable (S : SplitHistory) (P : FrozenProfile) (D : FiniteRankData) (χ : ℝ → ℝ) (ν : ℝ)

/-- **The comparison forcing** at time `t` for the half-plane stream `ψ` of the vorticity of the
perturbation: the Euler minus the Boussinesq terms of the material tendency of `W₁`, Part I,
Sections 6.4.4-6.4.9. With `c = C_l(t)`, the truncated profile `Q`, its stream `Ψ̄`, the streams
`φ` of `ω`, `φ₁` of `ω₁` and `φ₂ = φ - φ₁`, the half-plane streams `ψ₂` of `ω̂₂` and
`ψ₁ = ψ - ψ₂`: `jetCorrected(F̄ - F̄_2D) + jetCorrected(𝓛 Ŵ₂ - 𝓛_2D Ŵ₂) + (D_E - D_2D) W₁ +
(eulerCoupling - planarCoupling) W₁ + (stretch_E - stretch_2D) W₁ + velocityTermDifference(Ŵ₂) -
∑ᵢ (aᵢ(Ω(ω₁)) - aᵢ(ω₁)) F̄ᵢ`. -/
def comparisonForcing (ψ : ℝ^2 → ℝ) (t : ℝ) : PerturbationState :=
  jetCorrected (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
      P.residual) +
    jetCorrected (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
        (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
      P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)) +
    rateDifference P (S.scale t) (S.profileStream t) (S.remainder t) +
    (eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
        (S.remainderStream t) (S.remainder t) -
      planarCoupling P (S.remainder t) (fun y ↦ ψ y - S.modeStream t y)) +
    (rescaledStretch (S.scale t) (S.stream t) (S.remainder t) -
      stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.remainder t)) +
    velocityTermDifference (S.scale t) (S.stream t) ψ (S.finiteRankPart P D χ ν t) -
    ∑ i, (D.approx.functional i
        (mainSource (S.scale t) (S.remainder t).omega (S.remainderStream t)) -
      D.approx.functional i (S.remainder t).omega) • P.modeRange D.approx i

/-- The velocity difference `Δv = (ū_E - ū) + (u_E(φ) - ∇^⊥ψ)` at time `t`: the 3D velocity of the
truncated profile minus the Boussinesq profile velocity, plus the 3D velocity of the perturbation
minus the planar velocity of its half-plane stream `ψ`. -/
def velocityDifference (ψ : ℝ^2 → ℝ) (t : ℝ) (x : ℝ^2) : ℝ^2 :=
  (rescaledVelocity (S.scale t) (S.profileStream t) x - P.velocity x) +
    (rescaledVelocity (S.scale t) (S.stream t) x - planarStreamVelocity ψ x)

/-- **The facts at one time and point that relate the Euler and the Boussinesq forcings**: the
point lies in the open upper half-plane inside the wall radius; the rates are normalized
(`c_l = c̄_l`, `c_ω = c̄_ω,E + u_x(φ)(0)`, `c_θ = c_l + 2 c_ω`); the strain and the velocity are
additive in `φ = φ₁ + φ₂`; the streams, the profile and the temperature are regular at the point;
`W = W₁ + Ŵ₂` with differentiable components; the linear part of the finite-rank tendency is
`𝓛_2D Ŵ₂` with the stream `ψ₂`; the strains of the half-plane streams are the strain functionals;
the jets of `W` are those of `Ŵ₂`; the jets of the residual and of the operators on `Ŵ₂` are
additive; and the coefficients of the nonlinear modes agree on the directions of each mode. -/
structure IsComparisonPoint (ψ : ℝ^2 → ℝ) (t : ℝ) (x : ℝ^2) : Prop where
  /-- The point lies in the open upper half-plane. -/
  mem : x ∈ upperHalfPlane
  /-- The spatial rate is the profile rate. -/
  cl : S.cl t = P.spatialRate
  /-- The vorticity rate is `c̄_ω,E + u_x(φ)(0)`. -/
  cω : S.cω t = profileVorticityRate P (S.scale t) (S.profileStream t) +
    rescaledStrain (S.scale t) (S.stream t)
  /-- The temperature rate is `c_l + 2 c_ω`. -/
  cθ : S.cθ t = S.cl t + 2 * S.cω t
  /-- The strain is additive in `φ = φ₁ + φ₂`. -/
  strain : rescaledStrain (S.scale t) (S.stream t) =
    rescaledStrain (S.scale t) (S.remainderStream t) +
      rescaledStrain (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y)
  /-- The transport field is `c̄_l x + ū_E + u_E(φ₁) + u_E(φ₂)`. -/
  transport : transportField S.sol S.scale S.cl t = fun y ↦
    profileTransport P (S.scale t) (S.profileStream t) y +
      rescaledVelocity (S.scale t) (S.remainderStream t) y +
      rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y
  /-- The velocity of `φ` is `u_E(φ₁) + u_E(φ₂)`. -/
  velocity : rescaledVelocity (S.scale t) (S.stream t) = fun y ↦
    rescaledVelocity (S.scale t) (S.remainderStream t) y +
      rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y
  /-- The velocity of the profile stream is `C¹` at the point. -/
  profileVelocity : ContDiffAt ℝ 1 (rescaledVelocity (S.scale t) (S.profileStream t)) x
  /-- The velocity of `φ₁` is `C¹` at the point. -/
  remainderVelocity : ContDiffAt ℝ 1 (rescaledVelocity (S.scale t) (S.remainderStream t)) x
  /-- The velocity of `φ₂` is `C¹` at the point. -/
  modeVelocity : ContDiffAt ℝ 1
    (rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y)) x
  /-- The temperature of the truncated profile is `C²` at the point. -/
  profileTemperature : ContDiffAt ℝ 2 (truncatedProfile P χ ν).2 x
  /-- The material derivative of the temperature gradient in stretching form at the point. -/
  temperatureMaterial : ∀ k : Fin 2, S.temperatureGradientMaterial k t x =
    S.cθ t * (∂[k] fun y ↦ S.sol.temperature y t) x -
      fderiv ℝ (fun y ↦ S.sol.temperature y t) x
        ((∂[k] (transportField S.sol S.scale S.cl t)) x)
  /-- The temperature gradient is the profile gradient plus the perturbation at the point. -/
  temperature : ∀ k : Fin 2, (∂[k] fun y ↦ S.sol.temperature y t) x =
    (∂[k] (truncatedProfile P χ ν).2) x + (S.perturbation P χ ν t).component k.succ x
  /-- The split `W = W₁ + Ŵ₂`. -/
  split : S.perturbation P χ ν t = S.remainder t + S.finiteRankPart P D χ ν t
  /-- The components of `W₁` are differentiable at the point. -/
  differentiable₁ : ∀ j, DifferentiableAt ℝ ((S.remainder t).component j) x
  /-- The components of `Ŵ₂` are differentiable at the point. -/
  differentiable₂ : ∀ j, DifferentiableAt ℝ ((S.finiteRankPart P D χ ν t).component j) x
  /-- The linear part of the finite-rank tendency is `𝓛_2D Ŵ₂` with the stream `ψ₂`. -/
  linearPart : ∀ j, (D.linearPart P (S.coefficient P D χ ν) t).component j x =
    (P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).component j x
  /-- The strain of `ψ₁ = ψ - ψ₂` is `c_ω(ω₁)`. -/
  remainderStrain : streamStrain (fun y ↦ ψ y - S.modeStream t y) =
    strainAtOrigin (S.remainder t).omega
  /-- The strain of `ψ` is `c_ω(ω)`. -/
  perturbationStrain : streamStrain ψ = strainAtOrigin (S.perturbation P χ ν t).omega
  /-- The jets of `W` are those of `Ŵ₂`. -/
  originJet : (S.perturbation P χ ν t).originJet = (S.finiteRankPart P D χ ν t).originJet
  /-- The vorticity of `W₁` is odd in `x₁`. -/
  remainderOdd : IsTangentiallyOdd (S.remainder t).omega
  /-- `ψ₁ = ψ - ψ₂` is a half-plane stream of `ω₁`. -/
  remainderStream : IsHalfPlaneStream (S.remainder t).omega (fun y ↦ ψ y - S.modeStream t y)
  /-- The near-origin defect of the modified system vanishes. -/
  jetDefect : P.jetDefect D.approx (S.perturbation P χ ν t) (S.finiteRankPart P D χ ν t) ψ = 0
  /-- The jets of the residual and of the operators on `Ŵ₂` are additive. -/
  residualJet : ∀ k, S.residualJet P χ ν k t - P.residual.originJet k =
    (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
        P.residual).originJet k +
      (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
          (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
        P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).originJet k
  /-- The coefficient of the nonlinear mode of each direction is the jet of that direction: for
  the two modes of Part I, Appendix C.2.1, `a^E_nl,3 = a^E_nl,2`. -/
  coefficientGroup : ∀ j, S.coefficient P D χ ν (.inr (nonlinearGroup j)) t =
    S.jetCoefficient P χ ν j t

variable {S P D χ ν}

/-- **The nonlinear-mode coefficients against the jets of the comparisons**: at a comparison
point, `a^E_nl,k - a_nl,k(W) = D²ₖ(F̄ - F̄_2D)(0) + D²ₖ(𝓛Ŵ₂ - 𝓛_2D Ŵ₂)(0) +
(u_x(φ)(0) - c_ω(ψ)) D²ₖŴ₂(0)` in each of the three directions. -/
theorem IsComparisonPoint.jetCoefficient_sub {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}
    (h : S.IsComparisonPoint P D χ ν ψ t x) (k : Fin 3) :
    S.jetCoefficient P χ ν k t - P.nonlinearFunctional (S.perturbation P χ ν t) k =
      (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
          P.residual).originJet k +
        (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
            (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
          P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).originJet k +
        (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
          (S.finiteRankPart P D χ ν t).originJet k := by
  rw [S.jetCoefficient_sub_nonlinearFunctional, h.residualJet k, h.perturbationStrain,
    h.originJet]
  ring

/-- A component of a combination of states, evaluated at a point. -/
private theorem sum_smul_component_apply {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (G : ι → PerturbationState) (j : Fin 3) (x : ℝ^2) :
    (∑ i ∈ s, f i • G i).component j x = ∑ i ∈ s, f i * (G i).component j x := by
  rw [PerturbationState.sum_component, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]

/-- A component of the finite-rank forcing `∑_m a_m(t) F̄_m` at a point: the strain mode, the
linear modes and the nonlinear mode of the component, when the coefficient of the mode of the
direction `j` is `c`. -/
private theorem rangeForcing_component_apply (a : D.Mode → ℝ → ℝ) (t : ℝ) (j : Fin 3)
    (x : ℝ^2) {c : ℝ} (ha : a (.inr (nonlinearGroup j)) t = c) :
    (D.rangeForcing P a t).component j x =
      a (.inl none) t * P.strainRange.component j x +
        ∑ i, a (.inl (some i)) t * (P.modeRange D.approx i).component j x +
        c * (nonlinearRange j).component j x := by
  rw [FiniteRankData.rangeForcing, sum_smul_component_apply, Fintype.sum_sum_type,
    Fintype.sum_option]
  have h := sum_smul_nonlinearModeRange_component (fun k ↦ a (.inr k) t) j x
  rw [sum_smul_component_apply] at h
  simp only [FiniteRankData.range] at h ⊢
  rw [h, ha]

/-- **The vorticity part of the material tendency at a comparison point**: `T^E_ω` is the
Boussinesq right side `(𝓛 - 𝓚₁ - 𝓚₂) W₁ + 𝓝(W) + F̄_2D - NF(W) - 𝓡` of the modified system with
the planar streams, plus the transport of `ω₁` by `c̄_l x + ū^N + U`, plus the comparison
forcing. -/
theorem IsComparisonPoint.remainderTendency_omega (hP : P.Spec) {ψ : ℝ^2 → ℝ} {t : ℝ}
    {x : ℝ^2} (h : S.IsComparisonPoint P D χ ν ψ t x) :
    (S.remainderTendency P D χ ν t).omega x =
      (P.linearizedOperator (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) -
          strainAtOrigin (S.remainder t).omega • P.strainRange -
          ∑ i, D.approx.functional i (S.remainder t).omega • P.modeRange D.approx i +
          nonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ + P.residual -
          ∑ k, P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k •
            nonlinearRange k -
          residualOperator P D (S.coefficient P D χ ν) t).omega x +
        (advectiveDerivativeWithin P.numericalTransport (S.remainder t).omega {y | 0 ≤ y 1} x +
          transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
            (S.remainder t).omega x) +
        (S.comparisonForcing P D χ ν ψ t).omega x := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  -- the planar side: the transport splits over `W₁ + Ŵ₂`, the transport of `W₁` cancels
  have hu := (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1) x hx0
  have hadd : ∀ k : Fin 2, partialDerivWithin k
      ((S.remainder t).omega + (S.finiteRankPart P D χ ν t).omega) {y | 0 ≤ y 1} x =
      partialDerivWithin k (S.remainder t).omega {y | 0 ≤ y 1} x +
        partialDerivWithin k (S.finiteRankPart P D χ ν t).omega {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (h.differentiable₁ 0).differentiableWithinAt
      (h.differentiable₂ 0).differentiableWithinAt
  have htr := hP.advectiveDerivativeWithin_transport_eq hx0 (S.remainder t).omega
  -- the values of the solution at the point
  have hW : ∀ j, (S.perturbation P χ ν t).component j x =
      (S.remainder t).component j x + (S.finiteRankPart P D χ ν t).component j x := fun j ↦ by
    rw [h.split, PerturbationState.add_component, Pi.add_apply]
  have hω : S.sol.vorticity x t = (truncatedProfile P χ ν).1 x + (S.remainder t).omega x +
      (S.finiteRankPart P D χ ν t).omega x := by
    have h0 := hW 0
    simp only [PerturbationState.component_zero] at h0
    have h1 : (S.perturbation P χ ν t).omega x =
        S.sol.vorticity x t - (truncatedProfile P χ ν).1 x := rfl
    linarith
  have hθ : (∂[(0 : Fin 2)] fun y ↦ S.sol.temperature y t) x =
      (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x + (S.remainder t).eta x +
        (S.finiteRankPart P D χ ν t).eta x := by
    have h1 := h.temperature 0
    have h0 := hW 1
    simp only [PerturbationState.component_one] at h0
    rw [h1]
    change _ + (S.perturbation P χ ν t).eta x = _
    rw [h0]
    ring
  have hl : (D.linearPart P (S.coefficient P D χ ν) t).omega x =
      (P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).omega x :=
    h.linearPart 0
  have hb := h.jetCoefficient_sub 0
  rw [h.split] at hb
  have hr := rangeForcing_component_apply (P := P) (D := D) (S.coefficient P D χ ν) t 0 x
    (h.coefficientGroup 0)
  simp only [PerturbationState.component_zero] at hr
  have hjc : ∀ G : PerturbationState, (jetCorrected G).omega x =
      G.omega x - G.originJet 0 * (nonlinearRange 0).omega x := fun G ↦ by
    have e := sum_smul_nonlinearRange_component (fun k ↦ G.originJet k) 0 x
    simp only [PerturbationState.component_zero] at e
    rw [jetCorrected, PerturbationState.sub_omega, Pi.sub_apply, e]
  have hvt : (velocityTermDifference (S.scale t) (S.stream t) ψ
      (S.finiteRankPart P D χ ν t)).omega x =
      -(advectiveDerivative (rescaledVelocity (S.scale t) (S.stream t))
          (S.finiteRankPart P D χ ν t).omega x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v)
          (S.finiteRankPart P D χ ν t).omega x) +
      (rescaledStrain (S.scale t) (S.stream t) * (S.finiteRankPart P D χ ν t).omega x -
        streamStrain ψ * (S.finiteRankPart P D χ ν t).omega x) -
      (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet 0 * (nonlinearRange 0).omega x := by
    have e := sum_smul_nonlinearRange_component
      (fun k ↦ (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet k) 0 x
    simp only [PerturbationState.component_zero] at e
    simp only [velocityTermDifference, PerturbationState.sub_omega, PerturbationState.add_omega,
      Pi.sub_apply, Pi.add_apply, e, rescaledStretch, stretchTerm]
  have hmodes : ∀ f : Fin D.approx.rank → ℝ,
      (∑ i, f i • P.modeRange D.approx i).omega x =
        ∑ i, f i * (P.modeRange D.approx i).omega x := fun f ↦ by
    have e := sum_smul_component_apply Finset.univ f (P.modeRange D.approx) 0 x
    simpa using e
  have hnl := sum_smul_nonlinearRange_component
    (fun k ↦ P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k) 0 x
  simp only [PerturbationState.component_zero] at hnl
  -- the comparison forcing with its jets as numbers
  simp only [comparisonForcing, PerturbationState.add_omega, PerturbationState.sub_omega,
    Pi.add_apply, Pi.sub_apply, hjc, hvt, hmodes]
  generalize (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
    P.residual).originJet 0 = J₁ at hb ⊢
  generalize (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
    (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
    P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).originJet 0 = J₂ at hb ⊢
  generalize (S.finiteRankPart P D χ ν t).originJet 0 = J₃ at hb ⊢
  -- every term at the point
  simp only [SplitHistory.remainderTendency, SplitHistory.finiteRankMaterial,
    SplitHistory.finiteRankTendency, PerturbationState.component_zero,
    PerturbationState.add_omega, PerturbationState.smul_omega,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, hl, h.transport, map_add, hnl, hadd,
    h.velocity, advectiveDerivative, rescaledResidual, rescaledLinearization, rateDifference,
    eulerCoupling, planarCoupling, rescaledStretch, stretchTerm, FrozenProfile.linearizedOperator,
    nonlinearTerm, velocityTerm, htr, FrozenProfile.modifiedVelocity, transportTerm, hω, hθ,
    h.cω, SplitHistory.coefficient, modifiedCoefficient, sub_mul, Finset.sum_sub_distrib]
  linear_combination (-(nonlinearRange 0).omega x) * hb +
    (truncatedProfile P χ ν).1 x * h.strain - P.strainRange.omega x * h.remainderStrain

/-! ### The temperature parts -/

/-- A component of a `C¹` vector field is differentiable. -/
private theorem differentiableAt_component {b : ℝ^2 → ℝ^2} {x : ℝ^2} (hb : ContDiffAt ℝ 1 b x)
    (l : Fin 2) : DifferentiableAt ℝ (fun y ↦ b y l) x :=
  (EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).differentiableAt.comp x (hb.differentiableAt one_ne_zero)

/-- The advection of a `C²` function by a `C¹` field is differentiable. -/
private theorem differentiableAt_advectiveDerivative {b : ℝ^2 → ℝ^2} {f : ℝ^2 → ℝ} {x : ℝ^2}
    (hb : ContDiffAt ℝ 1 b x) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (advectiveDerivative b f) x := by
  have e : advectiveDerivative b f = fun y ↦ b y 0 * (∂[(0 : Fin 2)] f) y +
      b y 1 * (∂[(1 : Fin 2)] f) y := by
    funext y
    rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
  have h2 : ∀ l : Fin 2, DifferentiableAt ℝ (∂[l] f) x := fun l ↦
    ((contDiffAt_partialDeriv 1 hf l).differentiableAt one_ne_zero)
  rw [e]
  exact ((differentiableAt_component hb 0).mul (h2 0)).add
    ((differentiableAt_component hb 1).mul (h2 1))

/-- The derivative of `-f + c g`. -/
private theorem partialDeriv_neg_add_mul {f g : ℝ^2 → ℝ} {x : ℝ^2}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (c : ℝ) (k : Fin 2) :
    (∂[k] fun y ↦ -f y + c * g y) x = -(∂[k] f) x + c * (∂[k] g) x := by
  rw [show (∂[k] fun y ↦ -f y + c * g y) x =
      (∂[k] fun y ↦ -f y) x + (∂[k] fun y ↦ c * g y) x from
    partialDeriv_add hf.neg (hg.const_mul c)]
  have h1 : (∂[k] fun y ↦ -f y) x = -(∂[k] f) x := partialDeriv_neg
  have h2 : (∂[k] fun y ↦ c * g y) x = c * (∂[k] g) x := by
    have := partialDeriv_const_smul c (f := g) (i := k) (x := x)
    simpa using this
  rw [h1, h2]

variable {ψ : ℝ^2 → ℝ} {t : ℝ} {x : ℝ^2}

/-- The profile transport `c̄_l x + ū_E` is `C¹` at a comparison point. -/
theorem IsComparisonPoint.contDiffAt_profileTransport (h : S.IsComparisonPoint P D χ ν ψ t x) :
    ContDiffAt ℝ 1 (profileTransport P (S.scale t) (S.profileStream t)) x :=
  (contDiffAt_id.const_smul P.spatialRate).add h.profileVelocity

/-- The components of the profile transport and their derivatives. -/
theorem IsComparisonPoint.partialDeriv_profileTransport (h : S.IsComparisonPoint P D χ ν ψ t x)
    (k l : Fin 2) :
    (∂[k] fun y ↦ profileTransport P (S.scale t) (S.profileStream t) y l) x =
      (if k = l then P.spatialRate else 0) +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y l) x := by
  have e : (fun y ↦ profileTransport P (S.scale t) (S.profileStream t) y l) =
      fun y ↦ P.spatialRate * y l + rescaledVelocity (S.scale t) (S.profileStream t) y l := by
    funext y
    simp [profileTransport]
  have hc : DifferentiableAt ℝ (fun y : ℝ^2 ↦ P.spatialRate * y l) x :=
    ((EuclideanSpace.proj l : ℝ^2 →L[ℝ] ℝ).differentiableAt).const_mul _
  rw [e, show (∂[k] fun y ↦ P.spatialRate * y l +
      rescaledVelocity (S.scale t) (S.profileStream t) y l) x =
      (∂[k] fun y : ℝ^2 ↦ P.spatialRate * y l) x +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y l) x from
    partialDeriv_add hc (differentiableAt_component h.profileVelocity l)]
  have h1 : (∂[k] fun y : ℝ^2 ↦ P.spatialRate * y l) x = if k = l then P.spatialRate else 0 := by
    have := partialDeriv_const_smul P.spatialRate (f := fun y : ℝ^2 ↦ y l) (i := k) (x := x)
    simp only [smul_eq_mul, partialDeriv_coord] at this
    rw [this]
    split_ifs <;> simp
  rw [h1]

/-- **The derivative of the transport field** at a comparison point: `∂ₖVₗ = c̄_l δₖₗ +
∂ₖū_E,ₗ + ∂ₖu_E(φ₁)ₗ + ∂ₖu_E(φ₂)ₗ`. -/
theorem IsComparisonPoint.partialDeriv_transport (h : S.IsComparisonPoint P D χ ν ψ t x)
    (k l : Fin 2) :
    (∂[k] (transportField S.sol S.scale S.cl t)) x l =
      (if k = l then P.spatialRate else 0) +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.profileStream t) y l) x +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.remainderStream t) y l) x +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t)
          (fun y ↦ S.stream t y - S.remainderStream t y) y l) x := by
  have hT := h.contDiffAt_profileTransport
  have hd : DifferentiableAt ℝ (transportField S.sol S.scale S.cl t) x := by
    rw [h.transport]
    exact ((hT.differentiableAt one_ne_zero).add
      (h.remainderVelocity.differentiableAt one_ne_zero)).add
      (h.modeVelocity.differentiableAt one_ne_zero)
  rw [partialDeriv_apply k l hd, h.transport]
  have e : (fun y ↦ (profileTransport P (S.scale t) (S.profileStream t) y +
      rescaledVelocity (S.scale t) (S.remainderStream t) y +
      rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y) l) =
      fun y ↦ profileTransport P (S.scale t) (S.profileStream t) y l +
        rescaledVelocity (S.scale t) (S.remainderStream t) y l +
        rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y l := by
    funext y
    simp
  have h3 := partialDeriv_add (i := k)
      (f := fun y ↦ profileTransport P (S.scale t) (S.profileStream t) y l +
        rescaledVelocity (S.scale t) (S.remainderStream t) y l)
      ((differentiableAt_component hT l).add (differentiableAt_component h.remainderVelocity l))
      (differentiableAt_component h.modeVelocity l)
  have h2 := partialDeriv_add (i := k) (differentiableAt_component hT l)
      (differentiableAt_component h.remainderVelocity l)
  simp only at h2 h3
  rw [e, h3, h2, h.partialDeriv_profileTransport]

/-- The derivatives of the velocity of `φ` split over `φ = φ₁ + φ₂` at a comparison point. -/
theorem IsComparisonPoint.partialDeriv_velocity (h : S.IsComparisonPoint P D χ ν ψ t x)
    (k l : Fin 2) :
    (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.stream t) y l) x =
      (∂[k] fun y ↦ rescaledVelocity (S.scale t) (S.remainderStream t) y l) x +
        (∂[k] fun y ↦ rescaledVelocity (S.scale t)
          (fun y ↦ S.stream t y - S.remainderStream t y) y l) x := by
  rw [h.velocity]
  have e : (fun y ↦ (rescaledVelocity (S.scale t) (S.remainderStream t) y +
      rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y) l) =
      fun y ↦ rescaledVelocity (S.scale t) (S.remainderStream t) y l +
        rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y l := by
    funext y
    simp
  rw [e]
  exact partialDeriv_add (differentiableAt_component h.remainderVelocity l)
      (differentiableAt_component h.modeVelocity l)

/-- The product rule for the advection of the profile temperature by a `C¹` field at a
comparison point. -/
theorem IsComparisonPoint.partialDeriv_advectiveDerivative
    (h : S.IsComparisonPoint P D χ ν ψ t x) {b : ℝ^2 → ℝ^2} (hb : ContDiffAt ℝ 1 b x)
    (k : Fin 2) :
    (∂[k] (advectiveDerivative b (truncatedProfile P χ ν).2)) x =
      (∂[k] fun y ↦ b y 0) x * (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x +
          b x 0 * (∂[(0 : Fin 2)] fun y ↦ (∂[k] (truncatedProfile P χ ν).2) y) x +
        ((∂[k] fun y ↦ b y 1) x * (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x +
          b x 1 * (∂[(1 : Fin 2)] fun y ↦ (∂[k] (truncatedProfile P χ ν).2) y) x) := by
  have e := PDE.partialDeriv_advectiveDerivative k b (truncatedProfile P χ ν).2 x hb
    h.profileTemperature
  rw [Fin.sum_univ_two] at e
  rw [partialDeriv_partialDeriv_comm_at (0 : Fin 2) k h.profileTemperature,
    partialDeriv_partialDeriv_comm_at (1 : Fin 2) k h.profileTemperature]
  exact e

/-- The derivative of the temperature residual of the truncated profile at a comparison point. -/
theorem IsComparisonPoint.partialDeriv_profileTemperatureResidual
    (h : S.IsComparisonPoint P D χ ν ψ t x) (k : Fin 2) :
    (∂[k] (profileTemperatureResidual P (truncatedProfile P χ ν) (S.scale t)
        (S.profileStream t))) x =
      -(∂[k] (advectiveDerivative (profileTransport P (S.scale t) (S.profileStream t))
          (truncatedProfile P χ ν).2)) x +
        (P.spatialRate + 2 * profileVorticityRate P (S.scale t) (S.profileStream t)) *
          (∂[k] (truncatedProfile P χ ν).2) x :=
  partialDeriv_neg_add_mul (differentiableAt_advectiveDerivative h.contDiffAt_profileTransport
    h.profileTemperature) (h.profileTemperature.differentiableAt (by norm_num)) _ k

/-- **The `η` part of the material tendency at a comparison point**: `T^E_η` is the Boussinesq
right side of the modified system with the planar streams, plus the transport of `η₁` by
`c̄_l x + ū^N + U`, plus the comparison forcing. -/
theorem IsComparisonPoint.remainderTendency_eta (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x) :
    (S.remainderTendency P D χ ν t).eta x =
      (P.linearizedOperator (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) -
          strainAtOrigin (S.remainder t).omega • P.strainRange -
          ∑ i, D.approx.functional i (S.remainder t).omega • P.modeRange D.approx i +
          nonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ + P.residual -
          ∑ k, P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k •
            nonlinearRange k -
          residualOperator P D (S.coefficient P D χ ν) t).eta x +
        (advectiveDerivativeWithin P.numericalTransport (S.remainder t).eta {y | 0 ≤ y 1} x +
          transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
            (S.remainder t).eta x) +
        (S.comparisonForcing P D χ ν ψ t).eta x := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  have hu := (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1) x hx0
  have hadd : ∀ k : Fin 2, partialDerivWithin k
      ((S.remainder t).eta + (S.finiteRankPart P D χ ν t).eta) {y | 0 ≤ y 1} x =
      partialDerivWithin k (S.remainder t).eta {y | 0 ≤ y 1} x +
        partialDerivWithin k (S.finiteRankPart P D χ ν t).eta {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (h.differentiable₁ 1).differentiableWithinAt
      (h.differentiable₂ 1).differentiableWithinAt
  have htr := hP.advectiveDerivativeWithin_transport_eq hx0 (S.remainder t).eta
  have hW : ∀ j, (S.perturbation P χ ν t).component j x =
      (S.remainder t).component j x + (S.finiteRankPart P D χ ν t).component j x := fun j ↦ by
    rw [h.split, PerturbationState.add_component, Pi.add_apply]
  have hθ : ∀ k : Fin 2, (∂[k] fun y ↦ S.sol.temperature y t) x =
      (∂[k] (truncatedProfile P χ ν).2) x + (S.remainder t).component k.succ x +
        (S.finiteRankPart P D χ ν t).component k.succ x := fun k ↦ by
    rw [h.temperature k, hW k.succ]
    ring
  have hθ0 := hθ 0
  have hθ1 := hθ 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PerturbationState.component_one,
    PerturbationState.component_two] at hθ0 hθ1
  have hl : (D.linearPart P (S.coefficient P D χ ν) t).eta x =
      (P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).eta x :=
    h.linearPart 1
  have hb := h.jetCoefficient_sub 1
  rw [h.split] at hb
  have hr := rangeForcing_component_apply (P := P) (D := D) (S.coefficient P D χ ν) t 1 x
    (h.coefficientGroup 1)
  simp only [PerturbationState.component_one] at hr
  have hjc : ∀ G : PerturbationState, (jetCorrected G).eta x =
      G.eta x - G.originJet 1 * (nonlinearRange 1).eta x := fun G ↦ by
    have e := sum_smul_nonlinearRange_component (fun k ↦ G.originJet k) 1 x
    simp only [PerturbationState.component_one] at e
    rw [jetCorrected, PerturbationState.sub_eta, Pi.sub_apply, e]
  have hvt : (velocityTermDifference (S.scale t) (S.stream t) ψ
      (S.finiteRankPart P D χ ν t)).eta x =
      -(advectiveDerivative (rescaledVelocity (S.scale t) (S.stream t))
          (S.finiteRankPart P D χ ν t).eta x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v)
          (S.finiteRankPart P D χ ν t).eta x) +
      ((rescaledStretch (S.scale t) (S.stream t) (S.finiteRankPart P D χ ν t)).eta x -
        (stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.finiteRankPart P D χ ν t)).eta x) -
      (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet 1 * (nonlinearRange 1).eta x := by
    have e := sum_smul_nonlinearRange_component
      (fun k ↦ (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet k) 1 x
    simp only [PerturbationState.component_one] at e
    simp only [velocityTermDifference, PerturbationState.sub_eta, PerturbationState.add_eta,
      Pi.sub_apply, Pi.add_apply, e]
  have hmodes : ∀ f : Fin D.approx.rank → ℝ,
      (∑ i, f i • P.modeRange D.approx i).eta x =
        ∑ i, f i * (P.modeRange D.approx i).eta x := fun f ↦ by
    have e := sum_smul_component_apply Finset.univ f (P.modeRange D.approx) 1 x
    simpa using e
  have hnl := sum_smul_nonlinearRange_component
    (fun k ↦ P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k) 1 x
  simp only [PerturbationState.component_one] at hnl
  -- the derivatives at the point
  have hV0 := h.partialDeriv_transport 0 0
  have hV1 := h.partialDeriv_transport 0 1
  have hv0 := h.partialDeriv_velocity 0 0
  have hv1 := h.partialDeriv_velocity 0 1
  have hpT := h.partialDeriv_advectiveDerivative h.contDiffAt_profileTransport 0
  have hp₁ := h.partialDeriv_advectiveDerivative h.remainderVelocity 0
  have hp₂ := h.partialDeriv_advectiveDerivative h.modeVelocity 0
  have hF := h.partialDeriv_profileTemperatureResidual 0
  have hT0 := h.partialDeriv_profileTransport 0 0
  have hT1 := h.partialDeriv_profileTransport 0 1
  simp only [ite_true, (by decide : ((0 : Fin 2) = 1) = False), ite_false, zero_add]
    at hV0 hV1 hT0 hT1
  -- the comparison forcing with its jets as numbers
  simp only [comparisonForcing, PerturbationState.add_eta, PerturbationState.sub_eta,
    Pi.add_apply, Pi.sub_apply, hjc, hvt, hmodes]
  generalize (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
    P.residual).originJet 1 = J₁ at hb ⊢
  generalize (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
    (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
    P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).originJet 1 = J₂ at hb ⊢
  generalize (S.finiteRankPart P D χ ν t).originJet 1 = J₃ at hb ⊢
  -- every term at the point
  simp only [SplitHistory.remainderTendency, h.temperatureMaterial 0,
    SplitHistory.finiteRankMaterial, SplitHistory.finiteRankTendency,
    PerturbationState.component_one, PerturbationState.add_eta, PerturbationState.add_xi,
    PerturbationState.smul_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, hl, hnl, hadd,
    rescaledResidual, rescaledLinearization, rateDifference, eulerCoupling, planarCoupling,
    rescaledStretch, stretchTerm, FrozenProfile.linearizedOperator, nonlinearTerm, velocityTerm,
    htr, FrozenProfile.modifiedVelocity, transportTerm, h.cθ, h.cl, h.cω,
    SplitHistory.coefficient, modifiedCoefficient, sub_mul, Finset.sum_sub_distrib, hF, hpT,
    hp₁, hp₂, hv0, hv1]
  simp only [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two, advectiveDerivative]
  simp only [hV0, hV1, hT0, hT1, hθ0, hθ1]
  simp only [h.transport, h.velocity, profileTransport, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (-(nonlinearRange 1).eta x) * hb +
    2 * (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x * h.strain -
    P.strainRange.eta x * h.remainderStrain

/-- **The `ξ` part of the material tendency at a comparison point**: `T^E_ξ` is the Boussinesq
right side of the modified system with the planar streams, plus the transport of `ξ₁` by
`c̄_l x + ū^N + U`, plus the comparison forcing. -/
theorem IsComparisonPoint.remainderTendency_xi (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x) :
    (S.remainderTendency P D χ ν t).xi x =
      (P.linearizedOperator (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) -
          strainAtOrigin (S.remainder t).omega • P.strainRange -
          ∑ i, D.approx.functional i (S.remainder t).omega • P.modeRange D.approx i +
          nonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ + P.residual -
          ∑ k, P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k •
            nonlinearRange k -
          residualOperator P D (S.coefficient P D χ ν) t).xi x +
        (advectiveDerivativeWithin P.numericalTransport (S.remainder t).xi {y | 0 ≤ y 1} x +
          transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
            (S.remainder t).xi x) +
        (S.comparisonForcing P D χ ν ψ t).xi x := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  have hu := (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1) x hx0
  have hadd : ∀ k : Fin 2, partialDerivWithin k
      ((S.remainder t).xi + (S.finiteRankPart P D χ ν t).xi) {y | 0 ≤ y 1} x =
      partialDerivWithin k (S.remainder t).xi {y | 0 ≤ y 1} x +
        partialDerivWithin k (S.finiteRankPart P D χ ν t).xi {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (h.differentiable₁ 2).differentiableWithinAt
      (h.differentiable₂ 2).differentiableWithinAt
  have htr := hP.advectiveDerivativeWithin_transport_eq hx0 (S.remainder t).xi
  have hW : ∀ j, (S.perturbation P χ ν t).component j x =
      (S.remainder t).component j x + (S.finiteRankPart P D χ ν t).component j x := fun j ↦ by
    rw [h.split, PerturbationState.add_component, Pi.add_apply]
  have hθ : ∀ k : Fin 2, (∂[k] fun y ↦ S.sol.temperature y t) x =
      (∂[k] (truncatedProfile P χ ν).2) x + (S.remainder t).component k.succ x +
        (S.finiteRankPart P D χ ν t).component k.succ x := fun k ↦ by
    rw [h.temperature k, hW k.succ]
    ring
  have hθ0 := hθ 0
  have hθ1 := hθ 1
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, PerturbationState.component_one,
    PerturbationState.component_two] at hθ0 hθ1
  have hl : (D.linearPart P (S.coefficient P D χ ν) t).xi x =
      (P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).xi x :=
    h.linearPart 2
  have hb := h.jetCoefficient_sub 2
  rw [h.split] at hb
  have hr := rangeForcing_component_apply (P := P) (D := D) (S.coefficient P D χ ν) t 2 x
    (h.coefficientGroup 2)
  simp only [PerturbationState.component_two] at hr
  have hjc : ∀ G : PerturbationState, (jetCorrected G).xi x =
      G.xi x - G.originJet 2 * (nonlinearRange 2).xi x := fun G ↦ by
    have e := sum_smul_nonlinearRange_component (fun k ↦ G.originJet k) 2 x
    simp only [PerturbationState.component_two] at e
    rw [jetCorrected, PerturbationState.sub_xi, Pi.sub_apply, e]
  have hvt : (velocityTermDifference (S.scale t) (S.stream t) ψ
      (S.finiteRankPart P D χ ν t)).xi x =
      -(advectiveDerivative (rescaledVelocity (S.scale t) (S.stream t))
          (S.finiteRankPart P D χ ν t).xi x -
        transportTerm (streamVelocity ψ .u) (streamVelocity ψ .v)
          (S.finiteRankPart P D χ ν t).xi x) +
      ((rescaledStretch (S.scale t) (S.stream t) (S.finiteRankPart P D χ ν t)).xi x -
        (stretchTerm (streamVelocity ψ) (streamStrain ψ) (S.finiteRankPart P D χ ν t)).xi x) -
      (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet 2 * (nonlinearRange 2).xi x := by
    have e := sum_smul_nonlinearRange_component
      (fun k ↦ (rescaledStrain (S.scale t) (S.stream t) - streamStrain ψ) *
        (S.finiteRankPart P D χ ν t).originJet k) 2 x
    simp only [PerturbationState.component_two] at e
    simp only [velocityTermDifference, PerturbationState.sub_xi, PerturbationState.add_xi,
      Pi.sub_apply, Pi.add_apply, e]
  have hmodes : ∀ f : Fin D.approx.rank → ℝ,
      (∑ i, f i • P.modeRange D.approx i).xi x =
        ∑ i, f i * (P.modeRange D.approx i).xi x := fun f ↦ by
    have e := sum_smul_component_apply Finset.univ f (P.modeRange D.approx) 2 x
    simpa using e
  have hnl := sum_smul_nonlinearRange_component
    (fun k ↦ P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k) 2 x
  simp only [PerturbationState.component_two] at hnl
  -- the derivatives at the point
  have hV0 := h.partialDeriv_transport 1 0
  have hV1 := h.partialDeriv_transport 1 1
  have hv0 := h.partialDeriv_velocity 1 0
  have hv1 := h.partialDeriv_velocity 1 1
  have hpT := h.partialDeriv_advectiveDerivative h.contDiffAt_profileTransport 1
  have hp₁ := h.partialDeriv_advectiveDerivative h.remainderVelocity 1
  have hp₂ := h.partialDeriv_advectiveDerivative h.modeVelocity 1
  have hF := h.partialDeriv_profileTemperatureResidual 1
  have hT0 := h.partialDeriv_profileTransport 1 0
  have hT1 := h.partialDeriv_profileTransport 1 1
  simp only [ite_true, (by decide : ((1 : Fin 2) = 0) = False), ite_false, zero_add]
    at hV0 hV1 hT0 hT1
  -- the comparison forcing with its jets as numbers
  simp only [comparisonForcing, PerturbationState.add_xi, PerturbationState.sub_xi,
    Pi.add_apply, Pi.sub_apply, hjc, hvt, hmodes]
  generalize (rescaledResidual P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t) -
    P.residual).originJet 2 = J₁ at hb ⊢
  generalize (rescaledLinearization P (truncatedProfile P χ ν) (S.scale t) (S.profileStream t)
    (fun y ↦ S.stream t y - S.remainderStream t y) (S.finiteRankPart P D χ ν t) -
    P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).originJet 2 = J₂ at hb ⊢
  generalize (S.finiteRankPart P D χ ν t).originJet 2 = J₃ at hb ⊢
  -- every term at the point
  simp only [SplitHistory.remainderTendency, h.temperatureMaterial 1,
    SplitHistory.finiteRankMaterial, SplitHistory.finiteRankTendency,
    PerturbationState.component_two, PerturbationState.add_eta, PerturbationState.add_xi,
    PerturbationState.smul_xi, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hr, hl, hnl, hadd,
    rescaledResidual, rescaledLinearization, rateDifference, eulerCoupling, planarCoupling,
    rescaledStretch, stretchTerm, FrozenProfile.linearizedOperator, nonlinearTerm, velocityTerm,
    htr, FrozenProfile.modifiedVelocity, transportTerm, h.cθ, h.cl, h.cω,
    SplitHistory.coefficient, modifiedCoefficient, sub_mul, Finset.sum_sub_distrib, hF, hpT,
    hp₁, hp₂, hv0, hv1]
  simp only [fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two, advectiveDerivative]
  simp only [hV0, hV1, hT0, hT1, hθ0, hθ1]
  simp only [h.transport, h.velocity, profileTransport, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  linear_combination (-(nonlinearRange 2).xi x) * hb +
    2 * (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x * h.strain -
    P.strainRange.xi x * h.remainderStrain

/-- **The material tendency at a comparison point**, all components: `T^E_i` is the Boussinesq
right side of the modified system plus the transport of `W₁ᵢ` by `c̄_l x + ū^N + U` plus the
comparison forcing. -/
theorem IsComparisonPoint.remainderTendency_component (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x) (i : Fin 3) :
    (S.remainderTendency P D χ ν t).component i x =
      (P.linearizedOperator (S.remainder t) (fun y ↦ ψ y - S.modeStream t y) -
          strainAtOrigin (S.remainder t).omega • P.strainRange -
          ∑ i, D.approx.functional i (S.remainder t).omega • P.modeRange D.approx i +
          nonlinearTerm (S.remainder t + S.finiteRankPart P D χ ν t) ψ + P.residual -
          ∑ k, P.nonlinearFunctional (S.remainder t + S.finiteRankPart P D χ ν t) k •
            nonlinearRange k -
          residualOperator P D (S.coefficient P D χ ν) t).component i x +
        (advectiveDerivativeWithin P.numericalTransport ((S.remainder t).component i)
            {y | 0 ≤ y 1} x +
          transportTerm (P.modifiedVelocity ψ .u) (P.modifiedVelocity ψ .v)
            ((S.remainder t).component i) x) +
        (S.comparisonForcing P D χ ν ψ t).component i x := by
  fin_cases i
  · exact h.remainderTendency_omega hP
  · exact h.remainderTendency_eta hP
  · exact h.remainderTendency_xi hP

/-- **The transport field against the Boussinesq transport** at a comparison point: componentwise,
`c_l x + u_tot = (c̄_l x + ū^N) + U + Δv` with the combined planar velocity
`U = u(ψ) + u(ε̄)` of the modified system. -/
theorem IsComparisonPoint.transportField_apply (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x) :
    transportField S.sol S.scale S.cl t x 0 = P.numericalTransport x 0 +
        P.modifiedVelocity ψ .u x + S.velocityDifference P ψ t x 0 ∧
      transportField S.sol S.scale S.cl t x 1 = P.numericalTransport x 1 +
        P.modifiedVelocity ψ .v x + S.velocityDifference P ψ t x 1 := by
  have hx0 : 0 ≤ x 1 := le_of_lt h.mem
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem h.mem
  obtain ⟨hv0, hv1⟩ := hP.velocity_eq_add hx0
  have hψ0 : partialDerivWithin 0 ψ {y | 0 ≤ y 1} x = (∂[(0 : Fin 2)] ψ) x :=
    partialDerivWithin_of_mem_nhds 0 hH
  have hψ1 : partialDerivWithin 1 ψ {y | 0 ≤ y 1} x = (∂[(1 : Fin 2)] ψ) x :=
    partialDerivWithin_of_mem_nhds 1 hH
  have hu := congrFun h.velocity x
  rw [h.transport]
  simp only [SplitHistory.velocityDifference, FrozenProfile.numericalTransport,
    FrozenProfile.modifiedVelocity, profileTransport, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, Pi.add_apply, hu, hv0, hv1, streamVelocity, hψ0, hψ1,
    planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one]
  constructor <;> ring

/-- **The Euler forcing as the Boussinesq forcing plus the comparisons**, Part I,
Sections 6.4.4-6.4.9: at a comparison point where the weight `ρ` does not vanish,
`F^E(ρ) = F^B(ρ) + ρ Comp + W₁ᵢ Dρ(Δv)`, with the Boussinesq weighted forcing `F^B` of the state
`(W₁, W, Ŵ₂)` with the planar streams `ψ₁ = ψ - ψ₂`, `ψ` and the residual operator of the Euler
coefficients. With this identity the Boussinesq budgets bound the Euler forcing up to the two
comparison terms. Proof: the tendency of `W₁` in each component
(`remainderTendency_component`) and the transport field written with the Boussinesq transport
(`transportField_apply`). -/
theorem IsComparisonPoint.weightedForcing_eq (hP : P.Spec)
    (h : S.IsComparisonPoint P D χ ν ψ t x) {ρ : ℝ^2 → ℝ} (hρ : ρ x ≠ 0) (i : Fin 3) :
    S.weightedForcing P D χ ν ρ i x t =
      P.weightedForcing D.approx (S.remainder t) (S.perturbation P χ ν t)
          (S.finiteRankPart P D χ ν t) (residualOperator P D (S.coefficient P D χ ν) t)
          (fun y ↦ ψ y - S.modeStream t y) ψ ρ i x +
        ρ x * (S.comparisonForcing P D χ ν ψ t).component i x +
        (S.remainder t).component i x * fderiv ℝ ρ x (S.velocityDifference P ψ t x) := by
  have hms := hP.modifiedSystem_eq D.approx (S.remainder t) (S.finiteRankPart P D χ ν t)
    (residualOperator P D (S.coefficient P D χ ν) t) (fun y ↦ ψ y - S.modeStream t y) ψ
    h.remainderStrain hP.streamStrain_poissonErrorRemainderStream h.mem h.differentiable₁
    h.differentiable₂ i
  have hT := h.remainderTendency_component hP i
  obtain ⟨hV0, hV1⟩ := h.transportField_apply hP
  have hd : P.dampingCoefficient i ρ x =
      advectiveDerivative P.numericalTransport ρ x / ρ x + P.numericalRate i x := rfl
  rw [SplitHistory.weightedForcing, FrozenProfile.weightedForcing,
    FrozenProfile.modifiedForcing, h.split, hd]
  simp only [advectiveDerivative, fderiv_apply_eq_sum_partialDeriv_mul, Fin.sum_univ_two, hV0,
    hV1] at hT ⊢
  field_simp
  linear_combination ρ x * hT + ρ x * hms

/-! ### The comparison points of a supported history -/

/-- The linearized operator depends on the stream only on the closed upper half-plane. -/
private theorem linearizedOperator_component_congr {G : PerturbationState} {ψ ψ' : ℝ^2 → ℝ}
    (h : EqOn ψ ψ' {y | 0 ≤ y 1}) {x : ℝ^2} (hx : 0 ≤ x 1) (j : Fin 3) :
    (P.linearizedOperator G ψ).component j x = (P.linearizedOperator G ψ').component j x := by
  have hs : streamStrain ψ = streamStrain ψ' :=
    streamStrain_congr fun y (hy : 0 < y 1) ↦ h (le_of_lt hy : 0 ≤ y 1)
  have hv : ∀ k, strainFreeVelocity ψ k x = strainFreeVelocity ψ' k x := fun k ↦
    strainFreeVelocity_congr h k hx
  fin_cases j <;>
    simp only [FrozenProfile.linearizedOperator, transportTerm, hs, hv, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, PerturbationState.component_zero,
      PerturbationState.component_one, PerturbationState.component_two]

/-- **A supported history has comparison points**: at every time of the horizon with finite
`E_{4,m}`, for every half-plane stream `ψ` of the perturbation vorticity, every point of the open
upper half-plane off the axis `C_l x₁ = 1` is a comparison point (inside the wall radius and also
beyond it, where the rescaled velocities are still `C¹`). So the identity of the forcings holds
at every point where the estimates are made. Proof: the normalization and the regularity of an
admissible history, the split on the horizon, and the streams and jets of the finite-rank
part. -/
theorem IsSupportedHistory.isComparisonPoint {ν₂ δ : ℝ} (hS : S.IsSupportedHistory P D χ ν ν₂ δ)
    (hP : P.Spec) {B : Budgets D} (C : Certificates P D B) (hν : 0 < ν)
    (ht : t ∈ Icc 0 S.horizon) (hE : S.energy P χ ν t ≠ ⊤)
    (hψ : IsHalfPlaneStream (S.perturbation P χ ν t).omega ψ) (hx : x ∈ upperHalfPlane)
    (hcx : S.scale t * x 1 ≠ 1) : S.IsComparisonPoint P D χ ν ψ t x := by
  obtain ⟨_, k, _, _, _, T, hA, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht
  have hk := hA.order
  have hsol := hA.solution
  have hc := hsol.scale_pos t ht'
  obtain ⟨-, -, hcω, hcθ⟩ := hsol.normalization t ht'
  have hcl := hS.cl_eq ht
  -- the rescaled streams
  have hΦ := hsol.stream t ht'
  have hΨ := hA.profileStream t ht'
  have hφ : IsRescaledStream (S.scale t) (S.perturbation P χ ν t).omega (S.stream t) :=
    hΦ.sub hΨ
  have hφ₁ := hS.split.remainderStream t ht
  have hφ₂ : IsRescaledStream (S.scale t) ((S.perturbation P χ ν t).omega - (S.remainder t).omega)
      (fun y ↦ S.stream t y - S.remainderStream t y) := hφ.sub hφ₁
  have hΦd : Differentiable ℝ (fun q ↦ S.sol.streamFunction q t) :=
    hΦ.contDiff.differentiable (by norm_num)
  have hΨd : Differentiable ℝ (S.profileStream t) := hΨ.contDiff.differentiable (by norm_num)
  have hφd : Differentiable ℝ (S.stream t) := hφ.contDiff.differentiable (by norm_num)
  have hφ₁d : Differentiable ℝ (S.remainderStream t) := hφ₁.contDiff.differentiable (by norm_num)
  -- the velocities are additive in the streams
  have hu : rescaledVelocity (S.scale t) (S.stream t) = fun y ↦
      rescaledVelocity (S.scale t) (fun q ↦ S.sol.streamFunction q t) y -
        rescaledVelocity (S.scale t) (S.profileStream t) y := by
    funext y
    exact rescaledVelocity_sub (S.scale t) hΦd hΨd y
  have hvel : rescaledVelocity (S.scale t) (S.stream t) = fun y ↦
      rescaledVelocity (S.scale t) (S.remainderStream t) y +
        rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y := by
    funext y
    change _ = _ + rescaledVelocity (S.scale t) (S.stream t - S.remainderStream t) y
    rw [rescaledVelocity_sub (S.scale t) hφd hφ₁d y]
    abel
  have htr : transportField S.sol S.scale S.cl t = fun y ↦
      profileTransport P (S.scale t) (S.profileStream t) y +
        rescaledVelocity (S.scale t) (S.remainderStream t) y +
        rescaledVelocity (S.scale t) (fun y ↦ S.stream t y - S.remainderStream t y) y := by
    funext y
    ext i
    have e₁ := congrArg (fun v : ℝ^2 ↦ v i) (congrFun hvel y)
    have e₂ := congrArg (fun v : ℝ^2 ↦ v i) (congrFun hu y)
    simp only [PiLp.add_apply, PiLp.sub_apply] at e₁ e₂
    simp only [transportField, profileTransport, hcl, PiLp.add_apply, PiLp.smul_apply]
    linarith
  -- regularity at the point
  have hΨv := contDiffAt_rescaledVelocity_of_mul_ne hΨ.contDiff hcx
  have hφ₁v := contDiffAt_rescaledVelocity_of_mul_ne hφ₁.contDiff hcx
  have hφ₂v := contDiffAt_rescaledVelocity_of_mul_ne hφ₂.contDiff hcx
  have hθ : ContDiff ℝ 3 fun y ↦ S.sol.temperature y t :=
    ((hA.slices t ht').2.1).of_le (by exact_mod_cast (show 3 ≤ k + 1 by omega))
  have hω2 : ContDiff ℝ 2 fun y ↦ S.sol.vorticity y t :=
    ((hA.slices t ht').1.1).of_le (by exact_mod_cast (show 2 ≤ k by omega))
  have hVd : DifferentiableAt ℝ (transportField S.sol S.scale S.cl t) x := by
    rw [htr]
    exact (((contDiffAt_id.const_smul P.spatialRate).add hΨv).differentiableAt one_ne_zero |>.add
      (hφ₁v.differentiableAt one_ne_zero)).add (hφ₂v.differentiableAt one_ne_zero)
  -- the split and the finite-rank part
  have hsplit := hS.split.eq_sub t ht
  have hadd : S.perturbation P χ ν t = S.remainder t + S.finiteRankPart P D χ ν t := by
    rw [hsplit, sub_add_cancel]
  have hW₂ : S.perturbation P χ ν t - S.remainder t = S.finiteRankPart P D χ ν t := by
    rw [hsplit, sub_sub_cancel]
  have hcoef := hS.split.continuousOn_coefficient_Icc ht
  have hreg : ∀ j, ContDiff ℝ 3 ((S.finiteRankPart P D χ ν t).component j) :=
    C.contDiff_duhamelSum_component ht.1 hcoef
  have hWs : ∀ j, IsSmoothToBoundary 2 ((S.perturbation P χ ν t).component j) :=
    S.isSmoothToBoundary_perturbation hP hA.cutoff hω2 hθ
  -- the streams of the modes
  obtain ⟨R, -, -, -, hstream⟩ := C.separated.exists_separated
  have hψ₂ : IsHalfPlaneStream (S.finiteRankPart P D χ ν t).omega (S.modeStream t) :=
    hW₂ ▸ hS.split.modeStream t ht
  have hψD := R.isHalfPlaneStream_duhamelSum hstream ht.1 hcoef
  have hlin : ∀ j, (D.linearPart P (S.coefficient P D χ ν) t).component j x =
      (P.linearizedOperator (S.finiteRankPart P D χ ν t) (S.modeStream t)).component j x := by
    intro j
    rw [R.linearPart_eq P ht.1 hcoef]
    exact linearizedOperator_component_congr (hψD.eqOn hψ₂) (le_of_lt hx) j
  -- the strains of the planar streams
  have hL : 0 < 2 * max B.spaceTime.support 0 + 1 := by
    have := le_max_right B.spaceTime.support 0; linarith
  have hS1 : 1 ≤ S.support t := one_le_supportSize _ _ _ _
  have hoddW : IsTangentiallyOdd (S.perturbation P χ ν t).omega :=
    isTangentiallyOdd_sub (hA.symmetric t ht').1 (isTangentiallyOdd_truncatedProfile_fst hP)
  have hcW : ContDiffOn ℝ 2 (S.perturbation P χ ν t).omega {y | 0 ≤ y 1} :=
    hω2.contDiffOn.sub (((contDiffOn_truncatedProfile hP hA.cutoff).1).of_le (by norm_num))
  have hsuppW : ∀ y : ℝ^2, 0 ≤ y 1 → 2 * S.support t < ‖y‖ →
      (S.perturbation P χ ν t).omega y = 0 := fun y hy hyS ↦
    hS.perturbation_omega_eq_zero hν ht hy hyS.le
  have hDW : IsDecayingVorticity (S.perturbation P χ ν t).omega :=
    isDecayingVorticity_of_eq_zero hcW hoddW (by positivity) hsuppW
  have hodd₂ : IsTangentiallyOdd (S.finiteRankPart P D χ ν t).omega :=
    FiniteRankData.isTangentiallyOdd_duhamelSum_omega ht.1 fun m τ hτ ↦
      (C.spaceTime.odd m τ hτ).1
  have hω₁ : (S.remainder t).omega =
      (S.perturbation P χ ν t).omega - (S.finiteRankPart P D χ ν t).omega := by
    rw [hsplit, PerturbationState.sub_omega]
  have hD₁ : IsDecayingVorticity (S.remainder t).omega := by
    rw [hω₁]
    have hc₂ : ContDiffOn ℝ 2 (S.finiteRankPart P D χ ν t).omega {y | 0 ≤ y 1} :=
      ((hreg 0).of_le (by norm_num)).contDiffOn
    refine isDecayingVorticity_of_eq_zero (hcW.sub hc₂)
      (isTangentiallyOdd_sub hoddW hodd₂)
      (R := max (2 * S.support t) (2 * max B.spaceTime.support 0 + 1)) (by positivity)
      fun y hy hyR ↦ ?_
    have h₂ : (S.finiteRankPart P D χ ν t).omega y = 0 :=
      C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hy ((le_max_right _ _).trans_lt hyR)
    rw [Pi.sub_apply, hsuppW y hy ((le_max_left _ _).trans_lt hyR), h₂, sub_zero]
  have hψ₁ : IsHalfPlaneStream (S.remainder t).omega (fun y ↦ ψ y - S.modeStream t y) := by
    rw [hω₁]
    exact hψ.sub hψ₂
  -- the jets of the residual and of the operators on `Ŵ₂`
  have hφ₂' : IsRescaledStream (S.scale t) (S.finiteRankPart P D χ ν t).omega
      (fun y ↦ S.stream t y - S.remainderStream t y) := by
    rw [← hW₂, PerturbationState.sub_omega]; exact hφ₂
  have hψ₂J := hψ₂.isJetStream_of_eq_zero (hreg 0) hodd₂ hL
    fun y hy hyL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hy hyL
  have hG := C.isQuadraticJetState_duhamelSum ht.1 hcoef
  have hG0 : ∀ y : ℝ^2, 0 ≤ y 1 → 2 * max B.spaceTime.support 0 + 1 < ‖y‖ →
      (S.finiteRankPart P D χ ν t).omega y = 0 :=
    fun y hy hyL ↦ C.duhamelSum_component_eq_zero_of_lt_norm ht.1 0 hy hyL
  -- `a^E_nl,3 = a^E_nl,2`: the jets `∂ₓ²(·)₃(0)` and `∂ₓ∂ᵧ(·)₂(0)` agree for `W`, `Ŵ₂`, the
  -- profile and its residual
  have hgroup : ∀ j, S.coefficient P D χ ν (.inr (nonlinearGroup j)) t =
      S.jetCoefficient P χ ν j t := by
    have hWξ : (S.perturbation P χ ν t).originJet 2 = (S.perturbation P χ ν t).originJet 1 :=
      S.xxDerivAtOrigin_perturbation_xi hP hA.cutoff (hθ.of_le (by norm_num))
    have h₂ : (D.duhamelSum (S.coefficient P D χ ν) t).originJet 2 =
        (D.duhamelSum (S.coefficient P D χ ν) t).originJet 1 := by
      change (S.finiteRankPart P D χ ν t).originJet 2 = (S.finiteRankPart P D χ ν t).originJet 1
      rw [hS.originJet_finiteRankPart hP C hν ht hE]; exact hWξ
    have hst : P.state.originJet 2 = P.state.originJet 1 := hP.xxDerivAtOrigin_state_xi
    have hres : P.residual.originJet 2 = P.residual.originJet 1 := hP.xxDerivAtOrigin_residual_xi
    have k₁ := jets_residual_add_sub hP hA.cutoff hν hc hΨ hG (hreg 0).contDiffOn hL hG0 hφ₂'
      hψ₂J hψ₂.poisson 1
    have k₂ := jets_residual_add_sub hP hA.cutoff hν hc hΨ hG (hreg 0).contDiffOn hL hG0 hφ₂'
      hψ₂J hψ₂.poisson 2
    rw [hst, h₂, hres] at k₂
    simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte,
      add_zero] at k₁ k₂
    have e : S.jetCoefficient P χ ν 2 t = S.jetCoefficient P χ ν 1 t := by
      change rescaledStrain (S.scale t) (S.stream t) * (S.perturbation P χ ν t).originJet 2 +
          S.residualJet P χ ν 2 t =
        rescaledStrain (S.scale t) (S.stream t) * (S.perturbation P χ ν t).originJet 1 +
          S.residualJet P χ ν 1 t
      rw [SplitHistory.residualJet, SplitHistory.residualJet, hW₂, hWξ]
      exact congrArg (_ + ·) (sub_left_inj.mp (k₂.trans k₁.symm))
    exact apply_nonlinearGroup_castSucc (c := fun k ↦ S.jetCoefficient P χ ν k t) e
  exact
    { mem := hx
      cl := hcl
      cω := by
        have e := rescaledStrain_sub hΦ hΨ
        change rescaledStrain (S.scale t) (S.stream t) = _ at e
        rw [hcω, hcl]
        change P.spatialRate / 2 + rescaledStrain (S.scale t)
          (fun q ↦ S.sol.streamFunction q t) = P.spatialRate / 2 +
            rescaledStrain (S.scale t) (S.profileStream t) + rescaledStrain (S.scale t) (S.stream t)
        rw [e]
        ring
      cθ := hcθ
      strain := by
        have e := rescaledStrain_sub hφ hφ₁
        rw [e]
        ring
      transport := htr
      velocity := hvel
      profileVelocity := hΨv
      remainderVelocity := hφ₁v
      modeVelocity := hφ₂v
      profileTemperature := ((hS.contDiffAt_truncatedProfile hP hx).2).of_le (by norm_num)
      temperatureMaterial := S.temperatureGradientMaterial_eq
        (hθ.contDiffAt.of_le (by norm_num)) hVd
      temperature := fun k ↦ by
        rw [hS.perturbation_component_succ_eq hP ht hx k]
        ring
      split := hadd
      differentiable₁ := fun j ↦ by
        rw [hsplit, PerturbationState.sub_component]
        exact ((hWs j).differentiableAt [] (by norm_num) hx).sub
          ((hreg j).differentiable (by norm_num) x)
      differentiable₂ := fun j ↦ (hreg j).differentiable (by norm_num) x
      linearPart := hlin
      remainderStrain := hψ₁.streamStrain_eq_of_decay hD₁
      perturbationStrain := hψ.streamStrain_eq_of_decay hDW
      originJet := (hS.originJet_finiteRankPart hP C hν ht hE).symm
      remainderOdd := by
        rw [hω₁]
        exact isTangentiallyOdd_sub hoddW hodd₂
      remainderStream := hψ₁
      jetDefect := hP.jetDefect_eq_zero_of_jets D.approx (hψ.streamStrain_eq_of_decay hDW)
        (hS.originJet_finiteRankPart hP C hν ht hE).symm
        (fun j ↦ Boussinesq.IsSmoothToBoundary.of_contDiff (hreg j))
        (C.vanishesToOrder_duhamelSum_component ht.1 hcoef) (C.approximation hP)
      residualJet := fun k ↦ by
        have key := jets_residual_add hP hA.cutoff hν hc hΨ hG (hreg 0).contDiffOn hL hG0 hφ₂'
          hψ₂J hψ₂.poisson k
        rw [SplitHistory.residualJet, hW₂]
        exact key
      coefficientGroup := hgroup }

end SplitHistory

end Euler.BoundaryBlowup
