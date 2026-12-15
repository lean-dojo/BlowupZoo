/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stability.Linearization
public import BoussinesqBlowup.Boundary.Interfaces.Certificates
public import BoussinesqBlowup.Boundary.FiniteRank.Operator
public import BoussinesqBlowup.Boundary.FiniteRank.RangeJets
import PDE.FDeriv.Calculus
import PDE.FDeriv.PartialDeriv.OpenSet
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The main linear equation and the modified system

## Motivation

In which form does the equation of the energy component `W₁` enter the energy estimates? This
module proves the algebra that turns the right side of Part I (4.21a) into the modified system
(5.104): transport by the numerical velocity, damping, bad terms, nonlinearity, local residual
and local residual operator (step 3 of the outline, the energy; question `bb-steps`).

## The idea

For the energy component `W₁` of the split `W = W₁ + Ŵ₂`, Part I (4.21a) reads
`∂_t W₁ = (𝓛 - 𝓚₁ - 𝓚₂) W₁ + 𝓝(W) + F̄ - NF(W) - 𝓡`. Two regroupings give the form of the
estimates. Both are identities between expressions at one point; no time derivative is taken in
this module.

**The main equation (5.1)-(5.6).** With `b = c̄_l x + ū`, the damping coefficients
`d_{i,L}(ρ) = ρ⁻¹ b·∇ρ + (c̄_ω, 2 c̄_ω - ū_x, 2 c̄_ω + ū_x)ᵢ` (5.4) and the bad terms
`B₁ = η₁ - u_A·∇ω̄`, `B₂ = -v̄_x ξ₁ - u_A·∇θ̄_x - u_{x,A}·∇θ̄`,
`B₃ = -ū_y η₁ - u_A·∇θ̄_y - u_{y,A}·∇θ̄` (5.5), where `u_A = ũ - û` is the remainder of the
velocity approximation, the linear part is
`(𝓛 - 𝓚₁ - 𝓚₂) W₁ = -b·∇W₁ᵢ + d_{i,L}(1) W₁ᵢ + Bᵢ` (`linearizedOperator_sub_eq`), and a weighted
`W₁ᵢ ρ` satisfies (5.6). The finite-rank operators `𝓚₁`, `𝓚₂` remove from `𝓛` the action on the
profile of the strain and of the approximation `û` of the velocity, so only the remainder `u_A`
acts on the profile.

**The modified system (5.91)-(5.104).** With the Poisson error `ε̄ = ω̄ + Δφ̄^N`, its stream
`ψ̄ - φ̄^N` (so that `ū = ū^N + u(ε̄)` and `c̄_ω = c̄_ω^N + u_x(ε̄)(0)`, (5.94)), the split
`ε̄ = ε̄₁ + ε̄₂` of (5.92) and the combined velocity `U = u(ω + ε̄)` (5.93), Part I (5.104) is
`∂_t W₁ᵢ + (c̄_l x + ū^N)·∇W₁ᵢ = d^N_{i} W₁ᵢ + B_{mod,i} + Ñᵢ + F̄_{loc,i} - R_{loc,i}` with
`d^N = (c̄_ω^N, 2 c̄_ω^N - ū^N_x, 2 c̄_ω^N + ū^N_x)`, the modified bad terms (5.103) with
`U_A = u_A(ω₁) + u_A(ε̄₁)`, the modified nonlinearity `Ñᵢ = B_op(U, W)ᵢ - U_x(0) D²ᵢWᵢ(0) f_{χ,i}`
(5.100b), the local residual `F̄_loc` of (5.101) and the local residual operator
`R_loc = 𝓡 + R_ε̄ - D²R_ε̄(0) f_χ`, `R_ε̄ = B_op(u(ε̄), Ŵ₂)` (5.86), (5.88), (5.102).
`modifiedSystem_eq` proves this identity up to the near-origin correction `κᵢ f_{χ,i}`, with
`κᵢ = (c_ω(ψ) + c_ω(ε̄) - c_ω(W)) D²ᵢWᵢ(0) - D²ᵢR_ε̄,ᵢ(0) + D²ᵢIIᵢ(0) - D²ᵢF̄ᵢ(0)`, which vanishes
by the Taylor arguments of Part I, Section 5.8 (`jetDefect`).

The approximate space-time solutions of the modes come with exact half-plane stream functions
(`FiniteRankData.SeparatedSolution.isHalfPlaneStream_solution`), and the identity is written with
them: the terms `R_ε̂` of (5.86), (5.102) and `ε̂₁` of (5.93), (5.103) do not appear, and the
residual operator `𝓡` is the one with the exact streams. The Poisson errors `ε̂` of the
numerical streams of Part I (5.85) enter the bounds of `𝓡` through
`FrozenProfile.numericalResidual` (`Interfaces/LocalEvolution.lean`, `Stability/ModeErrors.lean`).

All derivatives of profile fields and states are taken within the closed upper half-plane; the
identities are proved on the open upper half-plane, where the equations hold.

## Main results

* `FrozenProfile.coupling`, `FrozenProfile.badTerm`, `FrozenProfile.numericalRate`: the coupling
  terms and the bad terms of (5.1), (5.5) and the rates `d^N` of (5.104) (definitions).
* `FrozenProfile.linearizedOperator_sub_eq`: the main linear equation (5.1),
  `(𝓛 - 𝓚₁ - 𝓚₂) W = -b·∇W + d(1) W + B(W)` (all profiles, velocity approximations and states
  whose stream function has the strain `c_ω(ω)`).
* `weighted_transport_add_eq`: the weighted equation (5.105)-(5.107) for a weight `ρ ≠ 0` and any
  velocity field `U` moved into the transport (all functions differentiable at the point).
* `FrozenProfile.numericalCoupling`, `FrozenProfile.modifiedRemainder`,
  `FrozenProfile.modifiedBadTerm`, `FrozenProfile.modifiedVelocity`,
  `FrozenProfile.modifiedStrain`, `FrozenProfile.modifiedNonlinearTerm`,
  `FrozenProfile.jetDefect`: the terms `U_A`, `B_mod`, `U`, `U_x(0)`, `Ñ` and the near-origin
  defect `κ` of the modified system (definitions).
* `FrozenProfile.Spec.velocity_eq_add`, `FrozenProfile.Spec.velocityDeriv_eq_add`,
  `FrozenProfile.Spec.vorticityRate_eq_add`: `ū = ū^N + u(ε̄)`, the same for the gradient, and
  `c̄_ω = c̄_ω^N + u_x(ε̄)(0)`, Part I (5.91) and (5.94) (all profiles with `P.Spec`).
* `FrozenProfile.Spec.residual_eq_localResidualRaw_add`: `F̄ = II + B_op(u_A(ε̄₁), W̄)` on the open
  upper half-plane, Part I (5.101) (all profiles with `P.Spec` for which the strain of the stream
  of `ε̄₁` is `c_ω(ε̄₁)`).
* `FrozenProfile.jetDefect_eq_zero`: the near-origin defect vanishes under the four identities
  of Part I, Section 5.8 (all states with these identities).
* `FrozenProfile.Spec.modifiedSystem_eq`: the modified system (5.104) with the exact streams of
  the modes, where no term of `ε̂` appears, as an identity for the right side of (4.21a) (all
  profiles with `P.Spec`, all states `W₁`, `W₂` differentiable at the point, all residuals `R`).
* `FrozenProfile.Spec.finiteRankRemainderDeriv_eq`: the same for the split of a normalized
  rescaled solution at one time, with the right side of (4.21b) subtracted from the right side
  of the perturbation system (all such solutions and splits with a separated representation).

## Relations

The bilinear operator `velocityTerm`, the jets `PerturbationState.originJet`, the Poisson-error
streams, `FrozenProfile.poissonErrorTerm`, `FrozenProfile.localResidualRaw`,
`FrozenProfile.localResidual` and `FrozenProfile.localResidualOperator` are interface notions
(`Interfaces/Velocity.lean`, `Interfaces/Perturbation.lean`, `Interfaces/Profile.lean`,
`Interfaces/LocalResidual.lean`), since the hypotheses of the bundle refer to them. The module
starts from `FrozenProfile.localOperator`, `FrozenProfile.linearizedOperator_eq_add` and
`velocityTerm_state_eq` (`Stability/Linearization.lean`), and uses the linearity of `𝓛`
(`linearizedOperator_sum_smul`) and `FiniteRankData.SeparatedSolution.linearPart_eq`
(`FiniteRank/Operator.lean`) and `rangeForcing_coefficient` (`FiniteRank/Evolution.lean`).
`finiteRankRemainderDeriv_eq` is `modifiedSystem_eq` for a split, and `modifiedSystem_eq` is
proved from `linearizedOperator_sub_eq`, `localOperator_eq` and
`residual_eq_localResidualRaw_add`.

`Stability/SplitEvolution.lean` uses `finiteRankRemainderDeriv_eq` for the right time derivative
of `W₁` along a split (`SplitHistory.IsSplit.hasDerivWithinAt_remainder`), and
`Stability/StrainRegularity.lean` uses it for the strain pairings. `Stability/WeightedForcing.lean`
uses `weighted_transport_add_eq` and the definitions for the weighted equations of the
components. `Stability/JetDefect.lean` proves the hypotheses of `jetDefect_eq_zero`. The
definitions of the terms are used throughout `Stability/`. For 3D Euler,
`ForcingComparison.lean`, `StrainForcingIdentity.lean` and `TwoPointBounds.lean` in
`EulerBlowup/Boundary/Stability/` use `modifiedSystem_eq`.

## What stays open

No time derivative of `W₁` is taken here: the equation (4.21a) itself is
`SplitHistory.IsSplit.hasDerivWithinAt_remainder`. The identities take as hypotheses that the
strain of the stream of `W₁` is `c_ω(ω₁)` and that the strain of the stream of `ε̄₁` is
`c_ω(ε̄₁)`; the second is `FrozenProfile.Spec.streamStrain_poissonErrorRemainderStream`
(`Stability/PoissonError.lean`). The near-origin defect `κ` stays in the identity;
`Stability/JetDefect.lean` proves that it vanishes. No term of the modified system is bounded in
this module.

## Reference

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (5.1)-(5.6), (5.85)-(5.106).
-/

@[expose] public noncomputable section

namespace Boussinesq.BoundaryBlowup

open Set Filter IncompressibleFlow PDE
open PDE (advectiveDerivative advectiveDerivativeWithin partialDerivWithin)
open scoped Topology

set_option linter.missingDocs true

/-! ### The bilinear operator -/

section VelocityTerm

variable (G : PerturbationState) (x : ℝ^2)

/-- `B_op(U, G)` is additive in the velocity field and its strain. -/
theorem velocityTerm_add_left (U V : VelocityComponent → ℝ^2 → ℝ) (c d : ℝ) :
    velocityTerm (U + V) (c + d) G = velocityTerm U c G + velocityTerm V d G := by
  ext y <;> simp only [velocityTerm, transportTerm, Pi.add_apply, PerturbationState.add_omega,
    PerturbationState.add_eta, PerturbationState.add_xi] <;> ring

/-- `B_op(U, G)` is subtractive in the velocity field and its strain. -/
theorem velocityTerm_sub_left (U V : VelocityComponent → ℝ^2 → ℝ) (c d : ℝ) :
    velocityTerm (U - V) (c - d) G = velocityTerm U c G - velocityTerm V d G := by
  ext y <;> simp only [velocityTerm, transportTerm, Pi.sub_apply, PerturbationState.sub_omega,
    PerturbationState.sub_eta, PerturbationState.sub_xi] <;> ring

/-- `B_op(U, G)` is linear in the velocity field and its strain over finite sums. -/
theorem velocityTerm_sum_smul_left {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (U : ι → VelocityComponent → ℝ^2 → ℝ) (c : ι → ℝ) :
    velocityTerm (fun k y ↦ ∑ i ∈ s, a i * U i k y) (∑ i ∈ s, a i * c i) G =
      ∑ i ∈ s, a i • velocityTerm (U i) (c i) G := by
  have hcomp : ∀ j y, (∑ i ∈ s, a i • velocityTerm (U i) (c i) G).component j y =
      ∑ i ∈ s, a i * (velocityTerm (U i) (c i) G).component j y := fun j y ↦ by
    rw [PerturbationState.sum_component, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  ext y
  · rw [show (∑ i ∈ s, a i • velocityTerm (U i) (c i) G).omega y = _ from hcomp 0 y]
    simp only [PerturbationState.component_zero, velocityTerm, transportTerm, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [show (∑ i ∈ s, a i • velocityTerm (U i) (c i) G).eta y = _ from hcomp 1 y]
    simp only [PerturbationState.component_one, velocityTerm, transportTerm, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [show (∑ i ∈ s, a i • velocityTerm (U i) (c i) G).xi y = _ from hcomp 2 y]
    simp only [PerturbationState.component_two, velocityTerm, transportTerm, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

end VelocityTerm

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The range `F̄ᵢ` of a mode of the velocity approximation is `B_op(Uᵢ, W̄)` without strain:
`-Uᵢ·∇W̄` and the stretching by `∇Uᵢ`. -/
theorem modeRange_eq_velocityTerm (A : VelocityApproximation) (i : Fin A.rank) :
    P.modeRange A i = velocityTerm (A.mode i) 0 P.state := by
  ext y <;> simp only [modeRange, velocityTerm, FrozenProfile.state,
    PerturbationState.ofScalars] <;> ring

/-- **`𝓚₂ = B_op(û, W̄)`**, Part I (4.13): `∑ᵢ aᵢ(ω) F̄ᵢ` is the action on the profile of the
approximation `û(ω)`. -/
theorem sum_modeRange_eq (A : VelocityApproximation) (ω : ℝ^2 → ℝ) :
    ∑ i, A.functional i ω • P.modeRange A i = velocityTerm (A.approx ω) 0 P.state := by
  have h := velocityTerm_sum_smul_left P.state Finset.univ (fun i ↦ A.functional i ω) A.mode
    (fun _ ↦ 0)
  simp only [mul_zero, Finset.sum_const_zero] at h
  simp only [modeRange_eq_velocityTerm]
  rw [← h]
  rfl

/-- **Linearity of `𝓛` for a difference**, for states with components differentiable within the
closed upper half-plane and stream functions `C²` there. -/
theorem linearizedOperator_sub (G G' : PerturbationState) (ψ ψ' : ℝ^2 → ℝ)
    (hG : ∀ j, DifferentiableOn ℝ (G.component j) {x | 0 ≤ x 1})
    (hG' : ∀ j, DifferentiableOn ℝ (G'.component j) {x | 0 ≤ x 1})
    (hψ : ContDiffOn ℝ 2 ψ {x | 0 ≤ x 1}) (hψ' : ContDiffOn ℝ 2 ψ' {x | 0 ≤ x 1}) :
    P.linearizedOperator (G - G') (fun y ↦ ψ y - ψ' y) =
      P.linearizedOperator G ψ - P.linearizedOperator G' ψ' := by
  have h := linearizedOperator_sum_smul Finset.univ ![1, -1] P ![G, G'] ![ψ, ψ']
    (fun k _ j ↦ by fin_cases k <;> simp [hG, hG'])
    (fun k _ ↦ by fin_cases k <;> simp [hψ, hψ'])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul,
    neg_smul] at h
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

/-- The coupling terms of the main equation (5.1): `(η, -v̄_x ξ, -ū_y η)`. -/
def coupling (W : PerturbationState) : PerturbationState where
  omega x := W.eta x
  eta x := -P.velocityDeriv 0 1 x * W.xi x
  xi x := -P.velocityDeriv 1 0 x * W.eta x

/-- The rates `(c̄_ω^N, 2 c̄_ω^N - ū^N_x, 2 c̄_ω^N + ū^N_x)ᵢ` of the modified system (5.104): the
damping `dampingCoefficient i ρ` of (5.106) is `ρ⁻¹ (c̄_l x + ū^N)·∇ρ` plus these. -/
def numericalRate (i : Fin 3) (x : ℝ^2) : ℝ :=
  ![P.numericalVorticityRate, 2 * P.numericalVorticityRate - P.numericalVelocityDeriv 0 0 x,
    2 * P.numericalVorticityRate + P.numericalVelocityDeriv 0 0 x] i

/-- The damping coefficient is the derivative of the weight along the numerical transport field
`c̄_l x + ū^N`, divided by the weight, plus the rate `numericalRate i`. True by definition. -/
theorem dampingCoefficient_eq (i : Fin 3) (ρ : ℝ^2 → ℝ) (x : ℝ^2) :
    P.dampingCoefficient i ρ x =
      advectiveDerivative P.numericalTransport ρ x / ρ x + P.numericalRate i x := rfl

/-- The bad terms `Bᵢ(W₁)` of Part I (5.5): the coupling terms and the action on the profile of
the remainder `u_A = ũ(ψ) - û(ω)` of the velocity approximation, `B = coupling + B_op(u_A, W̄)`
without strain (`B_op` carries the signs `-u_A·∇W̄ - ∇u_A·∇θ̄`). -/
def badTerm (A : VelocityApproximation) (W : PerturbationState) (ψ : ℝ^2 → ℝ) :
    PerturbationState :=
  P.coupling W + velocityTerm (A.remainder W.omega ψ) 0 P.state

/-- **The main linear equation (5.1)**: if the strain of the stream function is the functional
`c_ω(ω)` of the vorticity component, then
`(𝓛 - 𝓚₁ - 𝓚₂) W = localOperator W + B_op(ũ - û, W̄) = -b·∇W + d(1) W + B(W)`. It is the form
of the linear part in which only the remainder `u_A` of the velocity approximation acts on the
profile. Proof: `𝓛 = localOperator + B_op(u, W̄)` (`linearizedOperator_eq_add`),
`B_op(u, W̄) = B_op(ũ, W̄) + c_ω f̄_{c_ω}` (`velocityTerm_state_eq`), `𝓚₂ = B_op(û, W̄)`
(`sum_modeRange_eq`), and the linearity of `B_op` in the velocity. -/
theorem linearizedOperator_sub_eq (A : VelocityApproximation) (W : PerturbationState)
    (ψ : ℝ^2 → ℝ) (hs : streamStrain ψ = strainAtOrigin W.omega) :
    P.linearizedOperator W ψ - strainAtOrigin W.omega • P.strainRange -
        ∑ i, A.functional i W.omega • P.modeRange A i =
      P.localOperator W - P.coupling W + P.badTerm A W ψ := by
  have h4 := velocityTerm_state_eq P ψ
  have hsub := velocityTerm_sub_left P.state (strainFreeVelocity ψ) (A.approx W.omega) 0 0
  rw [sub_zero] at hsub
  have hrem : A.remainder W.omega ψ = strainFreeVelocity ψ - A.approx W.omega := by
    funext f y
    rfl
  rw [P.linearizedOperator_eq_add, P.sum_modeRange_eq, badTerm, hrem, hsub]
  ext x
  · simp only [PerturbationState.add_omega, PerturbationState.sub_omega,
      PerturbationState.smul_omega, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      (h4 x).1]
    rw [hs]
    simp only [velocityTerm, transportTerm, coupling, FrozenProfile.state,
      PerturbationState.ofScalars]
    ring
  · simp only [PerturbationState.add_eta, PerturbationState.sub_eta,
      PerturbationState.smul_eta, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      (h4 x).2.1]
    rw [hs]
    simp only [velocityTerm, transportTerm, coupling, FrozenProfile.state,
      PerturbationState.ofScalars]
    ring
  · simp only [PerturbationState.add_xi, PerturbationState.sub_xi,
      PerturbationState.smul_xi, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      (h4 x).2.2]
    rw [hs]
    simp only [velocityTerm, transportTerm, coupling, FrozenProfile.state,
      PerturbationState.ofScalars]
    ring

end FrozenProfile

/-- **The weighted modified equation (5.105)-(5.107)**: if `∂_t f = -b·∇f + d f + B` at a point
where `f` and the time-independent weight `ρ ≠ 0` are differentiable, then for any velocity field
`U`, `ρ ∂_t f = -(b + U)·∇(f ρ) + (ρ⁻¹ b·∇ρ + d)(f ρ) + (B + U·∇f) ρ + (ρ⁻¹ U·∇ρ)(f ρ)`. With
`b = c̄_l x + ū^N`, `d = d^N_i`, `B = B_mod,ᵢ + Ñᵢ + F̄_loc,ᵢ - R_loc,ᵢ` and `U = u(ω + ε̄)` the
last two terms contain `Ñᵢ(ρ) = (Ñᵢ + U·∇W₁ᵢ) ρ + T_{d,N}(ρ) W₁ᵢ ρ`, `T_{d,N}(ρ) = ρ⁻¹ U·∇ρ`, of
Part I (5.107), and the nonlinearity does not contain `∇W₁`. The weighted equations of the
components of the energy use it. Proof: the product rule for `f ρ` along `b` and along `U`. -/
theorem weighted_transport_add_eq (b U : ℝ^2 → ℝ^2) {f ρ : ℝ^2 → ℝ} {x : ℝ^2} (d B : ℝ)
    (hf : DifferentiableAt ℝ f x) (hρ : DifferentiableAt ℝ ρ x) (hρ0 : ρ x ≠ 0) :
    (-advectiveDerivative b f x + d * f x + B) * ρ x =
      -advectiveDerivative (fun y ↦ b y + U y) (fun y ↦ f y * ρ y) x +
        (advectiveDerivative b ρ x / ρ x + d) * (f x * ρ x) +
        (B + advectiveDerivative U f x) * ρ x +
        advectiveDerivative U ρ x / ρ x * (f x * ρ x) := by
  have hprod : ∀ V : ℝ^2 → ℝ^2, advectiveDerivative V (fun y ↦ f y * ρ y) x =
      advectiveDerivative V f x * ρ x + f x * advectiveDerivative V ρ x := fun V ↦ by
    simp only [advectiveDerivative, fderiv_fun_mul hf hρ, add_apply, smul_apply, smul_eq_mul]
    ring
  have hadd : advectiveDerivative (fun y ↦ b y + U y) (fun y ↦ f y * ρ y) x =
      advectiveDerivative b (fun y ↦ f y * ρ y) x +
        advectiveDerivative U (fun y ↦ f y * ρ y) x := by
    simp only [advectiveDerivative, map_add]
  rw [hadd, hprod b, hprod U]
  field_simp
  ring

/-! ### The Poisson error and the combined velocity -/

/-- A combination `∑ₖ aₖ F̄_{χ,k}` of the nonlinear ranges has the components `aⱼ f_{χ,j}`. -/
theorem sum_smul_nonlinearRange_component (a : Fin 3 → ℝ) (j : Fin 3) (x : ℝ^2) :
    (∑ k, a k • nonlinearRange k).component j x = a j * (nonlinearRange j).component j x := by
  rw [PerturbationState.sum_component, Finset.sum_apply, Fin.sum_univ_three]
  simp only [PerturbationState.smul_component, Pi.smul_apply, smul_eq_mul]
  fin_cases j <;> simp [nonlinearRange, PerturbationState.component]

/-- The localized mixed profile `(x₁ x₂³/6) χ_ε̄` is smooth. -/
theorem contDiff_poissonCorrector : ContDiff ℝ (⊤ : ℕ∞) poissonCorrector := by
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ^2 ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff
  have hκ := contDiff_nearCutoff (ν₁ := 1 / 192) (ν₂ := 3 / 2) (by norm_num)
  unfold poissonCorrector poissonCutoff
  exact ((h0.mul (h1.pow 3)).div_const 6).mul ((hκ.comp h0).mul (hκ.comp h1))

namespace FrozenProfile

variable (P : FrozenProfile)

/-- The coupling terms `(η, -v̄^N_x ξ, -ū^N_y η)` of the modified system (5.103), with the numerical
velocity. -/
def numericalCoupling (W : PerturbationState) : PerturbationState where
  omega x := W.eta x
  eta x := -P.numericalVelocityDeriv 0 1 x * W.xi x
  xi x := -P.numericalVelocityDeriv 1 0 x * W.eta x

/-- The combined velocity remainder `U_A = u_A(ω₁) + u_A(ε̄₁)` of Part I (5.93a), for the energy
component `ω₁` with stream function `ψ₁`; the evolving mode error stays in the exact mode stream.
It is not assumed zero. -/
def modifiedRemainder (A : VelocityApproximation) (ω₁ ψ₁ : ℝ^2 → ℝ) :
    VelocityComponent → ℝ^2 → ℝ :=
  A.remainder ω₁ ψ₁ + A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream

/-- The modified bad terms `B_mod` of Part I (5.103): `B_mod,1 = η₁ - U_A·∇ω̄`,
`B_mod,2 = -v̄^N_x ξ₁ - U_A·∇θ̄_x - U_{x,A}·∇θ̄`,
`B_mod,3 = -ū^N_y η₁ - U_A·∇θ̄_y - U_{y,A}·∇θ̄`. -/
def modifiedBadTerm (A : VelocityApproximation) (W₁ : PerturbationState) (ψ₁ : ℝ^2 → ℝ) :
    PerturbationState :=
  P.numericalCoupling W₁ + velocityTerm (P.modifiedRemainder A W₁.omega ψ₁) 0 P.state

/-- The combined velocity `U = u(ω + ε̄)` of Part I (5.93) for a perturbation with stream function
`ψ`: the velocity quantities of `ψ` plus those of the Poisson error stream. -/
def modifiedVelocity (ψ : ℝ^2 → ℝ) : VelocityComponent → ℝ^2 → ℝ :=
  streamVelocity ψ + streamVelocity P.poissonErrorStream

/-- The strain `U_x(0) = c_ω(ω) + c_ω(ε̄)` of the combined velocity, so that
`c̄_ω + c_ω(ω) = c̄_ω^N + U_x(0)` (5.94). -/
def modifiedStrain (ψ : ℝ^2 → ℝ) : ℝ :=
  streamStrain ψ + streamStrain P.poissonErrorStream

/-- The modified nonlinearity `B_op(U, W)ᵢ - U_x(0) D²ᵢWᵢ(0) f_{χ,i}` of a state `W`, with the
combined velocity `U` of the stream `ψ` of the full perturbation. For the full perturbation `W` it
is `Ñ` of Part I (5.100b); for its finite-rank part `Ŵ₂` it is `N_{Ŵ₂}` of Part I (5.110). -/
def modifiedNonlinearTerm (W : PerturbationState) (ψ : ℝ^2 → ℝ) : PerturbationState :=
  velocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) W -
    ∑ k, (P.modifiedStrain ψ * W.originJet k) • nonlinearRange k

/-- The near-origin defect `κᵢ` of the modified system:
`(U_x(0) - c_ω(W)) D²ᵢWᵢ(0) - D²ᵢR_ε̄,ᵢ(0) + D²ᵢIIᵢ(0) - D²ᵢF̄ᵢ(0)`. Part I, Section 5.8 shows it is
zero: `U_x(0) = c_ω(W) + c_ω(ε̄)` for the exact streams, `D²R_ε̄(0) = c_ω(ε̄) D²Ŵ₂(0)`,
`D²W₁(0) = 0` and `D²II(0) = D²F̄(0)`. -/
def jetDefect (A : VelocityApproximation) (W W₂ : PerturbationState) (ψ : ℝ^2 → ℝ)
    (k : Fin 3) : ℝ :=
  (P.modifiedStrain ψ - strainAtOrigin W.omega) * W.originJet k -
    (P.poissonErrorTerm W₂).originJet k + (P.localResidualRaw A).originJet k -
    P.residual.originJet k

/-- The nonlinear functionals of (4.18) in terms of the jets: `a_{nl,k}(W) = c_ω(W) D²W(0)ₖ +
D²F̄(0)ₖ`. -/
theorem nonlinearFunctional_eq (W : PerturbationState) (k : Fin 3) :
    P.nonlinearFunctional W k =
      strainAtOrigin W.omega * W.originJet k + P.residual.originJet k := by
  fin_cases k <;> rfl

/-- **The near-origin defect vanishes** under the four identities of Part I, Section 5.8:
`u_x(0) = c_ω(W)` for the stream of the full perturbation, `D²W(0) = D²Ŵ₂(0)` (the jets of `W₁`
vanish), `D²R_ε̄(0) = u_x(ε̄)(0) D²Ŵ₂(0)` and `D²II(0) = D²F̄(0)`. With it the modified system has
no correction term. Proof: substitution of the four identities in the definition. -/
theorem jetDefect_eq_zero (A : VelocityApproximation) (W W₂ : PerturbationState)
    (ψ : ℝ^2 → ℝ) (hs : streamStrain ψ = strainAtOrigin W.omega)
    (hJ : W.originJet = W₂.originJet)
    (hεJ : ∀ k, (P.poissonErrorTerm W₂).originJet k =
      streamStrain P.poissonErrorStream * W₂.originJet k)
    (hII : (P.localResidualRaw A).originJet = P.residual.originJet) :
    P.jetDefect A W W₂ ψ = 0 := by
  funext k
  simp only [jetDefect, modifiedStrain, hs, hJ, hεJ, hII, Pi.zero_apply]
  ring

/-- The local residual `F̄_loc,ᵢ = IIᵢ - D²ᵢIIᵢ(0) f_{χ,i}` componentwise. -/
theorem localResidual_component (A : VelocityApproximation) (j : Fin 3) (x : ℝ^2) :
    (P.localResidual A).component j x = (P.localResidualRaw A).component j x -
      (P.localResidualRaw A).originJet j * (nonlinearRange j).component j x := by
  fin_cases j <;> rfl

end FrozenProfile

/-- `B_op(U, G)` is additive in the state at a point of the closed upper half-plane where the
components are differentiable within it. -/
theorem velocityTerm_add_right (U : VelocityComponent → ℝ^2 → ℝ) (c : ℝ)
    (G G' : PerturbationState) {x : ℝ^2} (hx : 0 ≤ x 1)
    (hG : ∀ j, DifferentiableWithinAt ℝ (G.component j) {y | 0 ≤ y 1} x)
    (hG' : ∀ j, DifferentiableWithinAt ℝ (G'.component j) {y | 0 ≤ y 1} x) (j : Fin 3) :
    (velocityTerm U c (G + G')).component j x =
      (velocityTerm U c G).component j x + (velocityTerm U c G').component j x := by
  have hu := (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1) x hx
  have kω : ∀ k : Fin 2, partialDerivWithin k (G.omega + G'.omega) {y | 0 ≤ y 1} x =
      partialDerivWithin k G.omega {y | 0 ≤ y 1} x +
        partialDerivWithin k G'.omega {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (hG 0) (hG' 0)
  have kη : ∀ k : Fin 2, partialDerivWithin k (G.eta + G'.eta) {y | 0 ≤ y 1} x =
      partialDerivWithin k G.eta {y | 0 ≤ y 1} x +
        partialDerivWithin k G'.eta {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (hG 1) (hG' 1)
  have kξ : ∀ k : Fin 2, partialDerivWithin k (G.xi + G'.xi) {y | 0 ≤ y 1} x =
      partialDerivWithin k G.xi {y | 0 ≤ y 1} x +
        partialDerivWithin k G'.xi {y | 0 ≤ y 1} x := fun k ↦
    partialDerivWithin_fun_add k hu (hG 2) (hG' 2)
  fin_cases j
  · change (velocityTerm U c (G + G')).omega x =
      (velocityTerm U c G).omega x + (velocityTerm U c G').omega x
    simp only [velocityTerm, transportTerm, PerturbationState.add_omega, Pi.add_apply, kω]
    ring
  · change (velocityTerm U c (G + G')).eta x =
      (velocityTerm U c G).eta x + (velocityTerm U c G').eta x
    simp only [velocityTerm, transportTerm, PerturbationState.add_eta,
      PerturbationState.add_xi, Pi.add_apply, kη]
    ring
  · change (velocityTerm U c (G + G')).xi x =
      (velocityTerm U c G).xi x + (velocityTerm U c G').xi x
    simp only [velocityTerm, transportTerm, PerturbationState.add_eta,
      PerturbationState.add_xi, Pi.add_apply, kξ]
    ring

namespace FrozenProfile.Spec

variable {P : FrozenProfile} (hP : P.Spec)
include hP

/-! ### The split `ū = ū^N + u(ε̄)` -/

/-- For a profile with `P.Spec`, the stream function `ψ̄ - φ̄^N` of the Poisson error is `C⁴` on the
closed upper half-plane, as the difference of the stream function of the profile and the numerical
stream function. -/
theorem poissonErrorStream_contDiffOn :
    ContDiffOn ℝ 4 P.poissonErrorStream {y | 0 ≤ y 1} :=
  hP.streamFunction_regular.sub hP.numericalStream_regular.contDiffOn

/-- `ū = ū^N + u(ε̄)` on the closed upper half-plane, Part I (5.94). -/
theorem velocity_eq_add {x : ℝ^2} (hx : 0 ≤ x 1) :
    P.velocity x 0 = P.numericalVelocity x 0 + streamVelocity P.poissonErrorStream .u x ∧
      P.velocity x 1 = P.numericalVelocity x 1 + streamVelocity P.poissonErrorStream .v x := by
  have hu := (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1) x hx
  have dψ := (hP.streamFunction_regular.differentiableOn (by norm_num)) x hx
  have dφ := (hP.numericalStream_regular.contDiffOn.differentiableOn (by norm_num)) x hx
  have he : P.poissonErrorStream = fun y ↦ P.streamFunction y - P.numericalStream y := rfl
  simp only [FrozenProfile.velocity, FrozenProfile.numericalVelocity, streamVelocity, he,
    partialDerivWithin_fun_sub _ hu dψ dφ]
  constructor
  · simp
    ring
  · simp

/-- `∇ū = ∇ū^N + ∇u(ε̄)` on the closed upper half-plane: `ū_x`, `v̄_x` and `ū_y`. -/
theorem velocityDeriv_eq_add {x : ℝ^2} (hx : 0 ≤ x 1) :
    P.velocityDeriv 0 0 x =
        P.numericalVelocityDeriv 0 0 x + streamVelocity P.poissonErrorStream .ux x ∧
      P.velocityDeriv 0 1 x =
        P.numericalVelocityDeriv 0 1 x + streamVelocity P.poissonErrorStream .vx x ∧
      P.velocityDeriv 1 0 x =
        P.numericalVelocityDeriv 1 0 x + streamVelocity P.poissonErrorStream .uy x := by
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hu := hHu x hx
  have cψ : ContDiffOn ℝ 2 P.streamFunction {y | 0 ≤ y 1} :=
    hP.streamFunction_regular.of_le (by norm_num)
  have cφ : ContDiffOn ℝ 2 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn.of_le (by norm_num)
  have he : P.poissonErrorStream = fun y ↦ P.streamFunction y - P.numericalStream y := rfl
  have hv : ∀ ψ : ℝ^2 → ℝ, (fun y ↦ (WithLp.toLp 2 ![-partialDerivWithin 1 ψ {y | 0 ≤ y 1} y,
      partialDerivWithin 0 ψ {y | 0 ≤ y 1} y] : ℝ^2) 0) =
        fun y ↦ -partialDerivWithin 1 ψ {y | 0 ≤ y 1} y := fun ψ ↦ funext fun y ↦ by simp
  have hv1 : ∀ ψ : ℝ^2 → ℝ, (fun y ↦ (WithLp.toLp 2 ![-partialDerivWithin 1 ψ {y | 0 ≤ y 1} y,
      partialDerivWithin 0 ψ {y | 0 ≤ y 1} y] : ℝ^2) 1) =
        fun y ↦ partialDerivWithin 0 ψ {y | 0 ≤ y 1} y := fun ψ ↦ funext fun y ↦ by simp
  simp only [FrozenProfile.velocityDeriv, FrozenProfile.numericalVelocityDeriv,
    FrozenProfile.velocity, FrozenProfile.numericalVelocity, hv, hv1, streamVelocity, he,
    partialDerivWithin_fun_neg _ hu, partialDerivWithin_partialDerivWithin_fun_sub _ _ hHu hx cψ cφ]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- `c̄_ω = c̄_ω^N + u_x(ε̄)(0)`, Part I (5.91) and (5.94). -/
theorem vorticityRate_eq_add :
    P.vorticityRate = P.numericalVorticityRate + streamStrain P.poissonErrorStream := by
  have hU := isOpen_upperHalfPlane
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have cψ : ContDiffOn ℝ 2 P.streamFunction {y | 0 ≤ y 1} :=
    hP.streamFunction_regular.of_le (by norm_num)
  have cφ : ContDiffOn ℝ 2 P.numericalStream {y | 0 ≤ y 1} :=
    hP.numericalStream_regular.contDiffOn.of_le (by norm_num)
  have t1 : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.streamFunction)) (𝓝[upperHalfPlane] 0)
      (𝓝 (iteratedPartialDerivWithin [0, 1] P.streamFunction {y | 0 ≤ y 1} 0)) :=
    Boussinesq.tendsto_iteratedPartialDeriv_upperHalfPlane [0, 1] (by simpa using cψ)
  have t2 : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.numericalStream)) (𝓝[upperHalfPlane] 0)
      (𝓝 (iteratedPartialDerivWithin [0, 1] P.numericalStream {y | 0 ≤ y 1} 0)) :=
    Boussinesq.tendsto_iteratedPartialDeriv_upperHalfPlane [0, 1] (by simpa using cφ)
  have hn : EqOn (P.numericalVelocityDeriv 0 0)
      (fun x ↦ -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.numericalStream)) x) upperHalfPlane := by
    intro x hx
    rw [P.numericalVelocityDeriv_eqOn 0 0 hx]
    simp only [planarStreamVelocity_apply_zero, partialDeriv_neg_fun]
  set L₁ := iteratedPartialDerivWithin [0, 1] P.streamFunction {y | 0 ≤ y 1} 0
  set L₂ := iteratedPartialDerivWithin [0, 1] P.numericalStream {y | 0 ≤ y 1} 0
  have h1 : originLimit (P.velocityDeriv 0 0) = -L₁ :=
    (originLimit_congr FrozenProfile.Spec.velocityDeriv_zero_zero).trans
      (originLimit_eq_of_tendsto t1.neg)
  have h2 : originLimit (P.numericalVelocityDeriv 0 0) = -L₂ :=
    (originLimit_congr hn).trans (originLimit_eq_of_tendsto t2.neg)
  have he : P.poissonErrorStream = fun y ↦ P.streamFunction y - P.numericalStream y := rfl
  have h3 : streamStrain P.poissonErrorStream = -(L₁ - L₂) := by
    rw [streamStrain, mixedDerivAtOrigin, he, originLimit_congr
      (eqOn_partialDeriv_partialDeriv_sub hU (cψ.mono hs) (cφ.mono hs) 0 1),
      originLimit_eq_of_tendsto (t1.sub t2)]
  rw [FrozenProfile.vorticityRate, FrozenProfile.numericalVorticityRate, h1, h2, h3]
  ring

/-- The transport by `c̄_l x + ū` is the transport by `c̄_l x + ū^N` plus that by `u(ε̄)`. -/
theorem advectiveDerivativeWithin_transport_eq {x : ℝ^2} (hx : 0 ≤ x 1) (f : ℝ^2 → ℝ) :
    advectiveDerivativeWithin P.transport f {y | 0 ≤ y 1} x =
      advectiveDerivativeWithin P.numericalTransport f {y | 0 ≤ y 1} x +
        transportTerm (streamVelocity P.poissonErrorStream .u)
          (streamVelocity P.poissonErrorStream .v) f x := by
  obtain ⟨h0, h1⟩ := hP.velocity_eq_add hx
  simp only [advectiveDerivativeWithin_eq_sum, Fin.sum_univ_two, FrozenProfile.transport,
    FrozenProfile.numericalTransport, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, h0, h1,
    transportTerm]
  ring

/-- **The local part with the numerical velocity**: on the closed upper half-plane,
`localOperator W = -(c̄_l x + ū^N)·∇W + d^N W + (numerical coupling) + B_op(u(ε̄), W)`. -/
theorem localOperator_eq {x : ℝ^2} (hx : 0 ≤ x 1) (W : PerturbationState) (j : Fin 3) :
    (P.localOperator W).component j x =
      -advectiveDerivativeWithin P.numericalTransport (W.component j) {y | 0 ≤ y 1} x +
        P.numericalRate j x * W.component j x + (P.numericalCoupling W).component j x +
        (P.poissonErrorTerm W).component j x := by
  obtain ⟨d0, d1, d2⟩ := hP.velocityDeriv_eq_add hx
  have hr := hP.vorticityRate_eq_add
  have ht := hP.advectiveDerivativeWithin_transport_eq hx
  have hω : (P.localOperator W).omega x =
      -advectiveDerivativeWithin P.numericalTransport W.omega {y | 0 ≤ y 1} x +
        P.numericalRate 0 x * W.omega x + (P.numericalCoupling W).omega x +
        (P.poissonErrorTerm W).omega x := by
    simp only [FrozenProfile.localOperator, FrozenProfile.numericalRate,
      FrozenProfile.numericalCoupling, FrozenProfile.poissonErrorTerm, velocityTerm, ht, hr]
    simp only [Matrix.cons_val_zero]
    ring
  have hη : (P.localOperator W).eta x =
      -advectiveDerivativeWithin P.numericalTransport W.eta {y | 0 ≤ y 1} x +
        P.numericalRate 1 x * W.eta x + (P.numericalCoupling W).eta x +
        (P.poissonErrorTerm W).eta x := by
    simp only [FrozenProfile.localOperator, FrozenProfile.numericalRate,
      FrozenProfile.numericalCoupling, FrozenProfile.poissonErrorTerm, velocityTerm, ht, hr,
      d0, d1]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  have hξ : (P.localOperator W).xi x =
      -advectiveDerivativeWithin P.numericalTransport W.xi {y | 0 ≤ y 1} x +
        P.numericalRate 2 x * W.xi x + (P.numericalCoupling W).xi x +
        (P.poissonErrorTerm W).xi x := by
    simp only [FrozenProfile.localOperator, FrozenProfile.numericalRate,
      FrozenProfile.numericalCoupling, FrozenProfile.poissonErrorTerm, velocityTerm, ht, hr,
      d0, d2]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  fin_cases j
  exacts [hω, hη, hξ]

/-- **The essentially local velocity** of Part I (5.101): if the strain of the stream of `ε̄₁` is
the functional `c_ω(ε̄₁)`, then on the closed upper half-plane `FrozenProfile.localVelocity` is
`ū - u_A(ε̄₁)` for each of the five velocity quantities. -/
theorem localVelocity_eq (A : VelocityApproximation)
    (hε : streamStrain P.poissonErrorRemainderStream = strainAtOrigin P.poissonErrorRemainder)
    {x : ℝ^2} (hx : 0 ≤ x 1) :
    P.localVelocity A .u x = P.velocity x 0 -
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream .u x ∧
      P.localVelocity A .v x = P.velocity x 1 -
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream .v x ∧
      P.localVelocity A .ux x = P.velocityDeriv 0 0 x -
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream .ux x ∧
      P.localVelocity A .uy x = P.velocityDeriv 1 0 x -
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream .uy x ∧
      P.localVelocity A .vx x = P.velocityDeriv 0 1 x -
        A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream .vx x := by
  set E := mixedDerivAtOrigin P.poissonError
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hu := hHu x hx
  have cQ : ContDiff ℝ 2 (fun y ↦ E * poissonCorrector y) :=
    contDiff_const.mul (contDiff_poissonCorrector.of_le (by simp))
  have cε : ContDiffOn ℝ 2 P.poissonErrorStream {y | 0 ≤ y 1} :=
    hP.poissonErrorStream_contDiffOn.of_le (by norm_num)
  have he : P.poissonErrorRemainderStream =
      fun y ↦ P.poissonErrorStream y + E * poissonCorrector y := rfl
  have h1 : ∀ i : Fin 2, partialDerivWithin i P.poissonErrorRemainderStream {y | 0 ≤ y 1} x =
      partialDerivWithin i P.poissonErrorStream {y | 0 ≤ y 1} x +
        E * (∂[i] poissonCorrector) x := fun i ↦ by
    rw [he, partialDerivWithin_fun_add i hu ((cε.differentiableOn (by norm_num)) x hx)
      ((cQ.differentiable (by norm_num)) x).differentiableWithinAt,
      ((cQ.differentiable (by norm_num)) x).partialDerivWithin_eq i hu, partialDeriv_const_mul_fun]
  have h2 : ∀ i k : Fin 2, partialDerivWithin k (partialDerivWithin i
      P.poissonErrorRemainderStream {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x =
      partialDerivWithin k (partialDerivWithin i P.poissonErrorStream {y | 0 ≤ y 1})
        {y | 0 ≤ y 1} x + E * (∂[k] (∂[i] poissonCorrector)) x := fun i k ↦ by
    rw [he, partialDerivWithin_partialDerivWithin_fun_add i k hHu hx cε cQ.contDiffOn,
      partialDerivWithin_partialDerivWithin_of_contDiff i k cQ hHu hx,
      partialDeriv_partialDeriv_const_mul]
  obtain ⟨v0, v1⟩ := hP.velocity_eq_add hx
  obtain ⟨d0, d1, d2⟩ := hP.velocityDeriv_eq_add hx
  simp only [FrozenProfile.localVelocity, VelocityApproximation.remainder, strainFreeVelocity,
    streamVelocity, v0, v1, d0, d1, d2, h1, h2, hε]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- **The residual and its essentially local part**, Part I (5.101): on the open upper half-plane
`F̄ = II + B_op(u_A(ε̄₁), W̄)` without strain, componentwise, for the local residual `II`
(`FrozenProfile.localResidualRaw`) with the essentially local velocity `ū - u_A(ε̄₁)`. The
modified system uses it to replace `F̄` by its local part. Proof: `localVelocity_eq` and the
residual equations of the profile on the open upper half-plane. -/
theorem residual_eq_localResidualRaw_add (A : VelocityApproximation)
    (hε : streamStrain P.poissonErrorRemainderStream = strainAtOrigin P.poissonErrorRemainder)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    P.residual.component j x = (P.localResidualRaw A).component j x +
      (velocityTerm (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0
        P.state).component j x := by
  have hU := isOpen_upperHalfPlane
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have hxH : 0 ≤ x 1 := le_of_lt hx
  obtain ⟨lu, lv, lux, luy, lvx⟩ := hP.localVelocity_eq A hε hxH
  have cψ : ContDiffOn ℝ 2 P.streamFunction upperHalfPlane :=
    (hP.streamFunction_regular.mono hs).of_le (by norm_num)
  have hcomm := Boussinesq.eqOn_partialDeriv_comm cψ hx
  have h01 : P.velocityDeriv 0 1 x = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] P.streamFunction)) x := by
    rw [P.velocityDeriv_eqOn 0 1 hx]
    simp only [planarStreamVelocity_apply_one]
  have h10 : P.velocityDeriv 1 0 x = -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.streamFunction)) x := by
    rw [P.velocityDeriv_eqOn 1 0 hx]
    simp only [planarStreamVelocity_apply_zero, partialDeriv_neg_fun]
  have e0 := eqOn_partialDeriv hU P.state_eta_eqOn
  have e1 := eqOn_partialDeriv hU P.state_xi_eqOn
  have hv := P.velocity_eqOn hx
  have hω : P.residual.omega x = (P.localResidualRaw A).omega x +
      (velocityTerm (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0
        P.state).omega x := by
    simp only [FrozenProfile.residual, FrozenProfile.vorticityResidual,
      FrozenProfile.localResidualRaw, FrozenProfile.localTransport, velocityTerm, transportTerm,
      advectiveDerivativeWithin_eq_sum, Fin.sum_univ_two, FrozenProfile.transport,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, lu, lv, FrozenProfile.state,
      PerturbationState.ofScalars]
    ring
  have hη : P.residual.eta x = (P.localResidualRaw A).eta x +
      (velocityTerm (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0
        P.state).eta x := by
    rw [hP.eqOn_residual_eta hx, Boussinesq.rescaledEtaTendency_eq]
    beta_reduce
    simp only [FrozenProfile.localResidualRaw, FrozenProfile.localTransport, velocityTerm,
      transportTerm_eqOn _ _ _ hx, lu, lv, lux, lvx, P.state_eta_eqOn hx, P.state_xi_eqOn hx,
      e0 0 hx, e0 1 hx, hv, FrozenProfile.Spec.velocityDeriv_zero_zero hx, h01]
    simp only [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one,
      FrozenProfile.temperatureRate]
    ring
  have hξ : P.residual.xi x = (P.localResidualRaw A).xi x +
      (velocityTerm (A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream) 0
        P.state).xi x := by
    rw [hP.eqOn_residual_xi hx, Boussinesq.rescaledXiTendency_eq]
    beta_reduce
    simp only [FrozenProfile.localResidualRaw, FrozenProfile.localTransport, velocityTerm,
      transportTerm_eqOn _ _ _ hx, lu, lv, lux, luy, P.state_eta_eqOn hx, P.state_xi_eqOn hx,
      e1 0 hx, e1 1 hx, hv, FrozenProfile.Spec.velocityDeriv_zero_zero hx, h10, hcomm]
    simp only [planarStreamVelocity_apply_zero, planarStreamVelocity_apply_one,
      FrozenProfile.temperatureRate]
    ring
  fin_cases j
  exacts [hω, hη, hξ]

/-- **The modified system**, Part I (5.104) in the formulation with the exact stream functions of
the modes, where no term of `ε̂` appears. On the open upper half-plane, for the
energy component `W₁` with stream function `ψ₁` whose strain is `c_ω(ω₁)`, the finite-rank part
`W₂`, the full perturbation `W = W₁ + W₂` with stream function `ψ`, and any residual `R`, the right
side of (4.21a), `(𝓛 - 𝓚₁ - 𝓚₂) W₁ + 𝓝(W) + F̄ - NF(W) - R`, equals
`-(c̄_l x + ū^N)·∇W₁ᵢ + d^N_i W₁ᵢ + B_mod,ᵢ + Ñᵢ + F̄_loc,ᵢ - R_loc,ᵢ + κᵢ f_{χ,i}`,
where `R_loc = R + R_ε̄ - D²R_ε̄(0) f_χ` and `κ` is the near-origin defect `jetDefect`. The strain
of the stream of `ε̄₁` is assumed to be the functional `c_ω(ε̄₁)`. This is the equation that the
energy estimates treat term by term. Proof: the main equation `linearizedOperator_sub_eq`, the
local part with the numerical velocity (`localOperator_eq`), the residual
(`residual_eq_localResidualRaw_add`), and the additivity of `B_op` in the velocity and in the
state; the rest is algebra at the point. -/
theorem modifiedSystem_eq (A : VelocityApproximation) (W₁ W₂ R : PerturbationState)
    (ψ₁ ψ : ℝ^2 → ℝ) (hs₁ : streamStrain ψ₁ = strainAtOrigin W₁.omega)
    (hε : streamStrain P.poissonErrorRemainderStream = strainAtOrigin P.poissonErrorRemainder)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (hW₁ : ∀ j, DifferentiableAt ℝ (W₁.component j) x)
    (hW₂ : ∀ j, DifferentiableAt ℝ (W₂.component j) x) (j : Fin 3) :
    (P.linearizedOperator W₁ ψ₁ - strainAtOrigin W₁.omega • P.strainRange -
        ∑ i, A.functional i W₁.omega • P.modeRange A i + nonlinearTerm (W₁ + W₂) ψ +
        P.residual - ∑ k, P.nonlinearFunctional (W₁ + W₂) k • nonlinearRange k -
        R).component j x =
      -advectiveDerivativeWithin P.numericalTransport (W₁.component j) {y | 0 ≤ y 1} x +
        P.numericalRate j x * W₁.component j x +
        (P.modifiedBadTerm A W₁ ψ₁ + P.modifiedNonlinearTerm (W₁ + W₂) ψ + P.localResidual A -
          P.localResidualOperator R W₂).component j x +
        P.jetDefect A (W₁ + W₂) W₂ ψ j * (nonlinearRange j).component j x := by
  have hxH : 0 ≤ x 1 := le_of_lt hx
  set rem₁ := A.remainder W₁.omega ψ₁
  set remε := A.remainder P.poissonErrorRemainder P.poissonErrorRemainderStream
  have hb : velocityTerm (P.modifiedRemainder A W₁.omega ψ₁) 0 P.state =
      velocityTerm rem₁ 0 P.state + velocityTerm remε 0 P.state := by
    have h := velocityTerm_add_left P.state rem₁ remε 0 0
    rw [add_zero] at h
    exact h
  have hn : velocityTerm (P.modifiedVelocity ψ) (P.modifiedStrain ψ) (W₁ + W₂) =
      velocityTerm (streamVelocity ψ) (streamStrain ψ) (W₁ + W₂) +
        P.poissonErrorTerm (W₁ + W₂) :=
    velocityTerm_add_left _ _ _ _ _
  have hε₂ := velocityTerm_add_right (streamVelocity P.poissonErrorStream)
    (streamStrain P.poissonErrorStream) W₁ W₂ hxH (fun j ↦ (hW₁ j).differentiableWithinAt)
    (fun j ↦ (hW₂ j).differentiableWithinAt) j
  rw [P.linearizedOperator_sub_eq A W₁ ψ₁ hs₁]
  simp only [PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply,
    Pi.sub_apply, FrozenProfile.badTerm, FrozenProfile.modifiedBadTerm, hb,
    FrozenProfile.modifiedNonlinearTerm, hn, FrozenProfile.localResidualOperator,
    sum_smul_nonlinearRange_component, hP.localOperator_eq hxH W₁ j,
    hP.residual_eq_localResidualRaw_add A hε hx j, P.localResidual_component,
    FrozenProfile.nonlinearFunctional_eq, FrozenProfile.jetDefect, nonlinearTerm]
  rw [show (P.poissonErrorTerm (W₁ + W₂)).component j x =
    (P.poissonErrorTerm W₁).component j x + (P.poissonErrorTerm W₂).component j x from hε₂]
  simp only [FrozenProfile.modifiedStrain]
  ring

/-- **The right side of (4.21a) in the form (5.104)** at one time `t ≥ 0`, an identity between the
two expressions with the frozen profile rates (no time derivative is taken; the time derivative of
`W₁` is `SplitHistory.IsSplit.hasDerivWithinAt_remainder`). For a normalized rescaled solution whose
temperature slice is `C²` on the closed upper half-plane, a split `W(t) = W₁(t) + Ŵ₂(t)` with
coefficients continuous on `[0, t]` and a separated representation, `Ŵ₂(t)` differentiable with
stream function `C²` up to the boundary, the strain of the stream `ψ - ψ̂₂` of `W₁` equal to
`c_ω(ω₁)` and that of `ε̄₁` equal to `c_ω(ε̄₁)`, the expression `F̄ + 𝓛W + 𝓝(W)` (the time
derivative of the perturbation in the perturbation system) minus the right side of (4.21b) is, at
every point of the open upper half-plane,
`-(c̄_l x + ū^N)·∇W₁ᵢ + d^N_i W₁ᵢ + B_mod,ᵢ + Ñᵢ + F̄_loc,ᵢ - R_loc,ᵢ + κᵢ f_{χ,i}`. Proof: the
linear part of (4.21b) is `𝓛(Ŵ₂, Ψ̂₂)` (`linearPart_eq`), `𝓛` is linear, so `𝓛W - 𝓛Ŵ₂ = 𝓛W₁`, and
then `modifiedSystem_eq`. -/
theorem finiteRankRemainderDeriv_eq {D : FiniteRankData} (R : D.SeparatedSolution)
    {sol : VorticityStreamFields} {cl cω cθ : ℝ → ℝ} {times : Set ℝ}
    (hsol : IsNormalizedRescaledSolutionOn sol cl cω cθ times) {W₁ : ℝ → PerturbationState}
    {t : ℝ} (ht : 0 ≤ t)
    (hc : ∀ m, ContinuousOn (fun s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) (Icc 0 t))
    (htimes : t ∈ times)
    (hWt : W₁ t = perturbation P sol t - finiteRankPart P D W₁ (perturbation P sol) t)
    (hθ : ContDiffOn ℝ 2 (fun y ↦ sol.temperature y t) {y | 0 ≤ y 1})
    (hW₂ : ∀ j, Differentiable ℝ ((finiteRankPart P D W₁ (perturbation P sol) t).component j))
    (hψ₂ : ContDiffOn ℝ 2 (finiteRankStream P D W₁ (perturbation P sol) t) {y | 0 ≤ y 1})
    (hs₁ : streamStrain (fun y ↦ perturbationStream P sol t y -
        finiteRankStream P D W₁ (perturbation P sol) t y) = strainAtOrigin (W₁ t).omega)
    (hε : streamStrain P.poissonErrorRemainderStream = strainAtOrigin P.poissonErrorRemainder)
    (hgroup : ∀ i, P.nonlinearFunctional (perturbation P sol t) (nonlinearGroup i).castSucc =
      P.nonlinearFunctional (perturbation P sol t) i)
    {x : ℝ^2} (hx : x ∈ upperHalfPlane) (j : Fin 3) :
    (P.residual + P.linearizedOperator (perturbation P sol t) (perturbationStream P sol t) +
        nonlinearTerm (perturbation P sol t) (perturbationStream P sol t)).component j x -
      (D.rangeForcing P (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t +
        D.linearPart P (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t +
        residualOperator P D (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m)
          t).component j x =
    -advectiveDerivativeWithin P.numericalTransport ((W₁ t).component j) {y | 0 ≤ y 1} x +
      P.numericalRate j x * (W₁ t).component j x +
      (P.modifiedBadTerm D.approx (W₁ t) (fun y ↦ perturbationStream P sol t y -
          finiteRankStream P D W₁ (perturbation P sol) t y) +
        P.modifiedNonlinearTerm (perturbation P sol t) (perturbationStream P sol t) +
        P.localResidual D.approx -
        P.localResidualOperator
          (residualOperator P D (fun m s ↦ D.coefficient P (W₁ s) (perturbation P sol s) m) t)
          (finiteRankPart P D W₁ (perturbation P sol) t)).component j x +
      P.jetDefect D.approx (perturbation P sol t) (finiteRankPart P D W₁ (perturbation P sol) t)
        (perturbationStream P sol t) j * (nonlinearRange j).component j x := by
  set W := perturbation P sol
  set W₂ := finiteRankPart P D W₁ W t
  set ψ := perturbationStream P sol t
  set ψ₂ := finiteRankStream P D W₁ W t
  set a : D.Mode → ℝ → ℝ := fun m s ↦ D.coefficient P (W₁ s) (W s) m
  have hHu := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace (n := 2) 1
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hWsum : W t = W₁ t + W₂ := by rw [hWt, sub_add_cancel]
  -- regularity of the perturbation at time `t`
  have hψs := hsol.regularity.streamFunction_spatial_contDiff htimes
  have hωs := hsol.regularity.vorticity_spatial_contDiff htimes
  have cθ' : ContDiffOn ℝ 2 P.temperature {y | 0 ≤ y 1} :=
    hP.temperature_regular.contDiffOn.of_le (by norm_num)
  have hWd : ∀ i, DifferentiableOn ℝ ((W t).component i) {y | 0 ≤ y 1} := by
    intro i
    fin_cases i
    · exact (hωs.differentiable one_ne_zero).differentiableOn.sub
        (hP.vorticity_regular.contDiffOn.differentiableOn (by norm_num))
    · exact ((hθ.sub cθ').partialDerivWithin (m := 1) 0 hHu (by norm_num)).differentiableOn
        one_ne_zero
    · exact ((hθ.sub cθ').partialDerivWithin (m := 1) 1 hHu (by norm_num)).differentiableOn
        one_ne_zero
  have hψd : ContDiffOn ℝ 2 ψ {y | 0 ≤ y 1} :=
    hψs.contDiffOn.sub (hP.streamFunction_regular.of_le (by norm_num))
  have hW₁d : ∀ i, DifferentiableAt ℝ ((W₁ t).component i) x := fun i ↦ by
    rw [hWt, PerturbationState.sub_component]
    exact ((hWd i).differentiableAt hH).sub (hW₂ i x)
  rw [R.linearPart_eq P ht hc, rangeForcing_coefficient,
    sum_smul_nonlinearModeRange (P.nonlinearFunctional (W t)) (by simpa using (hgroup 2).symm)]
  have hlin : P.linearizedOperator (W t) ψ =
      P.linearizedOperator (W₁ t) (fun y ↦ ψ y - ψ₂ y) + P.linearizedOperator W₂ ψ₂ := by
    rw [hWt, P.linearizedOperator_sub _ _ _ _ hWd (fun i ↦ (hW₂ i).differentiableOn) hψd hψ₂,
      sub_add_cancel]
  have hmod := hP.modifiedSystem_eq D.approx (W₁ t) W₂
    (residualOperator P D a t) (fun y ↦ ψ y - ψ₂ y) ψ hs₁ hε hx hW₁d
    (fun i ↦ hW₂ i x) j
  rw [← hWsum] at hmod
  rw [← hmod]
  change ((P.residual + P.linearizedOperator (W t) ψ + nonlinearTerm (W t) ψ).component j x -
      (strainAtOrigin (W₁ t).omega • P.strainRange +
          (∑ i, D.approx.functional i (W₁ t).omega • P.modeRange D.approx i) +
          ∑ k, P.nonlinearFunctional (W t) k • nonlinearRange k +
        P.linearizedOperator W₂ ψ₂ + residualOperator P D a t).component j x) = _
  rw [hlin]
  simp only [PerturbationState.add_component, PerturbationState.sub_component, Pi.add_apply,
    Pi.sub_apply]
  ring

end FrozenProfile.Spec

end Boussinesq.BoundaryBlowup
