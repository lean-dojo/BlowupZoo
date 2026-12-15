/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.CouplingSource
public import EulerBlowup.Boundary.Stability.ResidualComparison
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets
import BoussinesqBlowup.Boundary.Stream.ProfileStream

/-!
# The decomposition of the coupling difference

## Motivation

The Euler and the Boussinesq coupling terms on `W₁` differ in the velocity of `ω₁`, in the
velocity of the profile and in the profile itself. Is their difference the sum of four terms
that can each be estimated on its own? This module proves the identity (step 4 of the Euler
outline, the comparison of Part I, Section 6.4.9 with Section 6.4.4; questions `bb-steps` and
`bb-euler`).

## The idea

On the quadrant the coupling difference `eulerCoupling - planarCoupling` of the inner comparisons
is

`𝓛_R(ω₁, η₁) - sourceAdvection Q ψ_D - couplingCross P c Ψ̄ W₁ + couplingTail P χ ν c φ₁ ψ₁`,

with the lower order operator `𝓛_R` of the velocity remainder `u_R(φ₁)`, the transport of the
truncated profile `Q` by the strain-free planar velocity of the half-plane stream `ψ_D` of
`D₁ = Ω(ω₁) - ω₁`, the profile velocity differences in the couplings of `η₁` and `ξ₁`, and the
truncation tails transported by the strain-free planar velocity `ũ(ψ₁)` of `ω₁`.

The pointwise algebra at the points of the open upper half-plane (`couplingDifference_omega_eq`,
`couplingDifference_eta_eq`, `couplingDifference_xi_eq`) reduces the identity to one fact on the
transports of the truncated profile:
`u(φ₁)·∇Q = (u_R + ũ(ψ_D) + ũ(ψ₁) + c^E (x₀, -x₁))·∇Q` near the point. Inside `B(0, R₄)` it is
the velocity decomposition `u(φ₁) = ∇^⊥Ψ + u_R` of (6.45)-(6.49) with the main stream
`Ψ = qP(Ω) = ψ_D + ψ₁` on the closed half-plane and the exact strain identity
`c^E = c(ψ_D) + c(ψ₁)`; beyond it the truncated profile vanishes.

## Main results

* `exists_couplingDifference_eqOn`: the identity at the comparison times. There is `ν₁ > 0` such
  that for `ν ≥ ν₁`, `δ ≤ ν₁⁻¹`, every comparison time and every half-plane stream `ψ₁` of `ω₁`
  the two sides agree on the quadrant in every component, with `ψ_D` the quadrant potential of
  `D₁` (all profiles with `P.Spec`, all data and budgets with the bundle, all cutoffs, all
  bootstrap histories).
* `couplingDifference_eqOn`: the identity for a state `W`, a rescaled stream `φ` of its
  vorticity, a half-plane stream `ψ₁` and a `C²` profile stream `Ψ`, under the hypotheses that
  the history supplies (all such states and streams).
* `couplingDifference_omega_eq`, `couplingDifference_eta_eq`, `couplingDifference_xi_eq`: the
  three components at a point of the open upper half-plane, given the transport identity there
  (all profiles, states and streams with the stated regularity at the point).
* `mainStream_eqOn_add`, `rescaledStrain_eq_add`, `rescaledVelocity_eq_add`: the main stream is
  `qP(D) + ψ₁` on the closed half-plane, `c^E = c(qP(D)) + c(ψ₁)`, and
  `u^E(φ₁) = u_R + ũ(qP(D)) + ũ(ψ₁) + c^E (x₀, -x₁)` inside `B(0, R₄)` (all supported rescaled
  streams with the two sources).
* `advectiveDerivative_rescaledVelocity_eventuallyEq`,
  `partialDeriv_advectiveDerivative_rescaledVelocity`: the transport identity and its two first
  derivatives (all functions `f`, of class `C²` at the point for the derivatives).

## Relations

The four terms are defined in `CouplingTerms.lean` and `InnerComparisons.lean`. The velocity
decomposition uses the main source and the main stream of `Velocity/MainTerms.lean` and the
velocity remainder `velocityRemainder` (`Velocity/RescaledVelocity.lean`). The source class is
`IsSource` (`Velocity/SourceBounds.lean`); at the comparison times the two sources are given by
`exists_isSource_mainSource` (`Velocity/MainTermsNorm.lean`) and
`exists_isSource_couplingSource` (`CouplingSource.lean`). The half-plane streams are
`IsHalfPlaneStream` of the Boussinesq library.

`exists_couplingComparison` (`CouplingEstimate.lean`) uses `exists_couplingDifference_eqOn` and
bounds the four terms. `FiniteRankNonlocal.lean` uses `strainFreeVelocity_eventuallyEq` and
`FiniteRankEstimate.lean` uses `transportTerm_eventuallyEq_zero` for the same algebra on the
finite-rank part. `exists_couplingDifference_eqOn` is `couplingDifference_eqOn` at a comparison
time. No other module uses the remaining results.

## What stays open

Nothing in this module: the identity is an equality, with no constant. The threshold `ν₁` of
`exists_couplingDifference_eqOn` is not computed. If `χ` is not a truncation cutoff there is no
comparison time and the statement is empty.

## References

* J. Chen and T. Y. Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler
  equations with smooth data I: Analysis*, arXiv:2210.07191, (6.40)-(6.49), Sections 6.4.4 and
  6.4.9.
-/

@[expose] public noncomputable section

open PDE (advectiveDerivative_eq_sum_mul_partialDeriv contDiff_partialDeriv_of_succ
  partialDeriv_add partialDeriv_congr_nhds partialDeriv_coord partialDeriv_neg
  partialDeriv_partialDeriv_comm_at partialDeriv_sub)

open PDE (partialDeriv_const partialDeriv_mul)

open Boussinesq.HalfPlane (Icc_subset_lifeSpan)
namespace Euler.BoundaryBlowup

open Set Filter Boussinesq Boussinesq.BoundaryBlowup IncompressibleFlow
open PDE (advectiveDerivative partialDerivWithin)
open SobolevSpace.Approximation (radialCutoff)
open scoped Topology ContDiff

set_option linter.missingDocs true

/-! ### The strain-free velocity at the points of the open half-plane -/

section StrainFree

variable {ψ : ℝ^2 → ℝ} {x : ℝ^2}

/-- Near a point of the open upper half-plane the strain-free velocity uses the ordinary
derivatives. -/
theorem strainFreeVelocity_eventuallyEq (hx : x ∈ upperHalfPlane) :
    strainFreeVelocity ψ .u =ᶠ[𝓝 x] (fun y ↦ -(∂[(1 : Fin 2)] ψ) y - streamStrain ψ * y 0) ∧
      strainFreeVelocity ψ .v =ᶠ[𝓝 x] fun y ↦ (∂[(0 : Fin 2)] ψ) y + streamStrain ψ * y 1 := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have h1 := PDE.eqOn_partialDerivWithin (f := ψ) isOpen_upperHalfPlane hs
  constructor <;>
  · filter_upwards [isOpen_upperHalfPlane.mem_nhds hx] with y hy
    simp only [strainFreeVelocity, h1 _ hy]

/-- At a point of the open upper half-plane the derivative components of the strain-free
velocity are the ordinary second derivatives. -/
theorem strainFreeVelocity_deriv_apply (hx : x ∈ upperHalfPlane) :
    strainFreeVelocity ψ .ux x = -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x - streamStrain ψ ∧
      strainFreeVelocity ψ .uy x = -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x ∧
      strainFreeVelocity ψ .vx x = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x := by
  have hs := Boussinesq.upperHalfPlane_subset_closed
  have h2 := PDE.eqOn_partialDerivWithin_partialDerivWithin (f := ψ) isOpen_upperHalfPlane hs
  exact ⟨by simp only [strainFreeVelocity, h2 1 0 hx], by simp only [strainFreeVelocity, h2 1 1 hx],
    by simp only [strainFreeVelocity, h2 0 0 hx]⟩

/-- The derivatives of the strain-free velocity of a stream `C²` at a point of the open upper
half-plane. -/
theorem strainFreeVelocity_partialDeriv (hx : x ∈ upperHalfPlane) (hψ : ContDiffAt ℝ 2 ψ x) :
    DifferentiableAt ℝ (strainFreeVelocity ψ .u) x ∧
      DifferentiableAt ℝ (strainFreeVelocity ψ .v) x ∧
      (∂[(0 : Fin 2)] (strainFreeVelocity ψ .u)) x =
        -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x - streamStrain ψ ∧
      (∂[(1 : Fin 2)] (strainFreeVelocity ψ .u)) x = -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] ψ)) x ∧
      (∂[(0 : Fin 2)] (strainFreeVelocity ψ .v)) x = (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x ∧
      (∂[(1 : Fin 2)] (strainFreeVelocity ψ .v)) x =
        (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ)) x + streamStrain ψ := by
  obtain ⟨hu, hv⟩ := strainFreeVelocity_eventuallyEq (ψ := ψ) hx
  have d1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] ψ) x :=
    (hψ.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have d0 : DifferentiableAt ℝ (∂[(0 : Fin 2)] ψ) x :=
    (hψ.partialDeriv 0 (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have dc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : ℝ^2 ↦ streamStrain ψ * y j) x := fun j ↦
    (differentiableAt_const _).mul (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hdu : ∀ k : Fin 2, (∂[k] (strainFreeVelocity ψ .u)) x =
      -(∂[k] (∂[(1 : Fin 2)] ψ)) x - streamStrain ψ * (if k = 0 then 1 else 0) := fun k ↦ by
    have hn : (∂[k] fun y ↦ -(∂[(1 : Fin 2)] ψ) y) x = -(∂[k] (∂[(1 : Fin 2)] ψ)) x :=
      partialDeriv_neg
    rw [partialDeriv_congr_nhds k hu, partialDeriv_sub (f := fun y ↦ -(∂[(1 : Fin 2)] ψ) y)
      (g := fun y ↦ streamStrain ψ * y 0) d1.neg (dc 0), hn]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord]
  have hdv : ∀ k : Fin 2, (∂[k] (strainFreeVelocity ψ .v)) x =
      (∂[k] (∂[(0 : Fin 2)] ψ)) x + streamStrain ψ * (if k = 1 then 1 else 0) := fun k ↦ by
    rw [partialDeriv_congr_nhds k hv, partialDeriv_add (f := fun y ↦ (∂[(0 : Fin 2)] ψ) y)
      (g := fun y ↦ streamStrain ψ * y 1) d0 (dc 1)]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord]
  refine ⟨(d1.neg.sub (dc 0)).congr_of_eventuallyEq hu, (d0.add (dc 1)).congr_of_eventuallyEq hv,
    ?_, ?_, ?_, ?_⟩
  · rw [hdu 0]; simp
  · rw [hdu 1]; simp
  · rw [hdv 0]; simp
  · rw [hdv 1]; simp

end StrainFree

/-! ### The pointwise algebra -/

section Algebra

variable (P : FrozenProfile) (χ : ℝ → ℝ) (ν c : ℝ) (Ψ φ ψD ψ₁ : ℝ^2 → ℝ) (W : PerturbationState)

/-- **The vorticity component of the coupling difference** at a point of the open upper
half-plane, given the transport identity for `ω̄₀`. -/
theorem couplingDifference_omega_eq {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hω : DifferentiableAt ℝ P.vorticity x)
    (hQ : DifferentiableAt ℝ (truncatedProfile P χ ν).1 x)
    (hkey : advectiveDerivative (rescaledVelocity c φ) (truncatedProfile P χ ν).1 x =
      advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).1 x +
        transportTerm (strainFreeVelocity ψD .u) (strainFreeVelocity ψD .v)
          (truncatedProfile P χ ν).1 x +
        transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v)
          (truncatedProfile P χ ν).1 x +
        rescaledStrain c φ * (x 0 * (∂[(0 : Fin 2)] (truncatedProfile P χ ν).1) x -
          x 1 * (∂[(1 : Fin 2)] (truncatedProfile P χ ν).1) x)) :
    (eulerCoupling P c (truncatedProfile P χ ν) Ψ φ W - planarCoupling P W ψ₁).omega x =
      (lowerOperator c (truncatedProfile P χ ν) φ W - sourceAdvection (truncatedProfile P χ ν) ψD -
        couplingCross P c Ψ W + couplingTail P χ ν c φ ψ₁).omega x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hT : ∀ k : Fin 2, (∂[k] (vorticityTail P χ ν)) x =
      (∂[k] (truncatedProfile P χ ν).1) x - (∂[k] P.vorticity) x := fun k ↦ by
    rw [vorticityTail_eq, partialDeriv_sub hQ hω]
  have hv : vorticityTail P χ ν x = (truncatedProfile P χ ν).1 x - P.vorticity x :=
    congrFun (vorticityTail_eq P χ ν) x
  simp only [PerturbationState.add_omega, PerturbationState.sub_omega, Pi.add_apply,
    Pi.sub_apply, eulerCoupling, planarCoupling, lowerOperator, sourceAdvection, couplingCross,
    couplingTail, FrozenProfile.strainRange, transportTerm,
    PDE.partialDerivWithin_of_mem_nhds _ hH] at hkey ⊢
  rw [hkey, hT 0, hT 1, hv]
  simp only [div_eq_mul_inv, one_mul]
  ring

/-- **The `η` component of the coupling difference** at a point of the open upper half-plane,
given the transport identity for `∂ₓ(·∇θ̄₀)`. -/
theorem couplingDifference_eta_eq {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hθ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 P.temperature y)
    (hQ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (truncatedProfile P χ ν).2 y)
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ : ContDiffAt ℝ 2 P.streamFunction x)
    (hΨ : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 1) x)
    (hkey : (∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ)
        (truncatedProfile P χ ν).2)) x =
      (∂[(0 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x +
        (∂[(0 : Fin 2)] (transportTerm (strainFreeVelocity ψD .u) (strainFreeVelocity ψD .v)
          (truncatedProfile P χ ν).2)) x +
        (∂[(0 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v)
          (truncatedProfile P χ ν).2)) x +
        rescaledStrain c φ * ((∂[(0 : Fin 2)] (truncatedProfile P χ ν).2) x +
          x 0 * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2)) x -
          x 1 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2)) x)) :
    (eulerCoupling P c (truncatedProfile P χ ν) Ψ φ W - planarCoupling P W ψ₁).eta x =
      (lowerOperator c (truncatedProfile P χ ν) φ W - sourceAdvection (truncatedProfile P χ ν) ψD -
        couplingCross P c Ψ W + couplingTail P χ ν c φ ψ₁).eta x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  obtain ⟨dBu, dBv, eBu0, -, eBv0, -⟩ := strainFreeVelocity_partialDeriv hx hψ₁
  obtain ⟨eux, -, evx⟩ := strainFreeVelocity_deriv_apply (ψ := ψ₁) hx
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  set θ := P.temperature with hθdef
  set Bu := strainFreeVelocity ψ₁ .u with hBu
  set Bv := strainFreeVelocity ψ₁ .v with hBv
  have hθx := hθ.self_of_nhds
  have hQx := hQ.self_of_nhds
  have dθ : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] θ) x := fun k ↦
    (hθx.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have dQ : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] Q₂) x := fun k ↦
    (hQx.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  -- the transports near `x`
  have tθ := transportTerm_eventuallyEq Bu Bv θ hx
  have tQ := transportTerm_eventuallyEq Bu Bv Q₂ hx
  have hTd : ∀ k : Fin 2, ∂[k] (temperatureTail P χ ν) =ᶠ[𝓝 x]
      fun y ↦ (∂[k] Q₂) y - (∂[k] θ) y := by
    intro k
    filter_upwards [hθ, hQ] with y hy1 hy2
    rw [temperatureTail_eq, partialDeriv_sub (g := fun z ↦ truncationLevel P ν + P.temperature z)
      (hy2.differentiableAt (by norm_num))
      ((differentiableAt_const _).add (hy1.differentiableAt (by norm_num))),
      partialDeriv_add (differentiableAt_const _) (hy1.differentiableAt (by norm_num)),
      partialDeriv_const, zero_add]
  have tT : transportTerm Bu Bv (temperatureTail P χ ν) =ᶠ[𝓝 x] fun y ↦
      (Bu y * (∂[(0 : Fin 2)] Q₂) y + Bv y * (∂[(1 : Fin 2)] Q₂) y) -
        (Bu y * (∂[(0 : Fin 2)] θ) y + Bv y * (∂[(1 : Fin 2)] θ) y) := by
    filter_upwards [transportTerm_eventuallyEq Bu Bv (temperatureTail P χ ν) hx,
      (hTd 0), (hTd 1)] with y h1 h2 h3
    rw [h1, h2, h3]; ring
  have dq : DifferentiableAt ℝ (fun y ↦ Bu y * (∂[(0 : Fin 2)] Q₂) y +
      Bv y * (∂[(1 : Fin 2)] Q₂) y) x := (dBu.mul (dQ 0)).add (dBv.mul (dQ 1))
  have dt : DifferentiableAt ℝ (fun y ↦ Bu y * (∂[(0 : Fin 2)] θ) y +
      Bv y * (∂[(1 : Fin 2)] θ) y) x := (dBu.mul (dθ 0)).add (dBv.mul (dθ 1))
  have hd : ∀ g : ℝ^2 → ℝ, DifferentiableAt ℝ (∂[(0 : Fin 2)] g) x →
      DifferentiableAt ℝ (∂[(1 : Fin 2)] g) x →
      (∂[(0 : Fin 2)] (fun y ↦ Bu y * (∂[(0 : Fin 2)] g) y + Bv y * (∂[(1 : Fin 2)] g) y)) x =
        (∂[(0 : Fin 2)] Bu) x * (∂[(0 : Fin 2)] g) x +
          Bu x * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] g)) x +
          ((∂[(0 : Fin 2)] Bv) x * (∂[(1 : Fin 2)] g) x +
            Bv x * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] g)) x) := by
    intro g h0 h1
    rw [partialDeriv_add (f := fun y ↦ Bu y * (∂[(0 : Fin 2)] g) y)
      (g := fun y ↦ Bv y * (∂[(1 : Fin 2)] g) y) (dBu.mul h0) (dBv.mul h1),
      partialDeriv_mul dBu h0, partialDeriv_mul dBv h1]
  have XT : (∂[(0 : Fin 2)] (transportTerm Bu Bv (temperatureTail P χ ν))) x =
      (∂[(0 : Fin 2)] (transportTerm Bu Bv Q₂)) x - (∂[(0 : Fin 2)] (transportTerm Bu Bv θ)) x := by
    rw [partialDeriv_congr_nhds 0 tT, partialDeriv_sub dq dt, partialDeriv_congr_nhds 0 tQ,
      partialDeriv_congr_nhds 0 tθ]
  -- the profile state near `x`
  have hη : P.state.eta =ᶠ[𝓝 x] ∂[(0 : Fin 2)] θ :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) P.state_eta_eqOn
  have hηx : P.state.eta x = (∂[(0 : Fin 2)] θ) x := hη.self_of_nhds
  have hξx : P.state.xi x = (∂[(1 : Fin 2)] θ) x := P.state_xi_eqOn hx
  have hηd : ∀ k : Fin 2, partialDerivWithin k P.state.eta {y | 0 ≤ y 1} x =
      (∂[k] (∂[(0 : Fin 2)] θ)) x := fun k ↦ by
    rw [PDE.partialDerivWithin_of_mem_nhds k hH, partialDeriv_congr_nhds k hη]
  have hsymθ : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] θ)) x = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ)) x :=
    (partialDeriv_partialDeriv_comm_at 0 1 hθx).symm
  have hsymQ : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] Q₂)) x =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Q₂)) x := (partialDeriv_partialDeriv_comm_at 0 1 hQx).symm
  -- the tail derivatives at `x`
  have eT0 : (∂[(0 : Fin 2)] (temperatureTail P χ ν)) x =
      (∂[(0 : Fin 2)] Q₂) x - (∂[(0 : Fin 2)] θ) x := (hTd 0).self_of_nhds
  have eT00 : (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] (temperatureTail P χ ν))) x =
      (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] Q₂)) x - (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] θ)) x := by
    rw [partialDeriv_congr_nhds 0 (hTd 0), partialDeriv_sub (dQ 0) (dθ 0)]
  have eT10 : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (temperatureTail P χ ν))) x =
      (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] Q₂)) x - (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] θ)) x := by
    rw [partialDeriv_congr_nhds 1 (hTd 0), partialDeriv_sub (dQ 0) (dθ 0)]
  -- the planar transport of `θ̄_x`
  have hP : strainFreeVelocity ψ₁ .ux x * P.state.eta x +
      strainFreeVelocity ψ₁ .vx x * P.state.xi x + transportTerm Bu Bv P.state.eta x =
        (∂[(0 : Fin 2)] (transportTerm Bu Bv θ)) x := by
    rw [partialDeriv_congr_nhds 0 tθ, hd θ (dθ 0) (dθ 1)]
    simp only [transportTerm, hηd, hηx, hξx, eux, evx, eBu0, eBv0, hsymθ]
    ring
  -- the cross term
  have hcross : (∂[(0 : Fin 2)] (correctedVelocityDifference P c Ψ 1)) x =
      (∂[(0 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 1) x - P.velocityDeriv 0 1 x := by
    have d0 : DifferentiableAt ℝ (∂[(0 : Fin 2)] P.streamFunction) x :=
      (hψ.partialDeriv 0 (k := 1) (by norm_num)).differentiableAt (by norm_num)
    have dl : DifferentiableAt ℝ (fun y : ℝ^2 ↦
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * y 1) x :=
      (differentiableAt_const _).mul (EuclideanSpace.proj 1 : ℝ^2 →L[ℝ] ℝ).differentiableAt
    have e : correctedVelocityDifference P c Ψ 1 = fun y ↦
        (rescaledVelocity c Ψ y 1 - (∂[(0 : Fin 2)] P.streamFunction) y) +
          (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * y 1 := by
      funext y
      simp only [correctedVelocityDifference, planarStreamVelocity_apply_one, one_ne_zero,
        ite_false]
      ring
    rw [e, partialDeriv_add (f := fun y ↦ rescaledVelocity c Ψ y 1 -
        (∂[(0 : Fin 2)] P.streamFunction) y) (hΨ.sub d0) dl, partialDeriv_sub hΨ d0,
      P.velocityDeriv_eqOn 0 1 hx]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord, planarStreamVelocity_apply_one,
      zero_ne_one, ite_false, mul_zero, add_zero]
  simp only [PerturbationState.add_eta, PerturbationState.sub_eta, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, eulerCoupling, planarCoupling, lowerOperator, sourceAdvection,
    couplingCross, couplingTail, FrozenProfile.strainRange, hηd, hηx]
  rw [hkey, hcross, XT, eT0, eT00, eT10, ← hP]
  rw [← hQ₂, hsymQ] at *
  simp only [← hBu, ← hBv, hηx]
  ring

/-- **The `ξ` component of the coupling difference** at a point of the open upper half-plane,
given the transport identity for `∂ᵧ(·∇θ̄₀)`. The profile velocity `u(Ψ̄)₀` need not be
differentiable where `η` vanishes (at the axis `r = 0` of the rescaled variables). -/
theorem couplingDifference_xi_eq {x : ℝ^2} (hx : x ∈ upperHalfPlane)
    (hθ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 P.temperature y)
    (hQ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (truncatedProfile P χ ν).2 y)
    (hψ₁ : ContDiffAt ℝ 2 ψ₁ x) (hψ : ContDiffAt ℝ 2 P.streamFunction x)
    (hΨ : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 0) x ∨ W.eta x = 0)
    (hkey : (∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ)
        (truncatedProfile P χ ν).2)) x =
      (∂[(1 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) (truncatedProfile P χ ν).2)) x +
        (∂[(1 : Fin 2)] (transportTerm (strainFreeVelocity ψD .u) (strainFreeVelocity ψD .v)
          (truncatedProfile P χ ν).2)) x +
        (∂[(1 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v)
          (truncatedProfile P χ ν).2)) x +
        rescaledStrain c φ * (x 0 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (truncatedProfile P χ ν).2)) x -
          (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2) x -
          x 1 * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (truncatedProfile P χ ν).2)) x)) :
    (eulerCoupling P c (truncatedProfile P χ ν) Ψ φ W - planarCoupling P W ψ₁).xi x =
      (lowerOperator c (truncatedProfile P χ ν) φ W - sourceAdvection (truncatedProfile P χ ν) ψD -
        couplingCross P c Ψ W + couplingTail P χ ν c φ ψ₁).xi x := by
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  obtain ⟨dBu, dBv, -, eBu1, -, eBv1⟩ := strainFreeVelocity_partialDeriv hx hψ₁
  obtain ⟨eux, euy, -⟩ := strainFreeVelocity_deriv_apply (ψ := ψ₁) hx
  set Q₂ := (truncatedProfile P χ ν).2 with hQ₂
  set θ := P.temperature with hθdef
  set Bu := strainFreeVelocity ψ₁ .u with hBu
  set Bv := strainFreeVelocity ψ₁ .v with hBv
  have hθx := hθ.self_of_nhds
  have hQx := hQ.self_of_nhds
  have dθ : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] θ) x := fun k ↦
    (hθx.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have dQ : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] Q₂) x := fun k ↦
    (hQx.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have tθ := transportTerm_eventuallyEq Bu Bv θ hx
  have tQ := transportTerm_eventuallyEq Bu Bv Q₂ hx
  have hTd : ∀ k : Fin 2, ∂[k] (temperatureTail P χ ν) =ᶠ[𝓝 x]
      fun y ↦ (∂[k] Q₂) y - (∂[k] θ) y := by
    intro k
    filter_upwards [hθ, hQ] with y hy1 hy2
    rw [temperatureTail_eq, partialDeriv_sub (g := fun z ↦ truncationLevel P ν + P.temperature z)
      (hy2.differentiableAt (by norm_num))
      ((differentiableAt_const _).add (hy1.differentiableAt (by norm_num))),
      partialDeriv_add (differentiableAt_const _) (hy1.differentiableAt (by norm_num)),
      partialDeriv_const, zero_add]
  have tT : transportTerm Bu Bv (temperatureTail P χ ν) =ᶠ[𝓝 x] fun y ↦
      (Bu y * (∂[(0 : Fin 2)] Q₂) y + Bv y * (∂[(1 : Fin 2)] Q₂) y) -
        (Bu y * (∂[(0 : Fin 2)] θ) y + Bv y * (∂[(1 : Fin 2)] θ) y) := by
    filter_upwards [transportTerm_eventuallyEq Bu Bv (temperatureTail P χ ν) hx,
      (hTd 0), (hTd 1)] with y h1 h2 h3
    rw [h1, h2, h3]; ring
  have dq : DifferentiableAt ℝ (fun y ↦ Bu y * (∂[(0 : Fin 2)] Q₂) y +
      Bv y * (∂[(1 : Fin 2)] Q₂) y) x := (dBu.mul (dQ 0)).add (dBv.mul (dQ 1))
  have dt : DifferentiableAt ℝ (fun y ↦ Bu y * (∂[(0 : Fin 2)] θ) y +
      Bv y * (∂[(1 : Fin 2)] θ) y) x := (dBu.mul (dθ 0)).add (dBv.mul (dθ 1))
  have hd : ∀ g : ℝ^2 → ℝ, DifferentiableAt ℝ (∂[(0 : Fin 2)] g) x →
      DifferentiableAt ℝ (∂[(1 : Fin 2)] g) x →
      (∂[(1 : Fin 2)] (fun y ↦ Bu y * (∂[(0 : Fin 2)] g) y + Bv y * (∂[(1 : Fin 2)] g) y)) x =
        (∂[(1 : Fin 2)] Bu) x * (∂[(0 : Fin 2)] g) x +
          Bu x * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] g)) x +
          ((∂[(1 : Fin 2)] Bv) x * (∂[(1 : Fin 2)] g) x +
            Bv x * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] g)) x) := by
    intro g h0 h1
    rw [partialDeriv_add (f := fun y ↦ Bu y * (∂[(0 : Fin 2)] g) y)
      (g := fun y ↦ Bv y * (∂[(1 : Fin 2)] g) y) (dBu.mul h0) (dBv.mul h1),
      partialDeriv_mul dBu h0, partialDeriv_mul dBv h1]
  have XT : (∂[(1 : Fin 2)] (transportTerm Bu Bv (temperatureTail P χ ν))) x =
      (∂[(1 : Fin 2)] (transportTerm Bu Bv Q₂)) x -
        (∂[(1 : Fin 2)] (transportTerm Bu Bv θ)) x := by
    rw [partialDeriv_congr_nhds 1 tT, partialDeriv_sub dq dt, partialDeriv_congr_nhds 1 tQ,
      partialDeriv_congr_nhds 1 tθ]
  have hξ : P.state.xi =ᶠ[𝓝 x] ∂[(1 : Fin 2)] θ :=
    Filter.eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) P.state_xi_eqOn
  have hξx : P.state.xi x = (∂[(1 : Fin 2)] θ) x := hξ.self_of_nhds
  have hηx : P.state.eta x = (∂[(0 : Fin 2)] θ) x := P.state_eta_eqOn hx
  have hξd : ∀ k : Fin 2, partialDerivWithin k P.state.xi {y | 0 ≤ y 1} x =
      (∂[k] (∂[(1 : Fin 2)] θ)) x := fun k ↦ by
    rw [PDE.partialDerivWithin_of_mem_nhds k hH, partialDeriv_congr_nhds k hξ]
  have hsymθ : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] θ)) x = (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ)) x :=
    (partialDeriv_partialDeriv_comm_at 0 1 hθx).symm
  have hsymQ : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] Q₂)) x =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Q₂)) x := (partialDeriv_partialDeriv_comm_at 0 1 hQx).symm
  have hsymψ : (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] ψ₁)) x =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ₁)) x := (partialDeriv_partialDeriv_comm_at 0 1 hψ₁).symm
  have eT1 : (∂[(1 : Fin 2)] (temperatureTail P χ ν)) x =
      (∂[(1 : Fin 2)] Q₂) x - (∂[(1 : Fin 2)] θ) x := (hTd 1).self_of_nhds
  have eT01 : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] (temperatureTail P χ ν))) x =
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] Q₂)) x - (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] θ)) x := by
    rw [partialDeriv_congr_nhds 0 (hTd 1), partialDeriv_sub (dQ 1) (dθ 1)]
  have eT11 : (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] (temperatureTail P χ ν))) x =
      (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] Q₂)) x - (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] θ)) x := by
    rw [partialDeriv_congr_nhds 1 (hTd 1), partialDeriv_sub (dQ 1) (dθ 1)]
  have hP : strainFreeVelocity ψ₁ .uy x * P.state.eta x -
      strainFreeVelocity ψ₁ .ux x * P.state.xi x + transportTerm Bu Bv P.state.xi x =
        (∂[(1 : Fin 2)] (transportTerm Bu Bv θ)) x := by
    rw [partialDeriv_congr_nhds 1 tθ, hd θ (dθ 0) (dθ 1)]
    simp only [transportTerm, hξd, hηx, hξx, eux, euy, eBu1, eBv1, hsymθ, hsymψ]
    ring
  have hcross : (∂[(1 : Fin 2)] (correctedVelocityDifference P c Ψ 0)) x * W.eta x =
      ((∂[(1 : Fin 2)] fun y ↦ rescaledVelocity c Ψ y 0) x - P.velocityDeriv 1 0 x) * W.eta x := by
    rcases hΨ with hΨ | hη
    swap
    · rw [hη, mul_zero, mul_zero]
    congr 1
    have d1 : DifferentiableAt ℝ (∂[(1 : Fin 2)] P.streamFunction) x :=
      (hψ.partialDeriv 1 (k := 1) (by norm_num)).differentiableAt (by norm_num)
    have dl : DifferentiableAt ℝ (fun y : ℝ^2 ↦
        (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * y 0) x :=
      (differentiableAt_const _).mul (EuclideanSpace.proj 0 : ℝ^2 →L[ℝ] ℝ).differentiableAt
    have e : correctedVelocityDifference P c Ψ 0 = fun y ↦
        (rescaledVelocity c Ψ y 0 + (∂[(1 : Fin 2)] P.streamFunction) y) -
          (rescaledStrain c Ψ - strainAtOrigin P.vorticity) * y 0 := by
      funext y
      simp only [correctedVelocityDifference, planarStreamVelocity_apply_zero, ite_true]
      ring
    have hneg : (∂[(1 : Fin 2)] fun y ↦ -(∂[(1 : Fin 2)] P.streamFunction) y) x =
        -(∂[(1 : Fin 2)] (∂[(1 : Fin 2)] P.streamFunction)) x := partialDeriv_neg
    rw [e, partialDeriv_sub (f := fun y ↦ rescaledVelocity c Ψ y 0 +
        (∂[(1 : Fin 2)] P.streamFunction) y) (hΨ.add d1) dl, partialDeriv_add hΨ d1,
      P.velocityDeriv_eqOn 1 0 hx]
    simp only [PDE.partialDeriv_const_mul_fun, partialDeriv_coord, planarStreamVelocity_apply_zero,
      one_ne_zero, ite_false, mul_zero, sub_zero, hneg]
    ring
  simp only [PerturbationState.add_xi, PerturbationState.sub_xi, Pi.add_apply,
    Pi.sub_apply, Pi.neg_apply, eulerCoupling, planarCoupling, lowerOperator, sourceAdvection,
    couplingCross, couplingTail, FrozenProfile.strainRange, hξd, hξx]
  rw [hkey, XT, eT1, eT01, eT11, ← hP]
  rw [← hQ₂] at *
  simp only [← hBu, ← hBv, hξx, hsymQ]
  linear_combination hcross

end Algebra

/-! ### The velocity of the remainder stream -/

section Decomposition

variable {c S MΩ MD : ℝ} {ωe ω₁ φ ψ₁ : ℝ^2 → ℝ}

/-- **The main stream splits as `Ψ = qP(D) + ψ₁`** on the closed upper half-plane, with
`D = Ω - ω₁`: both sides are half-plane streams of `Ω`. -/
theorem mainStream_eqOn_add (hS : IsSupportedRescaledStream c S ωe φ)
    (hΩ : IsSource (mainSource c ωe φ) MΩ) (hD : IsSource (couplingSource c ω₁ φ) MD)
    (hω : ∀ y ∈ upperHalfPlane, ωe y = ω₁ y) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁) :
    EqOn (mainStream c φ)
      (fun y ↦ GreenFunction.quadrantPotential (couplingSource c ω₁ φ) y + ψ₁ y) {y | 0 ≤ y 1} := by
  have hv : ∀ y ∈ upperHalfPlane, ω₁ y = (mainSource c ωe φ - couplingSource c ω₁ φ) y := by
    intro y hy
    simp only [Pi.sub_apply, couplingSource, mainSource, weightedVorticity, hω y hy]
    ring
  have h := hψ₁.eqOn ((hΩ.isHalfPlaneStream.sub hD.isHalfPlaneStream).congr_vorticity hv)
  intro y hy
  have := h hy
  simp only [Pi.sub_apply] at this
  rw [mainStream_eqOn_quadrantPotential hS hy]
  linarith

/-- **The strain identity** `c^E = c(qP(D)) + c(ψ₁)`: `c^E = -φ_xy(0) = -Ψ_xy(0)`, and
`ψ₁ = Ψ - qP(D)` on the open half-plane with `∂ₓ∂ᵧqP(D) → m(D) = -c(qP(D))` at the origin. -/
theorem rescaledStrain_eq_add (hS : IsSupportedRescaledStream c S ωe φ)
    (hΩ : IsSource (mainSource c ωe φ) MΩ) (hD : IsSource (couplingSource c ω₁ φ) MD)
    (hω : ∀ y ∈ upperHalfPlane, ωe y = ω₁ y) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁) :
    rescaledStrain c φ =
      streamStrain (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) + streamStrain ψ₁ := by
  have hΨ : ContDiff ℝ 2 (mainStream c φ) := contDiff_mainStream hS.scale_pos hS.stream.contDiff
  have hE := mainStream_eqOn_add hS hΩ hD hω hψ₁
  have hqC : ∀ y ∈ upperHalfPlane, ContDiffAt ℝ 2
      (fun z ↦ -GreenFunction.quadrantPotential (couplingSource c ω₁ φ) z) y := fun y hy ↦
    (hD.isHalfPlaneStream.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).neg
  have hneg : (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun z ↦
      -GreenFunction.quadrantPotential (couplingSource c ω₁ φ) z)) = fun y ↦
        -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)]
          (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)))) y := by
    have h1 : (∂[(1 : Fin 2)] fun z ↦
        -GreenFunction.quadrantPotential (couplingSource c ω₁ φ) z) = fun z ↦
          -(∂[(1 : Fin 2)] (GreenFunction.quadrantPotential (couplingSource c ω₁ φ))) z := by
      funext z; exact partialDeriv_neg
    funext y
    rw [h1]
    exact partialDeriv_neg
  have hlim : Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] fun z ↦
      -GreenFunction.quadrantPotential (couplingSource c ω₁ φ) z)) (𝓝[upperHalfPlane] 0)
        (𝓝 (-mixedCoefficient (couplingSource c ω₁ φ))) := by
    rw [hneg]
    exact hD.tendsto_mixedDeriv_quadrantPotential.neg
  have h := originLimit_partialDeriv_partialDeriv_add (f := ψ₁) (h := mainStream c φ)
    (fun y hy ↦ by
      have := hE (Boussinesq.upperHalfPlane_subset_closed hy)
      simp only at this ⊢
      linarith) hqC hlim hΨ
  have e1 : streamStrain ψ₁ = -(-mixedCoefficient (couplingSource c ω₁ φ) +
      (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0) := by
    rw [streamStrain, mixedDerivAtOrigin, h, mixedDeriv_mainStream_zero hS]
  have e2 : rescaledStrain c φ = -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] φ)) 0 :=
    partialDeriv_rescaledVelocity_zero_zero hS.stream
  rw [e1, e2, hD.streamStrain_quadrantPotential]
  ring

/-- **The velocity decomposition** `u^E(φ₁) = u_R + ũ(qP(D)) + ũ(ψ₁) + c^E (x₀, -x₁)` at the
points of the open upper half-plane inside `B(0, R₄)`. -/
theorem rescaledVelocity_eq_add (hS : IsSupportedRescaledStream c S ωe φ)
    (hΩ : IsSource (mainSource c ωe φ) MΩ) (hD : IsSource (couplingSource c ω₁ φ) MD)
    (hω : ∀ y ∈ upperHalfPlane, ωe y = ω₁ y) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁) {y : ℝ^2}
    (hy : y ∈ upperHalfPlane) (hyR : ‖y‖ < cutoffRadius c 4) :
    rescaledVelocity c φ y 0 = velocityRemainder c φ y 0 +
        strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .u y +
        strainFreeVelocity ψ₁ .u y + rescaledStrain c φ * y 0 ∧
      rescaledVelocity c φ y 1 = velocityRemainder c φ y 1 +
        strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .v y +
        strainFreeVelocity ψ₁ .v y - rescaledStrain c φ * y 1 := by
  set q := GreenFunction.quadrantPotential (couplingSource c ω₁ φ) with hq
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy
  have dq : DifferentiableAt ℝ q y :=
    (hD.isHalfPlaneStream.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have d1 : DifferentiableAt ℝ ψ₁ y :=
    (hψ₁.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have hev : mainStream c φ =ᶠ[𝓝 y] fun z ↦ q z + ψ₁ z :=
    eventuallyEq_of_mem hH (mainStream_eqOn_add hS hΩ hD hω hψ₁)
  have hk : ∀ k : Fin 2, (∂[k] (mainStream c φ)) y = (∂[k] q) y + (∂[k] ψ₁) y := fun k ↦ by
    rw [partialDeriv_congr_nhds k hev, partialDeriv_add dq d1]
  obtain ⟨hDu, hDv⟩ := strainFreeVelocity_eventuallyEq (ψ := q) hy
  obtain ⟨h1u, h1v⟩ := strainFreeVelocity_eventuallyEq (ψ := ψ₁) hy
  have eDu : strainFreeVelocity q .u y = -(∂[(1 : Fin 2)] q) y - streamStrain q * y 0 :=
    hDu.self_of_nhds
  have eDv : strainFreeVelocity q .v y = (∂[(0 : Fin 2)] q) y + streamStrain q * y 1 :=
    hDv.self_of_nhds
  have e1u : strainFreeVelocity ψ₁ .u y = -(∂[(1 : Fin 2)] ψ₁) y - streamStrain ψ₁ * y 0 :=
    h1u.self_of_nhds
  have e1v : strainFreeVelocity ψ₁ .v y = (∂[(0 : Fin 2)] ψ₁) y + streamStrain ψ₁ * y 1 :=
    h1v.self_of_nhds
  have hs := rescaledStrain_eq_add hS hΩ hD hω hψ₁
  rw [← hq] at hs
  have hE := rescaledVelocity_eq hS.scale_pos hS.stream.contDiff hyR
  constructor
  · rw [hE, PiLp.add_apply, planarStreamVelocity_apply_zero, hk 1, eDu, e1u, hs]
    ring
  · rw [hE, PiLp.add_apply, planarStreamVelocity_apply_one, hk 0, eDv, e1v, hs]
    ring

/-- **The transport identity** `u^E(φ₁)·∇f = u_R·∇f + ũ(qP(D))·∇f + ũ(ψ₁)·∇f +
c^E (x₀ ∂ₓf - x₁ ∂ᵧf)` near the points of the open upper half-plane inside `B(0, R₄)`. -/
theorem advectiveDerivative_rescaledVelocity_eventuallyEq
    (hS : IsSupportedRescaledStream c S ωe φ)
    (hΩ : IsSource (mainSource c ωe φ) MΩ) (hD : IsSource (couplingSource c ω₁ φ) MD)
    (hω : ∀ y ∈ upperHalfPlane, ωe y = ω₁ y) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁) {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) (hxR : ‖x‖ < cutoffRadius c 4) (f : ℝ^2 → ℝ) :
    advectiveDerivative (rescaledVelocity c φ) f =ᶠ[𝓝 x] fun y ↦
      advectiveDerivative (velocityRemainder c φ) f y +
        transportTerm
          (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .u)
          (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .v) f y +
        transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f y +
        rescaledStrain c φ * (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y) := by
  have hU : upperHalfPlane ∩ Metric.ball (0 : ℝ^2) (cutoffRadius c 4) ∈ 𝓝 x :=
    inter_mem (isOpen_upperHalfPlane.mem_nhds hx)
      (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hxR))
  filter_upwards [hU] with y hy
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy.1
  obtain ⟨e0, e1⟩ := rescaledVelocity_eq_add hS hΩ hD hω hψ₁ hy.1 (mem_ball_zero_iff.1 hy.2)
  simp only [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, transportTerm,
    PDE.partialDerivWithin_of_mem_nhds _ hH]
  rw [e0, e1]
  ring

end Decomposition

/-! ### The derivatives of the transports -/

section Derivatives

variable {c S MΩ MD : ℝ} {ωe ω₁ φ ψ₁ f : ℝ^2 → ℝ} {x : ℝ^2}

/-- The derivatives of the strain part `s (x₀ ∂ₓf - x₁ ∂ᵧf)` of a transport. -/
theorem partialDeriv_strainTransport (hf : ContDiffAt ℝ 2 f x) (s : ℝ) :
    DifferentiableAt ℝ
        (fun y ↦ s * (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y)) x ∧
      (∂[(0 : Fin 2)] fun y ↦ s * (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y)) x =
        s * ((∂[(0 : Fin 2)] f) x + x 0 * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] f)) x -
          x 1 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] f)) x) ∧
      (∂[(1 : Fin 2)] fun y ↦ s * (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y)) x =
        s * (x 0 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] f)) x - (∂[(1 : Fin 2)] f) x -
          x 1 * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] f)) x) := by
  have d : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] f) x := fun k ↦
    (hf.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have dc : ∀ j : Fin 2, DifferentiableAt ℝ (fun y : ℝ^2 ↦ y j) x := fun j ↦
    (EuclideanSpace.proj j : ℝ^2 →L[ℝ] ℝ).differentiableAt
  have hg : ∀ k : Fin 2,
      (∂[k] fun y ↦ y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y) x =
        ((∂[k] fun y : ℝ^2 ↦ y 0) x * (∂[(0 : Fin 2)] f) x + x 0 * (∂[k] (∂[(0 : Fin 2)] f)) x) -
          ((∂[k] fun y : ℝ^2 ↦ y 1) x * (∂[(1 : Fin 2)] f) x +
            x 1 * (∂[k] (∂[(1 : Fin 2)] f)) x) := fun k ↦ by
    rw [partialDeriv_sub (f := fun y ↦ y 0 * (∂[(0 : Fin 2)] f) y)
      (g := fun y ↦ y 1 * (∂[(1 : Fin 2)] f) y) ((dc 0).mul (d 0)) ((dc 1).mul (d 1)),
      partialDeriv_mul (dc 0) (d 0), partialDeriv_mul (dc 1) (d 1)]
  refine ⟨(differentiableAt_const s).mul (((dc 0).mul (d 0)).sub ((dc 1).mul (d 1))), ?_, ?_⟩
  · rw [PDE.partialDeriv_const_mul_fun]
    simp only [hg, partialDeriv_coord]
    simp
  · rw [PDE.partialDeriv_const_mul_fun]
    simp only [hg, partialDeriv_coord]
    simp only [one_ne_zero, ite_false, ite_true, zero_mul, one_mul, zero_add]
    ring

/-- **The derivatives of the transport identity** at the points of the open upper half-plane
inside `B(0, R₄)`, for `f` of class `C²` there. -/
theorem partialDeriv_advectiveDerivative_rescaledVelocity
    (hS : IsSupportedRescaledStream c S ωe φ)
    (hΩ : IsSource (mainSource c ωe φ) MΩ) (hD : IsSource (couplingSource c ω₁ φ) MD)
    (hω : ∀ y ∈ upperHalfPlane, ωe y = ω₁ y) (hψ₁ : IsHalfPlaneStream ω₁ ψ₁)
    (hx : x ∈ upperHalfPlane) (hxR : ‖x‖ < cutoffRadius c 4) (hf : ContDiffAt ℝ 2 f x) :
    (∂[(0 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) f)) x =
        (∂[(0 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) f)) x +
          (∂[(0 : Fin 2)] (transportTerm
            (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .u)
            (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .v) f))
              x +
          (∂[(0 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f))
            x +
          rescaledStrain c φ * ((∂[(0 : Fin 2)] f) x + x 0 * (∂[(0 : Fin 2)] (∂[(0 : Fin 2)] f)) x -
            x 1 * (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] f)) x) ∧
      (∂[(1 : Fin 2)] (advectiveDerivative (rescaledVelocity c φ) f)) x =
        (∂[(1 : Fin 2)] (advectiveDerivative (velocityRemainder c φ) f)) x +
          (∂[(1 : Fin 2)] (transportTerm
            (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .u)
            (strainFreeVelocity (GreenFunction.quadrantPotential (couplingSource c ω₁ φ)) .v) f))
              x +
          (∂[(1 : Fin 2)] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f))
            x +
          rescaledStrain c φ * (x 0 * (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] f)) x -
            (∂[(1 : Fin 2)] f) x - x 1 * (∂[(1 : Fin 2)] (∂[(1 : Fin 2)] f)) x) := by
  set q := GreenFunction.quadrantPotential (couplingSource c ω₁ φ) with hq
  have hc := hS.scale_pos
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
  have hev := advectiveDerivative_rescaledVelocity_eventuallyEq hS hΩ hD hω hψ₁ hx hxR f
  rw [← hq] at hev
  have df : ∀ k : Fin 2, DifferentiableAt ℝ (∂[k] f) x := fun k ↦
    (hf.partialDeriv k (k := 1) (by norm_num)).differentiableAt (by norm_num)
  have hw : radius c x ≠ 0 := by
    have h1 := mul_abs_le_of_norm_lt hc hxR 1
    have h2 : c * x 1 ≤ c * |x 1| := mul_le_mul_of_nonneg_left (le_abs_self _) hc.le
    unfold radius
    linarith
  have dU := differentiableAt_rescaledVelocity_apply hS.stream.contDiff hw
  have dE : DifferentiableAt ℝ (advectiveDerivative (rescaledVelocity c φ) f) x := by
    have e : advectiveDerivative (rescaledVelocity c φ) f = fun y ↦
        rescaledVelocity c φ y 0 * (∂[(0 : Fin 2)] f) y +
          rescaledVelocity c φ y 1 * (∂[(1 : Fin 2)] f) y := by
      funext y; rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two]
    rw [e]
    exact ((dU 0).mul (df 0)).add ((dU 1).mul (df 1))
  have dT : ∀ ψ : ℝ^2 → ℝ, ContDiffAt ℝ 2 ψ x →
      DifferentiableAt ℝ (transportTerm (strainFreeVelocity ψ .u) (strainFreeVelocity ψ .v) f) x :=
    fun ψ hψ ↦ by
      obtain ⟨du, dv, -⟩ := strainFreeVelocity_partialDeriv hx hψ
      exact ((du.mul (df 0)).add (dv.mul (df 1))).congr_of_eventuallyEq
        (transportTerm_eventuallyEq _ _ f hx)
  have dD := dT q (hD.isHalfPlaneStream.contDiffOn.contDiffAt hH)
  have d1 := dT ψ₁ (hψ₁.contDiffOn.contDiffAt hH)
  obtain ⟨dL, eL0, eL1⟩ := partialDeriv_strainTransport hf (rescaledStrain c φ)
  have hR : advectiveDerivative (velocityRemainder c φ) f =ᶠ[𝓝 x] fun y ↦
      ((advectiveDerivative (rescaledVelocity c φ) f y -
        transportTerm (strainFreeVelocity q .u) (strainFreeVelocity q .v) f y) -
        transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f y) -
        rescaledStrain c φ * (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y) := by
    filter_upwards [hev] with y hy
    rw [hy]
    ring
  have hRk : ∀ k : Fin 2, (∂[k] (advectiveDerivative (velocityRemainder c φ) f)) x =
      (∂[k] (advectiveDerivative (rescaledVelocity c φ) f)) x -
        (∂[k] (transportTerm (strainFreeVelocity q .u) (strainFreeVelocity q .v) f)) x -
        (∂[k] (transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f)) x -
        (∂[k] fun y ↦ rescaledStrain c φ *
          (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y)) x := fun k ↦ by
    rw [partialDeriv_congr_nhds k hR,
      partialDeriv_sub (f := fun y ↦ (advectiveDerivative (rescaledVelocity c φ) f y -
        transportTerm (strainFreeVelocity q .u) (strainFreeVelocity q .v) f y) -
        transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f y)
        (g := fun y ↦ rescaledStrain c φ *
          (y 0 * (∂[(0 : Fin 2)] f) y - y 1 * (∂[(1 : Fin 2)] f) y)) ((dE.sub dD).sub d1) dL,
      partialDeriv_sub (f := fun y ↦ advectiveDerivative (rescaledVelocity c φ) f y -
        transportTerm (strainFreeVelocity q .u) (strainFreeVelocity q .v) f y)
        (g := transportTerm (strainFreeVelocity ψ₁ .u) (strainFreeVelocity ψ₁ .v) f)
        (dE.sub dD) d1,
      partialDeriv_sub dE dD]
  constructor
  · rw [hRk 0, eL0]; ring
  · rw [hRk 1, eL1]; ring

/-- Where the first derivatives of `f` vanish, so do its transports. -/
theorem advectiveDerivative_eventuallyEq_zero (V : ℝ^2 → ℝ^2)
    (h0 : ∂[(0 : Fin 2)] f =ᶠ[𝓝 x] fun _ ↦ 0) (h1 : ∂[(1 : Fin 2)] f =ᶠ[𝓝 x] fun _ ↦ 0) :
    advectiveDerivative V f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [h0, h1] with y e0 e1
  rw [advectiveDerivative_eq_sum_mul_partialDeriv, Fin.sum_univ_two, e0, e1]
  ring

/-- Where the first derivatives of `f` vanish near a point of the open upper half-plane, so do
its transports by the planar velocities. -/
theorem transportTerm_eventuallyEq_zero (Uu Uv : ℝ^2 → ℝ) (hx : x ∈ upperHalfPlane)
    (h0 : ∂[(0 : Fin 2)] f =ᶠ[𝓝 x] fun _ ↦ 0) (h1 : ∂[(1 : Fin 2)] f =ᶠ[𝓝 x] fun _ ↦ 0) :
    transportTerm Uu Uv f =ᶠ[𝓝 x] fun _ ↦ 0 := by
  filter_upwards [transportTerm_eventuallyEq Uu Uv f hx, h0, h1] with y e e0 e1
  rw [e, e0, e1]
  ring

end Derivatives

/-! ### The identity -/

section Identity

variable {P : FrozenProfile} {χ : ℝ → ℝ} {ν c S MΩ MD : ℝ} {ωe φ Ψ ψ₁ : ℝ^2 → ℝ}
  {W : PerturbationState}

/-- **The decomposition of the coupling difference** on the quadrant, for a remainder `W` whose
vorticity has the rescaled stream `φ` through a field `ω` equal to it on the open half-plane (the
even extension), with main source `Ω = Ω(ω)` and `D = Ω - ω₁` sources, a half-plane stream `ψ₁`
of `ω₁`, a `C²` profile stream `Ψ`, the truncation inside `B(0, R₄)` and `η` vanishing at the
axis `r = 0`. It is the general form of `exists_couplingDifference_eqOn`. Proof: inside
`B(0, R₄)` the transport identity and its derivatives feed the pointwise algebra of the three
components; beyond `R₄ > 2ν` the truncated profile and all its transports vanish. -/
theorem couplingDifference_eqOn (hP : P.Spec) (hχ : IsTruncationCutoff χ) (hν : 0 < ν)
    (hS : IsSupportedRescaledStream c S ωe φ) (hΩ : IsSource (mainSource c ωe φ) MΩ)
    (hD : IsSource (couplingSource c W.omega φ) MD) (hω : ∀ y ∈ upperHalfPlane, ωe y = W.omega y)
    (hψ₁ : IsHalfPlaneStream W.omega ψ₁) (hΨ : ContDiff ℝ 2 Ψ)
    (hνR : 2 * ν < cutoffRadius c 4) (hη : ∀ x ∈ quadrant, radius c x = 0 → W.eta x = 0)
    (i : Fin 3) :
    EqOn ((eulerCoupling P c (truncatedProfile P χ ν) Ψ φ W - planarCoupling P W ψ₁).component i)
      ((lowerOperator c (truncatedProfile P χ ν) φ W -
          sourceAdvection (truncatedProfile P χ ν)
            (GreenFunction.quadrantPotential (couplingSource c W.omega φ)) -
          couplingCross P c Ψ W + couplingTail P χ ν c φ ψ₁).component i) quadrant := by
  intro x hx
  have hx' : x ∈ upperHalfPlane := by rw [upperHalfPlane_eq_setOf]; exact hx.2
  have hH := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx'
  have hU := isOpen_upperHalfPlane.mem_nhds hx'
  have hQr := contDiffOn_truncatedProfile (ν := ν) hP hχ
  have hQ1 : DifferentiableAt ℝ (truncatedProfile P χ ν).1 x :=
    (hQr.1.contDiffAt hH).differentiableAt (by norm_num)
  have hQ2 : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 (truncatedProfile P χ ν).2 y := by
    filter_upwards [hU] with y hy
    exact (hQr.2.contDiffAt (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le
      (by norm_num)
  have hθ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 P.temperature y := by
    filter_upwards [hU] with y hy
    exact (hP.temperature_regular.contDiffOn.contDiffAt
      (FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hy)).of_le (by norm_num)
  have hvort : DifferentiableAt ℝ P.vorticity x :=
    (hP.vorticity_regular.contDiffOn.contDiffAt hH).differentiableAt (by norm_num)
  have hψ : ContDiffAt ℝ 2 P.streamFunction x :=
    (hP.streamFunction_regular.contDiffAt hH).of_le (by norm_num)
  have hψ₁x : ContDiffAt ℝ 2 ψ₁ x := hψ₁.contDiffOn.contDiffAt hH
  have hΨ1 : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 1) x := by
    have e : (fun y ↦ rescaledVelocity c Ψ y 1) = ∂[(0 : Fin 2)] Ψ := by
      funext y; simp [rescaledVelocity]
    rw [e]
    exact (contDiff_partialDeriv_of_succ (m := 1) hΨ).differentiable one_ne_zero x
  have hΨ0 : DifferentiableAt ℝ (fun y ↦ rescaledVelocity c Ψ y 0) x ∨ W.eta x = 0 := by
    by_cases hw : radius c x = 0
    · exact Or.inr (hη x hx hw)
    · exact Or.inl (differentiableAt_rescaledVelocity_apply hΨ hw 0)
  -- inside `B(0, R₄)`: the transport identity and its derivatives, then the pointwise algebra
  by_cases hxR : ‖x‖ < cutoffRadius c 4
  · obtain ⟨k0, k1⟩ :=
      partialDeriv_advectiveDerivative_rescaledVelocity hS hΩ hD hω hψ₁ hx' hxR hQ2.self_of_nhds
    have kω :=
      (advectiveDerivative_rescaledVelocity_eventuallyEq hS hΩ hD hω hψ₁ hx' hxR
        (truncatedProfile P χ ν).1).self_of_nhds
    fin_cases i
    · exact couplingDifference_omega_eq P χ ν c Ψ φ _ ψ₁ W hx' hvort hQ1 kω
    · exact couplingDifference_eta_eq P χ ν c Ψ φ _ ψ₁ W hx' hθ hQ2 hψ₁x hψ hΨ1 k0
    · exact couplingDifference_xi_eq P χ ν c Ψ φ _ ψ₁ W hx' hθ hQ2 hψ₁x hψ hΨ0 k1
  · -- beyond `R₄ > 2ν` the truncated profile vanishes and so do all its transports
    obtain ⟨-, e1, e2, e3⟩ := truncatedProfile_derivatives_eq_zero (P := P) hχ hν x
      (hνR.trans_le (not_lt.1 hxR))
    have z1 : ∀ V : ℝ^2 → ℝ^2, advectiveDerivative V (truncatedProfile P χ ν).1 x = 0 := fun V ↦
      (advectiveDerivative_eventuallyEq_zero V (e1 0) (e1 1)).self_of_nhds
    have t1 : ∀ Uu Uv : ℝ^2 → ℝ, transportTerm Uu Uv (truncatedProfile P χ ν).1 x = 0 :=
      fun Uu Uv ↦ (transportTerm_eventuallyEq_zero Uu Uv hx' (e1 0) (e1 1)).self_of_nhds
    have z2 : ∀ (V : ℝ^2 → ℝ^2) (k : Fin 2),
        (∂[k] (advectiveDerivative V (truncatedProfile P χ ν).2)) x = 0 := fun V k ↦ by
      rw [partialDeriv_congr_nhds k (advectiveDerivative_eventuallyEq_zero V (e2 0) (e2 1)),
        partialDeriv_const]
    have t2 : ∀ (Uu Uv : ℝ^2 → ℝ) (k : Fin 2),
        (∂[k] (transportTerm Uu Uv (truncatedProfile P χ ν).2)) x = 0 := fun Uu Uv k ↦ by
      rw [partialDeriv_congr_nhds k (transportTerm_eventuallyEq_zero Uu Uv hx' (e2 0) (e2 1)),
        partialDeriv_const]
    have f1 : ∀ k : Fin 2, (∂[k] (truncatedProfile P χ ν).1) x = 0 := fun k ↦
      (e1 k).self_of_nhds
    have f2 : ∀ k : Fin 2, (∂[k] (truncatedProfile P χ ν).2) x = 0 := fun k ↦
      (e2 k).self_of_nhds
    have f3 : ∀ k l : Fin 2, (∂[l] (∂[k] (truncatedProfile P χ ν).2)) x = 0 := fun k l ↦
      (e3 k l).self_of_nhds
    fin_cases i
    · exact couplingDifference_omega_eq P χ ν c Ψ φ _ ψ₁ W hx' hvort hQ1 (by simp [z1, t1, f1])
    · exact couplingDifference_eta_eq P χ ν c Ψ φ _ ψ₁ W hx' hθ hQ2 hψ₁x hψ hΨ1
        (by simp [z2, t2, f2, f3])
    · exact couplingDifference_xi_eq P χ ν c Ψ φ _ ψ₁ W hx' hθ hQ2 hψ₁x hψ hΨ0
        (by simp [z2, t2, f2, f3])

end Identity

/-! ### At the comparison times -/

section History

variable {P : FrozenProfile} {D : FiniteRankData} {B : Budgets D}

/-- **The coupling difference at the comparison times** (Part I, Section 6.4.9 with Section
6.4.4): for every half-plane stream `ψ₁` of `ω₁`, on the quadrant
`eulerCoupling - planarCoupling = 𝓛_R(ω₁, η₁) - sourceAdvection Q (qP(D₁)) - couplingCross +
couplingTail` with `D₁ = Ω(ω₁) - ω₁` built from `ω₁` itself (the main source sees `ω₁` only on the
closed half-plane, where it is its even extension). With this identity the field `coupling` of
`InnerComparisons` reduces to four bounds (`exists_couplingComparison`). Proof: at a comparison
time the history gives a supported rescaled stream of `ω₁`, the two sources and the truncation
inside `B(0, R₄)`, and `couplingDifference_eqOn` applies. -/
theorem exists_couplingDifference_eqOn (hP : P.Spec) (C : Certificates P D B) {χ : ℝ → ℝ}
    {ν₂ : ℝ} :
    ∃ ν₁, 0 < ν₁ ∧ ∀ ν, ν₁ ≤ ν → ∀ δ, δ ≤ ν₁⁻¹ → ∀ (S : SplitHistory) (t : ℝ),
      S.IsComparisonTime P D χ ν ν₂ δ t → ∀ ψ₁, IsHalfPlaneStream (S.remainder t).omega ψ₁ → ∀ i,
        EqOn ((eulerCoupling P (S.scale t) (truncatedProfile P χ ν) (S.profileStream t)
            (S.remainderStream t) (S.remainder t) -
              planarCoupling P (S.remainder t) ψ₁).component i)
          ((lowerOperator (S.scale t) (truncatedProfile P χ ν) (S.remainderStream t)
                (S.remainder t) -
              sourceAdvection (truncatedProfile P χ ν) (GreenFunction.quadrantPotential
                (couplingSource (S.scale t) (S.remainder t).omega (S.remainderStream t))) -
              couplingCross P (S.scale t) (S.profileStream t) (S.remainder t) +
              couplingTail P χ ν (S.scale t) (S.remainderStream t) ψ₁).component i) quadrant := by
  by_cases hχ : IsTruncationCutoff χ
  swap
  · refine ⟨1, one_pos, fun ν _ δ _ S t ht ↦ ?_⟩
    obtain ⟨_, _, _, _, _, _, hA, _⟩ := ht.history.toIsSupportedHistory.admissible
    exact absurd hA.cutoff hχ
  obtain ⟨νs, Cs, hνs, -, hCs, hsrc⟩ := exists_isSource_mainSource
  obtain ⟨Ks, νD, -, hνD, hDs⟩ := exists_isSource_couplingSource (χ := χ) (ν₂ := ν₂) (γ := 1) hP C
  set E : ℝ := (energyThreshold : ℝ) with hEdef
  have hE0 : 0 ≤ E := by rw [hEdef]; norm_num [energyThreshold]
  set K₁ := 1 + (EnergyComponent.grow 0).scale⁻¹ + (EnergyComponent.holder 0).scale⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by
    have := inv_pos.2 (EnergyComponent.grow 0).scale_pos
    have := inv_pos.2 (EnergyComponent.holder 0).scale_pos
    rw [hK₁]; linarith
  set L := max B.spaceTime.support 0 with hLdef
  have hL0 : 0 ≤ L := le_max_right _ _
  set ν₁ := max (max νD (512 * (1 + L))) (2 * (1 + L) / νs) with hν₁def
  have hν₁D : νD ≤ ν₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hν₁5 : 512 * (1 + L) ≤ ν₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hν₁s : 2 * (1 + L) / νs ≤ ν₁ := le_max_right _ _
  have hν₁0 : 0 < ν₁ := lt_of_lt_of_le (by positivity) hν₁5
  refine ⟨ν₁, hν₁0, fun ν hν δ hδ S t ht ψ₁ hψ₁ i ↦ ?_⟩
  have hν0 : 0 < ν := hν₁0.trans_le hν
  have hS := ht.history.toIsSupportedHistory
  obtain ⟨_, _, _, _, _, T, hAd, hT₀⟩ := hS.admissible
  have ht' := Icc_subset_lifeSpan hT₀ ht.mem
  have hc : 0 < S.scale t := hAd.solution.scale_pos t ht'
  have hδs : 2 * (1 + L) * δ ≤ νs := by
    have h := hδ.trans (inv_anti₀ (by positivity) hν₁s)
    rw [inv_div, le_div_iff₀ (by positivity)] at h
    linarith
  have hδ512 : δ ≤ 1 / 512 := by
    have h := hδ.trans (inv_anti₀ (by positivity) hν₁5)
    have h1 : (512 * (1 + L))⁻¹ ≤ 1 / 512 := by
      rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    exact h.trans h1
  obtain ⟨-, -, hIS, hcS', hsn, -, hlin⟩ :=
    hS.remainder_omega_mem_weighted hP C hν0 ht.mem ht.energy_le
  have hΩ := (hsrc hIS (hcS'.trans_le hδs) hsn fun y hy ↦ (hlin y hy).trans
    (mul_le_mul_of_nonneg_right (by rw [← hEdef, ← hK₁]; nlinarith [mul_nonneg hE0 hK₁0])
      (norm_nonneg _))).1
  have hD := hDs ν (hν₁D.trans hν) δ (hδ.trans (inv_anti₀ (by linarith) hν₁D)) S t ht
  have hω : ∀ y ∈ upperHalfPlane, PDE.Analysis.evenReflection (S.remainder t).omega y =
      (S.remainder t).omega y := fun y hy ↦
    PDE.Analysis.evenReflection_of_nonneg
      (Boussinesq.upperHalfPlane_subset_closed hy)
  have hcS : S.scale t * (1 + S.support t) < δ :=
    (hS.support t ht.mem).trans_le (min_le_left _ _)
  have hνS : ν ≤ S.support t := hS.support_ge.trans (SplitHistory.support_zero_le S t)
  have hcS2 : S.scale t * (2 * S.support t) < 1 / 256 := by nlinarith
  have hνR : 2 * ν < cutoffRadius (S.scale t) 4 := by
    rw [cutoffRadius, ← one_div, lt_div_iff₀ (by positivity)]
    nlinarith
  have hb : 4 * B.spaceTime.support < ν := by
    have := le_max_left B.spaceTime.support 0
    linarith
  have hη : ∀ x ∈ quadrant, radius (S.scale t) x = 0 → (S.remainder t).eta x = 0 := by
    intro x hx hw
    have hx1 : S.scale t * x 1 = 1 := by unfold radius at hw; linarith
    have hn : x 1 ≤ ‖x‖ := (le_abs_self _).trans (by simpa using PiLp.norm_apply_le x 1)
    have hxS : 2 * S.support t < ‖x‖ := by
      by_contra h
      have h' := not_lt.1 h
      nlinarith
    simpa only [PerturbationState.component_one] using
      hS.remainder_eq_zero C.spaceTime hb hν0 ht.mem hx.2 hxS 1
  exact couplingDifference_eqOn hP hχ hν0 hIS hΩ hD hω hψ₁ (hAd.profileStream t ht').contDiff hνR
    hη i

end History

end Euler.BoundaryBlowup
