/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.Velocity
public import BoussinesqBlowup.Boundary.Interfaces.Norms
public import PDE.Fluid.Incompressible.HalfPlane.OriginGradient
public import PDE.Elliptic.Classical.Harmonic.SubquadraticGrowth
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.ExteriorPotential
import PDE.FDeriv.Calculus
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.Fluid.Incompressible.HalfPlane.DecayingVanishing

/-!
# The Green stream function as a half-plane stream function

## Motivation

Is the stream function of a vorticity on the half-plane determined by the conditions of
`IsHalfPlaneStream`, and does one exist? Why is the strain of its velocity at the origin the
functional `c_ω` of Part I (5.67)? (step 1 of the outline, the local theory; the uniqueness and
the strain are used in steps 2 to 4; question `bb-steps`)

## The idea

For a compactly supported `C²` vorticity `ω` odd in `x₁`, the Dirichlet Green potential
`φ = halfSpaceGreenPotential ω` is a half-plane stream function of `ω` in the sense of
`IsHalfPlaneStream`: it is `C²` on the closed upper half-plane, solves `-Δφ = ω`, vanishes on the
boundary, is odd in `x₁` and tends to zero at infinity. Its velocity `∇^⊥φ` is the Biot-Savart
velocity `IncompressibleFlow.halfPlaneVelocity ω` of PDEAtlas, so the principal-value formulas of
Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq and 3D Euler equations with
smooth data I: analysis*, (3.1)-(3.4), apply to it, and its strain at the origin is the
functional of Part I (5.67): `streamStrain φ = strainAtOrigin ω`.

Half-plane stream functions are unique on the closed upper half-plane: the difference of two is
harmonic, vanishes on the boundary and is `o(|x|²)`, so it is `c x₂` by Liouville's theorem on
the half-plane (`LaplacianEquation.eq_mul_apply_of_isLittleO`), and oddness in `x₁` forces
`c = 0`. So every half-plane stream function `ψ` of such an `ω` is `φ` there, with
`streamStrain ψ = strainAtOrigin ω`.

The velocity quantities `strainFreeVelocity ψ` are derivatives within the closed upper
half-plane, so they depend only on `ψ` there (`strainFreeVelocity_congr`), and the interior trace
`streamStrain ψ` is the mixed derivative within the closed half-plane at the origin for every `ψ`
that is `C²` there (`streamStrain_eq_neg_partialDerivWithin`).

## Main results

* `isHalfPlaneStream_halfSpaceGreenPotential`: the Green potential is a half-plane stream
  function (construction, for all compactly supported `C²` vorticities odd in `x₁`).
* `mixedDerivAtOrigin_halfSpaceGreenPotential`, `streamStrain_halfSpaceGreenPotential`: the mixed
  derivative of the Green stream at the origin, and `streamStrain φ = strainAtOrigin ω`.
* `IsHalfPlaneStream.eqOn`: two half-plane stream functions of the same vorticity agree on the
  closed upper half-plane (all vorticities; no regularity or decay of `ω` is used).
* `IsHalfPlaneStream.eqOn_halfSpaceGreenPotential`,
  `IsHalfPlaneStream.eventuallyEq_halfSpaceGreenPotential`: every half-plane stream function is
  the Green stream function on the closed half-plane, and near every point of the open one.
* `IsHalfPlaneStream.streamStrain_eq`: `streamStrain ψ = strainAtOrigin ω` for every half-plane
  stream function (all compactly supported `C²` vorticities odd in `x₁`).

## Relations

`IsHalfPlaneStream`, `streamStrain`, `strainFreeVelocity_congr`, `streamStrain_congr` and
`streamStrain_eq_neg_partialDerivWithin` are in `Interfaces/Velocity.lean`. The Green potential,
its regularity up to the boundary, its decay and its mixed derivative at the origin are of
PDEAtlas.

`Stream/DecayingStream.lean` uses `IsHalfPlaneStream.eqOn` for vorticities that decay without
compact support, and `Stream/FiniteEnergy.lean` the identification with the Green stream.
`WellPosedness/Existence.lean` and `Blowup/SmoothData.lean` use the existence,
`WellPosedness/Uniqueness.lean` and `Stability/SolutionTransport.lean` the identification on the
closed half-plane. Several modules of `EulerBlowup/Boundary/Stability/` use
`IsHalfPlaneStream.eqOn` to compare two stream functions.

## What stays open

Nothing in this module. Vorticities without compact support are treated in
`Stream/DecayingStream.lean`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open GreenFunction PotentialTheory.Planar IncompressibleFlow PDE.Common
open PDE (laplacian partialDerivWithin partialDerivWithin_congr partialDerivWithin_eqOn
  partialDerivWithin_of_mem_nhds)

open PDE (laplacian_sub partialDeriv_partialDeriv_comm_at)
open SobolevSpace.HalfSpace (closure_upper_two)

open PDE (partialDeriv_neg)

namespace Boussinesq.BoundaryBlowup

variable {ω : ℝ^2 → ℝ}

/-- **Existence of the half-plane stream function**: the Green potential of a compactly supported
`C²` vorticity odd in `x₁` is a half-plane stream function of it. The local theory builds its
solutions with this stream function. Proof: the five conditions are theorems of PDEAtlas on the
Green potential; it tends to zero at infinity, so it is `o(|x|²)`. -/
theorem isHalfPlaneStream_halfSpaceGreenPotential (hω : ContDiff ℝ 2 ω)
    (hc : HasCompactSupport ω) (hodd : IsTangentiallyOdd ω) :
    IsHalfPlaneStream ω (halfSpaceGreenPotential ω) where
  contDiffOn := by
    have h := contDiffOn_two_halfSpaceGreenPotential_closure hω hc
    rwa [closure_upper_two] at h
  poisson := by
    intro x hx
    rw [upperHalfPlane_eq_halfSpaceUpper] at hx
    exact (halfSpaceGreenPotential_local_poisson hω.continuous hc hx hω.contDiffAt).2
  boundary := by
    intro x₁
    apply halfSpaceGreenPotential_boundary
    change horizontalBoundaryPoint x₁ PDE.Common.lastIndex = 0
    simp [horizontalBoundaryPoint, PDE.Common.lastIndex]
  odd := by
    intro x _
    have hint := hasIntegrableHalfSpaceGreenPotential_of_continuous hω.continuous hc x
    exact (halfSpaceGreenPotential_coordinateReflection_of_odd (i := 0) (by decide) ω x
      (fun y hy ↦ hodd y (le_of_lt hy)) hint).2
  growth := by
    have h0 : Tendsto (halfSpaceGreenPotential ω) (cocompact (ℝ^2)) (𝓝 0) :=
      tendsto_halfSpaceGreenPotential_cocompact hω.continuous hc
    have h1 : halfSpaceGreenPotential ω =o[cocompact (ℝ^2)] (fun _ ↦ (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr h0
    have h2 : (fun _ : ℝ^2 ↦ (1 : ℝ)) =O[cocompact (ℝ^2)] (fun x ↦ ‖x‖ ^ 2) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      have hfar : ∀ᶠ x : ℝ^2 in cocompact (ℝ^2), 1 ≤ ‖x‖ :=
        tendsto_norm_cocompact_atTop.eventually_ge_atTop 1
      filter_upwards [hfar] with x hx
      rw [norm_one, norm_pow, norm_norm, one_mul]
      exact one_le_pow₀ hx
    exact (h1.trans_isBigO h2).mono inf_le_left

/-- The mixed derivative of the Green stream at the origin, taken from the upper half-plane, is
`∂₁∂₀φ(0)`. -/
theorem mixedDerivAtOrigin_halfSpaceGreenPotential (hω : ContDiff ℝ 2 ω)
    (hc : HasCompactSupport ω) :
    mixedDerivAtOrigin (halfSpaceGreenPotential ω) =
      (∂[(1 : Fin 2)] (∂[(0 : Fin 2)] (halfSpaceGreenPotential ω))) 0 := by
  have h := tendsto_secondPartialDeriv_halfSpaceGreenPotential_mixed hω hc 0
  rw [← upperHalfPlane_eq_halfSpaceUpper] at h
  have : (𝓝[upperHalfPlane] (0 : ℝ^2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_upperHalfPlane]
    simp
  exact h.limUnder_eq

/-- **Part I (5.67) for the Green stream**: `streamStrain φ = strainAtOrigin ω`. Proof: the mixed
derivative of the Green potential at the origin is `(4/π) ∫ f_* ω` over the quadrant for an odd
vorticity, a theorem of PDEAtlas; the two definitions carry the same sign. -/
theorem streamStrain_halfSpaceGreenPotential (hω : ContDiff ℝ 2 ω) (hc : HasCompactSupport ω)
    (hodd : IsTangentiallyOdd ω) :
    streamStrain (halfSpaceGreenPotential ω) = strainAtOrigin ω := by
  have h := pi_mul_partialDeriv_partialDeriv_zero_origin hω hc hodd
  unfold streamStrain strainAtOrigin
  rw [mixedDerivAtOrigin_halfSpaceGreenPotential hω hc]
  have hk : (∫ y in Boussinesq.BoundaryBlowup.quadrant, strainKernel y * ω y) =
      ∫ y in GreenFunction.quadrant, hessianKernel 0 1 y * ω y := by
    congr 1
    funext y
    rw [strainKernel, hessianKernel_zero_one]
  rw [hk]
  field_simp
  linarith [Real.pi_pos]

/-! ### Uniqueness and identification -/

/-- **Uniqueness of the half-plane stream function.** Two half-plane stream functions of the
same vorticity agree on the closed upper half-plane. So the velocity is determined by the
vorticity. Proof: the difference is harmonic in the open half-plane, vanishes on the boundary
and is `o(|x|²)`, so it is `c x₂` by Liouville's theorem on the half-plane; it is odd in `x₁`,
so it vanishes at `(0, 1)` and `c = 0`. -/
theorem IsHalfPlaneStream.eqOn {ψ₁ ψ₂ : ℝ^2 → ℝ} (h₁ : IsHalfPlaneStream ω ψ₁)
    (h₂ : IsHalfPlaneStream ω ψ₂) : EqOn ψ₁ ψ₂ {x | 0 ≤ x 1} := by
  have : Fact (0 < 2) := ⟨by norm_num⟩
  have hg : ContDiffOn ℝ 2 (fun x ↦ ψ₁ x - ψ₂ x) {x : ℝ^2 | 0 ≤ x 1} :=
    h₁.contDiffOn.sub h₂.contDiffOn
  have hΔ : ∀ x : ℝ^2, 0 < x 1 → laplacian (fun y ↦ ψ₁ y - ψ₂ y) x = 0 := by
    intro x hx
    have hxU : {x : ℝ^2 | 0 ≤ x 1} ∈ 𝓝 x :=
      mem_of_superset (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦
        (le_of_lt hy : 0 ≤ y 1)
    rw [laplacian_sub ψ₁ ψ₂ x (h₁.contDiffOn.contDiffAt hxU) (h₂.contDiffOn.contDiffAt hxU)]
    have e1 := h₁.poisson x hx
    have e2 := h₂.poisson x hx
    linarith
  have hb : ∀ x : ℝ^2, x 1 = 0 → ψ₁ x - ψ₂ x = 0 := by
    intro x hx
    have hxb : x = horizontalBoundaryPoint (x 0) := by
      ext i; fin_cases i <;> simp [horizontalBoundaryPoint, hx]
    rw [hxb, h₁.boundary, h₂.boundary, sub_zero]
  obtain ⟨c, hc⟩ := LaplacianEquation.eq_mul_apply_of_isLittleO (1 : Fin 2) hg hΔ hb
    (h₁.growth.sub h₂.growth)
  set e : ℝ^2 := EuclideanSpace.single 1 1
  have he1 : e 1 = 1 := by simp [e]
  have hRe : coordinateReflection 0 e = e :=
    coordinateReflection_single_of_ne 0 1 (by decide) 1
  have hz : ∀ {ψ : ℝ^2 → ℝ}, IsHalfPlaneStream ω ψ → ψ e = 0 := by
    intro ψ hψ
    have := hψ.odd e (by rw [he1]; norm_num)
    rw [hRe] at this
    linarith
  have hc0 : c = 0 := by
    have := hc e (by rw [he1]; norm_num)
    rw [hz h₁, hz h₂, he1] at this
    linarith
  intro x hx
  have := hc x hx
  rw [hc0, zero_mul] at this
  linarith

section Green

variable (hω : ContDiff ℝ 2 ω) (hc : HasCompactSupport ω) (hodd : IsTangentiallyOdd ω)
  {ψ : ℝ^2 → ℝ} (hψ : IsHalfPlaneStream ω ψ)
include hω hc hodd hψ

/-- Every half-plane stream function of a compactly supported `C²` vorticity odd in `x₁` is the
Green stream function on the closed upper half-plane. -/
theorem IsHalfPlaneStream.eqOn_halfSpaceGreenPotential :
    EqOn ψ (halfSpaceGreenPotential ω) {x | 0 ≤ x 1} :=
  hψ.eqOn (isHalfPlaneStream_halfSpaceGreenPotential hω hc hodd)

/-- Near every point of the open upper half-plane, a half-plane stream function is the Green
stream function. -/
theorem IsHalfPlaneStream.eventuallyEq_halfSpaceGreenPotential {x : ℝ^2}
    (hx : x ∈ upperHalfPlane) : ψ =ᶠ[𝓝 x] halfSpaceGreenPotential ω :=
  eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦
    hψ.eqOn_halfSpaceGreenPotential hω hc hodd (le_of_lt hy : 0 ≤ y 1)

/-- **Part I (5.67) for every half-plane stream function**: `streamStrain ψ = strainAtOrigin ω`,
so `c_ω = c_l / 2 + u_x(0)` uses the strain functional of (5.67). Proof: `ψ` is the Green stream
function on the closed half-plane, and `streamStrain` depends only on the values there. -/
theorem IsHalfPlaneStream.streamStrain_eq : streamStrain ψ = strainAtOrigin ω := by
  rw [← streamStrain_halfSpaceGreenPotential hω hc hodd]
  exact streamStrain_congr fun y (hy : 0 < y 1) ↦
    hψ.eqOn_halfSpaceGreenPotential hω hc hodd (le_of_lt hy : 0 ≤ y 1)

end Green

end Boussinesq.BoundaryBlowup
