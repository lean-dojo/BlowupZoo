/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import PDE.Fluid.Incompressible.HalfPlane.DecayingVanishing
import PDE.Analysis.Calculus.HalfSpaceGluing
import PDE.FDeriv.Calculus
import PDE.Fluid.Boussinesq.VorticityStream.OriginJets

/-!
# Half-plane stream functions of decaying vorticities

## Motivation

What is the stream function of a vorticity that decays at infinity without compact support, as
the profile does, and why is the strain `u_x(0)` of its velocity the functional `c_ω` of Part I
(5.67)? (the velocity of the perturbation and of the profile enters steps 2 to 4 of the outline;
question `bb-steps`)

## The idea

The profile vorticity of Chen and Hou, *Stable nearly self-similar blowup of the 2D Boussinesq
and 3D Euler equations with smooth data I: analysis*, decays like `r^{ᾱ₁}` with
`ᾱ₁ ∈ [-0.343, -0.342]` (Part I (Decay)) and is not compactly supported, so the identification of
`Stream/HalfPlaneStream.lean` for compact support does not reach it. For a vorticity that is `C²`
on the closed upper half-plane, odd in `x₁` there and bounded by `C (1 + |x|)^(-β)` with `β > 0`
(`IncompressibleFlow.IsDecayingVorticity`), the grouped quadrant potential
`GreenFunction.quadrantPotential ω` is a half-plane stream function. By uniqueness every
half-plane stream function `ψ` of `ω` equals it on the closed upper half-plane. The properties of
the potential then pass to `ψ`:

* `streamStrain ψ = strainAtOrigin ω`, Part I (5.67), with the mixed derivative converging at the
  origin;
* `ũ` and `ṽ` are grouped Biot-Savart integrals on the closed half-plane;
* Part I (4.22): `ũ, ṽ = O(|x|³)` on the closed half-plane when `ω` vanishes to third order, with
  the weighted tail `∫ |ω|/|y|⁴` in place of an `L¹` norm, and `∇ũ = O(|x|²)` when also `∂₀^H ω`
  (and, for `ũ_y`, `ω`) vanish to second order.

## Main results

* `isDecayingVorticity_of_decay`, `isDecayingVorticity_of_eq_zero`: the decaying class from a
  bound `C (1 + |x|)^(-β)`, and for vorticities that vanish outside a ball (all `C²` vorticities
  odd in `x₁`).
* `isHalfPlaneStream_quadrantPotential`: the grouped quadrant potential is a half-plane stream
  function (construction, for all decaying vorticities).
* `IsHalfPlaneStream.eqOn_quadrantPotential`: every half-plane stream function equals it on the
  closed upper half-plane (all half-plane stream functions of a decaying vorticity).
* `IsHalfPlaneStream.tendsto_mixedDeriv_of_decay`, `IsHalfPlaneStream.streamStrain_eq_of_decay`:
  the mixed derivative converges at the origin and `streamStrain ψ = strainAtOrigin ω`.
* `IsHalfPlaneStream.strainFreeVelocity_u_eq_of_decay`,
  `IsHalfPlaneStream.strainFreeVelocity_v_eq_of_decay`: `ũ` and `ṽ` as grouped Biot-Savart
  integrals.
* `IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_u_of_decay`, the same with `v`, `ux`,
  `vx`, `uy`: the orders of vanishing of `ũ`, `ṽ` and of their derivatives at the origin.
* `integrableOn_strainKernel_mul_of_decay`: `f_* ω` is integrable on the quadrant (all decaying
  vorticities).
* `FrozenProfile.Spec.strain_eq`: `ū_x(0) = c_ω(ω̄)` for the frozen profile, Part I (5.67) (all
  profiles with `P.Spec`). It is a theorem; the profile hypotheses do not contain it.

## Relations

`IsHalfPlaneStream`, `streamStrain` and `strainFreeVelocity` are defined in
`Interfaces/Velocity.lean`; uniqueness is `IsHalfPlaneStream.eqOn` of
`Stream/HalfPlaneStream.lean`. The quadrant potential, its regularity, its derivatives and their
expansions at the origin are of PDEAtlas (`GreenFunction.quadrantPotential`,
`IncompressibleFlow.IsDecayingVorticity`).

`Stability/PoissonError.lean`, `Stability/PoissonErrorSplit.lean`, `Stability/SplitEvolution.lean`,
`FiniteRank/JetEvolution.lean` and `FiniteRank/KernelJets.lean` use `streamStrain_eq_of_decay` to
write `u_x(0)` as the strain functional. `Stream/QuadraticVanishing.lean` and
`Stability/JetDefect.lean` use the five theorems on the order of vanishing. For 3D Euler,
`EulerBlowup/Boundary/Stability/ForcingComparison.lean` and
`EulerBlowup/Boundary/Stability/ResidualTailTerms.lean` use the decaying class.

## What stays open

Nothing is assumed in this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set
open GreenFunction PotentialTheory PotentialTheory.Planar IncompressibleFlow PDE.Common SobolevSpace
open PDE (laplacian partialDerivWithin partialDerivWithin_of_mem_nhds)

open PDE (partialDeriv_neg partialDeriv_partialDeriv_comm_at)

namespace Boussinesq.BoundaryBlowup

variable {ω ψ : ℝ^2 → ℝ}

/-- The decaying class from the interface hypotheses: `C²` on the closed upper half-plane, odd in
`x₁`, and `|ω(x)| ≤ C (1 + |x|)^(-β)` on the open upper half-plane, `β > 0`. -/
theorem isDecayingVorticity_of_decay (hω : ContDiffOn ℝ 2 ω {x | 0 ≤ x 1})
    (hodd : IsTangentiallyOdd ω) {C β : ℝ} (hβ : 0 < β)
    (hdecay : ∀ x ∈ upperHalfPlane, |ω x| ≤ C * (1 + ‖x‖) ^ (-β)) : IsDecayingVorticity ω :=
  ⟨hω, hodd, C, β, hβ, fun y hy ↦ hdecay y hy⟩

/-- The decaying class for vorticities that vanish on the closed upper half-plane outside a ball:
`C²` on the closed upper half-plane and odd in `x₁`. -/
theorem isDecayingVorticity_of_eq_zero (hω : ContDiffOn ℝ 2 ω {x | 0 ≤ x 1})
    (hodd : IsTangentiallyOdd ω) {R : ℝ} (hR : 0 < R)
    (hsupp : ∀ x : ℝ^2, 0 ≤ x 1 → R < ‖x‖ → ω x = 0) : IsDecayingVorticity ω := by
  have hK : IsCompact (Metric.closedBall (0 : ℝ^2) R ∩ {x | 0 ≤ x 1}) :=
    (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const
      ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)))
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hω.continuousOn.mono inter_subset_right)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨Metric.mem_closedBall_self hR.le, by simp⟩)
  refine isDecayingVorticity_of_decay hω hodd (C := M * (1 + R)) one_pos fun y hy ↦ ?_
  have hpos : 0 < 1 + ‖y‖ := by positivity
  have hy0 : 0 ≤ y 1 := le_of_lt (show (0 : ℝ) < y 1 from hy)
  rw [Real.rpow_neg_one]
  rcases le_or_gt ‖y‖ R with h | h
  · have h1 : |ω y| ≤ M := by
      simpa using hM y ⟨by simpa using h, hy0⟩
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith [abs_nonneg (ω y)]
  · rw [hsupp y hy0 h, abs_zero]
    positivity

private theorem setIntegral_strainKernel_eq (ω : ℝ^2 → ℝ) :
    (∫ y in Boussinesq.BoundaryBlowup.quadrant, strainKernel y * ω y) =
      ∫ y in GreenFunction.quadrant, hessianKernel 0 1 y * ω y := by
  congr 1
  funext y
  rw [strainKernel, hessianKernel_zero_one]

section Decaying

variable (hD : IsDecayingVorticity ω)
include hD

/-- **Existence for decaying data**: the grouped quadrant potential of a decaying vorticity is a
half-plane stream function of it. With uniqueness this identifies every half-plane stream
function. Proof: the regularity, the Poisson equation, the boundary value, the oddness and the
growth of the potential are theorems of PDEAtlas. -/
theorem isHalfPlaneStream_quadrantPotential : IsHalfPlaneStream ω (quadrantPotential ω) where
  contDiffOn := contDiffOn_quadrantPotential hD
  poisson x hx := laplacian_quadrantPotential hD hx
  boundary x₁ := quadrantPotential_of_eq_zero ω (by simp [horizontalBoundaryPoint])
  odd x _ := quadrantPotential_coordinateReflection_zero ω x
  growth := quadrantPotential_isLittleO hD

/-- Every half-plane stream function of a decaying vorticity is the grouped quadrant potential on
the closed upper half-plane. Proof: uniqueness of half-plane stream functions
(`IsHalfPlaneStream.eqOn`) and `isHalfPlaneStream_quadrantPotential`. -/
theorem IsHalfPlaneStream.eqOn_quadrantPotential (hψ : IsHalfPlaneStream ω ψ) :
    EqOn ψ (quadrantPotential ω) {x | 0 ≤ x 1} :=
  hψ.eqOn (isHalfPlaneStream_quadrantPotential hD)

/-- The mixed derivative of every half-plane stream function of a decaying vorticity tends to
`(4/π) ∫_{ℝ²₊₊} K₁ ω` at the origin from the upper half-plane. -/
theorem IsHalfPlaneStream.tendsto_mixedDeriv_of_decay (hψ : IsHalfPlaneStream ω ψ) :
    Tendsto (∂[(0 : Fin 2)] (∂[(1 : Fin 2)] ψ)) (𝓝[upperHalfPlane] 0)
      (𝓝 (4 / Real.pi * ∫ y in GreenFunction.quadrant, hessianKernel 0 1 y * ω y)) := by
  have h := tendsto_partialDeriv_partialDeriv_quadrantPotential hD
  rw [← upperHalfPlane_eq_halfSpaceUpper] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hloc : quadrantPotential ω =ᶠ[𝓝 x] ψ :=
    eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) fun y (hy : 0 < y 1) ↦
      (hψ.eqOn_quadrantPotential hD (le_of_lt hy : 0 ≤ y 1)).symm
  exact ((hloc.partialDeriv 1).partialDeriv 0).eq_of_nhds

/-- **Part I (5.67) for decaying data**: every half-plane stream function `ψ` of a decaying
vorticity has `streamStrain ψ = strainAtOrigin ω`, so `c_ω = c_l / 2 + u_x(0)` uses the strain
functional of (5.67). Proof: `ψ` is the quadrant potential on the closed half-plane, and the
mixed derivative of the potential converges at the origin to `(4/π) ∫ f_* ω`
(`tendsto_mixedDeriv_of_decay`). -/
theorem IsHalfPlaneStream.streamStrain_eq_of_decay (hψ : IsHalfPlaneStream ω ψ) :
    streamStrain ψ = strainAtOrigin ω := by
  have := neBot_upperHalfPlane
  unfold streamStrain mixedDerivAtOrigin originLimit
  rw [(hψ.tendsto_mixedDeriv_of_decay hD).limUnder_eq, strainAtOrigin,
    setIntegral_strainKernel_eq]
  ring

/-- `ũ = u - u_x(0) x₁` on the closed upper half-plane, with `u = -∫_{ℝ²₊₊} g₁ₛ(x, y) ω(y) dy`
the grouped Biot-Savart velocity. -/
theorem IsHalfPlaneStream.strainFreeVelocity_u_eq_of_decay (hψ : IsHalfPlaneStream ω ψ)
    {x : ℝ^2} (hx : 0 ≤ x 1) :
    strainFreeVelocity ψ .u x =
      -(∫ y in GreenFunction.quadrant, symmetrizedKernel (gradientKernel 1) x y * ω y) -
        strainAtOrigin ω * x 0 := by
  rw [strainFreeVelocity_congr (hψ.eqOn_quadrantPotential hD) .u hx]
  simp only [strainFreeVelocity,
    (isHalfPlaneStream_quadrantPotential hD).streamStrain_eq_of_decay hD]
  rw [((contDiff_one_quadrantPotential hD).differentiable one_ne_zero x).partialDerivWithin_eq 1
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 x hx), partialDeriv_quadrantPotential hD]

/-- `ṽ = v + u_x(0) x₂` on the closed upper half-plane, with `v = ∫_{ℝ²₊₊} g₀ₛ(x, y) ω(y) dy`. -/
theorem IsHalfPlaneStream.strainFreeVelocity_v_eq_of_decay (hψ : IsHalfPlaneStream ω ψ)
    {x : ℝ^2} (hx : 0 ≤ x 1) :
    strainFreeVelocity ψ .v x =
      (∫ y in GreenFunction.quadrant, symmetrizedKernel (gradientKernel 0) x y * ω y) +
        strainAtOrigin ω * x 1 := by
  rw [strainFreeVelocity_congr (hψ.eqOn_quadrantPotential hD) .v hx]
  simp only [strainFreeVelocity,
    (isHalfPlaneStream_quadrantPotential hD).streamStrain_eq_of_decay hD]
  rw [((contDiff_one_quadrantPotential hD).differentiable one_ne_zero x).partialDerivWithin_eq 0
    (PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1 x hx), partialDeriv_quadrantPotential hD]

omit hD in
/-- In the open upper half-plane the iterated derivatives within the closed half-plane are the
ordinary iterated partial derivatives. -/
private theorem partialDerivWithin_partialDerivWithin_of_pos (f : ℝ^2 → ℝ) (i j : Fin 2)
    {x : ℝ^2} (hx : 0 < x 1) :
    partialDerivWithin i (partialDerivWithin j f {y | 0 ≤ y 1}) {y | 0 ≤ y 1} x =
      (∂[i] (∂[j] f)) x := by
  have hsub : upperHalfPlane ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun y (hy : 0 < y 1) ↦
    (le_of_lt hy : 0 ≤ y 1)
  have hnhds (y : ℝ^2) (hy : y ∈ upperHalfPlane) : {y : ℝ^2 | 0 ≤ y 1} ∈ 𝓝 y :=
    mem_of_superset (isOpen_upperHalfPlane.mem_nhds hy) hsub
  rw [partialDerivWithin_of_mem_nhds i (hnhds x hx)]
  have hloc : partialDerivWithin j f {y | 0 ≤ y 1} =ᶠ[𝓝 x] ∂[j] f := by
    filter_upwards [isOpen_upperHalfPlane.mem_nhds (show x ∈ upperHalfPlane from hx)] with z hz
    exact partialDerivWithin_of_mem_nhds j (hnhds z hz)
  exact (hloc.partialDeriv i).eq_of_nhds

omit hD in
/-- Third-order vanishing gives a cubic bound on the quadrant near the origin. -/
private theorem exists_cubic_bound (h3 : VanishesToOrder 3 ω) :
    ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧
      ∀ y ∈ GreenFunction.quadrant, ‖y‖ < δ → |ω y| ≤ M * ‖y‖ ^ 3 := by
  obtain ⟨C, hC⟩ := h3.bound
  rw [Filter.Eventually, mem_nhdsWithin] at hC
  obtain ⟨U, hU, h0U, hUsub⟩ := hC
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  refine ⟨max C 0, δ, le_max_right _ _, hδ, fun y hy hyδ ↦ ?_⟩
  have hmem : y ∈ U ∩ {x : ℝ^2 | 0 ≤ x 1} :=
    ⟨hball (by rw [Metric.mem_ball, dist_zero_right]; exact hyδ), le_of_lt hy.2⟩
  have := hUsub hmem
  simp only [mem_ofPred_eq, Real.norm_eq_abs, norm_pow, abs_norm] at this
  calc |ω y| ≤ C * ‖y‖ ^ 3 := this
    _ ≤ max C 0 * ‖y‖ ^ 3 := by gcongr; exact le_max_left _ _

/-- **Part I (4.22) for decaying data, `ũ`**: on the closed upper half-plane, `ũ = O(|x|³)` at
the origin for every half-plane stream function of a decaying vorticity vanishing to third order.
The constant involves the weighted tail `∫_{ℝ²₊₊} |ω|/|y|⁴` instead of an `L¹` norm. Proof: `ũ` is
the grouped Biot-Savart integral minus its linear part at the origin
(`strainFreeVelocity_u_eq_of_decay`), and the expansion of the gradient of the quadrant
potential at the origin is a theorem of PDEAtlas. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_u_of_decay
    (hψ : IsHalfPlaneStream ω ψ) (h3 : VanishesToOrder 3 ω) :
    VanishesToOrder 3 (strainFreeVelocity ψ .u) := by
  obtain ⟨M, δ, hM0, hδ, hM⟩ := exists_cubic_bound h3
  have h := (partialDeriv_quadrantPotential_sub_isBigO hD 1 0
    (fun _ _ hy hxy ↦ abs_symmetrizedKernel_gradientKernel_one_sub_le hy hxy) hM0 hδ hM).neg_left
  refine (h.mono nhdsWithin_le_nhds).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x 1)
  rw [hψ.strainFreeVelocity_u_eq_of_decay hD hx, ← partialDeriv_quadrantPotential hD,
    strainAtOrigin, setIntegral_strainKernel_eq]
  ring

/-- **Part I (4.22) for decaying data, `ṽ`**: on the closed upper half-plane, `ṽ = O(|x|³)`. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_v_of_decay
    (hψ : IsHalfPlaneStream ω ψ) (h3 : VanishesToOrder 3 ω) :
    VanishesToOrder 3 (strainFreeVelocity ψ .v) := by
  obtain ⟨M, δ, hM0, hδ, hM⟩ := exists_cubic_bound h3
  have h := partialDeriv_quadrantPotential_sub_isBigO hD 0 1
    (fun _ _ hy hxy ↦ abs_symmetrizedKernel_gradientKernel_zero_sub_le hy hxy) hM0 hδ hM
  refine (h.mono nhdsWithin_le_nhds).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 ≤ x 1)
  rw [hψ.strainFreeVelocity_v_eq_of_decay hD hx, ← partialDeriv_quadrantPotential hD,
    strainAtOrigin, setIntegral_strainKernel_eq]
  ring

/-- **`∇ũ = O(|x|²)` for decaying data, `ũ_x`**: on the closed upper half-plane, when the tangential
derivative of `ω` within the closed half-plane vanishes to second order. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_ux_of_decay
    (hψ : IsHalfPlaneStream ω ψ) (h2 : VanishesToOrder 2 (partialDerivWithin 0 ω {y | 0 ≤ y 1})) :
    VanishesToOrder 2 (strainFreeVelocity ψ .ux) := by
  have hΨ := isHalfPlaneStream_quadrantPotential hD
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  suffices h : VanishesToOrder 2 (strainFreeVelocity (quadrantPotential ω) .ux) from
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (strainFreeVelocity_congr (hψ.eqOn_quadrantPotential hD) .ux)).symm (EventuallyEq.refl _ _)
  refine isBigO_closedUpper_of_isBigO_upper ?_ ?_
  · have h := (((contDiffOn_quadrantPotential hD).partialDerivWithin (m := 1) 1 hU
      (by norm_num)).partialDerivWithin (m := 0) 0 hU (by norm_num)).continuousOn
    exact h.neg.sub continuousOn_const
  · refine (partialDeriv_partialDeriv_quadrantPotential_sub_isBigO hD h2).neg_left.congr' ?_
      (EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [strainFreeVelocity,
      partialDerivWithin_partialDerivWithin_of_pos _ 0 1 (show 0 < x 1 from hx),
      hΨ.streamStrain_eq_of_decay hD, strainAtOrigin, setIntegral_strainKernel_eq]
    ring

/-- **`∇ũ = O(|x|²)` for decaying data, `ṽ_x`**: on the closed upper half-plane. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_vx_of_decay
    (hψ : IsHalfPlaneStream ω ψ) (h2 : VanishesToOrder 2 (partialDerivWithin 0 ω {y | 0 ≤ y 1})) :
    VanishesToOrder 2 (strainFreeVelocity ψ .vx) := by
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  suffices h : VanishesToOrder 2 (strainFreeVelocity (quadrantPotential ω) .vx) from
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (strainFreeVelocity_congr (hψ.eqOn_quadrantPotential hD) .vx)).symm (EventuallyEq.refl _ _)
  refine isBigO_closedUpper_of_isBigO_upper ?_ ?_
  · exact (((contDiffOn_quadrantPotential hD).partialDerivWithin (m := 1) 0 hU
      (by norm_num)).partialDerivWithin (m := 0) 0 hU (by norm_num)).continuousOn
  · refine (partialDeriv_zero_partialDeriv_zero_quadrantPotential_isBigO hD h2).congr' ?_
      (EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp only [strainFreeVelocity,
      partialDerivWithin_partialDerivWithin_of_pos _ 0 0 (show 0 < x 1 from hx)]

/-- **`∇ũ = O(|x|²)` for decaying data, `ũ_y = ω + ∂₀²ψ`**: on the closed upper half-plane, when
also `ω` vanishes to second order. -/
theorem IsHalfPlaneStream.vanishesToOrder_strainFreeVelocity_uy_of_decay
    (hψ : IsHalfPlaneStream ω ψ) (h2 : VanishesToOrder 2 (partialDerivWithin 0 ω {y | 0 ≤ y 1}))
    (hω2 : VanishesToOrder 2 ω) :
    VanishesToOrder 2 (strainFreeVelocity ψ .uy) := by
  have hU : UniqueDiffOn ℝ {y : ℝ^2 | 0 ≤ y 1} := PDE.Analysis.uniqueDiffOn_coordinateHalfSpace 1
  suffices h : VanishesToOrder 2 (strainFreeVelocity (quadrantPotential ω) .uy) from
    h.congr' (eventuallyEq_nhdsWithin_of_eqOn
      (strainFreeVelocity_congr (hψ.eqOn_quadrantPotential hD) .uy)).symm (EventuallyEq.refl _ _)
  refine isBigO_closedUpper_of_isBigO_upper ?_ ?_
  · exact (((contDiffOn_quadrantPotential hD).partialDerivWithin (m := 1) 1 hU
      (by norm_num)).partialDerivWithin (m := 0) 1 hU (by norm_num)).continuousOn.neg
  · have hsub : HalfSpace.upper 2 ⊆ {y : ℝ^2 | 0 ≤ y 1} := fun y (hy : 0 < y 1) ↦
      (le_of_lt hy : 0 ≤ y 1)
    have hsum := (hω2.mono (nhdsWithin_mono _ hsub)).add
      (partialDeriv_zero_partialDeriv_zero_quadrantPotential_isBigO hD h2)
    refine hsum.congr' ?_ (EventuallyEq.refl _ _)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x 1 := hx
    have hp := laplacian_quadrantPotential hD hx'
    simp only [laplacian, Fin.sum_univ_two] at hp
    simp only [strainFreeVelocity, partialDerivWithin_partialDerivWithin_of_pos _ 1 1 hx']
    linarith

/-- The strain integrand `f_* ω` of a decaying vorticity is integrable on the quadrant. So the
functional `c_ω` is an integral, and it is additive on such vorticities. Proof: the integrability
of the Hessian kernel against a decaying vorticity, of PDEAtlas. -/
theorem integrableOn_strainKernel_mul_of_decay :
    IntegrableOn (fun y ↦ strainKernel y * ω y) Boussinesq.BoundaryBlowup.quadrant := by
  refine (integrableOn_hessianKernel_mul_quadrant_of_decay hD).congr_fun (fun y _ ↦ ?_)
    measurableSet_quadrant
  simp only [strainKernel, hessianKernel_zero_one]

end Decaying

/-- **The exact strain of the frozen profile, Part I (5.67)**: for a profile with `P.Spec`, the
strain `ū_x(0)` of the exact velocity at the origin is the functional `c_ω(ω̄)`, the integral of
`-(4/π) y₁ y₂ |y|⁻⁴ ω̄(y)` over the first quadrant. The paper prints `ū_x(0) ≈ -2.532674`, Part I
(2.14). This is a theorem, not a hypothesis on the profile: it uses the regularity, the symmetry,
the stream function and the decay of `P.Spec`. Proof: the exact stream function is the grouped
quadrant potential of the decaying vorticity, and its mixed derivative at the origin is the
integral (`IsHalfPlaneStream.tendsto_mixedDeriv_of_decay`). -/
theorem FrozenProfile.Spec.strain_eq {P : FrozenProfile} (hP : P.Spec) :
    originLimit (P.velocityDeriv 0 0) = strainAtOrigin P.vorticity := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  have hα := hP.farFieldExponent_mem
  have hD : IsDecayingVorticity P.vorticity := by
    refine isDecayingVorticity_of_decay (hP.vorticity_regular.contDiffOn.of_le (by norm_num))
      hP.symmetric.vorticity_odd (C := C) (β := -P.farFieldExponent) (by linarith [hα.2])
      fun y hy ↦ ?_
    have h := hC 0 (by norm_num) y hy
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simpa using h
  have hvel : Set.EqOn (P.velocityDeriv 0 0)
      (fun x ↦ -(∂[(0 : Fin 2)] (∂[(1 : Fin 2)] P.streamFunction)) x) upperHalfPlane := by
    intro x hx
    have h : (fun y ↦ planarStreamVelocity P.streamFunction y 0) =
        -(∂[(1 : Fin 2)] P.streamFunction) := by
      funext y
      simp [planarStreamVelocity_apply_zero]
    rw [P.velocityDeriv_eqOn 0 0 hx, h]
    exact partialDeriv_neg
  have ht := (hP.stream.tendsto_mixedDeriv_of_decay hD).neg
  have := neBot_upperHalfPlane
  rw [originLimit_congr hvel]
  unfold originLimit
  rw [ht.limUnder_eq, strainAtOrigin, setIntegral_strainKernel_eq]
  ring

end Boussinesq.BoundaryBlowup
