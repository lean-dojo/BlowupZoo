/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import BoussinesqBlowup.Boundary.Interfaces.ProfileSpec
public import PDE.Fluid.Incompressible.HalfPlane.HolderVorticity
import BoussinesqBlowup.Boundary.Stream.DecayingStream
import PDE.Elliptic.PotentialTheory.GreenFunction.HalfSpace.HigherClosureRegularity

/-!
# The stream function of the profile is `C⁴` up to the boundary

## Motivation

The jets of the residuals at the origin and the linearization use four continuous derivatives of
the exact stream function `ψ̄` of the profile on the closed upper half-plane. Part I, Section 2.4
takes `∇ū ∈ C^{4,α}` from classical estimates. Does it follow from the hypotheses on the profile
vorticity, or is it one more hypothesis (question `bb-assumed`)?

## The idea

`ψ̄` is the half-plane stream function of `ω̄` (the field `stream` of `FrozenProfile.Spec`), and
`ω̄` is `C⁴` on the closed upper half-plane, odd in `x₁` and bounded by `C (1 + |x|)^{ᾱ₁}` with
`ᾱ₁ < 0`. By uniqueness `ψ̄` is the grouped quadrant potential of `ω̄` there
(`IsHalfPlaneStream.eqOn_quadrantPotential`). Near a point `x` that potential is the half-space
Green potential of the compactly supported near source `χ_R ω̄`, which is `Cᵏ` up to the boundary
when `χ_R ω̄` is (`contDiffOn_halfSpaceGreenPotential_closure_of_contDiffOn`, `k ≥ 2`), plus the
grouped potential of the far source, which is smooth near `x`. The splitting is that of the
decaying Hölder class `IncompressibleFlow.IsHolderVorticity`, and `ω̄` is in it with exponent
`1/2`: its decay extends to the boundary by continuity, and as a `C¹` function it is Lipschitz on
each compact convex half-disc.

## Main results

* `contDiffOn_quadrantPotential_of_isHolderVorticity`: the grouped quadrant potential of a
  decaying Hölder vorticity that is `Cᵏ` on the closed upper half-plane, `k ≥ 2`, is `Cᵏ` there
  (all such vorticities).
* `FrozenProfile.Spec.isHolderVorticity`: `ω̄` is a decaying `1/2`-Hölder vorticity (all profiles
  with `P.Spec`).
* `FrozenProfile.Spec.isDecayingVorticity`, `FrozenProfile.Spec.streamFunction_eqOn`: `ω̄` is a
  decaying vorticity and `ψ̄` is its grouped quadrant potential on the closed upper half-plane.
* `FrozenProfile.Spec.streamFunction_regular`: `ψ̄` has four continuous derivatives on the closed
  upper half-plane (all profiles with `P.Spec`). It was a field of `FrozenProfile.Spec`; the fields
  `stream`, `symmetric`, `vorticity_regular`, `farFieldExponent_mem` and `vorticity_decay` give it.

## Relations

The near and far sources, the decaying Hölder class and the smoothness of the far potential are
of PDEAtlas (`GreenFunction.nearSource`, `IncompressibleFlow.IsHolderVorticity`,
`IsHolderVorticity.contDiffAt_farSource`), which proves the `C²` case
(`IsHolderVorticity.contDiffOn_quadrantPotential`). The identification of `ψ̄` with the potential
is `IsHalfPlaneStream.eqOn_quadrantPotential` (`Stream/DecayingStream.lean`).

`FiniteRank/ProfileJets.lean` and the modules of `Stability/` that differentiate `ψ̄` up to the
boundary use `FrozenProfile.Spec.streamFunction_regular` (`Linearization`, `ModifiedSystem`,
`PoissonError`, `JetDefect`, `SolutionTransport`, `StrainRegularity`, `FiniteRankStability`). For
3D Euler, `EulerBlowup/Boundary/Stability/` uses it in `CouplingIdentity`, `FarXiProfileComparison`,
`JetIdentity`, `OnePointBounds`, `ProfileVelocityExpansionStream`, `ResidualTail`,
`ResidualTailTerms` and `VelocityDifference`, `ResidualTailTerms` uses
`FrozenProfile.Spec.isHolderVorticity`, and `ResidualTailTerms` and
`ProfileVelocityExpansionFactors` use `FrozenProfile.Spec.isDecayingVorticity` or
`FrozenProfile.Spec.streamFunction_eqOn`.

## What stays open

Nothing is assumed in this module. Part I states the stronger `∇ū ∈ C^{4,α}`; the proof uses four
continuous derivatives of `ψ̄` only.
-/

@[expose] public section

noncomputable section

open Filter Topology Set Metric
open GreenFunction IncompressibleFlow SobolevSpace SobolevSpace.Approximation

namespace Boussinesq.BoundaryBlowup

/-- **The grouped quadrant potential of a `Cᵏ` decaying Hölder vorticity is `Cᵏ` up to the
boundary**: if `f` is in the decaying Hölder class and `Cᵏ` on the closed upper half-plane,
`k ≥ 2`, then `GreenFunction.quadrantPotential f` is `Cᵏ` on the closed upper half-plane. Proof:
near a point `x` the potential is the Green potential of the compact near source `χ_R f`, which is
`Cᵏ` within the closed half-plane, plus the smooth grouped potential of the far source. -/
theorem contDiffOn_quadrantPotential_of_isHolderVorticity {α : ℝ} {f : ℝ^2 → ℝ} {k : ℕ}
    (hk : 2 ≤ k) (hf : IsHolderVorticity α f) (hfk : ContDiffOn ℝ k f {y | 0 ≤ y 1}) :
    ContDiffOn ℝ k (quadrantPotential f) {y | 0 ≤ y 1} := by
  intro x _
  have hR : 0 < 2 * (‖x‖ + 1) := by positivity
  have hxR : ‖x‖ < 2 * (‖x‖ + 1) / 2 := by linarith
  set R := 2 * (‖x‖ + 1)
  have hNk : ContDiffOn ℝ k (nearSource R f) (closure (HalfSpace.upper 2)) := by
    rw [HalfSpace.closure_upper_two]
    exact (((contDiff_radialCutoff (n := 2) R (k := k)).contDiffOn).mul hfk).congr
      fun y hy ↦ nearSource_of_nonneg hy
  have hN : ContDiffOn ℝ k (halfSpaceGreenPotential (nearSource R f)) {y | 0 ≤ y 1} := by
    rw [← HalfSpace.closure_upper_two]
    exact contDiffOn_halfSpaceGreenPotential_closure_of_contDiffOn hk hNk
      (hasCompactSupport_nearSource hR)
  have hsum : ContDiffWithinAt ℝ k (fun y ↦ halfSpaceGreenPotential (nearSource R f) y +
      quadrantPotential (farSource R f) y) {y | 0 ≤ y 1} x :=
    (hN.contDiffWithinAt ‹_›).add (hf.contDiffAt_farSource hR hxR).contDiffWithinAt
  exact hsum.congr_of_eventuallyEq
    ((hf.quadrantPotential_eventuallyEq hR hxR).filter_mono nhdsWithin_le_nhds)
    (hf.quadrantPotential_eq hR hxR)

/-- **The profile vorticity is a decaying `1/2`-Hölder vorticity**: for a profile with `P.Spec`,
`ω̄` is continuous and odd in `x₁` on the closed upper half-plane, bounded by
`C (1 + |y|)^{ᾱ₁}` there, and `1/2`-Hölder inside every disc. Proof: the decay extends from the
open half-plane by continuity, and `ω̄` is `C¹`, so Lipschitz on each compact convex half-disc. -/
theorem FrozenProfile.Spec.isHolderVorticity {P : FrozenProfile} (hP : P.Spec) :
    IsHolderVorticity (1 / 2) P.vorticity := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  have hα := hP.farFieldExponent_mem
  have hcont : ContinuousOn P.vorticity {y | 0 ≤ y 1} :=
    hP.vorticity_regular.contDiffOn.continuousOn
  have hsub : upperHalfPlane ⊆ {y : ℝ^2 | 0 ≤ y 1} :=
    closure_upperHalfPlane ▸ subset_closure
  have hdecay : ∀ y : ℝ^2, 0 ≤ y 1 →
      |P.vorticity y| ≤ C * (1 + ‖y‖) ^ P.farFieldExponent := by
    intro y hy
    have hy' : y ∈ closure upperHalfPlane := by rw [closure_upperHalfPlane]; exact hy
    refine ContinuousWithinAt.closure_le (g := fun w ↦ C * (1 + ‖w‖) ^ P.farFieldExponent) hy'
      ((hcont.abs y hy).mono hsub) ?_ fun w hw ↦ ?_
    · refine (continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
        fun w ↦ Or.inl ?_)).continuousWithinAt
      have h : (0 : ℝ) < 1 + ‖w‖ := by positivity
      exact h.ne'
    · have h := hC 0 (by norm_num) w hw
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      simpa using h
  refine
    { exponent_pos := by norm_num
      exponent_lt_one := by norm_num
      continuousOn := hcont
      odd := hP.symmetric.vorticity_odd
      decay := ⟨C, -P.farFieldExponent, by linarith [hα.2], fun y hy ↦ by
        simpa using hdecay y hy⟩
      holder := fun ρ ↦ ?_ }
  set s : Set (ℝ^2) := {y | 0 ≤ y 1} ∩ closedBall 0 |ρ|
  have hconv : Convex ℝ s := by
    refine Convex.inter ?_ (convex_closedBall 0 |ρ|)
    rw [← HalfSpace.closure_upper_two]
    exact (HalfSpace.convex_upper 2).closure
  have hcpt : IsCompact s := by
    refine (isCompact_closedBall 0 |ρ|).inter_left ?_
    rw [← HalfSpace.closure_upper_two]
    exact isClosed_closure
  obtain ⟨K, hK⟩ :=
    (hP.vorticity_regular.contDiffOn.mono inter_subset_left).exists_lipschitzOnWith
      (by norm_num) hconv hcpt
  refine ⟨K * √(2 * |ρ|), fun y z hy hz hyρ hzρ ↦ ?_⟩
  have hyρ' : ‖y‖ ≤ |ρ| := hyρ.trans (le_abs_self ρ)
  have hzρ' : ‖z‖ ≤ |ρ| := hzρ.trans (le_abs_self ρ)
  have hys : y ∈ s := ⟨hy, mem_closedBall_zero_iff.mpr hyρ'⟩
  have hzs : z ∈ s := ⟨hz, mem_closedBall_zero_iff.mpr hzρ'⟩
  have hL : |P.vorticity y - P.vorticity z| ≤ K * ‖y - z‖ := by
    have := hK.dist_le_mul y hys z hzs
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hyz : ‖y - z‖ ≤ 2 * |ρ| := by
    calc ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
      _ ≤ 2 * |ρ| := by linarith
  have hsq : √‖y - z‖ ≤ √(2 * |ρ|) := Real.sqrt_le_sqrt hyz
  rw [← Real.sqrt_eq_rpow]
  calc |P.vorticity y - P.vorticity z| ≤ K * ‖y - z‖ := hL
    _ = K * (√‖y - z‖ * √‖y - z‖) := by rw [Real.mul_self_sqrt (norm_nonneg _)]
    _ ≤ K * (√(2 * |ρ|) * √‖y - z‖) := by gcongr
    _ = K * √(2 * |ρ|) * √‖y - z‖ := by ring

/-- The profile vorticity is a decaying vorticity (`C²`, odd, `|ω̄| ≲ ⟨x⟩^{ᾱ₁}`). -/
theorem FrozenProfile.Spec.isDecayingVorticity {P : FrozenProfile} (hP : P.Spec) :
    IsDecayingVorticity P.vorticity := by
  obtain ⟨C, hC⟩ := hP.vorticity_decay
  refine isDecayingVorticity_of_decay (hP.vorticity_regular.contDiffOn.of_le (by norm_num))
    hP.symmetric.vorticity_odd (C := C) (β := -P.farFieldExponent)
    (by linarith [hP.farFieldExponent_mem.2]) fun y hy ↦ ?_
  have h := hC 0 (by norm_num) y hy
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  simpa using h

/-- The exact stream function of the profile is the grouped quadrant potential of `ω̄` on the
closed upper half-plane. Proof: by uniqueness (`IsHalfPlaneStream.eqOn_quadrantPotential`). -/
theorem FrozenProfile.Spec.streamFunction_eqOn {P : FrozenProfile} (hP : P.Spec) :
    EqOn P.streamFunction (GreenFunction.quadrantPotential P.vorticity) {x | 0 ≤ x 1} :=
  IsHalfPlaneStream.eqOn_quadrantPotential hP.isDecayingVorticity hP.stream

/-- **The stream function of the profile is `C⁴` up to the boundary**: for a profile with
`P.Spec`, the exact stream function `ψ̄` has four continuous derivatives on the closed upper
half-plane. This is a theorem, not a hypothesis on the profile: it uses the regularity, the
symmetry and the decay of `ω̄` and that `ψ̄` is its half-plane stream function. Proof: `ψ̄` is the
grouped quadrant potential of the decaying vorticity, which is `C⁴` there as `ω̄` is `C⁴` and in
the decaying Hölder class (`contDiffOn_quadrantPotential_of_isHolderVorticity`). -/
theorem FrozenProfile.Spec.streamFunction_regular {P : FrozenProfile} (hP : P.Spec) :
    ContDiffOn ℝ 4 P.streamFunction {x | 0 ≤ x 1} :=
  (contDiffOn_quadrantPotential_of_isHolderVorticity (k := 4) (by norm_num)
    hP.isHolderVorticity hP.vorticity_regular.contDiffOn).congr hP.streamFunction_eqOn

end Boussinesq.BoundaryBlowup
