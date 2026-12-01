/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import EulerBlowup.Boundary.Stability.OperatorJets
public import BoussinesqBlowup.Boundary.FiniteRank.ModeJets
public import BoussinesqBlowup.Boundary.Stability.Linearization
public import BoussinesqBlowup.Boundary.Stream.HalfPlaneStream
public import PDE.Fluid.HalfPlaneSystem.BiotSavartLaw

/-!
# The jets at the wall point of the Boussinesq linearization on a state vanishing to first order

## Motivation

The coefficients of the nonlinear modes of the Euler split contain the second derivatives at
the wall point of `(𝓛 - 𝓛_2D) Ŵ₂`. The jets of the 3D operator `𝓛` are computed in
`OperatorJets.lean`. What are the jets of the Boussinesq operator `𝓛_2D` on the same state, as
limits of the operator itself? (step 4 of the Euler outline, the jets of Part I, Section 6.4.9;
question `bb-euler`)

## The idea

For a state `G` vanishing to first order at the origin with the symmetry of the modes and a
half-plane stream function `ψ` of its vorticity, the Boussinesq linearized operator of Chen and
Hou, Part I (4.10), is on the open upper half-plane the local part, the Boussinesq tendencies of
`G` with the profile stream, plus the velocity part, which with the strain-free velocity and the
strain range is again a tendency: `c_ω(ψ) ω̄ - ∇^⊥ψ·∇ω̄` for the vorticity and the derivatives of
`2 c_ω(ψ) θ̄ - ∇^⊥ψ·∇θ̄` for `η` and `ξ` (`linearizedOperator_omega_eqOn_tendency` and its
companions). The jet lemmas of PDEAtlas for the tendencies then give

`∂ₓ∂ᵧ(𝓛G)₁ → λ₁ ω_xy(0) + η_xy(0) + c_ω(ψ) ω̄_xy(0)`,
`∂ₓ∂ᵧ(𝓛G)₂ → λ₂ η_xy(0) + c_ω(ψ) θ̄_xyx(0)`, `∂ₓ²(𝓛G)₃ → λ₂ ξ_xx(0) + c_ω(ψ) θ̄_xyx(0)`,

as limits of the operator itself (compare `FrozenProfile.Spec.jets_of_linearizedOperator`, stated
for smooth functions close to `𝓛G`). They need `ψ` of class `C⁴` up to the wall, which holds for
compactly supported `C³` vorticities by the regularity of the half-plane Biot-Savart law
(`IsHalfPlaneStream.isJetStream`).

## Main results

* `tendsto_mixedDeriv_linearizedOperator_omega`, `tendsto_mixedDeriv_linearizedOperator_eta`,
  `tendsto_xxDeriv_linearizedOperator_xi`: the three jets above, with `λ₁ = c̄_ω - 2 c̄_l`
  (`FrozenProfile.jetRateOmega`) and `λ₂` (`FrozenProfile.jetRateTheta`), and each component is
  `C²` near the wall point (all profiles with `P.Spec`, all states with `IsQuadraticJetState`,
  all jet streams `ψ` with `-Δψ = ω` on the open upper half-plane).
* `IsHalfPlaneStream.isJetStream`: a half-plane stream function of a compactly supported `C³`
  odd vorticity is a jet stream (all such vorticities and streams).
* `linearizedOperator_omega_eqOn_tendency`, `linearizedOperator_eta_eqOn_tendency`,
  `linearizedOperator_xi_eqOn_tendency`: each component of `𝓛_2D G` is a sum of two tendencies
  on the open upper half-plane (all profiles, states and streams; the third needs `P.Spec` and
  `ψ` of class `C²`).
* `IsJetStream.tendsto_streamStrain`: `ψ_xy → -c_ω(ψ)` at the wall point for a jet stream.

## Relations

The tendencies, the jet streams and the jets of the tendencies are those of PDEAtlas. The
planar operator in coordinates is `FrozenProfile.linearizedOperator_omega_eq` and its
companions (`BoussinesqBlowup/Boundary/FiniteRank/ModeJets.lean`), and the jets of the profile
are in `BoussinesqBlowup/Boundary/FiniteRank/ProfileJets.lean`. The states are
`IsQuadraticJetState` and the lemmas on sums are in `OperatorJets.lean`. The regularity of the
half-plane Biot-Savart law is `HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity` with
`HalfPlaneSystem.IsVelocityLaw.contDiffOn_succ` (`PDE/Fluid/HalfPlaneSystem`).

`JetIdentity.lean` and `FiniteRankComparison.lean` use the three jets together with the jets of
the 3D operator, for the identity of the residual jets and for the jet-corrected operator
difference on `Ŵ₂`.

## What stays open

Nothing in this module. The jets are limits from the open upper half-plane.
-/

@[expose] public noncomputable section

open Set Filter Metric Boussinesq Boussinesq.BoundaryBlowup PDE PDE.Common IncompressibleFlow
open GreenFunction
open scoped Topology

namespace Euler.BoundaryBlowup

set_option linter.missingDocs true

set_option quotPrecheck false in
local notation "H̄" => {y : ℝ^2 | 0 ≤ y 1}

/-! ### The half-plane stream is a jet stream -/

/-- **A half-plane stream function of a compactly supported `C³` odd vorticity is a jet stream**:
`C⁴` up to the boundary, odd in `x` and zero on the boundary. The jets of the Boussinesq operator
at the wall point need a stream of this class. Proof: the derivative of the stream within the
closed half-plane is the rotated Biot-Savart velocity, which is `C³` there. -/
theorem _root_.Boussinesq.BoundaryBlowup.IsHalfPlaneStream.isJetStream {ω ψ : ℝ^2 → ℝ}
    (hω : ContDiff ℝ 3 ω) (hc : HasCompactSupport ω) (hodd : IsTangentiallyOdd ω)
    (hψ : IsHalfPlaneStream ω ψ) : IsJetStream ψ := by
  -- on the closed upper half-plane `ψ` is the Green potential of `ω`
  have hG := hψ.eqOn_halfSpaceGreenPotential (hω.of_le (by norm_num)) hc hodd
  obtain ⟨R, hR, hRs⟩ := hc.exists_pos_le_norm
  obtain ⟨N, hNb, hNh⟩ := exists_norm_iteratedFDerivWithin_le_of_hasCompactSupport (k := 2)
    (f := ω) (by exact_mod_cast hω) hc (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  -- the half-plane Biot-Savart velocity of `ω` is `C³` up to the wall
  have hU : ContDiffOn ℝ (2 + 1) (halfPlaneVelocity ω) H̄ :=
    (HalfPlaneSystem.isVelocityLaw_halfPlaneVelocity R).contDiffOn_succ (k := 2) (N := N)
      (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) le_rfl
      (hω.of_le (by norm_num)).contDiffOn (fun y _ hy ↦ hRs y hy.le) hNb hNh
  -- the rotated velocity `L`, the candidate for the derivative of `ψ` within the half-plane
  set L : ℝ^2 → ℝ^2 →L[ℝ] ℝ := fun x ↦
    halfPlaneVelocity ω x 1 • (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ) +
      (-halfPlaneVelocity ω x 0) • (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ) with hL
  have hU1 : ContDiffOn ℝ 3 (fun x ↦ halfPlaneVelocity ω x 1) H̄ :=
    (EuclideanSpace.proj (1 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  have hU0 : ContDiffOn ℝ 3 (fun x ↦ halfPlaneVelocity ω x 0) H̄ :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ^2 →L[ℝ] ℝ).contDiff.comp_contDiffOn hU
  have hLC : ContDiffOn ℝ 3 L H̄ :=
    (hU1.smul contDiffOn_const).add (hU0.neg.smul contDiffOn_const)
  have hψ2 := hψ.contDiffOn
  have hu := uniqueDiffOn_closedUpper
  have hfd : ContinuousOn (fderivWithin ℝ ψ H̄) H̄ :=
    hψ2.continuousOn_fderivWithin hu (by norm_num)
  -- the derivative of `ψ` is `L` in the open half-plane, hence up to the wall by continuity
  have heq₀ : EqOn (fderivWithin ℝ ψ H̄) L upperHalfPlane := by
    intro x hx
    have hn : H̄ ∈ 𝓝 x := FrozenProfile.closedUpperHalfPlane_mem_nhds_of_mem hx
    have hψG : ψ =ᶠ[𝓝 x] halfSpaceGreenPotential ω := Filter.mem_of_superset hn fun y hy ↦ hG hy
    rw [fderivWithin_of_mem_nhds hn, hψG.fderiv_eq, fderiv_eq_sum_partialDeriv_smul_proj,
      Fin.sum_univ_two]
    simp [hL, halfPlaneVelocity, planarStreamVelocity]
  have heq : EqOn (fderivWithin ℝ ψ H̄) L H̄ :=
    heq₀.of_subset_closure hfd hLC.continuousOn upperHalfPlane_subset_closed
      (by rw [closure_upperHalfPlane])
  -- a function whose derivative within the half-plane is `C³` is `C⁴` there
  have h4 : ContDiffOn ℝ (3 + 1) ψ H̄ :=
    (contDiffOn_succ_iff_fderivWithin hu).2 ⟨hψ2.differentiableOn (by norm_num),
      fun h ↦ by simp at h, hLC.congr heq⟩
  refine ⟨by exact_mod_cast h4, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hψ.odd x (le_of_lt (show 0 < x 1 from hx)), neg_one_mul]
  · have hxe : x = horizontalBoundaryPoint (x 0) := by
      ext i
      fin_cases i
      · simp
      · simpa using hx
    rw [hxe]
    exact hψ.boundary (x 0)

/-! ### The Boussinesq linearization as a sum of tendencies -/

section Decomposition

variable (P : FrozenProfile) (G : PerturbationState) (ψ : ℝ^2 → ℝ)

/-- **The vorticity component of the Boussinesq linearization as two tendencies** on the open
upper half-plane: the local part and `c_ω(ψ) ω̄ - ∇^⊥ψ·∇ω̄`. -/
theorem linearizedOperator_omega_eqOn_tendency :
    EqOn (P.linearizedOperator G ψ).omega
      (fun x ↦ rescaledVorticityTendency P.spatialRate P.vorticityRate G.omega G.eta
          P.streamFunction x +
        rescaledVorticityTendency 0 (streamStrain ψ) P.vorticity (fun _ ↦ 0) ψ x)
      upperHalfPlane := by
  intro x hx
  obtain ⟨hu, hv, -, -, -⟩ := streamVelocity_eqOn ψ hx
  rw [P.linearizedOperator_omega_eq G ψ hx, (P.strainRange_eqOn).1 hx,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, hu, hv]
  simp only [rescaledVorticityTendency, advectiveDerivative_rescaled_eq]
  ring

/-- **The `η` component of the Boussinesq linearization as two tendencies** on the open upper
half-plane: the local part and the horizontal derivative of `2 c_ω(ψ) θ̄ - ∇^⊥ψ·∇θ̄`. -/
theorem linearizedOperator_eta_eqOn_tendency :
    EqOn (P.linearizedOperator G ψ).eta
      (fun x ↦ rescaledEtaTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction x +
        rescaledEtaTendency 0 (2 * streamStrain ψ) (∂[0] P.temperature) (∂[1] P.temperature) ψ x)
      upperHalfPlane := by
  intro x hx
  obtain ⟨hu, hv, hux, -, hvx⟩ := streamVelocity_eqOn ψ hx
  rw [P.linearizedOperator_eta_eq G ψ hx, (P.strainRange_eqOn).2.1 hx,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
    strainFreeVelocity_vx_eq, hu, hv, hux, hvx]
  simp only [rescaledEtaTendency_eq]
  ring

/-- **The `ξ` component of the Boussinesq linearization as two tendencies** on the open upper
half-plane, for a profile with `P.Spec` and a stream `C²` there: the local part and the vertical
derivative of `2 c_ω(ψ) θ̄ - ∇^⊥ψ·∇θ̄`. -/
theorem linearizedOperator_xi_eqOn_tendency (hP : P.Spec) (hψ : ContDiffOn ℝ 2 ψ upperHalfPlane) :
    EqOn (P.linearizedOperator G ψ).xi
      (fun x ↦ rescaledXiTendency P.spatialRate P.temperatureRate G.eta G.xi P.streamFunction x +
        rescaledXiTendency 0 (2 * streamStrain ψ) (∂[0] P.temperature) (∂[1] P.temperature) ψ x)
      upperHalfPlane := by
  intro x hx
  have hcomm := Boussinesq.eqOn_partialDeriv_comm hψ hx
  obtain ⟨hu, hv, hux, huy, -⟩ := streamVelocity_eqOn ψ hx
  rw [FrozenProfile.linearizedOperator_xi_eq hP G ψ hx, (P.strainRange_eqOn).2.2 hx,
    strainFreeVelocity_u_eq, strainFreeVelocity_v_eq, strainFreeVelocity_ux_eq,
    strainFreeVelocity_uy_eq, hu, hv, hux, huy]
  simp only [rescaledXiTendency_eq]
  rw [hcomm]
  ring

end Decomposition

/-! ### The jets -/

section Jets

variable {P : FrozenProfile} {G : PerturbationState} {ψ : ℝ^2 → ℝ}

/-- The strain of a jet stream at the wall point: `ψ_xy → -c_ω(ψ)`. -/
theorem _root_.Boussinesq.IsJetStream.tendsto_streamStrain (hψ : IsJetStream ψ) :
    Tendsto (∂[0] (∂[1] ψ)) (𝓝[upperHalfPlane] 0) (𝓝 (-streamStrain ψ)) := by
  rw [streamStrain, neg_neg]
  exact tendsto_originLimit (hψ.exists_tendsto [0, 1] (by norm_num))

/-- **The vorticity jet of the Boussinesq linearization** on a state vanishing to first order,
with a jet stream `ψ` of its vorticity: `∂ₓ∂ᵧ(𝓛G)₁ → λ₁ ω_xy(0) + η_xy(0) + c_ω(ψ) ω̄_xy(0)`,
and the component is `C²` near the wall point. It is the planar term of the jet difference in
the coefficients of the nonlinear modes. Proof: the component is a sum of two tendencies
(`linearizedOperator_omega_eqOn_tendency`), whose jets are those of PDEAtlas. -/
theorem tendsto_mixedDeriv_linearizedOperator_omega (hP : P.Spec) (hG : IsQuadraticJetState G)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    {q₀ q₁ : ℝ} (hq₀ : Tendsto (∂[0] (∂[1] G.omega)) (𝓝[upperHalfPlane] 0) (𝓝 q₀))
    (hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0) (𝓝 q₁)) :
    Tendsto (∂[0] (∂[1] (P.linearizedOperator G ψ).omega)) (𝓝[upperHalfPlane] 0)
        (𝓝 (P.jetRateOmega * q₀ + q₁ + streamStrain ψ * mixedDerivAtOrigin P.vorticity)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 (P.linearizedOperator G ψ).omega x := by
  have huxy := hψ.tendsto_stream_xyy hpoisson hG.tendsto_omega_x
  rw [show (-(0 : ℝ)) = -0 from rfl] at huxy
  have hA := tendsto_mixedDeriv_vorticityTendency P.spatialRate P.vorticityRate hG.omega
    (hG.eta.smooth.mono (by norm_num)) hP.isJetStream hG.tendsto_omega_x hq₀ hq₁ hP.tendsto_strain
    hP.tendsto_uxy
  have hB := tendsto_mixedDeriv_vorticityTendency 0 (streamStrain ψ)
    (hP.oddVorticity.mono (by norm_num)) (IsSmoothToBoundary.const 0) hψ
    hP.tendsto_xDeriv_vorticity hP.tendsto_mixedDeriv_vorticity tendsto_mixedDeriv_zero
    hψ.tendsto_streamStrain huxy
  have hAs := IsSmoothToBoundary.rescaledVorticityTendency P.spatialRate P.vorticityRate
    hG.omega.smooth (hG.eta.smooth.mono (by norm_num)) (hP.isJetStream.smooth.mono (by norm_num))
  have hBs := IsSmoothToBoundary.rescaledVorticityTendency 0 (streamStrain ψ)
    (hP.oddVorticity.smooth.mono (by norm_num)) (IsSmoothToBoundary.const (k := 2) 0)
    (hψ.smooth.mono (by norm_num))
  have hM := tendsto_mixedDeriv_add 1 0 hAs.eventually_contDiffAt hBs.eventually_contDiffAt hA hB
  have hEq := linearizedOperator_omega_eqOn_tendency P G ψ
  refine ⟨tendsto_mixedDeriv_congr_ball one_pos (fun x hx ↦ hEq hx.1) 1 0 ?_, ?_⟩
  · convert hM using 2
    simp only [FrozenProfile.jetRateOmega]
    ring
  · filter_upwards [hAs.eventually_contDiffAt, hBs.eventually_contDiffAt, self_mem_nhdsWithin]
      with x h1 h2 hx
    exact (h1.add h2).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hEq)

/-- **The `η` jet of the Boussinesq linearization** on a state vanishing to first order:
`∂ₓ∂ᵧ(𝓛G)₂ → λ₂ η_xy(0) + c_ω(ψ) θ̄_xyx(0)`, and the component is `C²` near the wall point.
Proof: as for the vorticity jet, with `linearizedOperator_eta_eqOn_tendency`. -/
theorem tendsto_mixedDeriv_linearizedOperator_eta (hP : P.Spec) (hG : IsQuadraticJetState G)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    {q₁ : ℝ} (hq₁ : Tendsto (∂[0] (∂[1] G.eta)) (𝓝[upperHalfPlane] 0) (𝓝 q₁)) :
    Tendsto (∂[0] (∂[1] (P.linearizedOperator G ψ).eta)) (𝓝[upperHalfPlane] 0)
        (𝓝 (P.jetRateTheta * q₁ + streamStrain ψ * mixedDerivAtOrigin P.state.eta)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 (P.linearizedOperator G ψ).eta x := by
  have huxy := hψ.tendsto_stream_xyy hpoisson hG.tendsto_omega_x
  have hθ := hP.evenTemperature
  have hθx : IsOddJetField 3 (∂[0] P.temperature) := hθ.partialDeriv_zero
  have hθy : IsEvenAxisJetField 3 (∂[1] P.temperature) := hθ.partialDeriv_one
  have hA := tendsto_mixedDeriv_etaTendency P.spatialRate P.temperatureRate hG.eta
    (hG.xi.mono (by norm_num)) hP.isJetStream hG.tendsto_eta_x hq₁ hP.tendsto_strain hP.tendsto_uxy
  have hB := tendsto_mixedDeriv_etaTendency 0 (2 * streamStrain ψ) hθx (hθy.mono (by norm_num)) hψ
    hP.tendsto_xxDeriv_temperature hP.tendsto_mixedDeriv_eta hψ.tendsto_streamStrain huxy
  have hAs := IsSmoothToBoundary.rescaledEtaTendency P.spatialRate P.temperatureRate
    hG.eta.smooth (hG.xi.smooth.mono (by norm_num)) hP.isJetStream.smooth
  have hBs := IsSmoothToBoundary.rescaledEtaTendency 0 (2 * streamStrain ψ) hθx.smooth
    (hθy.smooth.mono (by norm_num)) hψ.smooth
  have hM := tendsto_mixedDeriv_add 1 0 hAs.eventually_contDiffAt hBs.eventually_contDiffAt hA hB
  have hEq := linearizedOperator_eta_eqOn_tendency P G ψ
  refine ⟨tendsto_mixedDeriv_congr_ball one_pos (fun x hx ↦ hEq hx.1) 1 0 ?_, ?_⟩
  · convert hM using 2
    simp only [FrozenProfile.jetRateTheta, FrozenProfile.temperatureRate]
    ring
  · filter_upwards [hAs.eventually_contDiffAt, hBs.eventually_contDiffAt, self_mem_nhdsWithin]
      with x h1 h2 hx
    exact (h1.add h2).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hEq)

/-- **The `ξ` jet of the Boussinesq linearization** on a state vanishing to first order:
`∂ₓ²(𝓛G)₃ → λ₂ ξ_xx(0) + c_ω(ψ) θ̄_xyx(0)`, and the component is `C²` near the wall point.
Proof: as for the vorticity jet, with `linearizedOperator_xi_eqOn_tendency` and
`θ̄_yxx(0) = θ̄_xyx(0)`. -/
theorem tendsto_xxDeriv_linearizedOperator_xi (hP : P.Spec) (hG : IsQuadraticJetState G)
    (hψ : IsJetStream ψ) (hpoisson : ∀ x ∈ upperHalfPlane, -laplacian ψ x = G.omega x)
    {q₂ : ℝ} (hq₂ : Tendsto (∂[0] (∂[0] G.xi)) (𝓝[upperHalfPlane] 0) (𝓝 q₂)) :
    Tendsto (∂[0] (∂[0] (P.linearizedOperator G ψ).xi)) (𝓝[upperHalfPlane] 0)
        (𝓝 (P.jetRateTheta * q₂ + streamStrain ψ * mixedDerivAtOrigin P.state.eta)) ∧
      ∀ᶠ x in 𝓝[upperHalfPlane] (0 : ℝ^2), ContDiffAt ℝ 2 (P.linearizedOperator G ψ).xi x := by
  have huxy := hψ.tendsto_stream_xyy hpoisson hG.tendsto_omega_x
  have hθ := hP.evenTemperature
  have hθx : IsOddJetField 3 (∂[0] P.temperature) := hθ.partialDeriv_zero
  have hθy : IsEvenAxisJetField 3 (∂[1] P.temperature) := hθ.partialDeriv_one
  -- `θ̄_yxx(0) = θ̄_xyx(0)`
  have hr : Tendsto (∂[0] (∂[0] (∂[1] P.temperature))) (𝓝[upperHalfPlane] 0)
      (𝓝 (mixedDerivAtOrigin P.state.eta)) := by
    refine hP.tendsto_mixedDeriv_eta.congr' (eventuallyEq_nhdsWithin_of_eqOn ?_)
    exact eqOn_partialDeriv isOpen_upperHalfPlane (Boussinesq.eqOn_partialDeriv_comm
      (hθ.smooth.contDiffOn.of_le (by norm_num))) 0
  have hA := tendsto_partialDeriv_partialDeriv_xiTendency P.spatialRate P.temperatureRate
    (hG.eta.mono (by norm_num)) hG.xi hP.isJetStream hG.tendsto_eta_x hq₂ hP.tendsto_strain
    hP.tendsto_uxy
  have hB := tendsto_partialDeriv_partialDeriv_xiTendency 0 (2 * streamStrain ψ)
    (hθx.mono (by norm_num)) hθy hψ hP.tendsto_xxDeriv_temperature hr hψ.tendsto_streamStrain huxy
  have hAs := IsSmoothToBoundary.rescaledXiTendency P.spatialRate P.temperatureRate
    (hG.eta.smooth.mono (by norm_num)) hG.xi.smooth hP.isJetStream.smooth
  have hBs := IsSmoothToBoundary.rescaledXiTendency 0 (2 * streamStrain ψ)
    (hθx.smooth.mono (by norm_num)) hθy.smooth hψ.smooth
  have hM := tendsto_mixedDeriv_add 0 0 hAs.eventually_contDiffAt hBs.eventually_contDiffAt hA hB
  have hEq := linearizedOperator_xi_eqOn_tendency P G ψ hP
    (hψ.smooth.contDiffOn.of_le (by norm_num))
  refine ⟨tendsto_mixedDeriv_congr_ball one_pos (fun x hx ↦ hEq hx.1) 0 0 ?_, ?_⟩
  · convert hM using 2
    simp only [FrozenProfile.jetRateTheta, FrozenProfile.temperatureRate]
    ring
  · filter_upwards [hAs.eventually_contDiffAt, hBs.eventually_contDiffAt, self_mem_nhdsWithin]
      with x h1 h2 hx
    exact (h1.add h2).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_upperHalfPlane.mem_nhds hx) hEq)

end Jets

end Euler.BoundaryBlowup
