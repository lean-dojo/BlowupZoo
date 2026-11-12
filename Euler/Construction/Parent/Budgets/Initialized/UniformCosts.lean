/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Scales.Source.Bounds.UniformEnvelope

/-!
# Joined inputs from the activation geometry

The parent-to-packet constructor `joinedInputs` still needs a growth profile and its constant.
`geometryInputs` supplies them from the activation guards `J`: the profile is the source growth
profile of the geometry and the constant is `560 H¹⁰ / ε`, with `H` the horizon and `ε` the
smallness parameter of the older frame. All three source budgets then share one radius, as in
the packet smallness step of §5.5 of the paper.
`geometryParameterSize` is the parameter size of these inputs plus the child scale, and
`geometry_uniform_primitives` shows that it controls every primitive of the uniform correction and
of the physical-output comparison.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.TransversePacketProvider Euler.PacketSourceGeometry Euler.ParentInitializedRadius
  Euler.PacketUniformSource Euler.PacketTerminalDatum Euler.PacketCylinderField EulerMeanHarmonic

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {G : Parent} (L : LabelData G) (H : LowBounds G)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S) (τ : ℝ) (hτ : 0 < τ) (hτT : τ < G.T)
  (P : ParentFrame (G.transverseData m hm R S hS) τ)
  (J : Guards hτ hτT P (G.historyOn H m hm R S hS τ hτ hτT))
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (Ti TiTotal : ℝ) (hτ1 : τ ≤ 1) (hTi : τ⁻¹ ≤ Ti)
  (hT1 : G.T ≤ 1) (hTiTotal : G.T⁻¹ ≤ TiTotal)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))

/-- The joined inputs of the parent, with growth profile and constant `560 H¹⁰ / ε` taken from
the activation geometry. -/
@[expose] def geometryInputs :
    JoinedInputs (G.meanData H) (G.transverseData m hm R S hS) τ hτ hτT :=
  L.joinedInputs H m hm R S hS τ hτ hτT Ti P.growthCost
    hτ1 hTi J.growth_constant_pos.le (J.sourceGrowthProfile hball)
    (J.sourceGrowthProfile_pos hball) (J.sourceGrowthProfile_initial hball)
    Ω hΩ hΩo hsub hΩball (J.sourceGrowthProfile_propagator hball) TiTotal hT1 hTiTotal

local notation "A" => L.geometryInputs H m hm R S hS τ hτ hτT P J hball Ti TiTotal
  hτ1 hTi hT1 hTiTotal Ω hΩ hΩo hsub hΩball
local notation "BC" => sourceCoefficientBudget (G.meanData H)
  (Solver.joined (P := period) τ hτ hτT (G.historyOn H m hm R S hS τ hτ hτT)) rfl
    (JoinedInputs.normal A)

/-- The parameter size of the geometry inputs plus the child scale. -/
@[expose] def geometryParameterSize (ξ : U) : ℝ :=
  parameterSize L.K Ti TiTotal P.growthCost H.L J.δ ‖ξ‖+J.hchild

/-- The geometry parameter size controls the uniform source primitives and the frequency bound. -/
theorem geometry_uniform_primitives (ξ : U) (hδ : 0 < J.δ) (hδ1 : J.δ ≤ 1) :
    let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
    Euler.PacketRadiusPolynomial.RadiusPrimitives (A).mean (A).linear (A).normal BC J.δ ξ
      (profileEnvelope X) ∧
    (∀ t, J.primaryAmplitude hball*(A).linear.fullProfile t ≤ profileEnvelope X) ∧
    Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedOutputCost.uniformPower ≤
      frequencyConstant*X^frequencyPower := by
  let X := L.geometryParameterSize H m hm R S hS τ hτ hτT P J Ti TiTotal ξ
  have hL0 : 0 ≤ H.L := (mul_nonneg boundaryLocalizationC1_nonneg H.Bc_nonneg).trans H.L_lower
  obtain ⟨hx,hK,hI,hIT,hC,hB,hD,hN⟩ := parameterSize_bounds L.K Ti TiTotal
    P.growthCost H.L J.δ ‖ξ‖ (zero_le_one.trans L.K_one)
    ((inv_pos.mpr hτ).le.trans hTi) ((inv_pos.mpr G.T_pos).le.trans hTiTotal)
    J.growth_constant_pos.le hL0 hδ (norm_nonneg ξ)
  have hbase : parameterSize L.K Ti TiTotal P.growthCost H.L J.δ ‖ξ‖ ≤ X :=
    le_add_of_nonneg_right J.child_nonneg
  have hX : 1 ≤ X := hx.trans hbase
  have hhX : J.hchild ≤ X := le_add_of_nonneg_left (zero_le_one.trans hx)
  have hp := L.joined_radius_primitives H m hm R S hS τ hτ hτT Ti
    P.growthCost hτ1 hTi J.growth_constant_pos.le
    (J.sourceGrowthProfile hball) (J.sourceGrowthProfile_pos hball)
    (J.sourceGrowthProfile_initial hball) Ω hΩ hΩo hsub hΩball
    (J.sourceGrowthProfile_propagator hball) TiTotal hT1 hTiTotal J.δ ξ X
    (hK.trans hbase) (hI.trans hbase) (hIT.trans hbase) (hC.trans hbase)
    (hB.trans hbase) (hD.trans hbase) (hN.trans hbase)
  have hu := J.source_uniform_primitives hball (A).linear rfl (A).mean (A).normal
    BC ξ X hX hhX hδ1 hp
  exact ⟨hu.1,hu.2,frequency_bound X hX⟩

end Euler.ParentPacketFrames.LabelData
