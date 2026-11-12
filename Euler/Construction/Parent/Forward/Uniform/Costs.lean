/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Scales.Source.Bounds.UniformEnvelope
import Euler.Construction.Parent.Forward.RadiusPolynomial

/-!
# Uniform source guard for the first packet

The first normal stage's geometry-driven forward packet satisfies the same polynomial source guard
as the other packets. Its parameter size `X` collects `K`, `Tᵢ`, the propagator constant
`560 H¹⁰/ε`, `H.L`, `δ`, `‖ξ‖` and the child shear. In terms of `X`, the radius primitives and the
amplitude-weighted growth profile are bounded by `profileEnvelope X`, and the uniform output cost is
at most `frequencyConstant · X^frequencyPower`, which is the packet smallness condition (3.12) as it
is checked in §5.5 of the paper.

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
  (S : Set ℝ^3) (hS : IsCompact S)
  (P : ParentFrame (G.transverseData m hm R S hS) 0) (J : ForwardGuards P)
  (hball : (1 / 2 : ℝ) ≤ J.radius)
  (Ti : ℝ) (hT1 : G.T ≤ 1) (hTi : G.T⁻¹ ≤ Ti)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))

local notation "A" => L.geometryForwardInputs H m hm R S hS P J hball
  Ω hΩ hΩo hsub hΩball Ti hT1 hTi
local notation "BC" => sourceCoefficientBudget (G.meanData H)
  (Euler.TransversePacketProvider.Solver.forward
    (InitialData.zero period (G.transverseData m hm R S hS))) rfl (ForwardInputs.normal A)

/-- The parameter size of the geometry-driven forward packet: the common parameter size of
`K, Tᵢ, 560 H¹⁰/ε, H.L, δ, ‖ξ‖` plus the child shear. -/
@[expose] def geometryForwardParameterSize (ξ : U) : ℝ :=
  parameterSize L.K 0 Ti P.growthCost H.L J.δ ‖ξ‖+J.hchild

/-- With `X` the parameter size, the radius primitives are bounded by `profileEnvelope X`, the
amplitude-weighted profile is at most `profileEnvelope X`, and the uniform output cost is at
most `frequencyConstant · X^frequencyPower`. -/
theorem geometryForward_uniform_primitives (ξ : U) (hδ : 0 < J.δ) (hδ1 : J.δ ≤ 1) :
    let X := L.geometryForwardParameterSize H m hm R S hS P J Ti ξ
    Euler.PacketForwardRadius.RadiusPrimitives (A).linear (A).mean (A).normal BC J.δ ξ
      (profileEnvelope X) ∧
    (∀ t, J.primaryAmplitude hball*(A).linear.g t ≤ profileEnvelope X) ∧
    Euler.PacketInitializedOutputCost.uniformConstant*
      (profileEnvelope X)^Euler.PacketInitializedOutputCost.uniformPower ≤
      frequencyConstant*X^frequencyPower := by
  let X := L.geometryForwardParameterSize H m hm R S hS P J Ti ξ
  have hL0 : 0 ≤ H.L := (mul_nonneg boundaryLocalizationC1_nonneg H.Bc_nonneg).trans H.L_lower
  obtain ⟨hx,hK,_,hI,hC,hB,hD,hN⟩ := parameterSize_bounds L.K 0 Ti
    P.growthCost H.L J.δ ‖ξ‖ (zero_le_one.trans L.K_one) le_rfl
    ((inv_pos.mpr G.T_pos).le.trans hTi) J.growth_constant_pos.le hL0 hδ (norm_nonneg ξ)
  have hbase : parameterSize L.K 0 Ti P.growthCost H.L J.δ ‖ξ‖ ≤ X :=
    le_add_of_nonneg_right J.child_nonneg
  have hX : 1 ≤ X := hx.trans hbase
  have hhX : J.hchild ≤ X := le_add_of_nonneg_left (zero_le_one.trans hx)
  have hp := L.geometryForward_radius_primitives H m hm R S hS P J hball
    Ω hΩ hΩo hsub hΩball Ti hT1 hTi J.δ ξ X
    (hK.trans hbase) (hI.trans hbase) (hC.trans hbase) (hB.trans hbase)
    (hD.trans hbase) (hN.trans hbase)
  have hu := J.source_uniform_primitives hball (A).linear rfl (A).mean (A).normal
    BC ξ X hX hhX hδ1 hp
  exact ⟨hu.1,hu.2,frequency_bound X hX⟩

end Euler.ParentPacketFrames.LabelData
