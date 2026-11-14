/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Budgets.Initialized.RadiusPolynomial
public import Euler.Packets.Forward.Budgets.RadiusPolynomial
public import Euler.Packets.Parent.Data.ForwardInput

/-!
# Radius primitives of the short-time forward packet

The short-time forward budget of `Forward/Input` has constant growth profile and propagator constant
`2`. Its radius primitives obey the same source envelope as the geometry-driven budget: they are
bounded by `sourceEnvelope X` for any `X` dominating `K`, `Tᵢ`, `2`, `H.L`, `δ⁻¹` and `‖ξ‖`
(`shortForward_radius_primitives`). This is the packet smallness step of §5.5 of the paper for the
short-time packet.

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

open Set EulerMeanHarmonic Euler.PacketParentLabelBounds Euler.ParentCoefficientPolynomial
  Euler.PacketSourceRadius Euler.ParentInitializedRadius Euler.PacketTerminalDatum
  Euler.PacketCylinderField Euler.TransversePacketProvider

variable {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {A : Parent} (L : LabelData A) (H : LowBounds A)
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] Euler.TransverseFrameCoordinates.referencePlane m)
  (S : Set ℝ^3) (hS : IsCompact S)
  (CM : ℝ) (hCM : 0 ≤ CM)
  (hM : ∀ t x, ‖x‖ ≤ (1 / 2 : ℝ) → ‖A.strain.field t x‖ ≤ CM)
  (hshort : CM * A.T ≤ 1 / 2)
  (Ω : Set ℝ^3) (hΩ : MeasurableSet Ω) (hΩo : IsOpen Ω)
  (hsub : S ⊆ Ω) (hΩball : ∀ x ∈ Ω, ‖x‖ ≤ (1 / 2 : ℝ))
  (Ti : ℝ) (hT1 : A.T ≤ 1) (hTi : A.T⁻¹ ≤ Ti)

local notation "J" => L.forwardInputs H m hm R S hS CM hCM hM Ω hΩ hΩo hsub hΩball hshort Ti hT1 hTi
local notation "BC" => sourceCoefficientBudget (A.meanData H)
  (Euler.TransversePacketProvider.Solver.forward
    (InitialData.zero period (A.transverseData m hm R S hS))) rfl (ForwardInputs.normal J)
local notation "Cp" => (2 : ℝ)

/-- The radius primitives of the short-time forward packet are bounded by `sourceEnvelope X`
whenever `X` dominates `K`, `Tᵢ`, `2`, `H.L`, `δ⁻¹` and `‖ξ‖`. -/
theorem shortForward_radius_primitives (δ : ℝ) (ξ : U) (X : ℝ)
    (hKX : L.K ≤ X) (hTiX : Ti ≤ X) (hCpX : Cp ≤ X)
    (hLX : H.L ≤ X) (hδX : δ⁻¹ ≤ X) (hξX : ‖ξ‖ ≤ X) :
    Euler.PacketForwardRadius.RadiusPrimitives (J).linear (J).mean (J).normal BC δ ξ
    (sourceEnvelope X) := by
  let W := inputEnvelope X
  let V := sourceRadiusEnvelope W
  have hK0 := zero_le_one.trans L.K_one
  have hb := inputEnvelope_bounds L.K X L.K_one hKX
  have hW : 1 ≤ W := hb.1
  have hW0 := zero_le_one.trans hW
  have hWV : W ≤ V := le_sourceRadiusEnvelope W hW0
  have hXV : X ≤ V := hb.2.1.trans hWV
  have hLW : leafEnvelope L.K ≤ W := hb.2.2.1
  have hLV := hLW.trans hWV
  have hPW : Euler.PacketParentPhysicalBudgets.physicalCost L.K Cp ≤ W :=
    hb.2.2.2.2 Cp (by norm_num : (0 : ℝ) ≤ 2) hCpX
  obtain ⟨_,hr,hgK,hf,_,hn,hni,hnr,hgram,hi,_⟩ := leaf_bounds L.K hK0
  have hTi0 : 0 ≤ Ti := (inv_pos.mpr A.T_pos).le.trans hTi
  have hL0 : 0 ≤ H.L := (mul_nonneg boundaryLocalizationC1_nonneg H.Bc_nonneg).trans H.L_lower
  have hRs : L.scaledRadius ≤ coefficientRadius L.K := by
    unfold scaledRadius
    exact mul_le_of_le_one_left (coefficientRadius_nonneg L.K) A.ell_le_one
  have hIs : Euler.PacketParentTransverseCosts.inverseRadius L.scaledRadius (frameAmplitude L.K) ≤
      Euler.PacketParentTransverseCosts.inverseRadius (coefficientRadius L.K)
          (frameAmplitude L.K) := by
    unfold Euler.PacketParentTransverseCosts.inverseRadius
        Euler.PacketParentMeanCoercivity.gramInverseEnvelope
    gcongr
  have hFW : 6*(frameAmplitude L.K)^3 ≤ W := by
    convert hPW using 1; unfold Euler.PacketParentPhysicalBudgets.physicalCost; ring
  have hraw : Euler.PacketParentForwardBudget.radius 6 A.T
      L.scaledRadius (frameAmplitude L.K) (gradientAmplitude L.K)
      (6*(frameAmplitude L.K)^3) ≤ V :=
    Euler.PacketForwardRadius.source_radius_le A.T L.scaledRadius (frameAmplitude L.K)
      (gradientAmplitude L.K) (6*(frameAmplitude L.K)^3) W hW
      A.T_pos.le hT1 L.scaledRadius_nonneg (hRs.trans (hr.trans hLW))
      (frameAmplitude_nonneg L.K) (hf.trans hLW) (gradientAmplitude_nonneg L.K) (hgK.trans hLW)
      (by positivity [frameAmplitude_nonneg L.K]) hFW (hIs.trans (hi.trans hLW))
  have hmean : Euler.PacketParentMeanBudget.radius 6 A.T Ti (coefficientRadius L.K)
      (frameAmplitude L.K) (gradientAmplitude L.K) H.L ≤ V :=
    mean_radius_le A.T Ti (coefficientRadius L.K) (frameAmplitude L.K)
      (gradientAmplitude L.K) H.L W hW A.T_pos.le hT1 hTi0
      (hTiX.trans hb.2.1) (coefficientRadius_nonneg L.K) (hr.trans hLW)
      (frameAmplitude_nonneg L.K) (hf.trans hLW) (gradientAmplitude_nonneg L.K) (hgK.trans hLW)
      hL0 (hLX.trans hb.2.1)
      ((leaf_bounds L.K hK0).2.2.2.2.2.2.2.2.2.2.trans hLW) (hgram.trans hLW)
  have hJR : (J).linear.R ≤ V := by
    change max _ (max _ _) ≤ V
    exact max_le hraw (max_le (hnr.trans hLV) hmean)
  have hBC := (BC).parent_primitive_bound L.K hK0 hr hn
  change Euler.PacketForwardRadius.RadiusPrimitives (J).linear (J).mean (J).normal BC δ ξ V
  exact {
    one := hW.trans hWV
    total_time := hT1
    mean_time := hT1
    mean_inverse_time := hTi.trans (hTiX.trans hXV)
    original_forward := hJR
    original_mean := hJR
    forward_radius := hRs.trans (hr.trans hLV)
    forward_frame := hf.trans hLV
    forward_first := hgK.trans hLV
    forward_inverse := hIs.trans (hi.trans hLV)
    normal_radius := hr.trans hLV
    normal_amplitude := hn.trans hLV
    normal_inverse := hni.trans hLV
    mean_radius := hr.trans hLV
    mean_frame := hf.trans hLV
    mean_first := hgK.trans hLV
    mean_forcing := hW.trans hWV
    coefficient_radius := hr.trans hLV
    coefficient_cost := hBC.2.trans (hb.2.2.2.1.trans hWV)
    delta_inverse := hδX.trans hXV
    terminal := hξX.trans hXV }


end Euler.ParentPacketFrames.LabelData
