/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Budgets.Packet.Neighbor.Polynomial

/-!
# Polynomial caps on the terminal and boundary parameters

Two scalar parameters of a stage enter the uniform source envelope of the normal stage and need
fixed polynomial caps, so that they fit in the packet constant `P` of §5.5 of the paper.

## Main results

* `Euler.ParentPacketFrames.LabelData.selected_terminal_bound`: the selected terminal coordinate of
  the guards is at most `terminalConstant CM CH * K⁴` once the shear is at least one.
* `Euler.ParentPacketParameterCaps.boundary_parameter_bound`: the boundary localization parameter
  `L = C₁ Bc + 1` is at most `boundaryConstant CM * X^1000` whenever `Bc ≤ CM X^1000 + 2`.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.ParentPacketParameterCaps

open Real Euler.PacketParentLabelBounds Euler.TransverseActivationSelection EulerMeanHarmonic

/-- The constant `8 (activationConstant CM CH + 1) (1 + 3 (1 + embeddingCost)²)` of the terminal
cap. -/
def terminalConstant (CM CH : ℝ) : ℝ :=
  8*(activationConstant CM CH+1)*(1+3*(1+embeddingCost)^2)

/-- The terminal constant is nonnegative. -/
theorem terminalConstant_nonneg (CM CH : ℝ) (hCH : 0 ≤ CH) :
    0 ≤ terminalConstant CM CH := by
  unfold terminalConstant activationConstant
  positivity

/-- The constant `C₁ (CM + 2) + 1` of the boundary cap. -/
def boundaryConstant (CM : ℝ) : ℝ := boundaryLocalizationC1*(CM+2)+1

/-- The boundary constant is positive. -/
theorem boundaryConstant_pos (CM : ℝ) (hCM : 0 ≤ CM) : 0 < boundaryConstant CM := by
  unfold boundaryConstant
  positivity [boundaryLocalizationC1_nonneg]

/-- If `Bc ≤ CM X^1000 + 2` and `X ≥ 1`, then `C₁ Bc + 1 ≤ boundaryConstant CM X^1000`. -/
theorem boundary_parameter_bound (CM Bc L X : ℝ) (hX : 1 ≤ X)
    (hBc : Bc ≤ CM * X ^ 1000 + 2) (hL : L = boundaryLocalizationC1 * Bc + 1) :
    L ≤ boundaryConstant CM*X^1000 := by
  have hp : 1 ≤ X^1000 := one_le_pow₀ hX
  have hb : Bc ≤ (CM+2)*X^1000 := by nlinarith only [hBc,hp]
  have h := mul_le_mul_of_nonneg_left hb boundaryLocalizationC1_nonneg
  rw [hL]
  unfold boundaryConstant
  nlinarith only [h,hp]

end Euler.ParentPacketParameterCaps

namespace Euler.ParentPacketFrames.LabelData

open Set Euler.TransverseFrameCoordinates Euler.TransversePacketProvider Euler.PacketSourceGeometry
  Euler.PacketParentLabelBounds Euler.ParentPacketParameterCaps Euler.TransverseActivationSelection

variable {A : Parent} (L : LabelData A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hsupport : IsCompact support)
  {τ : ℝ} {hτ : 0 < τ} {hτT : τ < A.T}
  {P : ParentFrame (A.transverseData m hm R support hsupport) τ}
  {H : HistoryData ((A.transverseData m hm R support hsupport).initial τ hτ hτT.le)}
  (G : Guards hτ hτT P H)

/-- If the shear is at least one, the selected terminal coordinate is at most
`terminalConstant CM CH K⁴`. -/
theorem selected_terminal_bound (hH : 1 ≤ P.shear) :
    ‖G.terminal‖ ≤ terminalConstant G.CM G.CH*L.K^4 := by
  let D := A.transverseData m hm R support hsupport
  have hF : ∀ t x, ‖D.F.field t x‖ ≤ frameAmplitude L.K := by
    intro t x
    change ‖A.frame.field t x‖ ≤ frameAmplitude L.K
    exact L.frame_norm_bound t x
  have hInv := D.inverseBound_le_of_frame (frameAmplitude L.K) A.frame_det hF
  have hK2 : 1 ≤ L.K^2 := one_le_pow₀ L.K_one
  have hK4 : 1 ≤ L.K^4 := one_le_pow₀ L.K_one
  have hFcap : frameAmplitude L.K ≤ (1+embeddingCost)*L.K^2 := by
    unfold frameAmplitude gradientAmplitude
    nlinarith only [hK2]
  have hFsquare := pow_le_pow_left₀ (frameAmplitude_nonneg L.K) hFcap 2
  have hIcap : D.inverseBound ≤ (1+3*(1+embeddingCost)^2)*L.K^4 := by linarith
  have hAct : 0 ≤ 8*(activationConstant G.CM G.CH+1) := by
    unfold activationConstant
    positivity [G.CH_nonneg]
  calc
    _ ≤ P.terminalBound G.CM G.CH := G.terminal_properties.2.2.2.1
    _ ≤ 8*(activationConstant G.CM G.CH+1)*D.inverseBound := by
      unfold ParentFrame.terminalBound
      exact div_le_self (mul_nonneg hAct D.inverseBound_pos.le) hH
    _ ≤ 8*(activationConstant G.CM G.CH+1)*((1+3*(1+embeddingCost)^2)*L.K^4) :=
      mul_le_mul_of_nonneg_left hIcap hAct
    _ = _ := by unfold terminalConstant; ring

end Euler.ParentPacketFrames.LabelData
