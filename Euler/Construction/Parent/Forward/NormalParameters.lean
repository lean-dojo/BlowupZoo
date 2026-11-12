/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Packets.Geometry.NormalPacketParameters
public import Euler.Construction.Parent.Forward.Uniform.Costs

/-!
# Parameter size of the zero-history normal stage

The first normal stage uses the same parameter envelope as the stages with positive history, so the
packet smallness step of §5.5 of the paper covers it too. `forwardNormalParameterSize_bound` bounds
the parameter size of the geometry-driven forward packet by `envelope J C X n` when the label bound,
the time reciprocal, the low bounds, the horizon, the spike size, the child shear and the parent
shear sit at their scheduled values.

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

open Set Real Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry Euler.PacketSourceScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketBaseGuardScales
  Euler.PacketLowConstants Euler.ParentPacketParameterCaps Euler.NormalPacketParameters

variable {A : Parent} (L : LabelData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hsupport : IsCompact support)
  (P : ParentFrame (A.transverseData m hm R support hsupport) 0) (G : ForwardGuards P)

omit [CompleteSpace U] in
/-- The parameter size of the geometry-driven forward packet is at most `envelope J C X n`, given
the base inequalities on `X`, the label bound `K ≤ k_{n-1}^80`, the horizon and time bounds,
and the scheduled values of `δ`, the child shear and the parent shear. -/
theorem forwardNormalParameterSize_bound (J D : ℕ) (hJ : 2 ≤ J) (C X : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X)
    (n : ℕ) (Ti : ℝ)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4))
    (hK : L.K ≤ previousFrequency J D X n ^ 80)
    (hTi : Ti ≤ 12 / baseHorizon J X)
    (hBc : H.Bc ≤ gradientConstant * X ^ 1000 + 2)
    (hL : H.L = EulerMeanHarmonic.boundaryLocalizationC1 * H.Bc + 1)
    (hΘ : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hδ : G.δ = spike J X n) (hh : G.hchild = shear J X n)
    (hshear : P.shear = previousShear J X n) :
    L.geometryForwardParameterSize H m hm R support hsupport P G Ti G.initialCoordinate ≤
      envelope J C X n := by
  have hprev : 1 ≤ P.shear := hshear.symm ▸ one_le_previousShear J (by omega) X hX n
  have hterm : ‖G.initialCoordinate‖ ≤ terminalCap*L.K^4 := by
    rw [G.initialCoordinate_norm]
    exact one_le_mul_of_one_le_of_one_le terminalCap_one (one_le_pow₀ L.K_one)
  have hboundary := boundary_parameter_bound gradientConstant H.Bc H.L X hX hBc hL
  have hEi : P.epsilon⁻¹ ≤ 2*previousShear J X n := by
    rw [← hshear]
    exact P.epsilon_inv_le_twice_shear G.coupling_lower hprev
  have hbasepos := baseHorizon_pos J (by omega) (zero_lt_one.trans_le hX)
  have hraw := Euler.PacketParameterEnvelope.source_size_le J D hJ X hX
    C (boundaryConstant gradientConstant) terminalCap 80 320 hC
    (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)
    (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) hbaseH hbaseK n
    L.K 0 Ti P.growthCost H.L ‖G.initialCoordinate‖ P.horizon P.epsilon⁻¹
    (zero_le_one.trans L.K_one) (by simpa only [rpow_ofNat] using hK)
    (by positivity) hTi hboundary hterm (zero_le_one.trans G.horizon_lower) hΘ
    (inv_nonneg.mpr G.epsilon_pos.le) hEi
    (by rw [Euler.PacketSourceGeometry.ParentFrame.growthCost, div_eq_mul_inv])
  change Euler.ParentInitializedRadius.parameterSize L.K 0 Ti P.growthCost
    H.L G.δ ‖G.initialCoordinate‖+G.hchild ≤ _
  rw [hδ,hh]
  exact hraw

end Euler.ParentPacketFrames.LabelData
