/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Construction.Parent.Budgets.Initialized.UniformCosts
public import Euler.Construction.Parent.Budgets.Packet.ParameterCaps
public import Euler.Construction.Stage.Low.Constants
public import Euler.Construction.Scales.Costs.ParameterEnvelope

/-!
# One envelope for the normal-stage parameters

The size of the normal-stage parameters of a parent frame is controlled by one fixed envelope along
the scale sequence. `sourceConstant C` is the parameter-envelope constant for the source constant
`C`, the boundary constant and `terminalCap`, which covers the chosen terminal coordinate.
`envelope` is the parameter envelope with exponents `320`, `20` and `1000`, and `frequencySpec` is
the matching frequency cost. `frequency_guard` turns a parameter below the envelope into the
frequency smallness guard. `normalParameterSize_bound` shows the geometry parameter size of a parent
frame lies below the envelope, keeping the polynomial first shear. These are the scale requirements
of §5.5 of the paper.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 5.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 15.2 to 15.5.
-/

public section

noncomputable section

namespace Euler.NormalPacketParameters

open Real Euler.PacketLowConstants Euler.ParentPacketParameterCaps
  Euler.PacketUniformFrequencyScales Euler.PacketUniformSource Euler.PacketSourceFrequency
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence

/-- The cap `1 + terminalConstant` on the terminal coordinate. -/
def terminalCap : ℝ := 1+terminalConstant gradientConstant hessianConstant
/-- The parameter-envelope constant for the source constant `C`. -/
@[expose] def sourceConstant (C : ℝ) : ℝ :=
  Euler.PacketParameterEnvelope.constant C (boundaryConstant gradientConstant) terminalCap

/-- The terminal cap is at least one. -/
theorem terminalCap_one : 1 ≤ terminalCap := by
  have h := terminalConstant_nonneg gradientConstant hessianConstant hessian_nonneg
  unfold terminalCap
  linarith only [h]

/-- The source constant is positive. -/
theorem sourceConstant_pos (C : ℝ) : 0 < sourceConstant C :=
  Euler.PacketParameterEnvelope.constant_pos C (boundaryConstant gradientConstant) terminalCap
    (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)

/-- The parameter envelope of the normal stage at step `n`. -/
@[expose]
def envelope (J : ℕ) (C X : ℝ) (n : ℕ) : ℝ := parameterEnvelope J (sourceConstant C) 320 20 1000 X n

/-- The frequency cost specification matching `envelope`. -/
@[expose] def frequencySpec (C : ℝ) : CostSpec :=
  frequencyCostSpec (1+frequencyConstant) (sourceConstant C) 320
    (by have h := frequencyConstant_pos; linarith) (sourceConstant_pos C)
    20 1000 (frequencyPower+1) (theta/100) (by norm_num [theta])

/-- A parameter between `1` and the envelope satisfies the frequency smallness guard when the
frequency cost is at most one. -/
theorem frequency_guard (J : ℕ) (C X P : ℝ) (n : ℕ)
    (hP : 1 ≤ P) (hPE : P ≤ envelope J C X n)
    (hcost : (frequencySpec C).cost J (scaleSequence J X) n ≤ 1) :
    frequencyConstant*P^frequencyPower ≤ smallPower (frequency J X n) := by
  have hE : 1 ≤ envelope J C X n := hP.trans hPE
  have hguard := guard_of_cost_le J (1+frequencyConstant) (sourceConstant C) 320
    (by have h := frequencyConstant_pos; linarith) (sourceConstant_pos C)
    20 1000 (frequencyPower+1) (theta/100) (by norm_num [theta]) X n hcost
  apply le_trans _ hguard
  have hpow := pow_le_pow_left₀ (zero_le_one.trans hP) hPE frequencyPower
  have hstep := pow_le_pow_right₀ hE (Nat.le_add_right frequencyPower 1)
  have hC := frequencyConstant_pos.le
  calc
    _ ≤ frequencyConstant*(envelope J C X n)^frequencyPower := mul_le_mul_of_nonneg_left hpow hC
    _ ≤ (1+frequencyConstant)*(envelope J C X n)^(frequencyPower+1) :=
      mul_le_mul (le_add_of_nonneg_left zero_le_one) hstep
        (pow_nonneg (zero_le_one.trans hE) _) (add_nonneg zero_le_one hC)

end Euler.NormalPacketParameters

namespace Euler.ParentPacketFrames.LabelData

open Set Real Euler.TransverseFrameCoordinates Euler.PacketSourceGeometry Euler.PacketSourceScales
  Euler.PacketSourceScaleChoice Euler.PacketSourceScaleSequence Euler.PacketBaseGuardScales
  Euler.PacketLowConstants Euler.ParentPacketParameterCaps Euler.NormalPacketParameters

variable {A : Parent} (L : LabelData A) (H : LowBounds A)
  {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (m : ℝ^3) (hm : ‖m‖ = 1) (R : U ≃ₗᵢ[ℝ] referencePlane m)
  (support : Set ℝ^3) (hsupport : IsCompact support)
  (τ : ℝ) (hτ : 0 < τ) (hτT : τ < A.T)
  (P : ParentFrame (A.transverseData m hm R support hsupport) τ)
  (G : Guards hτ hτT P (A.historyOn H m hm R support hsupport τ hτ hτT))

/-- The geometry parameter size of a parent frame is at most the normal-stage envelope. -/
theorem normalParameterSize_bound (J D : ℕ) (hJ : 2 ≤ J) (C X : ℝ) (hC : 1 ≤ C) (hX : 1 ≤ X)
    (n : ℕ) (Ti TiTotal : ℝ)
    (hbaseH : X ^ 1000 ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 7))
    (hbaseK : X ^ D ≤ exp (X / ((J - 1 : ℕ) : ℝ) ^ 4))
    (hK : L.K ≤ previousFrequency J D X n ^ 80)
    (hTi : Ti ≤ 12 / baseHorizon J X) (hTiTotal : TiTotal ≤ 12 / baseHorizon J X)
    (hBc : H.Bc ≤ gradientConstant * X ^ 1000 + 2)
    (hL : H.L = EulerMeanHarmonic.boundaryLocalizationC1 * H.Bc + 1)
    (hM : G.CM = gradientConstant) (hH : G.CH = hessianConstant)
    (hΘ : P.horizon ≤ sourceTheta J C (scaleSequence J X) n)
    (hδ : G.δ = spike J X n) (hh : G.hchild = shear J X n)
    (hshear : P.shear = previousShear J X n) :
    L.geometryParameterSize H m hm R support hsupport τ hτ hτT P G Ti TiTotal G.terminal ≤
      envelope J C X n := by
  have hprev : 1 ≤ P.shear := hshear.symm ▸ one_le_previousShear J (by omega) X hX n
  have hterm := L.selected_terminal_bound m hm R support hsupport G hprev
  rw [hM,hH] at hterm
  have hterm' : ‖G.terminal‖ ≤ terminalCap*L.K^4 := hterm.trans
    (mul_le_mul_of_nonneg_right (by unfold terminalCap; linarith)
        (pow_nonneg (zero_le_one.trans L.K_one) _))
  have hboundary := boundary_parameter_bound gradientConstant H.Bc H.L X hX hBc hL
  have hEi : P.epsilon⁻¹ ≤ 2*previousShear J X n := by
    rw [← hshear]
    exact P.epsilon_inv_le_twice_shear G.coupling_lower hprev
  have hraw := Euler.PacketParameterEnvelope.source_size_le J D hJ X hX
    C (boundaryConstant gradientConstant) terminalCap 80 320 hC
    (boundaryConstant_pos gradientConstant gradient_nonneg).le (zero_le_one.trans terminalCap_one)
    (by norm_num) (by norm_num) (by norm_num) 4 (by norm_num) hbaseH hbaseK n
    L.K Ti TiTotal P.growthCost H.L ‖G.terminal‖ P.horizon P.epsilon⁻¹
    (zero_le_one.trans L.K_one) (by simpa only [rpow_ofNat] using hK)
    hTi hTiTotal hboundary hterm' (zero_le_one.trans G.horizon_lower) hΘ
    (inv_nonneg.mpr G.epsilon_pos.le) hEi
    (by rw [Euler.PacketSourceGeometry.ParentFrame.growthCost, div_eq_mul_inv])
  change Euler.ParentInitializedRadius.parameterSize L.K Ti TiTotal P.growthCost
    H.L G.δ ‖G.terminal‖+G.hchild ≤ _
  rw [hδ,hh]
  exact hraw

end Euler.ParentPacketFrames.LabelData
