/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Initialized.Uniform.Budget
public import Euler.Packets.Correction.OutputPolynomial

/-!
# Uniform weighted bounds of the canonical correction

The uniform correction of a `UniformSourceBudget` has all-order weighted bounds for its field,
pressure and time derivative, uniform in the source parameter `W`. The bound is `weightSize W`
times `Δ_k = delta (expansion k) = exp(-k^{ϑ/2})`, as the bound `P^c Δ_k` of Lemma 3.3.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Lemma 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 10.
-/

public section

noncomputable section

namespace Euler.PacketInitializedCost

open Euler.PacketCorrectionOutput Euler.PacketTerminalDatum

/-- The weight size, the output envelope at `envelope W`. -/
@[expose] def weightSize (W : ℝ) : ℝ := outputEnvelope period (envelope W)

/-- The weight size is positive. -/
theorem weightSize_pos (W : ℝ) (hW : 0 ≤ W) : 0 < weightSize W :=
  zero_lt_one.trans_le (output_components period (envelope W)
    (zero_le_one.trans (envelope_bounds W hW).1)).1

end Euler.PacketInitializedCost

namespace Euler.PacketTerminalDatum

open Set Euler.TransversePacketProvider Euler.PacketCylinderField Euler.PacketTimeProfile
  Euler.PacketCorrectionConstants Euler.PacketCorrectionScalar Euler.PacketSourceFrequency
  Euler.PacketCorrectionOutput Euler.SobolevGevreyOperators Euler.AllOrderDriftCorrection
open scoped ContDiff

namespace UniformSourceBudget

variable {M : Euler.MeanPacketProvider.Data}
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} {hTime : M.T = D.T} {S : Solver period D} {A : Solution period D 0}
  {α : ℝ} {hα : 0 < α} {W : ℝ} (B : UniformSourceBudget M hTime S A α hα W)
  (Ag : SourceCoefficientAgreement M D)
  (k : ℝ) (hk : 4 ≤ k) (hX : 64 ≤ expansion k) (hlog : 1 ≤ Real.log k)
  (hfrequency : Euler.PacketInitializedCost.uniformConstant *
    W ^ Euler.PacketInitializedCost.uniformPower ≤ smallPower k)
  (Ξ : Icc (0 : ℝ) D.T → ℝ^3 → ℝ^3) (hΞ : ∀ t, ContDiff ℝ ∞ (Ξ t))
  (hF : ∀ t x, fderiv ℝ (Ξ t) x = D.F.field t x)
  (hdet : ∀ t x, (Euler.PacketPiola.operatorMatrix (D.F.field t x)).det = 1)

local notation "Q" => B.budget Ag k hk hX hlog hfrequency Ξ hΞ hF hdet

/-- Weighted bounds for the field, pressure and time derivative of the uniform correction. -/
theorem budget_weighted (s N : ℕ) (hN : N + 6 ≤ s) (t : Icc (0 : ℝ) D.T) :
    weightedNorm period 6 N ((Q).initialRadius/4) (((Q).fieldTower period).realization s t) ≤
      Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
    weightedNorm period 6 N ((Q).initialRadius/4) (((Q).pressureTower period).realization s t) ≤
      Euler.PacketInitializedCost.weightSize W*delta (expansion k) ∧
    weightedNorm period 6 N ((Q).initialRadius/4)
        (((Q).timeDerivativeTower period).realization s t) ≤
      Euler.PacketInitializedCost.weightSize W*delta (expansion k) := by
  obtain ⟨_, hR, hH, hC, hK⟩ := B.parameters
  obtain ⟨_, _, _, he, hp, ht⟩ := correction_output_bound period D B.correction B.R B.scales.H0
    B.coefficients.multiplierCost (Euler.PacketInitializedCost.envelope W)
    (zero_le_one.trans B.one_le_radius) B.scales.H0_pos.le B.coefficients.multiplierCost_nonneg
    hR hH hC hK.inverse hK.base hK.pressure hK.linear hK.quadratic hK.radius
  have hsize : (Q).correctionSize period=correctionBase D*delta (expansion k) := by
    change Euler.GevreyMetricEstimate.metricAmplification D.inverseBound⁻¹*(delta (expansion k)/2)=_
    unfold correctionBase
    ring
  have hpressure : (Q).pressureCost period (N+6) (by omega)=
      correctionPressureCost D period B.correction B.R B.scales.H0 B.coefficients.multiplierCost :=
    by rfl
  have htime : (Q).timeDerivativeCost period (N+6) (by omega)=
      correctionTimeCost D period B.correction B.R B.scales.H0 B.coefficients.multiplierCost := by
    rfl
  have hqe := (Q).fieldTower_reducedNorm period s N hN t
  have hqp := (Q).pressureTower_reducedNorm_delta period (N+6) (by omega) N (by omega) s hN t
  have hqt := (Q).timeDerivativeTower_reducedNorm_delta period (N+6) (by omega) N (by omega) s hN t
  rw [hsize] at hqe
  rw [hpressure] at hqp
  rw [htime] at hqt
  exact ⟨hqe.trans (mul_le_mul_of_nonneg_right he (delta_pos _).le),
    hqp.trans (mul_le_mul_of_nonneg_right hp (delta_pos _).le),
    hqt.trans (mul_le_mul_of_nonneg_right ht (delta_pos _).le)⟩

end UniformSourceBudget

end Euler.PacketTerminalDatum
