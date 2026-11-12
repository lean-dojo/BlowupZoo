/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Parent.CoefficientBounds
public import Euler.Mean.Packets.Data.Basic
public import Euler.Analysis.Parameters.Sobolev.Acceleration
public import Euler.Analysis.Parameters.Sobolev.Inversion.TensorInverse

/-!
# Coercivity constants of the mean problem

The mean variational problem of §3.3 uses the inverse of the Gram operator and the inverse of the
coercivity constant of the time form. For a determinant-one deformation bounded by `C`, with time
derivative bounded by `C₁`, both are bounded by explicit polynomials: `(3C² + 1)²` for the Gram
inverse and `2 · transportEnvelope²` for the coercivity inverse when `T ≤ 1`.

## Main definitions

* `gramInverseEnvelope`, `transportEnvelope`, `inverseEnvelope`: the polynomial envelopes of the
  Gram inverse, the mean transport cost and the coercivity inverse.
* `accelerationCost`: the cost of the Gram inverse applied to an acceleration term. The mean
  budget (`Euler.PacketParentMeanBudget`) and the transverse costs
  (`Euler.PacketParentTransverseCosts`) both use it.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.3.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Section 8.
-/

public section

noncomputable section

namespace Euler.PacketParentMeanCoercivity

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.PacketPiola Euler.PacketCofactor
  EulerMeanSolenoidal Euler.MeanVariationalInverse Euler.MeanSourceFixedInverse

private local instance : NormedAddCommGroup solenoidalSpace := inferInstance
private local instance : InnerProductSpace ℝ solenoidalSpace := inferInstance
private local instance : NormedAddCommGroup (solenoidalSpace →L[ℝ] L2) := inferInstance
private local instance : NormedSpace ℝ (solenoidalSpace →L[ℝ] L2) := inferInstance

/-- The Gram inverse envelope `(3C² + 1)²`. -/
@[expose] def gramInverseEnvelope (C : ℝ) : ℝ := (3*C^2+1)^2

/-- The envelope of the mean transport cost. -/
@[expose] def transportEnvelope (C C₁ : ℝ) : ℝ :=
  1+(2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)+gramInverseEnvelope C*C

/-- The coercivity inverse envelope `2 · transportEnvelope²`. -/
@[expose] def inverseEnvelope (C C₁ : ℝ) : ℝ := 2*(transportEnvelope C C₁)^2

/-- The transport envelope is nonnegative. -/
theorem transportEnvelope_nonneg (C C₁ : ℝ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) :
    0 ≤ transportEnvelope C C₁ := by unfold transportEnvelope gramInverseEnvelope; positivity

/-- The inverse envelope is nonnegative. -/
theorem inverseEnvelope_nonneg (C C₁ : ℝ) : 0 ≤ inverseEnvelope C C₁ := by cas

section

open Euler.ParameterWordGevrey

/-- The cost `inverseBlockCost` of the Gram inverse, with inverse bound `gramInverseEnvelope C`
and coefficient bound `3C²`, applied to the acceleration amplitude `accelerationBlockAmplitude`
with coefficient bounds `C`, `C₁`, forcing bound `1` and velocity bound `V`. -/
@[expose] def accelerationCost (q : ℕ) (R C C₁ V : ℝ) : ℝ :=
  inverseBlockCost (Fin 4) q (gramInverseEnvelope C) R (3*C^2)
    (accelerationBlockAmplitude (Fin 4) q R C C₁ 1 V)

/-- The acceleration cost is nonnegative. -/
theorem accelerationCost_nonneg (q : ℕ) (R C C₁ V : ℝ)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hV : 0 ≤ V) :
    0 ≤ accelerationCost q R C C₁ V := by
  have hi : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  have hb := sobolevCoefficientAmplitude_nonneg (ι := Fin 4) q R (3*C^2) hR (by positivity)
  have hs := sobolevInverseCost_nonneg (gramInverseEnvelope C) _ hi hb q
  have hd := accelerationBlockAmplitude_nonneg (ι := Fin 4) q R C C₁ 1 V hR hC hC₁ zero_le_one hV
  unfold accelerationCost inverseBlockCost
  positivity

end

variable (D : Euler.MeanPacketProvider.Data) (C C₁ : ℝ) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁)
  (hdet : ∀ t x, (operatorMatrix (D.F.field t x)).det = 1)
  (hF : ∀ t x, ‖D.F.field t x‖ ≤ C)
  (hF₁ : ∀ t x, ‖D.F₁.field t x‖ ≤ C₁)

include hdet hF in
/-- The inverse operator has norm at most `3C²`. -/
private theorem inverseOperator_norm : ‖D.opInv‖ ≤ 3*C^2 :=
  (operatorPath_norm_le D.T D.FInv).trans
    (coefficientInverse_norm_le D.F D.FInv hdet D.inverse_left C hF)

include hdet hF in
/-- The inverse of the frame lower bound is at most the Gram envelope. -/
theorem gramInverse_bound : D.frameLower⁻¹ ≤ gramInverseEnvelope C := by
  have hi := inverseOperator_norm D C hdet hF
  change (((‖D.opInv‖+1)^2)⁻¹)⁻¹ ≤ (3*C^2+1)^2
  rw [inv_inv]
  gcongr

include hC hC₁ hdet hF hF₁ in
/-- For `T ≤ 1` the mean transport cost is at most the transport envelope. -/
private theorem transport_bound (hT : D.T ≤ 1) :
    meanTransportCost D.T D.opInv D.opF D.opF₁ ≤ transportEnvelope C C₁ := by
  have hFop : ‖D.opF‖ ≤ C :=
    (operatorPath_norm_le D.T D.F.field).trans (coefficientPath_norm_le D.F C hC hF)
  have hF₁op : ‖D.opF₁‖ ≤ C₁ :=
    (operatorPath_norm_le D.T D.F₁.field).trans (coefficientPath_norm_le D.F₁ C₁ hC₁ hF₁)
  have hQ : ‖solenoidalFrame D.T D.opF‖ ≤ C :=
    (solenoidalFrame_norm_le D.T D.opF).trans hFop
  have hQ₁ : ‖solenoidalFrame D.T D.opF₁‖ ≤ C₁ :=
    (solenoidalFrame_norm_le D.T D.opF₁).trans hF₁op
  have hi := gramInverse_bound D C hdet hF
  have hc : 0 ≤ D.frameLower⁻¹ := inv_nonneg.mpr D.frameLower_pos.le
  have hT0 := D.T_pos.le
  have hi0 : 0 ≤ gramInverseEnvelope C := by unfold gramInverseEnvelope; positivity
  change 1+((2*(D.frameLower⁻¹)^2*‖solenoidalFrame D.T D.opF‖^2*‖solenoidalFrame D.T D.opF₁‖+
      D.frameLower⁻¹*‖solenoidalFrame D.T D.opF₁‖)*D.T+D.frameLower⁻¹*‖solenoidalFrame D.T D.opF‖) ≤
          _
  unfold transportEnvelope
  calc
    _ ≤ 1+((2*(gramInverseEnvelope C)^2*C^2*C₁+gramInverseEnvelope C*C₁)*1+
        gramInverseEnvelope C*C) := by gcongr
    _ = _ := by ring

include hC hC₁ hdet hF hF₁ in
/-- For `T ≤ 1` the inverse coercivity constant is at most the inverse envelope. -/
theorem sourceInverse_bound (hT : D.T ≤ 1) :
    (sourceFixedCoercivity D.T D.F D.F₁ D.opInv)⁻¹ ≤ inverseEnvelope C C₁ := by
  have ht := transport_bound D C C₁ hC hC₁ hdet hF hF₁ hT
  have hp := meanTransportCost_pos D.T D.T_pos.le D.opInv D.opF D.opF₁
  change ((meanTransportCost D.T D.opInv D.opF D.opF₁)⁻¹^2/2)⁻¹ ≤ _
  calc
    _ = 2*(meanTransportCost D.T D.opInv D.opF D.opF₁)^2 := by field_simp
    _ ≤ 2*(transportEnvelope C C₁)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ht 2) (by norm_num : (0 : ℝ) ≤ 2)

end Euler.PacketParentMeanCoercivity
