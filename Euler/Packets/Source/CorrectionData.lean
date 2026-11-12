/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Cylinder.Parity.Basic

public import Euler.Packets.Source.PacketBounds
public import Euler.Packets.Correction.SourceData
public import Euler.Packets.Correction.Constants
import Euler.Packets.Field.Geometry.ParityAlgebra
import Euler.Packets.Correction.Coefficient.Parity
public import Euler.Correction.Assembly.Parity

/-!
# Correction data of the source packet

At frequency `k` the source packet gives the data of the correction equation (3.51) of §3.6: the
packet field rescaled by `k` and the residual multiplied by the inverse source coefficients. The
source packet bounds give their word estimates; the residual is of size `exp(-(7/10) X log k)`.
For even coefficients, a parity preserving solver and a primary with the joint parity, both fields
are odd, which is what the drift correction and the pressure construction need.

## Main definitions

* `sourceNormalizedField`: the source packet field at frequency `k`, rescaled by `k`.
* `sourceNormalizedResidualField`: the normalized residual of the source packet.
* `sourceCorrectionData`: the all-order correction data of the source packet.

## Main results

* `sourceNormalizedField_bound`, `sourceNormalizedField_normal_bound`: word bounds for the
  normalized field and its normal component.
* `sourceNormalizedResidualField_bound`: the normalized residual is of size
  `exp(-(7/10) X log k)`.
* `parityData_sourceCorrectionData`: the parities of the correction data.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.6.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.5 and 10.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Finset Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.ParameterWordGevrey
  Euler.PacketCoarseMajorant Euler.PacketCorrectionConstants Euler.CylinderFieldReflection

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The source packet field at frequency `k`, rescaled by `k`. -/
@[expose] def sourceNormalizedField (N : ℕ) (k : ℝ) :=
  ((sourcePacketPullbackField M hTime S A N k⁻¹).smul k).changeTime hTime

/-- The normalized residual field of the source packet. -/
@[expose] def sourceNormalizedResidualField (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :=
  (((sourceCoefficientData M S hTime).inverse.multiply
    (sourceResidualField M hTime S A Ag N hN k⁻¹ (inv_ne_zero (by linarith)))).smul k).changeTime
      hTime

/-- The all-order correction data of the source packet at frequency `k`. -/
@[expose] def sourceCorrectionData (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) : Euler.AllOrderCorrectionData.Data P D.T :=
  Euler.PacketCorrectionCoefficients.correctionDataOfFields D P k⁻¹
    (by rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
        exact inv_le_one_of_one_le₀ (by linarith))
    (sourceNormalizedField M hTime S A N k)
    (sourceNormalizedResidualField M hTime S A Ag N hN k hk)

section Bounds

variable {g : C(Icc (0 : ℝ) D.T, ℝ)} {hg : ∀ t, 0 < g t} {R : ℝ} (hR : 1 ≤ R)
  (hS : S.GradeBudget g hg R)
  (LM : Euler.MeanPacketProvider.Budget M 6 R)
  (WM : Euler.MeanPacketProvider.Budget.GradeGuards LM)
  (BC : CoefficientBudget (sourceCoefficientData M S hTime))
  (hRc : sobolevCoefficientRadius (Fin 4) BC.Rc ≤ R) (hcost : BC.termCost ≤ R)
  (K : Scales (Icc (0 : ℝ) M.T)) (α : ℝ) (hα : 0 < α)
  (hgrowth : timeProfileChange K.growth hTime = α • g)
  {H : ProfileRegularity P M.T M.T_pos.le D.support
    (primaryProfile (sourceOperators M S) A.vector A.scalar)}
  (hprimary : ProfileBudget H K R 1)

include hR hS WM hRc hcost hα hgrowth hprimary

/-- Word bound for the normalized field. -/
theorem sourceNormalizedField_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (sourceNormalizedField M hTime S A N k).WordBound 6 (4*R)
      (velocity R K.H0 BC.multiplierCost) 0 :=
  (sourcePacket_normalized_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary
    N hN k hk hbase).changeTime hTime

/-- The normal component of the normalized field is of size `1/k`. -/
theorem sourceNormalizedField_normal_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    ((sourceNormalizedField M hTime S A N k).map (normalComponentMap D.m₀)).WordBound 6 (4*R)
      (normal R K.H0 BC.multiplierCost/k) 0 :=
  ((sourcePacket_normal_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary
    N hN k hk hbase).changeTime hTime).of_raw_eq _ (fun _ _ _ ↦ rfl)

/-- The normalized residual is of size `exp(-(7/10) X log k)`. -/
theorem sourceNormalizedResidualField_bound (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k X : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (hcoef : BC.multiplierCost ≤ k ^ (1 / 100 : ℝ)) (hX : 6 ≤ X) (hNX : X - 1 ≤ (N : ℝ)) :
    (sourceNormalizedResidualField M hTime S A Ag N hN k hk).WordBound
      6 (4*R) (Real.exp (-(7/10)*X*Real.log k)) 0 :=
  (sourceResidual_normalized_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary
    Ag N hN k X hk hbase hcoef hX hNX).changeTime hTime

end Bounds

section Parity

variable (eM : Euler.MeanPacketProvider.EvenData M)
  (hF : ∀ t x, D.F.field t (-x) = D.F.field t x) (hDM : ∀ t x, D.M.field t (-x) = D.M.field t x)
  (hS : S.PreservesParity) (hA : A.JointParity)

include eM hF hDM hS hA

/-- The source packet field is reflection odd. -/
private theorem sourcePacketPullbackField_odd (N : ℕ) (κ : ℝ) :
    (sourcePacketPullbackField M hTime S A N κ).ReflectionOdd :=
  Field.reflectionOdd_of_raw _ ((ProfileParity.velocity_odd (fun i _ ↦
    sourceProfiles_parity M hTime S A eM hF hDM hS hA i) κ).matrix_apply _
      (coefficientEven_sourceOperators M S hF hDM).inverse)

/-- The normalized source packet field is reflection odd. -/
private theorem sourceNormalizedField_odd (N : ℕ) (k : ℝ) :
    (sourceNormalizedField M hTime S A N k).ReflectionOdd :=
  ((sourcePacketPullbackField_odd M hTime S A eM hF hDM hS hA N k⁻¹).smul k).changeTime hTime

/-- The residual field of the source packet is reflection odd. -/
private theorem sourceResidualField_odd (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) (hκ : κ ≠ 0) :
    (sourceResidualField M hTime S A Ag N hN κ hκ).ReflectionOdd := fun t ↦
  (sourceTailSumField M hTime S A N κ).reflection_neg_of_raw_odd t
    (ProfileRegularity.residualTail_odd M.T_pos (fun i _ ↦ sourceProfileWitness M hTime S A i)
      (fun i _ ↦ sourceProfiles_parity M hTime S A eM hF hDM hS hA i)
      (sourceCoefficientData M S hTime) (coefficientEven_sourceOperators M S hF hDM)
          (profiles_zero _ _) κ t)

/-- The normalized residual field of the source packet is reflection odd. -/
private theorem sourceNormalizedResidualField_odd (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    (sourceNormalizedResidualField M hTime S A Ag N hN k hk).ReflectionOdd :=
  (((sourceResidualField_odd M hTime S A eM hF hDM hS hA Ag N hN k⁻¹
    (inv_ne_zero (by linarith))).multiply (sourceCoefficientData M S hTime).inverse
      (coefficientEven_sourceOperators M S hF hDM).inverse).smul k).changeTime hTime

/-- The source correction data have the parities used by the drift correction. -/
theorem parityData_sourceCorrectionData (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    Euler.CorrectionAssembly.ParityData P (sourceCorrectionData M hTime S A Ag N hN k hk) where
  metric := Euler.PacketCorrectionCoefficients.metricTower_even D hF P
  linear := Euler.PacketCorrectionCoefficients.linearTower_even D hF hDM P
  quadratic := Euler.PacketCorrectionCoefficients.quadraticTower_odd D hF P k⁻¹
  approximation t := by
    change -reflection P ((sourceNormalizedField M hTime S A N k).path t) = _
    rw [sourceNormalizedField_odd M hTime S A eM hF hDM hS hA N k t, neg_neg]
    rfl
  residual t := by
    change -reflection P ((sourceNormalizedResidualField M hTime S A Ag N hN k hk).path t) = _
    rw [sourceNormalizedResidualField_odd M hTime S A eM hF hDM hS hA Ag N hN k hk t, neg_neg]
    rfl

end Parity

end Euler.PacketCylinderField
