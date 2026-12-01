/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer
import Euler.Packets.Cylinder.Field.Unique
import Euler.Packets.Tail.Exponential

import Euler.Packets.Coefficients.Operators.Normalization
public import Euler.Packets.Source.ResidualEquation
public import Euler.Transverse.Packets.Budgets.Normal

/-!
# Time derivative of the source packet

The time derivative of the normalized source packet has a word bound that depends on the source
and not on the truncation or the frequency. The time derivative of the inverse deformation
enters the formula.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.PacketCoarseMajorant
  Euler.ParameterWordGevrey Euler.PacketCoordinates Euler.PacketCorrectionCoefficients

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- The time derivative of the normalized source field. -/
def sourceNormalizedDerivativeField (N : ℕ) (k : ℝ) :=
  coordinateTimeField D (sourceVelocityField M hTime S A N k⁻¹)
    (sourceVelocityDerivativeField M hTime S A N k⁻¹) k

/-- `sourceNormalizedDerivativeField` is the time derivative of the normalized field. -/
theorem sourceNormalizedField_time (N : ℕ) (k : ℝ) :
    TimeDerivative D.T_pos.le (sourceNormalizedField M hTime S A N k)
      (sourceNormalizedDerivativeField M hTime S A N k) := by
  intro t
  change HasDerivWithinAt
    (Euler.VolterraConvolution.extendPath D.T D.T_pos.le
      (sourceNormalizedField M hTime S A N k).path) _ _ _
  rw [Field.path_eq_of_raw_eq (sourceNormalizedField M hTime S A N k)
    (coordinateField D (sourceVelocityField M hTime S A N k⁻¹) k) (fun _ _ _ ↦ rfl)]
  exact coordinateField_time D _ _ k (sourceVelocityField_time M hTime S A N k⁻¹) t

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
  (NB : Euler.TransversePacketJoin.NormalBudget D 6 R)

include hR hS WM hRc hcost hα hgrowth hprimary

/-- Word bound for the time derivative, uniform in the truncation and the frequency. -/
theorem sourceNormalizedDerivativeField_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (sourceNormalizedDerivativeField M hTime S A N k).WordBound 6 (4*R)
      (6*NB.blockAmplitude*(fixedVelocityGradeCost R K.H0 1+fixedVelocityGradeCost R K.H0 2+1))
      0 := by
  let G : ∀ i, i ≤ N → ProfileRegularity P M.T M.T_pos.le D.support (sourceProfiles M S A i) :=
    fun i _ ↦ sourceProfileWitness M hTime S A i
  have hG : ∀ i (hi : i ≤ N), 1 ≤ i → ProfileBudget (G i hi) K R i := fun i _ hi ↦
    sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary i hi
  have hzero : sourceProfiles M S A 0 = 0 := profiles_zero _ _
  have hk0 : 0 ≤ k := by linarith
  have hsmall : k⁻¹*tailBase R K.H0 BC.termCost N ≤ 1/2 := by
    simpa only [div_eq_mul_inv, mul_comm] using
      Euler.PacketTailBound.grade_ratio_le_half k (tailBase R K.H0 BC.termCost N) hk hbase
  have hv := (ProfileRegularity.velocity_bound M.T_pos G hG hR hzero hN
    BC.termCost BC.one_le_termCost k⁻¹ (inv_nonneg.mpr hk0) hsmall).changeTime hTime
  have ht := (ProfileRegularity.velocityDerivative_bound M.T_pos G hG hR hzero hN
    BC.termCost BC.one_le_termCost k⁻¹ (inv_nonneg.mpr hk0) hsmall).changeTime hTime
  have hKR : sobolevCoefficientRadius (Fin 4) NB.coefficientRadius ≤ 4*R :=
    NB.radius.trans (by linarith)
  have hlow1 := fixedVelocityGradeCost_nonneg R K.H0 (zero_le_one.trans hR) 1
  have hlow2 := fixedVelocityGradeCost_nonneg R K.H0 (zero_le_one.trans hR) 2
  have hT := tailBase_nonneg R K.H0 BC.termCost BC.termCost_nonneg N
  have ha := (inverseTimeCoefficient D).normalized_approximation_bound
    (sourceVelocityField M hTime S A N k⁻¹) NB.coefficientRadius NB.coefficientAmplitude
    NB.coefficient_bounds.1 NB.coefficient_bounds.2.1
    (fun n a ↦ (NB.coefficient_bounds.2.2 n a).2.1) hv (by linarith) hKR hk hT hbase hlow1 hlow2
  have hb := (inverseCoefficient D).normalized_approximation_bound
    (sourceVelocityDerivativeField M hTime S A N k⁻¹) NB.coefficientRadius NB.coefficientAmplitude
    NB.coefficient_bounds.1 NB.coefficient_bounds.2.1
    (fun n a ↦ (NB.coefficient_bounds.2.2 n a).1) ht (by linarith) hKR hk hT hbase hlow1 hlow2
  convert (ha.add hb).of_raw_eq (sourceNormalizedDerivativeField M hTime S A N k)
    (fun _ _ _ ↦ smul_add _ _ _) using 1
  dsimp [Euler.TransversePacketJoin.NormalBudget.blockAmplitude]
  ring

end Euler.PacketCylinderField
