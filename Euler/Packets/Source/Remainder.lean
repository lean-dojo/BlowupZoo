/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Budgets.BoundTransfer

public import Euler.Packets.Source.ResidualEquation
import Euler.Packets.Source.ProfileBudgets
import Euler.Packets.Grades.Forcing.RemainderBounds
import Euler.Packets.Field.Bounds.GraphBounds
import Euler.Analysis.Fields.Tower.Physical.L2

/-!
# Primary remainder of the source packet

The source packet is `κ` times its primary plus a remainder of size `k⁻²`. The remainder has a
physical `C¹` bound, which gives the gradient error of the velocity used in (3.13).

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.2.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.1, 1.2 and 13.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set Euler.PacketProfileRecursion Euler.PacketTimeProfile Euler.ParameterWordGevrey
  Euler.PacketCoarseMajorant Euler.CylinderSobolevSpace Euler.CylinderCoordinates
  Euler.CylinderPhysicalTensor

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Euler.TransversePacketProvider.Data U} (hTime : M.T = D.T)
  (S : Euler.TransversePacketProvider.Solver P D)
  (A : Euler.TransversePacketProvider.Solution P D 0)

/-- At grade one the high source profile is the primary. -/
theorem sourceProfiles_one_high : (sourceProfiles M S A 1).high = A.vector := by
  rw [sourceProfiles, profiles_one]
  rfl

/-- At grade one the mean source profile vanishes. -/
theorem sourceProfiles_one_mean : (sourceProfiles M S A 1).mean = 0 := by
  rw [sourceProfiles, profiles_one]
  rfl

/-- The source velocity minus `κ` times the primary. -/
@[expose] def sourcePrimaryRemainder (N : ℕ) (κ : ℝ) : VectorField :=
  sourceVelocity M S A N κ - κ • A.vector

/-- The primary remainder as a field. -/
def sourcePrimaryRemainderField (N : ℕ) (hN : 1 ≤ N) (κ : ℝ) :
    Field P D.T (sourcePrimaryRemainder M S A N κ) :=
  ((ProfileRegularity.primaryRemainderField M.T_pos
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) hN (profiles_zero _ _)
    (sourceProfiles_one_mean M S A) κ).changeTime hTime).congr
      (fun _ _ _ ↦ by rw [sourceProfiles_one_high]; rfl)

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

/-- The primary remainder is of size `k⁻²`. -/
private theorem sourcePrimaryRemainder_bound (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k)
    (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ)) :
    (sourcePrimaryRemainderField M hTime S A N hN k⁻¹).WordBound
      6 (4*R) ((fixedVelocityGradeCost R K.H0 2+2)/k^2) 0 :=
  ((ProfileRegularity.primaryRemainder_bound M.T_pos
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i)
    (fun i _ hi ↦ sourceProfiles_budget M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth
      hprimary i hi) hR (profiles_zero _ _) (sourceProfiles_one_mean M S A) hN BC k hk
    hbase).changeTime hTime).of_raw_eq _ (fun _ _ _ ↦ by rw [sourceProfiles_one_high]; rfl)

/-- Physical bound on the derivative of the primary remainder along a map `Y`: `k` times it is
at most `8‖Φ⁻¹‖ C_S R (G₂ + 2)` times `‖DY‖`. -/
theorem sourcePrimaryRemainder_physical_fderiv (N : ℕ) (hN : 1 ≤ N)
    (k : ℝ) (hk : 4 ≤ k) (hbase : tailBase R K.H0 BC.termCost N ≤ k ^ (1 / 100 : ℝ))
    (t : Icc (0 : ℝ) D.T) (Y : ℝ^3 → ℝ^3) (x : ℝ^3)
    (hY : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ (fun y ↦ sourcePrimaryRemainder M S A N k⁻¹
      (t, (Y y, k*inner ℝ D.m₀ (Y y)))) x‖ ≤
      (8*‖coordinateEquiv.symm.toContinuousLinearMap‖*sobolevEmbeddingConstant P 3*
        R*(fixedVelocityGradeCost R K.H0 2+2)/k)*‖fderiv ℝ Y x‖ := by
  have hk0 : k ≠ 0 := by linarith
  have hc := fixedVelocityGradeCost_nonneg R K.H0 (zero_le_one.trans hR) 2
  have he := sobolevEmbeddingConstant_nonneg P 3
  have hb : 0 ≤ sobolevEmbeddingConstant P 3*
      ((fixedVelocityGradeCost R K.H0 2+2)/k^2)*(4*R) := by positivity
  have hf := frequencyFactor_le_linear k (by linarith) D.m₀
  rw [D.m₀_unit] at hf
  norm_num only at hf
  calc
    _ ≤ (frequencyFactor k D.m₀*(sobolevEmbeddingConstant P 3*
        ((fixedVelocityGradeCost R K.H0 2+2)/k^2)*(4*R)))*‖fderiv ℝ Y x‖ :=
      (sourcePrimaryRemainder_bound M hTime S A hR hS LM WM BC hRc hcost K α hα hgrowth hprimary
        N hN k hk hbase).raw_physical_fderiv_le (by norm_num) t k D.m₀ Y x hY
    _ ≤ ((‖coordinateEquiv.symm.toContinuousLinearMap‖*2*k)*(sobolevEmbeddingConstant P 3*
        ((fixedVelocityGradeCost R K.H0 2+2)/k^2)*(4*R)))*‖fderiv ℝ Y x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hb) (norm_nonneg _)
    _ = _ := by field_simp; ring

end Euler.PacketCylinderField
