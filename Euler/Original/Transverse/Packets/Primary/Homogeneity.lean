/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Transverse.Packets.Primary.Fields.Paths
import Euler.Original.Transverse.Packets.Budgets.Homogeneity

/-!
# Homogeneity of the primary

The primary solution with compact terminal data is homogeneous in the terminal data.

## Main definitions

* `Euler.TransversePacketProvider.InitialData.smul`: scaling of initial data by a real number.

## Main results

* `Euler.TransversePacketPrimary.velocityPath_eq_smul`,
  `Euler.TransversePacketPrimary.derivativePath_eq_smul`: scaling the data scales the velocity
  and its time derivative.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.InitialData

open Euler.LpCylinderTranslation Euler.CylinderAngleAverage

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {D : Data U}

/-- Scale initial data by a real number. -/
@[expose] def smul (Y : InitialData P D) (a : ℝ) : InitialData P D where
  value := a • Y.value
  orbit := by simpa only [Submodule.coe_smul_of_tower,map_smul] using Y.orbit.const_smul a
  mean_zero := by
    change average P (a • (Y.value : CylinderL2 P U)) = 0
    rw [map_smul,Y.mean_zero,smul_zero]

end Euler.TransversePacketProvider.InitialData

namespace Euler.TransversePacketPrimary

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) (Y Z : InitialData P D)
  (a : ℝ) (h : Z.value = a • Y.value)

include h

/-- Scaling the data by `a` scales the forward initial data by `a`. -/
private theorem forwardInitial_eq_smul : (forwardInitial τ hτ hτT B Z).value =
    a • (forwardInitial τ hτ hτT B Y).value := by
  apply Subtype.ext
  change B.coefficients.endpointCoordinate P (Z.value : CylinderL2 P U) ⟨τ,hτ.le,le_rfl⟩ =
    a • B.coefficients.endpointCoordinate P (Y.value : CylinderL2 P U) ⟨τ,hτ.le,le_rfl⟩
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul,ContinuousMap.smul_apply]

/-- Scaling the data by `a` scales the history-interval velocity by `a`. -/
private theorem pastVelocity_eq_smul :
    pastVelocity τ hτ hτT B Z = a • pastVelocity τ hτ hτT B Y := by
  change B.coefficients.endpointVelocity P (Z.value : CylinderL2 P U) =
    a • B.coefficients.endpointVelocity P (Y.value : CylinderL2 P U)
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul]

/-- Scaling the data by `a` scales the history-interval time derivative by `a`. -/
private theorem pastDerivative_eq_smul :
    pastDerivative τ hτ hτT B Z = a • pastDerivative τ hτ hτT B Y := by
  dsimp only [pastDerivative, Euler.TransversePacketEndpoint.derivativePath, endpointData]
  have he : (Z.value : CylinderL2 P U) = a • (Y.value : CylinderL2 P U) := congrArg Subtype.val h
  rw [he,map_smul]
  congr 1

/-- Scaling the data by `a` scales the forward-interval velocity by `a`. -/
private theorem futureVelocity_eq_smul :
    futureVelocity τ hτ hτT B Z = a • futureVelocity τ hτ hτT B Y := by
  unfold futureVelocity
  rw [(zeroForcing (D.tail τ hτ.le hτT)).velocityPath_eq_smul
    (zeroForcing (D.tail τ hτ.le hτT))
    (forwardInitial τ hτ hτT B Y) (forwardInitial τ hτ hτT B Z) a
    (by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change (0 : CylinderL2 P ℝ^3) = a • 0
      exact (smul_zero a).symm) (forwardInitial_eq_smul τ hτ hτT B Y Z a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

/-- Scaling the data by `a` scales the forward-interval time derivative by `a`. -/
private theorem futureDerivative_eq_smul : futureDerivative τ hτ hτT B Z = a •
    futureDerivative τ hτ hτT B Y := by
  unfold futureDerivative
  rw [(zeroForcing (D.tail τ hτ.le hτT)).derivativePath_eq_smul
    (zeroForcing (D.tail τ hτ.le hτT))
    (forwardInitial τ hτ hτT B Y) (forwardInitial τ hτ hτT B Z) a
    (by
      apply ContinuousMap.ext
      intro t
      apply Subtype.ext
      change (0 : CylinderL2 P ℝ^3) = a • 0
      exact (smul_zero a).symm) (forwardInitial_eq_smul τ hτ hτT B Y Z a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

/-- Scaling the data by `a` scales the velocity path by `a`. -/
theorem velocityPath_eq_smul : velocityPath τ hτ hτT B Z = a • velocityPath τ hτ hτT B Y := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [velocityPath_left τ hτ hτT B Z th,velocityPath_left τ hτ hτT B Y th,
      pastVelocity_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [velocityPath_right τ hτ hτT B Z tr,velocityPath_right τ hτ hτT B Y tr,
      futureVelocity_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]

/-- Scaling the data by `a` scales the time-derivative path by `a`. -/
theorem derivativePath_eq_smul : derivativePath τ hτ hτT B Z = a • derivativePath τ hτ hτT B Y := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [derivativePath_left τ hτ hτT B Z th,derivativePath_left τ hτ hτT B Y th,
      pastDerivative_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [derivativePath_right τ hτ hτT B Z tr,derivativePath_right τ hτ hτT B Y tr,
      futureDerivative_eq_smul τ hτ hτT B Y Z a h,ContinuousMap.smul_apply]

end Euler.TransversePacketPrimary
