/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Packets.Cylinder.Field.Unique

public import Euler.Packets.Source.CorrectionData
public import Euler.Packets.Source.PressureAssembly
public import Euler.Packets.Field.Coordinate.Sobolev
public import Euler.Correction.AllOrder.Drift.Equation

/-!
# Residual identity of the source packet

The source packet satisfies the all-order approximation residual identity with its pressure
gradient. Its velocity, time derivative and residual are the fields built from the source
profiles, and its pressure is a lifted gradient by `sourcePressureWitness`, so the identity needs
no further approximation hypothesis.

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

open Set Euler.TransversePacketProvider Euler.PacketProfileRecursion Euler.PacketPointJets
  Euler.PacketPressure Euler.PacketCoordinates Euler.PacketCorrectionCoefficients
  Euler.AllOrderDriftCorrection

variable {P : ℝ} [Fact (0 < P)] (M : Euler.MeanPacketProvider.Data)
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : Data U} (hTime : M.T = D.T) (S : Solver P D) (A : Solution P D 0)

/-- The source velocity, the sum of the first `N + 1` assembled profiles. -/
@[expose] def sourceVelocity (N : ℕ) (κ : ℝ) : VectorField :=
  fieldSum (N+1) κ (assembledVelocity N (sourceProfiles M S A))

/-- The source pressure, the sum of the first `N + 1` assembled pressures. -/
@[expose] def sourcePressure (N : ℕ) (κ : ℝ) : ScalarField :=
  fieldSum (N+1) κ (assembledPressure N (sourceProfiles M S A))

/-- The source velocity as a field. -/
@[expose] def sourceVelocityField (N : ℕ) (κ : ℝ) : Field P D.T (sourceVelocity M S A N κ) :=
  (ProfileRegularity.velocityField M.T_pos
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) κ).changeTime hTime

/-- The time derivative of the source velocity. -/
@[expose] def sourceVelocityDerivative (N : ℕ) (κ : ℝ) : VectorField :=
  fieldSum (N+1) κ (ProfileRegularity.velocityTimeCoefficients (T := M.T) (N := N)
    (a := sourceProfiles M S A))

/-- The time derivative of the source velocity as a field. -/
@[expose] def sourceVelocityDerivativeField (N : ℕ) (κ : ℝ) :
    Field P D.T (sourceVelocityDerivative M S A N κ) :=
  (ProfileRegularity.velocityDerivativeField M.T_pos
    (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) κ).changeTime hTime

/-- `sourceVelocityDerivativeField` is the time derivative of the velocity field. -/
theorem sourceVelocityField_time (N : ℕ) (κ : ℝ) :
    TimeDerivative D.T_pos.le (sourceVelocityField M hTime S A N κ)
      (sourceVelocityDerivativeField M hTime S A N κ) :=
  Field.changeTime_derivative _ _ hTime M.T_pos.le D.T_pos.le
    (ProfileRegularity.velocityField_time M.T_pos
      (fun i (_ : i ≤ N) ↦ sourceProfileWitness M hTime S A i) κ)

/-- The normalized field has the tower of the coordinate field of the velocity. -/
theorem sourceNormalizedField_tower_eq (N : ℕ) (k : ℝ) :
    (sourceNormalizedField M hTime S A N k).toFieldTower =
      (coordinateField D (sourceVelocityField M hTime S A N k⁻¹) k).toFieldTower :=
  Field.toFieldTower_eq_of_path_eq _ _ (Field.path_eq_of_raw_eq _ _ (fun _ _ _ ↦ rfl))

/-- The pressure-gradient input of the normalized coordinate equation, with the factor `k²` of the
residual identity. -/
@[expose] def sourceCoordinatePressureField (N : ℕ) (k : ℝ) (hk : k ≠ 0) :
    Field P D.T (coordinatePressure D k (sourcePressure M S A N k⁻¹)) :=
  pressureField D k hk ((sourcePressureWitness M hTime S A k⁻¹ D.m₀ N k⁻¹).changeTime hTime)

/-- The normalized residual in coordinates. -/
def sourceCoordinateResidualField (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    Field P D.T (normalizedResidual D k (sourceVelocity M S A N k⁻¹) (sourcePressure M S A N k⁻¹))
      :=
  (sourceNormalizedResidualField M hTime S A Ag N hN k hk).congr (fun t x θ ↦ by
    change k • rawInverse D (t, (x, θ))
        (slicedMomentumResidual (Icc (0 : ℝ) D.T) k⁻¹
          (rawInverse D (t, (x, θ))) (D.strain (t, (x, θ))) (D.normalField (t, (x, θ)))
          (sourceVelocity M S A N k⁻¹) (sourcePressure M S A N k⁻¹) (t, (x, θ))) =
      k • rawInverse D (t, (x, θ))
        (slicedMomentumResidual (Icc (0 : ℝ) M.T) k⁻¹
          (rawInverse D (t, (x, θ))) (D.strain (t, (x, θ))) (D.normalField (t, (x, θ)))
          (sourceVelocity M S A N k⁻¹) (sourcePressure M S A N k⁻¹) (t, (x, θ)))
    rw [hTime])

/-- The source correction data are the coordinate data of the velocity, pressure and residual. -/
private theorem sourceCorrectionData_eq_coordinate (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) (hκ : |k⁻¹| ≤ 1) :
    sourceCorrectionData M hTime S A Ag N hN k hk =
      coordinateData D k hκ (sourceVelocityField M hTime S A N k⁻¹) (sourcePressure M S A N k⁻¹)
        (sourceCoordinateResidualField M hTime S A Ag N hN k hk) := by
  unfold sourceCorrectionData coordinateData correctionDataOfFields
  rw [sourceNormalizedField_tower_eq M hTime S A N k]
  rfl

/-- The finite pressure and every-order residual identity of the source packet, with no assumed
pressure field, approximation derivative or residual cancellation. -/
@[expose] def sourceApproximationResidual (Ag : SourceCoefficientAgreement M D)
    (N : ℕ) (hN : 1 ≤ N) (k : ℝ) (hk : 4 ≤ k) :
    ApproximationResidual P D.T_pos (sourceCorrectionData M hTime S A Ag N hN k hk) := by
  have hk0 : k ≠ 0 := by linarith
  have hκ : |k⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr (by linarith : 0 < k))]
    exact inv_le_one_of_one_le₀ (by linarith)
  let Pa := sourceCoordinatePressureField M hTime S A N k hk0
  exact
    { pressure := Pa.toFieldTower
      gradient := fun t ↦ pressureField_mem D k hk0 _ t
      equation := by
        intro q hq t ht
        rw [sourceCorrectionData_eq_coordinate M hTime S A Ag N hN k hk hκ]
        exact approximation_hasDerivAt D k hκ (sourceVelocityField M hTime S A N k⁻¹)
          (sourceVelocityDerivativeField M hTime S A N k⁻¹)
          (sourceVelocityField_time M hTime S A N k⁻¹) (sourcePressure M S A N k⁻¹)
          (sourceCoordinateResidualField M hTime S A Ag N hN k hk) Pa q hq t ht }

end Euler.PacketCylinderField
