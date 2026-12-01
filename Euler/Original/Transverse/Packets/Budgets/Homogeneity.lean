/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Original.Transverse.Strong.SolutionHomogeneity
public import Euler.Original.Transverse.Packets.Joined.Fields.Paths
public import Euler.Packets.Cylinder.Field.Algebra.Basic

/-!
# Homogeneity of the joined inverse

Admissible forcing is closed under scalar multiples, and the joined transverse inverse commutes
with them. One unit-amplitude radius budget therefore covers every recursive forcing amplitude,
including zero.

## Main definitions

* `Euler.TransversePacketProvider.Forcing.smul`: the scalar multiple of an admissible forcing.

## Main results

* `Euler.TransversePacketJoin.velocityPath_eq_smul`,
  `Euler.TransversePacketJoin.derivativePath_eq_smul`: the joined velocity and its time derivative
  scale with the forcing.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Sections 3.4 and 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4, 6.2, 7 and 9.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Forcing

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.PacketProfileRecursion Euler.PacketCylinderField Euler.CylinderAngleAverage

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} {raw raw' : VectorField}

/-- The forcing `a • f`, with the path `a • G.path` as its witness. -/
@[expose] def smul (G : Forcing P D raw) (a : ℝ) : Forcing P D (a • raw) where
  path := a • G.path
  path_orbit := by simpa only [map_smul] using G.path_orbit.const_smul a
  raw_eq := (Field.smul (⟨includePath P D.support D.support_measurable G.path,
    G.path_orbit,G.raw_eq⟩ : Field P D.T raw) a).raw_eq
  mean_zero t := by
    change average P (a • (G.path t : CylinderL2 P ℝ^3)) = 0
    rw [map_smul,G.mean_zero t,smul_zero]

/-- Forcing `a • f` gives the forward velocity path scaled by `a`. -/
theorem velocityPath_eq_smul (G : Forcing P D raw) (H : Forcing P D raw')
    (I J : InitialData P D) (a : ℝ) (h : H.path = a • G.path) (hi : J.value = a • I.value) :
    H.velocityPath J = a • G.velocityPath I := by
  change Euler.SourceCylinderEquation.velocity P D.support D.support_measurable D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower H.path J.value = _
  rw [h,hi]
  exact Euler.SourceCylinderEquation.velocity_smul P D.support D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower a G.path I.value

/-- Forcing `a • f` gives the forward derivative path scaled by `a`. -/
theorem derivativePath_eq_smul (G : Forcing P D raw) (H : Forcing P D raw')
    (I J : InitialData P D) (a : ℝ) (h : H.path = a • G.path) (hi : J.value = a • I.value) :
    H.derivativePath J = a • G.derivativePath I := by
  change Euler.SourceCylinderEquation.velocityDerivative P D.support
      D.support_measurable D.T D.T_pos.le
      D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower H.path J.value = _
  rw [h,hi]
  exact Euler.SourceCylinderEquation.velocityDerivative_smul P D.support
      D.support_measurable D.T D.T_pos.le
    D.frame D.frameDerivative D.frameLower D.frameLower_pos D.frame_lower a G.path I.value

end Euler.TransversePacketProvider.Forcing

namespace Euler.TransversePacketProvider.HistoryData

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.PacketProfileRecursion Euler.TimeLp

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (B : HistoryData D) {raw raw' : VectorField}
  (G : Forcing P D raw) (H : Forcing P D raw') (a : ℝ) (h : H.path = a • G.path)

include h

/-- Scaling the data by `a` scales the coordinate path by `a`. -/
private theorem coordinatePath_eq_smul : B.coordinatePath H = a • B.coordinatePath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.velocityPath P (pathLpOperator D.T D.T_pos.le (forcingPath H)) = _
  rw [hf, map_smul, map_smul]
  rfl

/-- Forcing `a • f` gives the history velocity path scaled by `a`. -/
theorem velocityPath_eq_smul : B.velocityPath H = a • B.velocityPath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.physicalVelocity P (forcingPath H) = _
  rw [hf,B.coefficients.physicalVelocity_smul P a (forcingPath G)]
  rfl

/-- Forcing `a • f` gives the history derivative path scaled by `a`. -/
theorem derivativePath_eq_smul : B.derivativePath H = a • B.derivativePath G := by
  have hf : forcingPath H = a • forcingPath G := by unfold forcingPath; rw [h,map_smul]
  change B.coefficients.physicalDerivative P (forcingPath H) = _
  rw [hf,B.coefficients.physicalDerivative_smul P a (forcingPath G)]
  rfl

end Euler.TransversePacketProvider.HistoryData


namespace Euler.TransversePacketJoin

open Set ContinuousLinearMap Euler.LpCylinderTranslation Euler.LpCylinderPaths
  Euler.PacketProfileRecursion Euler.TransversePacketProvider

variable {P : ℝ} [Fact (0 < P)]
  {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  {D : Data U} (τ : ℝ) (hτ : 0 < τ) (hτT : τ < D.T)
  (B : HistoryData (D.initial τ hτ hτT.le)) {raw raw' : VectorField}
  (G : Forcing P D raw) (H : Forcing P D raw') (a : ℝ) (h : H.path = a • G.path)

include h

omit [CompleteSpace U] in
/-- Scaling the data by `a` scales the history-interval forcing by `a`. -/
private theorem initial_forcing_eq_smul : (H.initial τ hτ hτT.le).path = a •
    (G.initial τ hτ hτT.le).path := by
  ext1 t
  simp only [Forcing.initial, h]
  rfl

omit [CompleteSpace U] in
/-- Scaling the data by `a` scales the forward-interval forcing by `a`. -/
private theorem tail_forcing_eq_smul :
    (H.tail τ hτ.le hτT).path = a • (G.tail τ hτ.le hτT).path := by
  ext1 t
  simp only [Forcing.tail, h]
  rfl

/-- Scaling the data by `a` scales the forward initial data by `a`. -/
theorem forwardInitial_eq_smul : (forwardInitial τ hτ hτT B H).value =
    a • (forwardInitial τ hτ hτT B G).value := by
  apply Subtype.ext
  change B.coordinatePath (H.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩ =
    a • B.coordinatePath (G.initial τ hτ hτT.le) ⟨τ,hτ.le,le_rfl⟩
  rw [B.coordinatePath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h),ContinuousMap.smul_apply]

/-- Scaling the data by `a` scales the history-interval velocity by `a`. -/
theorem pastVelocity_eq_smul : pastVelocity τ hτ hτT B H = a • pastVelocity τ hτ hτT B G :=
  B.velocityPath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h)

/-- Scaling the data by `a` scales the history-interval time derivative by `a`. -/
theorem pastDerivative_eq_smul : pastDerivative τ hτ hτT B H = a • pastDerivative τ hτ hτT B G := by
  have hd := B.derivativePath_eq_smul (G.initial τ hτ hτT.le) (H.initial τ hτ hτT.le) a
    (initial_forcing_eq_smul τ hτ hτT G H a h)
  -- Compare at each time without expanding the history path operators.
  apply ContinuousMap.ext
  intro t
  have ht := DFunLike.congr_fun hd t
  dsimp only [pastDerivative, ContinuousMap.smul_apply]
  convert! ht using 2

/-- Scaling the data by `a` scales the forward-interval velocity by `a`. -/
theorem futureVelocity_eq_smul : futureVelocity τ hτ hτT B H = a • futureVelocity τ hτ hτT B G := by
  unfold futureVelocity
  rw [(G.tail τ hτ.le hτT).velocityPath_eq_smul (H.tail τ hτ.le hτT)
    (forwardInitial τ hτ hτT B G) (forwardInitial τ hτ hτT B H) a
    (tail_forcing_eq_smul τ hτ hτT G H a h) (forwardInitial_eq_smul τ hτ hτT B G H a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

/-- Scaling the data by `a` scales the forward-interval time derivative by `a`. -/
theorem futureDerivative_eq_smul : futureDerivative τ hτ hτT B H = a •
    futureDerivative τ hτ hτT B G := by
  unfold futureDerivative
  rw [(G.tail τ hτ.le hτT).derivativePath_eq_smul (H.tail τ hτ.le hτT)
    (forwardInitial τ hτ hτT B G) (forwardInitial τ hτ hτT B H) a
    (tail_forcing_eq_smul τ hτ hτT G H a h) (forwardInitial_eq_smul τ hτ hτT B G H a h)]
  exact (includePath P D.support D.support_measurable).map_smul a _

/-- Forcing `a • f` gives the joined velocity path scaled by `a`. -/
theorem velocityPath_eq_smul : velocityPath τ hτ hτT B H = a • velocityPath τ hτ hτT B G := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [velocityPath_left τ hτ hτT B H th,velocityPath_left τ hτ hτT B G th,
      pastVelocity_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [velocityPath_right τ hτ hτT B H tr,velocityPath_right τ hτ hτT B G tr,
      futureVelocity_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]

/-- Forcing `a • f` gives the joined derivative path scaled by `a`. -/
theorem derivativePath_eq_smul : derivativePath τ hτ hτT B H = a • derivativePath τ hτ hτT B G := by
  apply ContinuousMap.ext
  intro t
  rw [ContinuousMap.smul_apply]
  by_cases ht : (t : ℝ) ≤ τ
  · let th : Icc (0 : ℝ) τ := ⟨t,t.property.1,ht⟩
    rw [derivativePath_left τ hτ hτT B H th,derivativePath_left τ hτ hτT B G th,
      pastDerivative_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]
  · let tr : Icc τ D.T := ⟨t,(not_le.mp ht).le,t.property.2⟩
    rw [derivativePath_right τ hτ hτT B H tr,derivativePath_right τ hτ hτT B G tr,
      futureDerivative_eq_smul τ hτ hτT B G H a h,ContinuousMap.smul_apply]

end Euler.TransversePacketJoin
