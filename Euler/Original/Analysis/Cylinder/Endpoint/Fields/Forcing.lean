/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Original.Analysis.Cylinder.Endpoint.Fields.Data
public import Euler.Original.Transverse.Fixed.Endpoint.Forcing

/-!
# The endpoint inverse as affine data minus a forced inverse

The endpoint inverse is the affine lift minus the zero-endpoint inverse of the forcing
`2 Q_t (Y/T)`. These identities transfer the support, translation and same-radius estimates of the
forced inverse to the nonzero-terminal construction.

## Main definitions

* `endpointForcing`: the exact forcing of the affine endpoint correction

## Main results

* `endpointCorrection_eq_forced`: the endpoint correction is the forced solve of the endpoint
  forcing
* `endpointSlope_eq_const_sub`: the coordinate velocity is `Y/T` minus the forced velocity
* `endpointDisplacement_eq_affine_sub`: the displacement is `t Y/T` minus the forced displacement
* `endpointCoordinate_eq_const_sub`: equality in continuous time follows from the true displacement
  derivative, including the endpoint derivatives
* `endpointCoordinate_eq_forced`: the continuous coordinate is `Y/T` minus the forced velocity path
* `endpointAcceleration_eq_forced`: the acceleration is minus the forced acceleration

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.CylinderDirichlet.Coefficients

open Set ContinuousLinearMap InnerProductSpace Euler.LpCylinderTranslation Euler.TimeLp
  Euler.VolterraConvolution Euler.TerminalTimePrimitive Euler.InitialTimePrimitive
  Euler.FixedEndpointForcing

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (P : ℝ) [Fact (0 < P)] {T : ℝ} (D : Coefficients T U E)

/-- The exact forcing of the affine endpoint correction. -/
@[expose] def endpointForcing : CylinderL2 P U →L[ℝ] C(Icc (0 : ℝ) T,CylinderL2 P E) :=
  affineForcing T (D.frameDerivative P)

omit [CompleteSpace U] [CompleteSpace E] in
/-- The endpoint forcing is `2 Q_t (Y/T)`. -/
theorem endpointForcing_apply (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointForcing P Y t = (2 : ℝ) • D.frameDerivative P t (T⁻¹ • Y) := by rfl

/-- The endpoint correction is the forced solve of the endpoint forcing. -/
private theorem endpointCorrection_eq_forced (Y : CylinderL2 P U) :
    D.endpointCorrection P Y =
      D.coordinateSolver P (pathLp T D.time_pos.le (D.endpointForcing P Y)) :=
  correction_eq_forced T D.time_pos.le (D.frame P) (D.frameDerivative P) (D.frameSecond P)
    (D.hessian P) (D.frame_derivative P) (D.frame_second_derivative P) (D.frame_equation P)
    D.lower D.lower_pos (D.frame_lower P) D.potential D.potential_nonneg
    (D.hessian_upper P) D.small Y

/-- The coordinate velocity is `Y/T` minus the forced velocity. -/
private theorem endpointSlope_eq_const_sub (Y : CylinderL2 P U) :
    D.endpointSlope P Y = constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
      D.velocityLp P (pathLp T D.time_pos.le (D.endpointForcing P Y)) := by
  change constantFieldOperator T D.time_pos.le (T⁻¹ • Y)-
    (D.endpointCorrection P Y : TimeLp T (CylinderL2 P U)) = _
  rw [D.endpointCorrection_eq_forced P Y]
  rfl

/-- The displacement is `t Y/T` minus the forced displacement. -/
private theorem endpointDisplacement_eq_affine_sub (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointDisplacement P Y t = (t : ℝ) • (T⁻¹ • Y)-
      D.displacementPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t := by
  have hz : initialTrace T D.time_pos.le
      (D.velocityLp P (pathLp T D.time_pos.le (D.endpointForcing P Y))) = 0 :=
    (D.coordinateSolver P (pathLp T D.time_pos.le (D.endpointForcing P Y))).property
  change initialPrimitive T D.time_pos.le (D.endpointSlope P Y) t = _
  rw [D.endpointSlope_eq_const_sub P Y,map_sub,ContinuousMap.sub_apply,
    initialPrimitive_constantFieldOperator,initialPrimitive_eq_terminal_sub,
    hz,sub_zero]
  rfl

/-- Equality in continuous time follows from the true displacement
derivative, including the endpoint derivatives. -/
theorem endpointCoordinate_eq_const_sub (Y : CylinderL2 P U) (t : Icc (0 : ℝ) T) :
    D.endpointCoordinate P Y t = T⁻¹ • Y-
      D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t := by
  have hc : HasDerivWithinAt (fun s : ℝ ↦ s • (T⁻¹ • Y)) (T⁻¹ • Y)
      (Icc (0 : ℝ) T) t := by
    simpa only [id_eq,one_smul]
        using ((hasDerivAt_id (t : ℝ)).smul_const (T⁻¹ • Y)).hasDerivWithinAt
  have hh := hc.sub (D.displacement_hasDerivWithinAt P (D.endpointForcing P Y) t)
  have he : HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointDisplacement P Y))
      (T⁻¹ • Y-D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) t)
      (Icc (0 : ℝ) T) t := by
    apply hh.congr_of_mem _ t.property
    intro s hs
    simpa only [Pi.sub_apply,extendPath,projIcc_of_mem D.time_pos.le hs] using
      D.endpointDisplacement_eq_affine_sub P Y ⟨s,hs⟩
  exact ((D.endpointDisplacement_hasDerivWithinAt P Y t).derivWithin
    ((uniqueDiffOn_Icc D.time_pos) _ t.property)).symm.trans
      (he.derivWithin ((uniqueDiffOn_Icc D.time_pos) _ t.property))

/-- The continuous coordinate is `Y/T` minus the forced velocity path. -/
theorem endpointCoordinate_eq_forced (Y : CylinderL2 P U) :
    D.endpointCoordinate P Y = ContinuousMap.const (Icc (0 : ℝ) T) (T⁻¹ • Y)-
      D.velocityPath P (pathLp T D.time_pos.le (D.endpointForcing P Y)) := by
  apply ContinuousMap.ext
  intro t
  exact D.endpointCoordinate_eq_const_sub P Y t

/-- The acceleration is minus the forced acceleration. -/
theorem endpointAcceleration_eq_forced (Y : CylinderL2 P U) :
    D.endpointAcceleration P Y = -D.accelerationPath P (D.endpointForcing P Y) := by
  apply ContinuousMap.ext
  intro t
  have hh := (hasDerivWithinAt_const (t : ℝ) (Icc (0 : ℝ) T) (T⁻¹ • Y)).sub
    (D.velocity_hasDerivWithinAt P (D.endpointForcing P Y) t)
  have he : HasDerivWithinAt (extendPath T D.time_pos.le (D.endpointCoordinate P Y))
      (-D.accelerationPath P (D.endpointForcing P Y) t) (Icc (0 : ℝ) T) t := by
    apply (hh.congr_deriv (zero_sub _)).congr_of_mem _ t.property
    intro s hs
    simpa only [Pi.sub_apply,extendPath,projIcc_of_mem D.time_pos.le hs] using
      D.endpointCoordinate_eq_const_sub P Y ⟨s,hs⟩
  exact ((D.endpointCoordinate_hasDerivWithinAt P Y t).derivWithin
    ((uniqueDiffOn_Icc D.time_pos) _ t.property)).symm.trans
      (he.derivWithin ((uniqueDiffOn_Icc D.time_pos) _ t.property))

end Euler.CylinderDirichlet.Coefficients
