/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

import Euler.Analysis.Gevrey.OperatorGevreyCalculus
import Euler.Analysis.Smooth.Paths.Coefficient.Basic

public import Euler.Transverse.Packets.Data.Basic
import Euler.Analysis.Calculus.DeformationTimeInverse
public import Euler.Transverse.Source.Potential.Time.Path

/-!
# Time identities from the deformation data

`F_t = MF` gives `(F⁻¹)_t = −F⁻¹M` and `m_t = −Mᵀm`, together with their translated
forms and derivative bounds. The identity `m_t = −Mᵀm` is the one used in §3.4 to obtain
`m · A_t = m · MA`.

## Main definitions

* `Data.inverseDerivative`: the time derivative `−F⁻¹M` of the inverse deformation.
* `Data.normalDerivative`: the time derivative `−Mᵀm` of the moving normal.
* `Data.potentialDerivative`: the time derivative of the vector-potential multiplier.

## Main results

* `Data.inverse_hasDerivWithinAt`, `Data.normal_hasDerivWithinAt`,
  `Data.potential_hasDerivWithinAt`: the three time derivatives.
* `Data.inverseDerivative_bound`, `Data.normalDerivative_bound`: their factorial bounds.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.4.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 6.2 and 7.
-/

public section

noncomputable section

namespace Euler.TransversePacketProvider.Data

open Set ContinuousLinearMap Euler.MeanCoefficients Euler.TransverseBoundedFrame
  Euler.BoundedFieldCalculus Euler.OperatorGevreyCalculus Euler.Gevrey
  Euler.SourcePotentialCoefficient Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (D : Data U)

/-- The canonical normed additive group of deformation operators on ℝ³. -/
public local instance deformationOperatorNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
/-- The canonical real normed space of deformation operators on ℝ³. -/
public local instance deformationOperatorNormedSpace :
    NormedSpace ℝ (ℝ^3 →L[ℝ] ℝ^3) := inferInstance
attribute [local instance] Euler.SourcePotentialCoefficient.potentialFieldNormedAddCommGroup
attribute [local instance] Euler.SourcePotentialCoefficient.potentialFieldNormedSpace
attribute [local instance] Euler.SourcePotentialCoefficient.potentialPathNormedAddCommGroup
attribute [local instance] Euler.SourcePotentialCoefficient.potentialPathNormedSpace
/-- The canonical normed additive group of bounded vector fields on ℝ³. -/
public local instance normalVectorFieldNormedAddCommGroup :
    NormedAddCommGroup (ℝ^3 →ᵇ ℝ^3) := inferInstance
/-- The canonical real normed space of bounded vector fields on ℝ³. -/
public local instance normalVectorFieldNormedSpace :
    NormedSpace ℝ (ℝ^3 →ᵇ ℝ^3) := inferInstance
/-- The canonical normed additive group of compact paths of bounded vector fields. -/
public local instance normalVectorPathNormedAddCommGroup :
    NormedAddCommGroup C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3) := inferInstance
/-- The canonical real normed space of compact paths of bounded vector fields. -/
public local instance normalVectorPathNormedSpace :
    NormedSpace ℝ C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3) := inferInstance

/-- The time derivative `(F⁻¹)_t = −F⁻¹M` of the inverse deformation. -/
@[expose] def inverseDerivative : C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3 →L[ℝ] ℝ^3) :=
  -pathCompositionMap D.FInv.field D.M.field

/-- The time derivative of the moving normal `m = F⁻ᵀm₀`, obtained by applying `normalMap m₀` to
`inverseDerivative`. -/
@[expose] def normalDerivative : C(Icc (0 : ℝ) D.T,ℝ^3 →ᵇ ℝ^3) :=
  SmoothTimeField.mapPath (E := ℝ^3) (normalMap D.m₀) D.inverseDerivative

/-- The inverse derivative is `−F⁻¹M`. -/
@[simp] theorem inverseDerivative_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    D.inverseDerivative t x = -((D.FInv.field t x).comp (D.M.field t x)) := by rfl

/-- The normal derivative is `−Mᵀm`. -/
@[simp] theorem normalDerivative_apply (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    D.normalDerivative t x = -((D.M.field t x).adjoint (D.normal.field t x)) := by
  change (-((D.FInv.field t x).comp (D.M.field t x))).adjoint D.m₀ =
    -((D.M.field t x).adjoint ((D.FInv.field t x).adjoint D.m₀))
  simp only [map_neg, adjoint_comp, neg_apply, comp_apply]

/-- The inverse deformation has time derivative `−F⁻¹M`. Its differentiability is not assumed;
it follows from the inverse identities and `F_t = MF`. -/
theorem inverse_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun r ↦ extendPath D.T D.T_pos.le D.FInv.field r x)
      (extendPath (Y := PotentialField) D.T D.T_pos.le D.inverseDerivative t x)
      (Icc (0 : ℝ) D.T) t := by
  have hFG (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) D.T) :
      (extendPath D.T D.T_pos.le D.F.field r x).comp
        (extendPath D.T D.T_pos.le D.FInv.field r x) = ContinuousLinearMap.id ℝ ℝ^3 := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.inverse_right (projIcc 0 D.T D.T_pos.le r) x v
  have hGF (r : ℝ) (_hr : r ∈ Icc (0 : ℝ) D.T) :
      (extendPath D.T D.T_pos.le D.FInv.field r x).comp
        (extendPath D.T D.T_pos.le D.F.field r x) = ContinuousLinearMap.id ℝ ℝ^3 := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.inverse_left (projIcc 0 D.T D.T_pos.le r) x v
  have hF₁ : extendPath D.T D.T_pos.le D.F₁.field t x =
      (extendPath D.T D.T_pos.le D.M.field t x).comp
        (extendPath D.T D.T_pos.le D.F.field t x) := by
    apply ContinuousLinearMap.ext
    intro v
    exact D.strain_equation (projIcc 0 D.T D.T_pos.le t) x v
  have hF := D.frame_time t ht x
  rw [hF₁] at hF
  exact Euler.DeformationTime.inverse_strain_hasDerivWithinAt (Icc (0 : ℝ) D.T) t ht
    (fun r ↦ extendPath D.T D.T_pos.le D.F.field r x)
    (fun r ↦ extendPath D.T D.T_pos.le D.FInv.field r x)
    (extendPath D.T D.T_pos.le D.M.field t x) hFG hGF hF

/-- The extended normal path has the normal derivative as its time derivative. -/
theorem normal_hasDerivWithinAt (t : ℝ) (ht : t ∈ Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun r ↦ extendPath D.T D.T_pos.le D.normal.field r x)
      (extendPath D.T D.T_pos.le D.normalDerivative t x) (Icc (0 : ℝ) D.T) t := by
  exact (normalMap D.m₀).hasFDerivAt.comp_hasDerivWithinAt t
    (D.inverse_hasDerivWithinAt t ht x)

/-- Translation commutes with the formula for the inverse derivative. -/
private theorem inverseDerivative_translation :
    translateCoefficientPath D.inverseDerivative = fun a ↦
      -pathCompositionMap (translateCoefficientPath D.FInv.field a)
        (translateCoefficientPath D.M.field a) := by rfl

/-- Translation commutes with the formula for the normal derivative. -/
private theorem normalDerivative_translation :
    translateCoefficientPath D.normalDerivative = fun a ↦
      SmoothTimeField.mapPath (E := ℝ^3) (normalMap D.m₀)
        (translateCoefficientPath D.inverseDerivative a) := by rfl

/-- The spatial translation orbit of the derivative of the inverse deformation is smooth. -/
theorem inverseDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.inverseDerivative) := by
  rw [D.inverseDerivative_translation]
  exact (pathComposition_contDiff _ _ D.FInv.translation_contDiff D.M.translation_contDiff).neg

/-- The spatial translation orbit of the derivative of the normal is smooth. -/
theorem normalDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.normalDerivative) := by
  rw [D.normalDerivative_translation]
  exact (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) D.T) (normalMap D.m₀)).contDiff.comp
    D.inverseDerivative_orbit

/-- Applying `normalMap m₀` along a path is an operator of norm at most one. -/
private theorem normalPathMap_norm :
    ‖SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) D.T) (normalMap D.m₀)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).mpr
  intro x
  change ‖normalMap D.m₀ (A t x)‖ ≤ ‖A‖
  calc
    _ ≤ ‖normalMap D.m₀‖ * ‖A t x‖ := (normalMap D.m₀).le_opNorm _
    _ ≤ 1 * ‖A t x‖ := mul_le_mul_of_nonneg_right (norm_normalMap_le D.m₀ D.m₀_unit) (norm_nonneg _)
    _ ≤ ‖A‖ := by simpa only [one_mul] using ((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)

/-- Factorial derivative bounds for the inverse derivative, from bounds on `F⁻¹` and `M`. -/
theorem inverseDerivative_bound (R CI CM : ℝ) (hR : 0 ≤ R) (hCI : 0 ≤ CI) (hCM : 0 ≤ CM)
    (hI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
      CI * majorant R 0 n)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ CM * majorant R 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath D.inverseDerivative) a‖ ≤ (3 * CI * CM) *
      majorant R 0 n := by
  rw [D.inverseDerivative_translation]
  exact neg_bound _ R (3*CI*CM) 0
    (pathComposition_bound _ _ D.FInv.translation_contDiff D.M.translation_contDiff
      R CI CM hR hCI hCM 0 0 hI hM) n a

/-- Factorial derivative bounds for the normal derivative, from bounds on `F⁻¹` and `M`. -/
theorem normalDerivative_bound (R CI CM : ℝ) (hR : 0 ≤ R) (hCI : 0 ≤ CI) (hCM : 0 ≤ CM)
    (hI : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.FInv.field) a‖ ≤
      CI * majorant R 0 n)
    (hM : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath D.M.field) a‖ ≤ CM * majorant R 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath D.normalDerivative) a‖ ≤ (3 * CI * CM) *
      majorant R 0 n := by
  rw [D.normalDerivative_translation]
  exact contraction_bound
      (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) D.T) (normalMap D.m₀))
    D.normalPathMap_norm _ D.inverseDerivative_orbit R (3*CI*CM) hR (by positivity) 0
    (D.inverseDerivative_bound R CI CM hR hCI hCM hI hM) n a

/-- The time derivative of the vector-potential multiplier path. -/
@[expose] def potentialDerivative : C(Icc (0 : ℝ) D.T,PotentialField) :=
  potentialTimePath D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower

/-- The spatial translation orbit of the derivative of the potential coefficient is smooth. -/
theorem potentialDerivative_orbit : ContDiff ℝ ∞ (translateCoefficientPath D.potentialDerivative) :=
  potentialTimePath_orbit D.normal D.normalDerivative D.normalLower D.normalLower_pos D.normal_lower
    D.normalDerivative_orbit

/-- The vector-potential multiplier path has time derivative `potentialDerivative`. -/
theorem potential_hasDerivWithinAt (t : Icc (0 : ℝ) D.T) (x : ℝ^3) :
    HasDerivWithinAt (fun r ↦ extendPath (Y := PotentialField) D.T D.T_pos.le
      (potentialCoefficient D.normal D.normalLower D.normalLower_pos D.normal_lower) r x)
      (D.potentialDerivative t x) (Icc (0 : ℝ) D.T) t := by
  convert potentialTimePath_hasDerivWithinAt D.T D.T_pos.le D.normal D.normalDerivative
    D.normalLower D.normalLower_pos D.normal_lower D.normal_hasDerivWithinAt t x using 1
  dsimp only [potentialDerivative]

end Euler.TransversePacketProvider.Data
