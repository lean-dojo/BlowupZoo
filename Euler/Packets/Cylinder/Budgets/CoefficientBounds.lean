/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Coefficients.Basic
public import Euler.Packets.Cylinder.Field.Algebra.Advection

/-!
# Coefficient bounds for the advection terms

The normal component map and the adjoint have norm at most one, so the coefficient paths built
from them keep the derivative bounds of the normal and of the inverse frame.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCylinderField

open Set ContinuousLinearMap InnerProductSpace Euler.MeanCoefficients Euler.CylinderScalarPrimitive
  Euler.PacketPointJets Euler.PacketProfileRecursion Euler.Gevrey
open scoped ContDiff BoundedContinuousFunction

/-- A linear map of norm at most one does not increase iterated derivatives. -/
private theorem mapped_derivative_le
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (f : ℝ^3 → E) (hf : ContDiff ℝ ∞ f)
    (n : ℕ) (a : ℝ^3) : ‖iteratedFDeriv ℝ n (L ∘ f) a‖ ≤ ‖iteratedFDeriv ℝ n f a‖ := by
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := ℝ^3)
    L (hf.contDiffAt (x := a)) (n := n) (by simp)
  exact h.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ n f a)))

/-- The normal component map has norm at most one. -/
theorem normalComponentMap_norm : ‖normalComponentMap‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro m
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg m)
  intro v
  rw [normalComponentMap_apply, scalarEmbed, toSpanSingleton_apply, norm_smul, unitVector_norm,
      mul_one]
  exact norm_inner_le_norm m v

/-- Mapping a coefficient path through `L` is bounded by `‖L‖`. -/
private theorem mapPath_norm_le
    {K E F : Type*} [TopologicalSpace K] [CompactSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) : ‖SmoothTimeField.mapPath (E := ℝ^3) (K := K) L‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro A
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg L) (norm_nonneg A))).mpr
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg A))).mpr
  intro x
  exact L.le_opNorm_of_le (((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t))

namespace Coefficient

variable {T : ℝ} {raw : VectorField} (N : Coefficient T raw)

/-- The coefficient path of `v ↦ ⟨m, v⟩` for a normal coefficient `N` with values `m = raw z`. -/
@[expose] def normalMatrix : Coefficient T (fun z ↦ normalComponentMap (raw z)) where
  path := normalComponentPath N.path
  orbit := normalComponentPath_orbit N.path N.orbit
  raw_eq t x θ := by rw [N.raw_eq]; rfl

/-- The normal matrix keeps the derivative bounds of the normal. -/
theorem normalMatrix_bound (Rc C : ℝ)
    (hN : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath N.path) a‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath N.normalMatrix.path) a‖ ≤ C*majorant Rc 0 n := by
  have he : translateCoefficientPath N.normalMatrix.path =
      (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) T) normalComponentMap) ∘
          translateCoefficientPath N.path := by rfl
  rw [he]
  exact (mapped_derivative_le
      (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) T) normalComponentMap)
    ((mapPath_norm_le normalComponentMap).trans normalComponentMap_norm)
    _ N.orbit n a).trans (hN n a)

end Coefficient

namespace Coefficient

variable {T : ℝ} {raw : Domain → ℝ^3 →L[ℝ] ℝ^3} (K : Coefficient T raw)

/-- The adjoint keeps the derivative bounds of a coefficient. -/
theorem adjoint_bound (Rc C : ℝ)
    (hK : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath K.path) a‖ ≤ C * majorant Rc 0 n)
    (n : ℕ) (a : ℝ^3) :
    ‖iteratedFDeriv ℝ n (translateCoefficientPath K.adjoint.path) a‖ ≤ C*majorant Rc 0 n := by
  let A : (ℝ^3 →L[ℝ] ℝ^3) →L[ℝ] (ℝ^3 →L[ℝ] ℝ^3) :=
    Euler.TransverseGramInverse.realAdjoint
  have hA : ‖A‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro v
    change ‖v.adjoint‖ ≤ 1*‖v‖
    rw [LinearIsometryEquiv.norm_map, one_mul]
  have he : translateCoefficientPath K.adjoint.path =
      (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) T) A) ∘
          translateCoefficientPath K.path := by
    funext b
    apply ContinuousMap.ext
    intro t
    apply BoundedContinuousFunction.ext
    intro x
    rfl
  rw [he]
  have hm := mapped_derivative_le
    (SmoothTimeField.mapPath (E := ℝ^3) (K := Icc (0 : ℝ) T) A)
    ((mapPath_norm_le A).trans hA)
    (translateCoefficientPath K.path) K.orbit n a
  exact hm.trans (hK n a)

end Coefficient
end Euler.PacketCylinderField
