/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Analysis.Cylinder.Cover.Bounded
import Euler.Analysis.Cylinder.Cover.Tensor
public import Euler.Analysis.Bounded.TensorCoordinates
public import Euler.Analysis.Fields.Tower.PointwiseGevrey
public import Euler.Analysis.Smooth.TimeField.Paths.Joint
import Euler.Analysis.Calculus.Injective.PathDerivativeWithin

/-!
# Field towers as smooth time fields on the cylinder cover

A field tower on `ℝ³ × ℝ/Pℤ` is pulled back along the covering map to a bounded smooth field on the
cover `ℝ⁴`, and packaged as a `SmoothTimeField`: a continuous path of bounded functions whose
spatial derivative tensors of every order are again continuous bounded paths (in the uniform time
norm). The word derivatives come from the Sobolev realizations of the tower, so no extra regularity
hypothesis is needed. Time derivatives of the realizations at interior times
(`toSmoothTimeField_timeDerivative_of_interior`) and the Gevrey jet bound
`‖∇ⁿ‖ ≤ C_S C (‖Φ⁻¹‖ ρ⁻¹)ⁿ (n!)²` coming from the weighted `H⁶` norm transfer as well.

## Main definitions

* `Euler.AllOrderCorrectionData.FieldTower.toSmoothTimeField`

## Main results

* `Euler.AllOrderCorrectionData.FieldTower.toSmoothTimeField_timeDerivative_of_interior`
* `Euler.AllOrderCorrectionData.FieldTower.toSmoothTimeField_jet_weighted`

## Implementation notes

The `private local instance` lines only speed up instance search for the normed structures
involved.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
-/

public section

noncomputable section

namespace Euler.AllOrderCorrectionData.FieldTower

open Set MeasureTheory ContinuousLinearMap Euler.LiftedGradientSpace Euler.CylinderCoordinates
  Euler.CylinderSobolev Euler.CylinderSobolevSpace Euler.CylinderBoundedCover
  Euler.CylinderSmoothOrbit Euler.SobolevWordLevel Euler.SobolevGevreyOperators
  Euler.VolterraConvolution
open scoped ContDiff BoundedContinuousFunction

/-- The standard basis of the tangent space `ℝ⁴` of the cylinder cover. -/
def coverBasis : Module.Basis (Fin 4) ℝ LiftTangent :=
  (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinateLinearEquiv

/-- The cover basis vectors are the standard coordinate directions. -/
@[simp] private theorem coverBasis_apply (i : Fin 4) : coverBasis i = standardDirection i := by
  simp only [coverBasis, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, standardDirection]
  rfl

variable {P T : ℝ} [Fact (0 < P)] (A : Euler.AllOrderCorrectionData.FieldTower P T)

private local instance (q : ℕ) : NormedAddCommGroup (SobolevSpace P q) := inferInstance
private local instance (q : ℕ) : NormedSpace ℝ (SobolevSpace P q) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] ℝ^3) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ
    (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance

/-- The pullback of the pointwise representative to the cover, as a continuous path of bounded
continuous functions. -/
@[expose] def boundedCover : C(Icc (0 : ℝ) T, LiftTangent →ᵇ ℝ^3) :=
  coverPathMap P (A.realization 3)

/-- The word derivative `∂_w` (a word of length `n` in the four coordinate directions) of the pulled
back field, obtained from the `H^{n+3}` realization by Sobolev embedding. -/
def boundedWord (n : ℕ) (w : Fin n → Fin 4) : C(Icc (0 : ℝ) T, LiftTangent →ᵇ ℝ^3) :=
  coverPathMap P ((wordAtLevel P 3 n w (le_refl (n+3))).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (A.realization (n+3)))

/-- The bounded word path evaluates to the iterated field derivative of the pointwise
representative. -/
private theorem boundedWord_apply (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.boundedWord n w t x = iteratedFieldDerivative P w (A.pointField t) (coveringMap P x) := by
  change Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x)
    (wordAtLevel P 3 n w (le_refl (n+3)) (A.realization (n+3) t)) = _
  simpa only [restrictOperator_self] using
    (A.pointField_wordAtLevel (n+3) 3 n (le_refl 3) (le_refl (n+3)) w t (coveringMap P x)).symm

/-- The bounded word path is the `n`-th Fréchet derivative of the pulled back field evaluated on the
basis vectors of the word. -/
theorem boundedWord_tensor (n : ℕ) (w : Fin n → Fin 4)
    (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.boundedWord n w t x = iteratedFDeriv ℝ n (A.boundedCover t : LiftTangent → ℝ^3) x
      (fun i ↦ coverBasis (w i)) := by
  rw [A.boundedWord_apply, coverField_word P w (A.pointField t) (A.pointField_smooth t)]
  simp only [coverBasis_apply]
  rfl

/-- The field tower as a smooth time field on the cylinder cover. -/
@[expose] def toSmoothTimeField : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent ℝ^3 :=
  SmoothTimeField.ofCoordinateJets coverBasis A.boundedCover
    (fun t ↦ by exact coverField_contDiff P (A.pointField t) (A.pointField_smooth t))
    A.boundedWord A.boundedWord_tensor

/-- The smooth time field of a tower is its pointwise representative composed with the covering
map. -/
@[simp] theorem toSmoothTimeField_apply (t : Icc (0 : ℝ) T) (x : LiftTangent) :
    A.toSmoothTimeField.field t x = A.pointField t (coveringMap P x) := by rfl

/-- Time derivatives of the `Hᵠ` realizations at interior times, for any `q ≥ 3`, give a time
derivative of the smooth time field; the endpoint derivatives follow by continuity of the
derivative path. -/
theorem toSmoothTimeField_timeDerivative_of_interior
    (B : Euler.AllOrderCorrectionData.FieldTower P T) (hT : 0 ≤ T)
    (q : ℕ) (hq : 3 ≤ q)
    (hd : ∀ (t : ℝ) (ht : t ∈ Ioo 0 T), HasDerivAt (extendPath T hT (A.realization q))
      (B.realization q ⟨t, ht.1.le, ht.2.le⟩) t) :
    SmoothTimeField.TimeDerivative T hT A.toSmoothTimeField B.toSmoothTimeField := by
  intro t x
  let L : SobolevSpace P q →L[ℝ] ℝ^3 :=
    (Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x)).comp (restrictOperator P hq)
  let u : C(Icc (0 : ℝ) T, ℝ^3) := L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (A.realization q)
  let v : C(Icc (0 : ℝ) T, ℝ^3) := L.compLeftContinuous ℝ (Icc (0 : ℝ) T) (B.realization q)
  have hu (s : Icc (0 : ℝ) T) : u s = A.pointField s (coveringMap P x) :=
    congrArg (Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x))
      (A.restrict_realization hq s)
  have hv (s : Icc (0 : ℝ) T) : v s = B.pointField s (coveringMap P x) :=
    congrArg (Euler.SobolevPointEvaluation.pointEvaluation P (coveringMap P x))
      (B.restrict_realization hq s)
  have hi : ∀ r ∈ Ioo 0 T, HasDerivAt
      (fun s ↦ (ContinuousLinearMap.id ℝ ℝ^3) (extendPath T hT u s))
      ((ContinuousLinearMap.id ℝ ℝ^3) (extendPath T hT v r)) r := by
    intro r hr
    have h := L.hasFDerivAt.comp_hasDerivAt r (hd r hr)
    change HasDerivAt (fun s ↦ L (A.realization q (projIcc 0 T hT s)))
      (L (B.realization q ⟨r,hr.1.le,hr.2.le⟩)) r at h
    change HasDerivAt (fun s ↦ L (A.realization q (projIcc 0 T hT s)))
      (L (B.realization q (projIcc 0 T hT r))) r
    simpa only [projIcc_of_mem hT ⟨hr.1.le,hr.2.le⟩] using h
  have ht := Euler.InjectivePathDerivative.hasDerivWithinAt_of_injective_map
    (ContinuousLinearMap.id ℝ ℝ^3) (fun _ _ h ↦ h) T hT u v hi t
  have he : extendPath T hT u =
      fun r ↦ A.pointField (projIcc 0 T hT r) (coveringMap P x) := by
    funext r
    exact hu (projIcc 0 T hT r)
  rw [he, hv] at ht
  change HasDerivWithinAt (fun r ↦ A.pointField (projIcc 0 T hT r) (coveringMap P x))
    (B.pointField t (coveringMap P x)) (Icc (0 : ℝ) T) t
  exact ht

/-- A uniform pointwise bound `C` on the `n`-th spatial derivative bounds the `n`-th jet of the
smooth time field. -/
private theorem toSmoothTimeField_jet_norm_le (n : ℕ) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ (t : Icc (0 : ℝ) T) (x : LiftTangent),
      ‖iteratedFDeriv ℝ n (fun y ↦ A.pointField t (coveringMap P y)) x‖ ≤ C) :
    ‖A.toSmoothTimeField.jet n‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hC).2
  intro t
  apply (BoundedContinuousFunction.norm_le hC).2
  intro x
  rw [A.toSmoothTimeField.jet_eq]
  exact hb t x

/-- Gevrey jet bound: if the weighted `H⁶` norms at level `n` are at most `C` for all times, then
`‖jet n‖ ≤ C_S C (‖Φ⁻¹‖ ρ⁻¹)ⁿ (n!)²`, with `C_S` the `H³` Sobolev embedding constant. -/
theorem toSmoothTimeField_jet_weighted (n : ℕ) (ρ C : ℝ) (hρ : 0 < ρ) (hC : 0 ≤ C)
    (hb : ∀ t : Icc (0 : ℝ) T,
      weightedNorm P 6 n ρ (A.realization (n+6) t) ≤ C) :
    letI : NormedAddCommGroup
        (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] ℝ^3)) := inferInstance
    ‖A.toSmoothTimeField.jet n‖ ≤
      (sobolevEmbeddingConstant P 3*C) *
        (‖coordinateEquiv.symm.toContinuousLinearMap‖*ρ⁻¹)^n * (n.factorial : ℝ)^2 := by
  have hS := sobolevEmbeddingConstant_nonneg P 3
  apply A.toSmoothTimeField_jet_norm_le n _ (by positivity)
  intro t x
  have hs := A.pointField_wordSum_gevrey (n+6) 6 n n (by norm_num) (le_refl (n+6))
    (le_refl n) ρ C hρ t (hb t) (coveringMap P x)
  have hc := coverField_tensor_norm_le P n (A.pointField t) (A.pointField_smooth t) x
  apply hc.trans
  calc
    _ ≤ ‖coordinateEquiv.symm.toContinuousLinearMap‖^n *
        ((sobolevEmbeddingConstant P 3*C)*(ρ⁻¹)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left hs (pow_nonneg (norm_nonneg _) n)
    _ = _ := by rw [mul_pow]; ring

end Euler.AllOrderCorrectionData.FieldTower
