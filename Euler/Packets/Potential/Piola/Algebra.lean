/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Mean.Boundary.Operator

/-!
# The algebra of the Piola curl identity

The curl of a field is read off from the antisymmetric part of its
gradient matrix. For any `3 × 3` matrices, antisymmetrizing the congruence
`Fᵀ A F` multiplies the axial vector of `A` by the adjugate of `F`
(`matrixAntisym_congruence`), a polynomial identity with no invertibility
assumption. When `det F = 1` the adjugate is `F⁻¹`, so a volume preserving
change of variables transforms the curl by `F⁻¹`. This is the pointwise
algebra behind the Piola identity for the curl in label coordinates, used
for the vector potential of the correction.

## Main definitions

* `matrixAntisym`: the axial vector of the antisymmetric part of a `3 × 3` matrix.
* `operatorMatrix`: the matrix of a linear map of `ℝ^3`.

## Main results

* `matrixAntisym_congruence`: the adjugate transformation law of the axial vector.
* `adjugate_operatorMatrix`: with determinant one, the adjugate is the matrix of the inverse.
* `curlLinear_congruence`: the curl vector of `Fᵀ A F` is `F⁻¹` applied to that of `A`.
* `curlLinear_piola`: the algebraic Piola identity for the curl.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 3.5.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 1.3, 1.4 and 9.
-/

public section

noncomputable section

namespace Euler.PacketPiola

open Matrix InnerProductSpace
open Core.SpatialCurl (curlLinear curlLinear_apply)

/-- Real `3 × 3` matrices. -/
abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ

/-- The axial vector of the antisymmetric part of a `3 × 3` matrix, with the
sign convention of the curl. -/
def matrixAntisym (A : Mat3) : Fin 3 → ℝ :=
  ![A 2 1 - A 1 2, A 0 2 - A 2 0, A 1 0 - A 0 1]

/-- The axial vector of `Fᵀ A F` is `adj(F)` applied to the axial vector of `A`. The identity is
polynomial and needs no invertibility of `F`. -/
private theorem matrixAntisym_congruence (F A : Mat3) :
    matrixAntisym (F.transpose * A * F) = F.adjugate.mulVec (matrixAntisym A) := by
  ext i
  fin_cases i <;>
    norm_num [matrixAntisym, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.adjugate_fin_three,
      Matrix.cons_val_two] <;>
    ring

/-- The matrix of a linear map of `ℝ^3` in the standard basis. -/
@[expose] def operatorMatrix (A : ℝ^3 →L[ℝ] ℝ^3) : Mat3 :=
  fun i j ↦ (A (EuclideanSpace.single j 1)) i

/-- Applying a linear map is multiplying by its matrix. -/
theorem operatorMatrix_apply (A : ℝ^3 →L[ℝ] ℝ^3) (x : ℝ^3) (i : Fin 3) :
    (A x) i = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
  have hx : (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ)) = x := by
    ext j
    simp [Pi.single_apply, mul_ite]
  calc
    (A x) i = (A (∑ j : Fin 3, x j • EuclideanSpace.single j (1 : ℝ))) i := by rw [hx]
    _ = (operatorMatrix A).mulVec (WithLp.ofLp x) i := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, operatorMatrix]
      apply Finset.sum_congr rfl
      intro j _
      exact mul_comm _ _

/-- The matrix of a composition is the product of the matrices. -/
theorem operatorMatrix_comp (A B : ℝ^3 →L[ℝ] ℝ^3) :
    operatorMatrix (A.comp B) = operatorMatrix A * operatorMatrix B := by
  ext i j
  exact operatorMatrix_apply A (B (EuclideanSpace.single j 1)) i

/-- The matrix of the identity is the identity matrix. -/
theorem operatorMatrix_id : operatorMatrix (ContinuousLinearMap.id ℝ ℝ^3) = 1 := by
  ext i j
  simp [operatorMatrix, Matrix.one_apply]

/-- The matrix of the adjoint is the transpose. -/
private theorem operatorMatrix_adjoint (A : ℝ^3 →L[ℝ] ℝ^3) :
    operatorMatrix A.adjoint = (operatorMatrix A).transpose := by
  ext i j
  have hi := A.adjoint_inner_right (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simpa only [operatorMatrix, Matrix.transpose_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, mul_one] using hi

/-- The axial vector of the matrix of `A` is the curl vector `curlLinear A`.
-/
private theorem matrixAntisym_operator (A : ℝ^3 →L[ℝ] ℝ^3) :
    matrixAntisym (operatorMatrix A) = WithLp.ofLp (curlLinear A) := by
  ext i
  fin_cases i <;> simp [matrixAntisym, operatorMatrix]

/-- The matrices of a linear equivalence and its inverse multiply to the
identity. -/
private theorem operatorMatrix_inverse (F : ℝ^3 ≃L[ℝ] ℝ^3) :
    operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap = 1 := by
  rw [← operatorMatrix_comp]
  have he : F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ ℝ^3 := by ext x; simp
  rw [he, operatorMatrix_id]

/-- With determinant one, the adjugate of the matrix of `F` is the matrix of
`F⁻¹`. -/
private theorem adjugate_operatorMatrix (F : ℝ^3 ≃L[ℝ] ℝ^3)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1) :
    (operatorMatrix F.toContinuousLinearMap).adjugate =
      operatorMatrix F.symm.toContinuousLinearMap := by
  calc
    (operatorMatrix F.toContinuousLinearMap).adjugate =
        (operatorMatrix F.toContinuousLinearMap).adjugate *
          (operatorMatrix F.toContinuousLinearMap * operatorMatrix F.symm.toContinuousLinearMap) :=
              by
      rw [operatorMatrix_inverse, Matrix.mul_one]
    _ = ((operatorMatrix F.toContinuousLinearMap).adjugate *
          operatorMatrix F.toContinuousLinearMap) * operatorMatrix F.symm.toContinuousLinearMap :=
      (Matrix.mul_assoc _ _ _).symm
    _ = operatorMatrix F.symm.toContinuousLinearMap := by
      rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]

/-- The curl vector of `Fᵀ A F` is `F⁻¹` applied to the curl vector of `A` when `det F = 1`. -/
private theorem curlLinear_congruence (F : ℝ^3 ≃L[ℝ] ℝ^3)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (A : ℝ^3 →L[ℝ] ℝ^3) :
    curlLinear (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap)) =
      F.symm (curlLinear A) := by
  have hm := matrixAntisym_congruence (operatorMatrix F.toContinuousLinearMap) (operatorMatrix A)
  rw [adjugate_operatorMatrix F hdet] at hm
  ext i
  change (curlLinear (F.toContinuousLinearMap.adjoint.comp (A.comp F.toContinuousLinearMap))) i =
    (F.symm.toContinuousLinearMap (curlLinear A)) i
  rw [operatorMatrix_apply F.symm.toContinuousLinearMap (curlLinear A) i]
  have he := congrFun hm i
  rw [Matrix.mul_assoc, ← operatorMatrix_adjoint, ← operatorMatrix_comp, ← operatorMatrix_comp,
    matrixAntisym_operator, matrixAntisym_operator] at he
  exact he

/-- The algebraic Piola identity for the curl: the curl vector of `Fᵀ B` is `F⁻¹` applied to
the curl vector of `B F⁻¹` when `det F = 1`. -/
theorem curlLinear_piola (F : ℝ^3 ≃L[ℝ] ℝ^3)
    (hdet : (operatorMatrix F.toContinuousLinearMap).det = 1)
    (B : ℝ^3 →L[ℝ] ℝ^3) :
    curlLinear (F.toContinuousLinearMap.adjoint.comp B) =
      F.symm (curlLinear (B.comp F.symm.toContinuousLinearMap)) := by
  have h := curlLinear_congruence F hdet (B.comp F.symm.toContinuousLinearMap)
  have he : (B.comp F.symm.toContinuousLinearMap).comp F.toContinuousLinearMap = B := by
    ext x
    simp
  rw [he] at h
  exact h

end Euler.PacketPiola
