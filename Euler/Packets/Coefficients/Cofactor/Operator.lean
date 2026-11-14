/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI

This file has been modified from its original form in NavierStokesAndEuler
(https://github.com/openai/NavierStokesAndEuler).
-/
module

public import Euler.Packets.Potential.Piola.Algebra
public import Euler.Packets.Potential.Multiplier
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The cofactor inverse

The Euler paper writes the inverse deformation as `F^{-1} = cof(F)^T`
(§4.1 (ii)), which holds because `det F = 1`. Here the cofactor is a
bounded bilinear map `cofactorBilinear` on `3 × 3` operators, built row by
row from cross products, with norm at most `3`. The adjugate is its value
on the diagonal, and for `det A = 1` it is a two-sided inverse of `A`. Any
other inverse equals it. Estimates for `F^{-1}` therefore follow from the
bilinear calculus applied to `F` alone, with no derivatives or norm bounds
for a separately given inverse.

## Main definitions

* `rowOperator`: the operator `v ↦ ⟨a, v⟩ e_i`, continuous linear in `a`.
* `cofactorBilinear`: the polarized cofactor as a continuous bilinear map.
* `adjugate`: the adjugate `cof(A)ᵀ`, the cofactor on the diagonal.

## Main results

* `cofactorBilinear_norm`: the cofactor has operator norm at most `3`.
* `adjugate_norm`: the adjugate is bounded by `3 ‖A‖²`.
* `adjugate_comp`, `comp_adjugate`: for `det A = 1` the adjugate is a two-sided inverse.
* `inverse_eq_adjugate`: for `det A = 1` every left inverse is the adjugate.

## References

* OpenAI, *Finite time blowup for the Euler equation*,
  [PDF](https://cdn.openai.com/pdf/315b36cd-ec98-4023-8342-93345194ece1/euler.pdf).
  Section 4.1.
* F. Zheng, *Finite-time blowup of the Euler equation without forcing*,
  [arXiv:2610.02509v1](https://arxiv.org/abs/2610.02509v1). Sections 2.1 and 3.1.
-/

public section

noncomputable section

namespace Euler.PacketCofactor

open Set ContinuousLinearMap InnerProductSpace EulerSmoothLimit Euler.PacketPiola
  Euler.PacketCrossProduct
open scoped ContDiff

/-- Linear operators on `ℝ³`. -/
abbrev EndSpace := ℝ^3 →L[ℝ] ℝ^3

private local instance : NormedAddCommGroup EndSpace := inferInstance
private local instance : NormedSpace ℝ EndSpace := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
private local instance : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) :=
    inferInstance
private local instance : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace) := inferInstance

/-- The operator `v ↦ ⟨a, v⟩ e_i` whose `i`-th row is `a`, as a linear map
in `a`. -/
@[expose] def rowLinear (i : Fin 3) : ℝ^3 →ₗ[ℝ] EndSpace where
  toFun a := (innerSL ℝ a).smulRight (basisVector i)
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      inner_add_left, add_apply, add_smul]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      real_inner_smul_left, RingHom.id_apply, smul_apply, smul_smul]

/-- The row operator has norm at most `‖a‖`. -/
private theorem rowLinear_norm (i : Fin 3) (a : ℝ^3) : ‖rowLinear i a‖ ≤ ‖a‖ := by
  apply opNorm_le_bound _ (norm_nonneg a)
  intro v
  change ‖(inner ℝ a v) • basisVector i‖ ≤ ‖a‖*‖v‖
  rw [norm_smul, norm_basisVector, mul_one, Real.norm_eq_abs]
  exact abs_real_inner_le_norm a v

/-- The row operator as a continuous linear map in `a`. -/
@[expose] def rowOperator (i : Fin 3) : ℝ^3 →L[ℝ] EndSpace :=
  (rowLinear i).mkContinuous 1 (fun a ↦ by simpa only [one_mul] using rowLinear_norm i a)

/-- The row operator sends `v` to `⟨a, v⟩ e_i`. -/
@[simp] theorem rowOperator_apply (i : Fin 3) (a v : ℝ^3) :
    rowOperator i a v = (inner ℝ a v) • basisVector i := by rfl

/-- The row operator has norm at most `‖a‖`. -/
private theorem rowOperator_norm (i : Fin 3) (a : ℝ^3) : ‖rowOperator i a‖ ≤ ‖a‖ :=
  rowLinear_norm i a

/-- The polarized cofactor of `A` and `B`: row `i` is `A e_j × B e_k` for
`(i, j, k)` cyclic. -/
@[expose] def cofactorValue (A B : EndSpace) : EndSpace :=
  rowOperator 0 (crossOperator (A (basisVector 1)) (B (basisVector 2)))+
  rowOperator 1 (crossOperator (A (basisVector 2)) (B (basisVector 0)))+
  rowOperator 2 (crossOperator (A (basisVector 0)) (B (basisVector 1)))

/-- The polarized cofactor as a bilinear map. -/
@[expose] def cofactorLinear : EndSpace →ₗ[ℝ] EndSpace →ₗ[ℝ] EndSpace where
  toFun A :=
    { toFun := cofactorValue A
      map_add' B C := by
        simp only [cofactorValue, add_apply, map_add]
        abel
      map_smul' c B := by
        simp only [cofactorValue, smul_apply, map_smul, smul_add, RingHom.id_apply] }
  map_add' A B := by
    apply LinearMap.ext
    intro C
    change cofactorValue (A+B) C = cofactorValue A C+cofactorValue B C
    simp only [cofactorValue, add_apply, map_add]
    abel
  map_smul' c A := by
    apply LinearMap.ext
    intro B
    change cofactorValue (c • A) B = c • cofactorValue A B
    simp only [cofactorValue, smul_apply, map_smul, smul_add]

/-- The polarized cofactor is bounded by `3 ‖A‖ ‖B‖`. -/
theorem cofactorValue_norm (A B : EndSpace) : ‖cofactorValue A B‖ ≤ 3*‖A‖*‖B‖ := by
  have h (i j k : Fin 3) :
      ‖rowOperator i (crossOperator (A (basisVector j)) (B (basisVector k)))‖ ≤ ‖A‖*‖B‖ := by
    apply (rowOperator_norm i _).trans
    change ‖cross (A (basisVector j)) (B (basisVector k))‖ ≤ ‖A‖*‖B‖
    exact (cross_norm_le _ _).trans (mul_le_mul (A.unit_le_opNorm _ (norm_basisVector j).le)
      (B.unit_le_opNorm _ (norm_basisVector k).le) (norm_nonneg _) (norm_nonneg A))
  calc
    ‖cofactorValue A B‖ ≤
        ‖rowOperator 0 (crossOperator (A (basisVector 1)) (B (basisVector 2)))‖+
        ‖rowOperator 1 (crossOperator (A (basisVector 2)) (B (basisVector 0)))‖+
        ‖rowOperator 2 (crossOperator (A (basisVector 0)) (B (basisVector 1)))‖ := norm_add₃_le
    _ ≤ 3*‖A‖*‖B‖ := by nlinarith [h 0 1 2, h 1 2 0, h 2 0 1]

/-- The polarized cofactor as a continuous bilinear map. -/
@[expose] def cofactorBilinear : EndSpace →L[ℝ] EndSpace →L[ℝ] EndSpace :=
  cofactorLinear.mkContinuous₂ 3 cofactorValue_norm

/-- The continuous cofactor evaluates to `cofactorValue`. -/
@[simp] theorem cofactorBilinear_apply (A B : EndSpace) : cofactorBilinear A B =
    cofactorValue A B := by rfl

/-- The continuous cofactor has operator norm at most `3`. -/
theorem cofactorBilinear_norm :
    letI : NormedAddCommGroup EndSpace := inferInstance
    letI : NormedSpace ℝ EndSpace := inferInstance
    letI : NormedAddCommGroup (EndSpace →L[ℝ] EndSpace) := inferInstance
    letI : NormedSpace ℝ (EndSpace →L[ℝ] EndSpace) := inferInstance
    ‖cofactorBilinear‖ ≤ 3 :=
  cofactorLinear.mkContinuous₂_norm_le (by norm_num) cofactorValue_norm

/-- The adjugate `cof(A)^T` of an operator, the cofactor evaluated on the
diagonal. -/
@[expose] def adjugate (A : EndSpace) : EndSpace := cofactorBilinear A A

/-- The adjugate is bounded by `3 ‖A‖²`. -/
theorem adjugate_norm (A : EndSpace) : ‖adjugate A‖ ≤ 3*‖A‖^2 := by
  change ‖cofactorValue A A‖ ≤ 3*‖A‖^2
  simpa only [pow_two, mul_assoc] using cofactorValue_norm A A

/-- The matrix of the adjugate operator is the matrix adjugate. -/
private theorem operatorMatrix_adjugate (A : EndSpace) :
    operatorMatrix (adjugate A) = (operatorMatrix A).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [operatorMatrix, adjugate, cofactorValue, rowOperator_apply,
      crossLeft_apply, cross, basisVector, EuclideanSpace.inner_single_right,
      cross_apply, Matrix.adjugate_fin_three, Matrix.cons_val_two] <;> ring

/-- An operator on `ℝ³` is determined by its matrix. -/
private theorem operatorMatrix_injective : Function.Injective operatorMatrix := by
  intro A B h
  apply ContinuousLinearMap.ext
  intro v
  ext i
  rw [operatorMatrix_apply, operatorMatrix_apply, h]

/-- For `det A = 1`, the adjugate is a left inverse of `A`. -/
theorem adjugate_comp (A : EndSpace) (hdet : (operatorMatrix A).det = 1) :
    (adjugate A).comp A = ContinuousLinearMap.id ℝ ℝ^3 := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp, operatorMatrix_adjugate, Matrix.adjugate_mul, hdet,
    one_smul, operatorMatrix_id]

/-- For `det A = 1`, the adjugate is a right inverse of `A`. -/
theorem comp_adjugate (A : EndSpace) (hdet : (operatorMatrix A).det = 1) :
    A.comp (adjugate A) = ContinuousLinearMap.id ℝ ℝ^3 := by
  apply operatorMatrix_injective
  rw [operatorMatrix_comp, operatorMatrix_adjugate, Matrix.mul_adjugate, hdet,
    one_smul, operatorMatrix_id]

/-- For `det A = 1`, every left inverse of `A` is the adjugate. -/
theorem inverse_eq_adjugate (A I : EndSpace) (hdet : (operatorMatrix A).det = 1)
    (hI : ∀ v, I (A v) = v) : I = adjugate A := by
  apply ContinuousLinearMap.ext
  intro v
  have hAv : A (adjugate A v) = v := congrArg (fun L : EndSpace ↦ L v) (comp_adjugate A hdet)
  calc
    I v = I (A (adjugate A v)) := by rw [hAv]
    _ = adjugate A v := hI _

end Euler.PacketCofactor
