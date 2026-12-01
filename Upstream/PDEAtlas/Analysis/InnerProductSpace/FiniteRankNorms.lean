/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.Matrix.Order
public import PDE.Analysis.Scalar.Inequalities.Basic
public import Upstream.SymLean.Numerics.MatrixPerturbation

/-!
# Norms of finite-rank maps from Gram matrices: trace and upper-matrix bounds

## Motivation

A finite-rank map `T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ` between real inner product spaces is known through the
Gram matrices `C = (⟪aᵢ, aⱼ⟫)` and `D = (⟪bᵢ, bⱼ⟫)`. How large are `‖T f‖` and `⟪T f, f⟫`, in
terms of these matrices or of matrices that enclose them?

## The idea

The first bound is the Hilbert-Schmidt norm: `‖T f‖² ≤ tr(C D) ‖f‖²`. For a fixed `f` put
`cᵢ = ⟪aᵢ, f⟫`. The matrix `‖f‖² C - c cᵀ` is positive semidefinite by the Cauchy-Schwarz
inequality, and the entrywise product of two positive semidefinite matrices is positive
semidefinite (Schur). Summing the entries of the product of this matrix with `D` gives
`‖f‖² tr(C D) - ‖T f‖² ≥ 0`. The same product theorem gives `tr(C D) ≥ 0`.

The second bound is spectral. Every quantity `∑ₖₗ Kₖₗ ⟪gₖ, f⟫ ⟪gₗ, f⟫` is a quadratic form at
the vector `γ` of the pairings of `f` with a family `g`. Let `U` be an invertible upper matrix
of the Gram matrix of `g`, `V` a matrix above `K`, and `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`.
Solve `U x = γ`. Then `q = xᵀ U x = ⟪∑ xₖ gₖ, f⟫ ≤ √q ‖f‖`, so `q ≤ ‖f‖²`, and
`γᵀ V γ ≤ t q ≤ t ‖f‖²`. With `g = a` and `K = D` this bounds `‖T f‖²`. With `g` the family
`a` followed by `b` and `K` the block matrix `½ [[0, 1], [1, 0]]` it bounds `⟪T f, f⟫`, and with
`-K` also `-⟪T f, f⟫`. In the language of eigenvalues the certificate says
`λmax(W^{1/2} K W^{1/2}) ≤ t` for the Gram matrix `W` of `g`.

## Main results

* `norm_sum_inner_smul_sq_le`, `norm_sum_inner_smul_le_sqrt` (all finite families):
  `‖T f‖² ≤ (∑ᵢⱼ ⟪aᵢ, aⱼ⟫ ⟪bᵢ, bⱼ⟫) ‖f‖²`.
* `sum_sum_inner_mul_inner_nonneg`, `trace_gram_mul_gram` (all finite families): the sum is
  `tr(C D)` and it is nonnegative.
* `dotProduct_gram_mulVec` (all finite families): the form of the Gram matrix is the squared
  norm of the combination.
* `sum_sum_mul_inner_nonneg` (all positive semidefinite `M`, all families `b`):
  `∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫ ≥ 0`.
* `dotProduct_mulVec_inner_le_of_upper` (all finite families, all matrices as above): the form
  of `V` at the pairings of `f` is at most `t ‖f‖²`.
* `norm_sum_inner_smul_sq_le_of_upper` (all finite families): `‖T f‖² ≤ t ‖f‖²` from upper
  matrices of `C` and `D`.
* `abs_inner_sum_inner_smul_le_of_upper` (all finite families in one space):
  `|⟪T f, f⟫| ≤ t ‖f‖²` from an upper matrix of the Gram matrix of `a` and `b` together.

## Relations

`PDE.Analysis.norm_sum_inner_smul_le` bounds `‖T‖` through a factor `Z` with `C ≤ Z Zᵀ`, and
`PDE.Analysis.Operator.norm_sum_smul_sq_le_of_sandwich` through the certificate
`g B - B A B ⪰ 0`. `norm_sum_inner_smul_sq_le_of_upper` is the certificate `t U - Uᵀ V U ⪰ 0` in
the other order, as the code of Hou, Wang and Yang tests it, and
`dotProduct_mulVec_inner_le_of_upper` extends it to an indefinite `K`. The matrix form of the
same argument is `CAS.Numerics.dotProduct_mulVec_mulVec_le_of_upper`. Upper matrices come from
`CAS.Numerics.dotProduct_mulVec_le_upperMatrix`. The product theorem is Mathlib's
`Matrix.PosSemidef.hadamard`.

## What stays open

Remark 8 of Hou, Wang and Yang states equalities: `sup |⟪f, T f⟫| = ρ(W^{1/2} K W^{1/2})` and
`‖T‖² = λmax(C^{1/2} D C^{1/2})`. Only the upper bounds are proved here, in forms without
square roots. The upper-matrix bounds ask for an invertible `U`.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, Remark 8, p. 33.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix
open scoped RealInnerProductSpace

namespace PDE.Analysis

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι]

/-! ### Combinations and pairings -/

/-- The squared norm of a combination `∑ⱼ vⱼ yⱼ` is the quadratic form of the Gram matrix of
`y` at `v`. -/
theorem norm_sq_sum_smul_eq_sum_inner (y : ι → E) (v : ι → ℝ) :
    ‖∑ j, v j • y j‖ ^ 2 = ∑ i, ∑ j, ⟪y i, y j⟫ * v i * v j := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right]
  ring

/-- The quadratic form of the Gram matrix of `g` at `x` is the squared norm of the combination
`∑ₖ xₖ gₖ`. So a matrix `U` is above the Gram matrix in the order of forms exactly when
`‖∑ₖ xₖ gₖ‖² ≤ xᵀ U x` for all `x`. -/
theorem dotProduct_gram_mulVec (g : ι → E) (x : ι → ℝ) :
    x ⬝ᵥ Matrix.gram ℝ g *ᵥ x = ‖∑ k, x k • g k‖ ^ 2 := by
  rw [norm_sq_sum_smul_eq_sum_inner, ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
  simp only [Matrix.gram_apply]

/-- The pairing of a combination `∑ⱼ vⱼ yⱼ` with `f` is `∑ⱼ vⱼ ⟪yⱼ, f⟫`. -/
theorem inner_sum_smul_left (y : ι → E) (v : ι → ℝ) (f : E) :
    ⟪∑ j, v j • y j, f⟫ = ∑ j, v j * ⟪y j, f⟫ := by
  rw [sum_inner]
  exact sum_congr rfl fun j _ ↦ real_inner_smul_left _ _ _

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
/-- If `‖x‖² ≤ t ‖f‖²` with `t ≥ 0`, then `‖x‖ ≤ √t ‖f‖`. -/
theorem norm_le_sqrt_mul_norm_of_sq_le {x : F} {f : E} {t : ℝ} (ht : 0 ≤ t)
    (h : ‖x‖ ^ 2 ≤ t * ‖f‖ ^ 2) : ‖x‖ ≤ √t * ‖f‖ := by
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg f), ← Real.sqrt_mul ht]
  exact Real.sqrt_le_sqrt h

/-! ### The trace bound -/

/-- **Schur's product theorem against a Gram matrix.** For a positive semidefinite real matrix
`M` and vectors `bᵢ` of a real inner product space, `∑ᵢⱼ Mᵢⱼ ⟪bᵢ, bⱼ⟫ ≥ 0`. The entrywise
product of `M` with the Gram matrix of `b` is positive semidefinite, and the sum is its form at
the vector of ones. -/
theorem sum_sum_mul_inner_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (b : ι → F) :
    0 ≤ ∑ i, ∑ j, M i j * ⟪b i, b j⟫ := by
  have h := (hM.hadamard (Matrix.posSemidef_gram ℝ b)).dotProduct_mulVec_nonneg fun _ ↦ (1 : ℝ)
  rw [star_trivial, ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec] at h
  simpa only [Matrix.hadamard_apply, Matrix.gram_apply, mul_one] using h

/-- For two finite families the sum `∑ᵢⱼ ⟪aᵢ, aⱼ⟫ ⟪bᵢ, bⱼ⟫` is nonnegative. It is the squared
Hilbert-Schmidt norm of `f ↦ ∑ⱼ ⟪aⱼ, f⟫ bⱼ`. -/
theorem sum_sum_inner_mul_inner_nonneg (a : ι → E) (b : ι → F) :
    0 ≤ ∑ i, ∑ j, ⟪a i, a j⟫ * ⟪b i, b j⟫ := by
  have h := sum_sum_mul_inner_nonneg (Matrix.posSemidef_gram ℝ a) b
  simpa only [Matrix.gram_apply] using h

/-- The sum `∑ᵢⱼ ⟪aᵢ, aⱼ⟫ ⟪bᵢ, bⱼ⟫` is the trace of the product of the two Gram matrices. -/
theorem trace_gram_mul_gram (a : ι → E) (b : ι → F) :
    (Matrix.gram ℝ a * Matrix.gram ℝ b).trace = ∑ i, ∑ j, ⟪a i, a j⟫ * ⟪b i, b j⟫ := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.gram_apply]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [real_inner_comm (b i) (b j)]

/-- **Trace bound** (Hou, Wang and Yang, Remark 8). For `T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ`,
`‖T f‖² ≤ tr(C D) ‖f‖²` with the Gram matrices `C` of `a` and `D` of `b`. With `cᵢ = ⟪aᵢ, f⟫`,
the matrix `‖f‖² C - c cᵀ` is positive semidefinite by the Cauchy-Schwarz inequality, and its
entrywise product with `D` sums to `‖f‖² tr(C D) - ‖T f‖²`. -/
theorem norm_sum_inner_smul_sq_le (a : ι → E) (b : ι → F) (f : E) :
    ‖∑ j, ⟪a j, f⟫ • b j‖ ^ 2 ≤ (∑ i, ∑ j, ⟪a i, a j⟫ * ⟪b i, b j⟫) * ‖f‖ ^ 2 := by
  -- the matrix `‖f‖² C - c cᵀ` is positive semidefinite
  have hM : (Matrix.of fun i j ↦ ‖f‖ ^ 2 * ⟪a i, a j⟫ - ⟪a i, f⟫ * ⟪a j, f⟫ :
      Matrix ι ι ℝ).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun i j ↦ ?_)
      fun x ↦ ?_
    · simp only [Matrix.of_apply, star_trivial]
      rw [real_inner_comm (a i) (a j)]
      ring
    · rw [star_trivial, ← CAS.Analysis.Matrix.sum_sum_mul_mul_eq_dotProduct_mulVec]
      simp only [Matrix.of_apply]
      have hsq : ⟪∑ i, x i • a i, f⟫ ^ 2 ≤ (‖∑ i, x i • a i‖ * ‖f‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      have hexp : ∑ i, ∑ j, (‖f‖ ^ 2 * ⟪a i, a j⟫ - ⟪a i, f⟫ * ⟪a j, f⟫) * x i * x j =
          ‖f‖ ^ 2 * ‖∑ i, x i • a i‖ ^ 2 - ⟪∑ i, x i • a i, f⟫ ^ 2 := by
        rw [norm_sq_sum_smul_eq_sum_inner a x, inner_sum_smul_left a x f,
          sq (∑ i, x i * ⟪a i, f⟫), sum_mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [hexp]
      nlinarith [hsq]
  -- its entrywise product with the Gram matrix of `b`
  have hS := sum_sum_mul_inner_nonneg hM b
  simp only [Matrix.of_apply] at hS
  have hT : ‖∑ j, ⟪a j, f⟫ • b j‖ ^ 2 = ∑ i, ∑ j, ⟪b i, b j⟫ * ⟪a i, f⟫ * ⟪a j, f⟫ :=
    norm_sq_sum_smul_eq_sum_inner b fun j ↦ ⟪a j, f⟫
  have hexp : ∑ i, ∑ j, (‖f‖ ^ 2 * ⟪a i, a j⟫ - ⟪a i, f⟫ * ⟪a j, f⟫) * ⟪b i, b j⟫ =
      (∑ i, ∑ j, ⟪a i, a j⟫ * ⟪b i, b j⟫) * ‖f‖ ^ 2 - ‖∑ j, ⟪a j, f⟫ • b j‖ ^ 2 := by
    rw [hT, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hexp] at hS
  linarith

/-- **Trace bound for the norm.** `‖T f‖ ≤ √(tr(C D)) ‖f‖` for `T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ`. -/
theorem norm_sum_inner_smul_le_sqrt (a : ι → E) (b : ι → F) (f : E) :
    ‖∑ j, ⟪a j, f⟫ • b j‖ ≤ √(∑ i, ∑ j, ⟪a i, a j⟫ * ⟪b i, b j⟫) * ‖f‖ :=
  norm_le_sqrt_mul_norm_of_sq_le (sum_sum_inner_mul_inner_nonneg a b)
    (norm_sum_inner_smul_sq_le a b f)

/-! ### Upper matrices -/

/-- **Forms of pairings from an upper matrix.** Let `g` be a finite family, `U` a matrix above
its Gram matrix, `‖∑ₖ xₖ gₖ‖² ≤ xᵀ U x`, and `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`, with
`t ≥ 0` and `U` onto. Then the form of `V` at the pairings `γₖ = ⟪gₖ, f⟫` is at most `t ‖f‖²`.

The proof solves `U x = γ`. Then `q = xᵀ U x` is the pairing of `∑ₖ xₖ gₖ` with `f`, so
`q² ≤ q ‖f‖²` and `q ≤ ‖f‖²`. The certificate bounds the form of `V` at `U x = γ` by `t q`. -/
theorem dotProduct_mulVec_inner_le_of_upper {κ : Type*} [Fintype κ] (g : κ → E)
    {U V : Matrix κ κ ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : κ → ℝ, ‖∑ k, x k • g k‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hcert : ∀ x : κ → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) (f : E) :
    (fun k ↦ ⟪g k, f⟫) ⬝ᵥ V *ᵥ (fun k ↦ ⟪g k, f⟫) ≤ t * ‖f‖ ^ 2 := by
  obtain ⟨x, hx⟩ := hsurj fun k ↦ ⟪g k, f⟫
  have hx' : U *ᵥ x = fun k ↦ ⟪g k, f⟫ := hx
  -- `q = xᵀ U x` is a pairing with `f`
  have hq : x ⬝ᵥ U *ᵥ x = ⟪∑ k, x k • g k, f⟫ := by
    rw [hx', inner_sum_smul_left]
    rfl
  have hq0 : 0 ≤ x ⬝ᵥ U *ᵥ x := (sq_nonneg _).trans (hU x)
  have hcs : x ⬝ᵥ U *ᵥ x ≤ ‖∑ k, x k • g k‖ * ‖f‖ := by
    rw [hq]
    exact real_inner_le_norm _ _
  have hsq : (x ⬝ᵥ U *ᵥ x) ^ 2 ≤ (x ⬝ᵥ U *ᵥ x) * ‖f‖ ^ 2 := by
    calc (x ⬝ᵥ U *ᵥ x) ^ 2 ≤ (‖∑ k, x k • g k‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ hq0 hcs 2
      _ = ‖∑ k, x k • g k‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ (x ⬝ᵥ U *ᵥ x) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right (hU x) (sq_nonneg _)
  have hqle : x ⬝ᵥ U *ᵥ x ≤ ‖f‖ ^ 2 :=
    PDE.Analysis.le_of_sq_le_mul (sq_nonneg _) (hsq.trans_eq (mul_comm _ _))
  calc (fun k ↦ ⟪g k, f⟫) ⬝ᵥ V *ᵥ (fun k ↦ ⟪g k, f⟫)
      = (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by rw [hx']
    _ ≤ t * (x ⬝ᵥ U *ᵥ x) := hcert x
    _ ≤ t * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_left hqle ht

/-- **The norm of a finite-rank map from upper matrices.** For `T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ`, let `U`
be above the Gram matrix of `a`, `V` above the Gram matrix of `b`, and
`(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`, with `t ≥ 0` and `U` onto. Then `‖T f‖² ≤ t ‖f‖²`.
This is the spectral bound `‖T‖² = λmax(C^{1/2} D C^{1/2}) ≤ t` of Hou, Wang and Yang, Remark 8,
as their code certifies it. -/
theorem norm_sum_inner_smul_sq_le_of_upper (a : ι → E) (b : ι → F) {U V : Matrix ι ι ℝ} {t : ℝ}
    (ht : 0 ≤ t) (hU : ∀ x : ι → ℝ, ‖∑ k, x k • a k‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι → ℝ, ‖∑ k, c k • b k‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) (f : E) :
    ‖∑ j, ⟪a j, f⟫ • b j‖ ^ 2 ≤ t * ‖f‖ ^ 2 :=
  (hV fun k ↦ ⟪a k, f⟫).trans (dotProduct_mulVec_inner_le_of_upper a ht hU hcert hsurj f)

/-- The pairing of `T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ` with `f` is `∑ⱼ ⟪aⱼ, f⟫ ⟪bⱼ, f⟫`. -/
theorem inner_sum_inner_smul_self (a b : ι → E) (f : E) :
    ⟪∑ j, ⟪a j, f⟫ • b j, f⟫ = ∑ j, ⟪a j, f⟫ * ⟪b j, f⟫ :=
  inner_sum_smul_left b (fun j ↦ ⟪a j, f⟫) f

/-- **The quadratic form of a finite-rank map from upper matrices.** For
`T f = ∑ⱼ ⟪aⱼ, f⟫ bⱼ` on one space, let `g` be the family `a` followed by `b`, `U` a matrix above
its Gram matrix and onto, and `V`, `V'` matrices above `K` and `-K` for
`K = ½ [[0, 1], [1, 0]]`, that is `∑ⱼ c (inl j) c (inr j) ≤ cᵀ V c` and
`-∑ⱼ c (inl j) c (inr j) ≤ cᵀ V' c`. If `(U x)ᵀ V (U x) ≤ t xᵀ U x` and the same for `V'`, with
`t ≥ 0`, then `|⟪T f, f⟫| ≤ t ‖f‖²`. This is the bound
`sup |⟪f, T f⟫| = ρ(W^{1/2} K W^{1/2}) ≤ t` of Hou, Wang and Yang, Remark 8, as their code
certifies it, with one test for each sign. -/
theorem abs_inner_sum_inner_smul_le_of_upper (a b : ι → E) {U V V' : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ}
    {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι ⊕ ι → ℝ, ‖∑ k, x k • Sum.elim a b k‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι ⊕ ι → ℝ, ∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V *ᵥ c)
    (hV' : ∀ c : ι ⊕ ι → ℝ, -∑ j, c (Sum.inl j) * c (Sum.inr j) ≤ c ⬝ᵥ V' *ᵥ c)
    (hcert : ∀ x : ι ⊕ ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hcert' : ∀ x : ι ⊕ ι → ℝ, (U *ᵥ x) ⬝ᵥ V' *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) (f : E) :
    |⟪∑ j, ⟪a j, f⟫ • b j, f⟫| ≤ t * ‖f‖ ^ 2 := by
  have h1 := dotProduct_mulVec_inner_le_of_upper (Sum.elim a b) ht hU hcert hsurj f
  have h2 := dotProduct_mulVec_inner_le_of_upper (Sum.elim a b) ht hU hcert' hsurj f
  have e1 := hV fun k ↦ ⟪Sum.elim a b k, f⟫
  have e2 := hV' fun k ↦ ⟪Sum.elim a b k, f⟫
  simp only [Sum.elim_inl, Sum.elim_inr] at e1 e2
  rw [inner_sum_inner_smul_self, abs_le]
  constructor <;> linarith

end PDE.Analysis
