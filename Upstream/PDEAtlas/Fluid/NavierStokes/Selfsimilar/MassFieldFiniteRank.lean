/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import Upstream.PDEAtlas.Fluid.NavierStokes.Selfsimilar.MassFieldGram
public import Upstream.PDEAtlas.Analysis.InnerProductSpace.FiniteRankNorms
public import PDE.Analysis.Operator.FiniteRankNonlinear
public import Upstream.SymLean.Numerics.CenterLDL

/-!
# Finite-rank maps on square integrable fields, from Gram bounds on functions

## Motivation

A finite-rank map sends a square integrable field `f` on `ℝⁿ` to `∑ⱼ ⟨f, qⱼ⟩ Xⱼ`, for two finite
families of square integrable fields. A certificate encloses integrals of products of the fields
`qⱼ` and `Xⱼ`. Which bounds of the map, stated with integrals of functions, follow from such
enclosures?

## The idea

The classes of the fields in `L²(ℝⁿ)ⁿ` form a Hilbert space, where the bounds of Remark 8 of Hou,
Wang and Yang are theorems about Gram matrices. The class of a combination of functions is the
combination of the classes, and inner products and norms of classes are integrals. So every
hypothesis and every conclusion of those theorems can be written with integrals of functions,
which is the form a certificate proves and the form the estimates of the paper use.

## Main results

All for every dimension `n` and all finite families of square integrable fields (scope: all).

* `norm_sq_massField`, `norm_sq_sum_smul_massField`, `inner_massField_comm`: norms and pairings
  of classes as integrals.
* `integral_norm_sq_sum_smul_eq_dotProduct`, `integral_norm_sq_sum_smul_le_upperMatrix`: the
  squared norm of a combination as the form of the matrix of the integrals `∫ ⟨qᵢ, qⱼ⟩`, and the
  upper matrix that an entrywise enclosure of these integrals gives.
* `integral_norm_sq_sum_smul_le_of_ldltCheck`: `‖∑ⱼ cⱼ qⱼ‖² ≤ g |c|²` for all `c` from an
  enclosure of the integrals `∫ ⟨qᵢ, qⱼ⟩` and a passing `LDLᵀ` check of `g I` minus its centre.
* `sum_sq_integral_inner_le_of_gram`: `∑ⱼ ⟨f, qⱼ⟩² ≤ g ‖f‖²` from `‖∑ⱼ cⱼ qⱼ‖² ≤ g |c|²`.
* `integral_norm_sq_sum_coord_smul_le_of_upper`: `‖∑ⱼ ⟨f, qⱼ⟩ Xⱼ‖² ≤ t ‖f‖²` from upper matrices
  `U`, `V` of the two Gram matrices with `U V U ≤ t U`.
* `integral_sum_norm_sq_sum_coord_smul_le_of_upper`: the same for fields `Xⱼ` with several
  columns, such as the columns of a gradient.
* `integral_norm_sq_sum_coord_smul_le_trace`: `‖∑ⱼ ⟨f, qⱼ⟩ Xⱼ‖² ≤ tr(C D) ‖f‖²`.
* `abs_sum_coord_mul_integral_inner_le`: `|∑ⱼ ⟨f, qⱼ⟩ ⟨Xⱼ, f⟩| ≤ s ‖f‖²` from
  `‖∑ⱼ ⟨f, qⱼ⟩ Xⱼ‖² ≤ s² ‖f‖²`.

## Relations

The classes are `massField` of PDEAtlas (`PDE/Fluid/NavierStokes/Selfsimilar/`), with
`inner_massField_massField` and the staged `sum_smul_massField`. The bounds on classes are
`PDE.Analysis.sum_sq_inner_le_of_gram_le`, `PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper` and
`PDE.Analysis.norm_sum_inner_smul_sq_le`. The upper matrix is `CAS.Numerics.upperMatrix`, with
`CAS.Numerics.dotProduct_mulVec_le_upperMatrix`; the check at a centre is
`CAS.Numerics.dotProduct_mulVec_ge_of_ldltCheck_center`. `dotProduct_gram_massField_le` of
`MassFieldGram.lean` is the converse of `sum_sq_integral_inner_le_of_gram`. Level 8 of BlowupZoo has
`norm_sq_massField` in dimension three (`Determinant.norm_massField_sq`).

## What stays open

Nothing.
-/

@[expose] public section

namespace NavierStokes.Selfsimilar

open MeasureTheory SobolevSpace SobolevSpace.GraphSpace
open scoped RealInnerProductSpace Matrix

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The squared norm of the class of a square integrable field is the integral of the squared
length of the field. -/
theorem norm_sq_massField (g : ℝ^n → ℝ^n) (hg : MemLp g 2 volume) :
    ‖massField g hg‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_massField_massField]
  simp only [real_inner_self_eq_norm_sq]

/-- The squared norm of a combination of classes is the integral of the squared length of the
combination of the fields. -/
theorem norm_sq_sum_smul_massField (g : ι → ℝ^n → ℝ^n) (hg : ∀ j, MemLp (g j) 2 volume)
    (c : ι → ℝ) :
    ‖∑ j, c j • massField (g j) (hg j)‖ ^ 2 = ∫ x, ‖∑ j, c j • g j x‖ ^ 2 := by
  have hf : MemLp (fun x ↦ ∑ j, c j • g j x) 2 volume :=
    memLp_finsetSum _ fun j _ ↦ (hg j).const_smul (c j)
  rw [sum_smul_massField g hg c hf, norm_sq_massField]

/-- The pairing of the class of `q` with the class of `f` is `∫ ⟨f, q⟩`. -/
theorem inner_massField_comm {q f : ℝ^n → ℝ^n} (hq : MemLp q 2 volume) (hf : MemLp f 2 volume) :
    ⟪massField q hq, massField f hf⟫ = ∫ x, ⟪f x, q x⟫ := by
  rw [inner_massField_massField]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ real_inner_comm _ _)

/-- The squared norm of a combination of fields is the quadratic form of the matrix of the
integrals `∫ ⟨qᵢ, qⱼ⟩` at the coefficients. -/
theorem integral_norm_sq_sum_smul_eq_dotProduct (q : ι → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) (c : ι → ℝ) :
    ∫ x, ‖∑ j, c j • q j x‖ ^ 2 = c ⬝ᵥ (Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫) *ᵥ c := by
  have hG : Matrix.gram ℝ (fun k ↦ massField (q k) (hq k)) =
      Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫ := by
    ext i j
    rw [Matrix.gram_apply, Matrix.of_apply, inner_massField_massField]
  rw [← norm_sq_sum_smul_massField q hq c, ← PDE.Analysis.dotProduct_gram_mulVec, hG]

open CAS.Numerics in
/-- **An enclosure of the integrals gives an upper matrix.** If `|∫ ⟨qᵢ, qⱼ⟩ - Cᵢⱼ| ≤ Eᵢⱼ` for
all entries and `p` is a positive vector, then `∫ |∑ₖ xₖ qₖ|² ≤ xᵀ (C + diag(w)) x` for all `x`,
with the Schur weights `w` of `E` and `p`. The upper matrix is the one of the authors' code. -/
theorem integral_norm_sq_sum_smul_le_upperMatrix [DecidableEq ι] (q : ι → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) {C E : Matrix ι ι ℝ}
    (hE : ∀ i j, |(∫ x, ⟪q i x, q j x⟫) - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (x : ι → ℝ) :
    ∫ y, ‖∑ k, x k • q k y‖ ^ 2 ≤ x ⬝ᵥ upperMatrix C E p *ᵥ x := by
  rw [integral_norm_sq_sum_smul_eq_dotProduct q hq x]
  exact dotProduct_mulVec_le_upperMatrix (A := Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫) hE hp x

open CAS.Numerics in
/-- **A Gram bound from an `LDLᵀ` factor at a centre.** Let the integrals `∫ ⟨qᵢ, qⱼ⟩` of `m`
square integrable fields be known up to `ε`: `|g δᵢⱼ - ∫ ⟨qᵢ, qⱼ⟩ - Mᵢⱼ / 2 ^ s| ≤ ε` for an
integer matrix `M`, and let the dense check `ldltCheck M L d s τ` pass with `m ε ≤ τ`. Then
`∫ |∑ⱼ cⱼ qⱼ|² ≤ g ∑ⱼ cⱼ²` for all `c`: the largest eigenvalue of the Gram matrix is at most
`g`. This is the test of the authors' code for the norm of the coefficient map. -/
theorem integral_norm_sq_sum_smul_le_of_ldltCheck {m : ℕ} (q : Fin m → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) {g : ℝ} {M L : Fin m → Fin m → ℤ} {d : Fin m → ℕ} {s : ℕ}
    {τ : ℚ} (hldl : ldltCheck M L d s τ = true) {ε : ℝ}
    (hG : ∀ i j, |(if i = j then g else 0) - (∫ x, ⟪q i x, q j x⟫) - (M i j : ℝ) / 2 ^ s| ≤ ε)
    (hε : m * ε ≤ τ) (c : Fin m → ℝ) :
    ∫ x, ‖∑ j, c j • q j x‖ ^ 2 ≤ g * ∑ j, c j ^ 2 := by
  set G : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ ∫ x, ⟪q i x, q j x⟫ with hGdef
  have hE : ∀ i j, |(g • (1 : Matrix (Fin m) (Fin m) ℝ) - G) i j - (M i j : ℝ) / 2 ^ s| ≤
      (Matrix.of fun _ _ : Fin m ↦ ε) i j := fun i j ↦ by
    have h := hG i j
    simp only [hGdef, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact h
  have hr : ∀ i, schurWeight (Matrix.of fun _ _ : Fin m ↦ ε) (fun _ ↦ (1 : ℝ)) i ≤ m * ε :=
    fun i ↦ by
      unfold schurWeight
      simp only [Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      exact le_of_eq (by ring)
  have key := dotProduct_mulVec_ge_of_ldltCheck_center hldl hE (fun _ ↦ one_pos) hr c
  have hcc : c ⬝ᵥ c = ∑ j, c j ^ 2 := by
    simp only [dotProduct, sq]
  have hnn : 0 ≤ c ⬝ᵥ (g • (1 : Matrix (Fin m) (Fin m) ℝ) - G) *ᵥ c := by
    refine le_trans (mul_nonneg (sub_nonneg.mpr hε) ?_) key
    rw [hcc]
    exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hsplit : c ⬝ᵥ (g • (1 : Matrix (Fin m) (Fin m) ℝ) - G) *ᵥ c =
      g * ∑ j, c j ^ 2 - c ⬝ᵥ G *ᵥ c := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, hcc]
  rw [integral_norm_sq_sum_smul_eq_dotProduct q hq c]
  rw [hsplit] at hnn
  linarith

/-- **The coefficient bound from a Gram bound**, (4.32) of Hou, Wang and Yang: if
`∫ |∑ⱼ cⱼ qⱼ|² ≤ g ∑ⱼ cⱼ²` for all `c`, then `∑ⱼ (∫ ⟨f, qⱼ⟩)² ≤ g ∫ |f|²` for every square
integrable `f`. -/
theorem sum_sq_integral_inner_le_of_gram (q : ι → ℝ^n → ℝ^n) (hq : ∀ j, MemLp (q j) 2 volume)
    {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ c : ι → ℝ, ∫ x, ‖∑ j, c j • q j x‖ ^ 2 ≤ g * ∑ j, c j ^ 2)
    {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∑ j, (∫ x, ⟪f x, q j x⟫) ^ 2 ≤ g * ∫ x, ‖f x‖ ^ 2 := by
  have key := PDE.Analysis.sum_sq_inner_le_of_gram_le (fun j ↦ massField (q j) (hq j)) hg
    (fun c ↦ by
      rw [PDE.Analysis.dotProduct_gram_mulVec, norm_sq_sum_smul_massField q hq c]
      exact h c) (massField f hf)
  simpa only [inner_massField_comm, norm_sq_massField] using key

/-- **The norm of a finite-rank map from upper matrices**, on functions. Let `U` be above the
Gram matrix of the fields `qⱼ` and `V` above that of the fields `Xⱼ`, in the order of quadratic
forms, with `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x` and `U` onto. Then
`∫ |∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ|² ≤ t ∫ |f|²` for every square integrable `f`. This is the spectral bound
of Remark 8 of Hou, Wang and Yang, as their code tests it. -/
theorem integral_norm_sq_sum_coord_smul_le_of_upper (q X : ι → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {U V : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι → ℝ, ∫ y, ‖∑ k, x k • q k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι → ℝ, ∫ y, ‖∑ k, c k • X k y‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∫ y, ‖∑ j, (∫ z, ⟪f z, q j z⟫) • X j y‖ ^ 2 ≤ t * ∫ y, ‖f y‖ ^ 2 := by
  have key := PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper
    (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) ht
    (fun x ↦ (norm_sq_sum_smul_massField q hq x).trans_le (hU x))
    (fun c ↦ (norm_sq_sum_smul_massField X hX c).trans_le (hV c)) hcert hsurj (massField f hf)
  simpa only [inner_massField_comm, norm_sq_massField, norm_sq_sum_smul_massField X hX]
    using key

/-- **The norm of a finite-rank map with several columns from upper matrices**, on functions.
The fields `Xⱼ` have columns `X j i`, `i` in a finite type, such as the three columns of a
gradient. Let `U` be above the Gram matrix of the `qⱼ` and `V` above the sum over the columns
of the Gram matrices of the `X · i`, with `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x` and `U` onto.
Then `∑ᵢ ∫ |∑ⱼ (∫ ⟨f, qⱼ⟩) X j i|² ≤ t ∫ |f|²`. -/
theorem integral_sum_norm_sq_sum_coord_smul_le_of_upper {μ : Type*} [Fintype μ]
    (q : ι → ℝ^n → ℝ^n) (X : ι → μ → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j i, MemLp (X j i) 2 volume)
    {U V : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hU : ∀ x : ι → ℝ, ∫ y, ‖∑ k, x k • q k y‖ ^ 2 ≤ x ⬝ᵥ U *ᵥ x)
    (hV : ∀ c : ι → ℝ, ∑ i, ∫ y, ‖∑ k, c k • X k i y‖ ^ 2 ≤ c ⬝ᵥ V *ᵥ c)
    (hcert : ∀ x : ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hsurj : Function.Surjective U.mulVec) {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∑ i, ∫ y, ‖∑ j, (∫ z, ⟪f z, q j z⟫) • X j i y‖ ^ 2 ≤ t * ∫ y, ‖f y‖ ^ 2 := by
  -- the columns of a field side by side, as one vector of a Hilbert space
  let b : ι → PiLp 2 fun _ : μ ↦ PiLp 2 fun _ : Fin n ↦ DerivLp n 2 Set.univ :=
    fun j ↦ WithLp.toLp 2 fun i ↦ massField (X j i) (hX j i)
  have hb (c : ι → ℝ) : ‖∑ j, c j • b j‖ ^ 2 = ∑ i, ∫ y, ‖∑ j, c j • X j i y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← norm_sq_sum_smul_massField (fun j ↦ X j i) (fun j ↦ hX j i) c]
    congr 2
    simp [b]
  have key := PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper
    (fun j ↦ massField (q j) (hq j)) b ht
    (fun x ↦ (norm_sq_sum_smul_massField q hq x).trans_le (hU x))
    (fun c ↦ (hb c).trans_le (hV c)) hcert hsurj (massField f hf)
  rw [hb] at key
  simpa only [inner_massField_comm, norm_sq_massField] using key

/-- **The trace bound of a finite-rank map**, on functions (Hou, Wang and Yang, Remark 8):
`∫ |∑ⱼ (∫ ⟨f, qⱼ⟩) Xⱼ|² ≤ (∑ᵢⱼ (∫ ⟨qᵢ, qⱼ⟩) (∫ ⟨Xᵢ, Xⱼ⟩)) ∫ |f|²` for every square integrable
`f`. The sum is the trace of the product of the two Gram matrices. -/
theorem integral_norm_sq_sum_coord_smul_le_trace (q X : ι → ℝ^n → ℝ^n)
    (hq : ∀ j, MemLp (q j) 2 volume) (hX : ∀ j, MemLp (X j) 2 volume)
    {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume) :
    ∫ y, ‖∑ j, (∫ z, ⟪f z, q j z⟫) • X j y‖ ^ 2 ≤
      (∑ i, ∑ j, (∫ y, ⟪q i y, q j y⟫) * ∫ y, ⟪X i y, X j y⟫) * ∫ y, ‖f y‖ ^ 2 := by
  have key := PDE.Analysis.norm_sum_inner_smul_sq_le
    (fun j ↦ massField (q j) (hq j)) (fun j ↦ massField (X j) (hX j)) (massField f hf)
  have hc (j : ι) : ⟪massField (q j) (hq j), massField f hf⟫ = ∫ z, ⟪f z, q j z⟫ :=
    inner_massField_comm (hq j) hf
  simp only [hc] at key
  simpa only [inner_massField_massField, norm_sq_massField, norm_sq_sum_smul_massField X hX]
    using key

/-- **The quadratic form of a finite-rank map from its norm**: if
`∫ |∑ⱼ cⱼ Xⱼ|² ≤ s² ∫ |f|²` for the coefficients `cⱼ` and `s ≥ 0`, then
`|∑ⱼ cⱼ ∫ ⟨Xⱼ, f⟩| ≤ s ∫ |f|²`, by the Cauchy-Schwarz inequality. -/
theorem abs_sum_coord_mul_integral_inner_le (X : ι → ℝ^n → ℝ^n)
    (hX : ∀ j, MemLp (X j) 2 volume) (c : ι → ℝ) {s : ℝ} (hs : 0 ≤ s)
    {f : ℝ^n → ℝ^n} (hf : MemLp f 2 volume)
    (h : ∫ y, ‖∑ j, c j • X j y‖ ^ 2 ≤ s ^ 2 * ∫ y, ‖f y‖ ^ 2) :
    |∑ j, c j * ∫ y, ⟪X j y, f y⟫| ≤ s * ∫ y, ‖f y‖ ^ 2 := by
  have hsum : ∑ j, c j * ∫ y, ⟪X j y, f y⟫ =
      ⟪∑ j, c j • massField (X j) (hX j), massField f hf⟫ := by
    rw [PDE.Analysis.inner_sum_smul_left]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_massField_massField]
  have hT : ‖∑ j, c j • massField (X j) (hX j)‖ ^ 2 ≤ (s * ‖massField f hf‖) ^ 2 := by
    rw [norm_sq_sum_smul_massField X hX c, mul_pow, norm_sq_massField]
    exact h
  have hT' : ‖∑ j, c j • massField (X j) (hX j)‖ ≤ s * ‖massField f hf‖ :=
    abs_le_of_sq_le_sq' hT (mul_nonneg hs (norm_nonneg _)) |>.2
  rw [hsum, ← norm_sq_massField f hf]
  calc |⟪∑ j, c j • massField (X j) (hX j), massField f hf⟫|
      ≤ ‖∑ j, c j • massField (X j) (hX j)‖ * ‖massField f hf‖ := abs_real_inner_le_norm _ _
    _ ≤ s * ‖massField f hf‖ * ‖massField f hf‖ :=
        mul_le_mul_of_nonneg_right hT' (norm_nonneg _)
    _ = s * ‖massField f hf‖ ^ 2 := by ring

end NavierStokes.Selfsimilar
