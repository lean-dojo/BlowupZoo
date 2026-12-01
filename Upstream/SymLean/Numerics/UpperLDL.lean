/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.CenterLDL
public import Upstream.SymLean.Numerics.MatrixPerturbation
public import Upstream.SymLean.Numerics.UpperTestMatrix
public import Upstream.SymLean.Numerics.SandwichLDL
public import CAS.Numerics.SandwichCheck
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The upper-matrix certificate of a Gram spectral bound, checked by two `LDLᵀ` tests

## Motivation

A bound `λ_max(W^{1/2} K W^{1/2}) ≤ t` for a Gram matrix `W` that is known only through an
enclosure is certified with upper matrices: `W ≤ U`, `K ≤ V` and `t U - Uᵀ V U ⪰ 0`, with `U`
invertible. For dyadic matrices `U = M_U / 2^s` and `V = M_V / 2^s`, which integer tests give the
last two facts?

## The idea

Two tests. The first is the `LDLᵀ` check of `M_U / 2^s` with a positive shift, which makes `U`
positive definite, hence onto. The second is the `LDLᵀ` check of the integer matrix

`N = t_n 2^{2s} M_U - t_d M_Uᵀ M_V M_U`,

which is `t_d 2^{3s} (t U - Uᵀ V U)` for `t = t_n / t_d`. A nonnegative form of `N` is the
inequality `(U x)ᵀ V (U x) ≤ t xᵀ U x`. Both tests are Gershgorin's condition on the residual of
an untrusted factor, in exact integers.

For a Gram matrix `W` of two families side by side and `K = ½ [[0, 1], [1, 0]]`, the bound
`|(W y)ᵀ K (W y)| ≤ t yᵀ W y` needs the test for `K` and for `-K`. The product `K U` exchanges
the two blocks of rows of `U`, so the two test matrices are formed with `n` products for each
entry (`swapTestMatrix`). The upper matrix `U` of a block matrix comes from one radius for each
block and a weight `q` of the second block in the Schur test.

## Main results

All for every size `n` and all integer matrices (scope: all).

* `dyadicMatrix M s`: the real matrix `M / 2^s`.
* `dotProduct_dyadicMatrix_test`: the form of `N = upperTestMatrix M_U M_V s t_n t_d` is
  `2^{3s} (t_n xᵀ U x - t_d (U x)ᵀ V (U x))`.
* `upperTestMatrix_eq_sandwichResidual`, `upperTestMatrix_eq_sandwichNumerator`,
  `ldltCheck_upperTestMatrix_of_sandwichCheck`: for a symmetric `M_U`, `N` is `sandwichResidual`
  of `SandwichLDL.lean` at equal scales and the numerator of SymLean's `sandwichCheck`, and a
  passing `sandwichCheck` is a passing check of `N`.
* `upperCertificate_of_ldltCheck`, `upperCertificate_of_sandwichCheck`: two passing checks give
  `(U x)ᵀ V (U x) ≤ (t_n / t_d) xᵀ U x` for all `x`, and `U` onto. The second check is the
  `LDLᵀ` check of `N`, or SymLean's `sandwichCheck` with its stored product.
* `upperCertificate_submatrix_of_ldltCheck`: the same for matrices read through an equivalence
  of the index type with `Fin n`.
* `swapTestMatrix_eq`: `swapTestMatrix M_U s t_n t_d ε` is `upperTestMatrix` at `ε` times
  `swapMatrix`; `swapIndex_eq_finAddFlip`: the exchange of the blocks is Mathlib's `finAddFlip`.
* `abs_dotProduct_swap_mulVec_le_of_ldltCheck`: for a symmetric `W ≤ U` with a nonnegative form
  on a sum type and `K = ½ [[0, 1], [1, 0]]`, three checks give `|(W y)ᵀ K (W y)| ≤ t yᵀ W y`.
* `dotProduct_mulVec_le_submatrix_dyadicMatrix_add`: the upper matrix of an entrywise enclosure
  with weights, for a reindexed centre.
* `dotProduct_fromBlocks_mulVec_le_submatrix_dyadicMatrix_add`: the upper matrix of a block
  matrix `[[A, B], [Bᵀ, C]]` from one radius for each block.
* `dotProduct_mulVec_le_dyadicMatrix_add`: a matrix whose entries are within `r` of `M / 2^s`
  lies below `(M + w I) / 2^s` in the order of forms when `n r ≤ w / 2^s`, with room `e` when
  `n r + e ≤ w / 2^s`.

## Relations

The integer matrices are defined in `UpperTestMatrix.lean`. The checks are `ldltCheck` of
`CAS/Numerics/MatrixPositivity.lean` with `quadForm_ge_of_ldltCheck`, and `U` is onto by
`mulVec_surjective_of_ldltCheck` (`SandwichLDL.lean`). The conclusion is the pair of
hypotheses `hcert`, `hU` of `dotProduct_mulVec_mulVec_le_of_upper` (`MatrixPerturbation.lean`),
which is the test `verify_gram_spectrum` of the code of Hou, Wang and Yang for
arXiv:2509.25116v3 (`docs/technical_notes/matrix_func.md`, "Symmetric and Gram spectral
certificates"); their code factors interval matrices, here the factors are checked at exact
dyadic upper matrices. The block `K` of the last theorem is `PDE.Analysis.Operator.swapHalf` of
PDEAtlas, by definition. The module belongs next to `CenterLDL.lean`, whose two theorems write
the matrix `M / 2^s` inline.

Three forms of the test `t U - U V U ⪰ 0` now exist, and one should stay.

* SymLean's `sandwichCheck` (`CAS/Numerics/SandwichCheck.lean`) takes a dyadic threshold and the
  product `U V` as data, which it compares in the kernel. With `t_d M_V` in the place of `M_V`
  and the threshold `t_n` it tests `t_d (t U - U V U)` for a rational `t = t_n / t_d`:
  `upperTestMatrix` is then its numerator (`upperTestMatrix_eq_sandwichNumerator`), and its
  check gives the check of this module (`ldltCheck_upperTestMatrix_of_sandwichCheck`). The
  stored product costs `n³` products where `upperTestMatrix` costs `n⁴`.
* `SandwichLDL.lean` has the integer matrix with a scale for each of `U` and `V`,
  `sandwichResidual` (`upperTestMatrix_eq_sandwichResidual`), and its certificate at the shift
  `0` and the scale `2a + b` of the factor. The stored factors of the November tests pass that
  check too: their scale is `90 = 2·30 + 30`, and a check that passes with a shift `τ ≥ 0`
  passes with the shift `0`.
* This module: one scale, any nonnegative shift, the product formed in the kernel, and the form
  `swapTestMatrix` for the block `K`. For a general `V` the certificate of this module takes
  the test of `sandwichCheck` (`upperCertificate_of_sandwichCheck`). For the block `K` the
  stored product would be a second copy of `M_U` with its blocks exchanged, and
  `swapTestMatrix` reads it from `M_U` in place.

`NavierStokes.Nonuniqueness.Determinant.dyadicMatrix` with `shiftDiagNumerator`
(`Determinant/Certificate.lean`) is the matrix `dyadicMatrix` in the formalization of the first
version of the paper; that module is not changed here, and one of the two definitions goes
when this one is in SymLean.

## What stays open

The dense check costs `n³` integer operations for each test. The kernel forms an entry of
`upperTestMatrix` with `n²` products, which is `n⁴` for the matrix; `swapTestMatrix` needs `n³`.
For matrices of the size of a trial space the packed checks of `PackedLDL` are the tool, and
their form of this certificate is not written.
-/

@[expose] public section

open Finset Matrix CAS.Analysis.Matrix

namespace CAS.Numerics

variable {n : ℕ}

/-- The real matrix `M / 2^s` of an integer matrix `M`. -/
noncomputable def dyadicMatrix (M : Fin n → Fin n → ℤ) (s : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (M i j : ℝ) / 2 ^ s

/-- The dyadic matrix is the integer matrix divided by `2^s`. -/
theorem dyadicMatrix_eq_smul (M : Fin n → Fin n → ℤ) (s : ℕ) :
    dyadicMatrix M s = ((2 : ℝ) ^ s)⁻¹ • Matrix.of fun i j ↦ (M i j : ℝ) := by
  ext i j
  simp only [dyadicMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The test matrix over the reals is `t_n 2^{2s} M_U - t_d M_Uᵀ (M_V M_U)`. -/
private theorem of_upperTestMatrix (MU MV : Fin n → Fin n → ℤ) (s tn td : ℕ) :
    (Matrix.of fun i j ↦ (upperTestMatrix MU MV s tn td i j : ℝ)) =
      ((tn : ℝ) * 2 ^ (2 * s)) • (Matrix.of fun i j ↦ (MU i j : ℝ)) -
        (td : ℝ) • ((Matrix.of fun i j ↦ (MU i j : ℝ))ᵀ *
          ((Matrix.of fun i j ↦ (MV i j : ℝ)) * Matrix.of fun i j ↦ (MU i j : ℝ))) := by
  ext i j
  simp only [upperTestMatrix, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul]
  push_cast
  ring

/-- **The two integer test matrices agree**: for a symmetric `M_U` and one scale `s`,
`upperTestMatrix M_U M_V s t_n t_d` is `sandwichResidual M_U M_V s s t_n t_d`, entry by entry.
The first sums `M_Uᵀ M_V M_U` and the second `M_U M_V M_U`. -/
theorem upperTestMatrix_eq_sandwichResidual {MU MV : Fin n → Fin n → ℤ}
    (hsymm : ∀ i j, MU i j = MU j i) (s tn td : ℕ) :
    upperTestMatrix MU MV s tn td = sandwichResidual MU MV s s tn td := by
  funext i j
  have e : ∑ k, MU k i * ∑ l, MV k l * MU l j = ∑ l, (∑ k, MU i k * MV k l) * MU l j := by
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [hsymm k i]
    ring
  simp only [upperTestMatrix, sandwichResidual, e, two_mul]

/-- **The test matrix is the numerator of SymLean's sandwich check**: for a symmetric `M_U` and
the product `P = M_U (t_d M_V)`, `upperTestMatrix M_U M_V s t_n t_d` is
`sandwichNumerator M_U P t_n s s 0`, entry by entry. -/
theorem upperTestMatrix_eq_sandwichNumerator {MU MV P : Fin n → Fin n → ℤ}
    (hsymm : ∀ i j, MU i j = MU j i) {td : ℕ}
    (hP : ∀ i j, P i j = ∑ k, MU i k * (td * MV k j)) (s tn : ℕ) :
    upperTestMatrix MU MV s tn td = sandwichNumerator MU P tn s s 0 := by
  funext i j
  have e : ∑ l, P i l * MU l j = td * ∑ k, MU k i * ∑ l, MV k l * MU l j := by
    simp only [hP, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun l _ ↦ ?_
    rw [hsymm k i]
    ring
  simp only [upperTestMatrix, sandwichNumerator, e, pow_zero, one_mul, two_mul]
  ring

/-- **A passing sandwich check of SymLean is a passing check of the test matrix**: for a
symmetric `M_U`, `sandwichCheck` with `t_d M_V` in the place of `M_V`, the stored product `P`
and the threshold `t_n` gives `ldltCheck` of `upperTestMatrix M_U M_V s t_n t_d` at the scale
`3s`, with a nonnegative shift. So `upperCertificate_of_ldltCheck` accepts the tests of
`sandwichCheck`. -/
theorem ldltCheck_upperTestMatrix_of_sandwichCheck {MU MV P L : Fin n → Fin n → ℤ}
    {d : Fin n → ℕ} {s tn td : ℕ} {τ : ℚ} (hsymm : ∀ i j, MU i j = MU j i)
    (h : sandwichCheck (fun i j ↦ (td : ℤ) * MV i j) MU P L d tn s s 0 τ = true) :
    ldltCheck (upperTestMatrix MU MV s tn td) L d (0 + 2 * s + s) τ = true ∧ 0 ≤ τ := by
  simp only [sandwichCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hBA, hτ⟩, hl⟩ := h
  rw [upperTestMatrix_eq_sandwichNumerator hsymm hBA]
  exact ⟨hl, hτ⟩

/-- **The form of the test matrix**: with `U = M_U / 2^s` and `V = M_V / 2^s`,
`∑ᵢⱼ Nᵢⱼ xᵢ xⱼ = 2^{3s} (t_n xᵀ U x - t_d (U x)ᵀ V (U x))`. -/
theorem dotProduct_dyadicMatrix_test (MU MV : Fin n → Fin n → ℤ) (s tn td : ℕ)
    (x : Fin n → ℝ) :
    ∑ i, ∑ j, (upperTestMatrix MU MV s tn td i j : ℝ) * x i * x j =
      2 ^ (3 * s) * (tn * (x ⬝ᵥ dyadicMatrix MU s *ᵥ x) -
        td * ((dyadicMatrix MU s *ᵥ x) ⬝ᵥ dyadicMatrix MV s *ᵥ (dyadicMatrix MU s *ᵥ x))) := by
  have hc : (2 : ℝ) ^ s ≠ 0 := by positivity
  have h := sum_sum_mul_mul_eq_dotProduct_mulVec
    (Matrix.of fun i j ↦ (upperTestMatrix MU MV s tn td i j : ℝ)) x
  simp only [Matrix.of_apply] at h
  rw [h, of_upperTestMatrix, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul,
    smul_mulVec, dotProduct_smul, ← Matrix.mul_assoc, dotProduct_transpose_mul_mul_mulVec,
    dyadicMatrix_eq_smul MU, dyadicMatrix_eq_smul MV]
  simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, mulVec_smul, smul_eq_mul]
  rw [show (2 : ℝ) ^ (3 * s) = (2 ^ s) ^ 3 by rw [← pow_mul, mul_comm],
    show (2 : ℝ) ^ (2 * s) = (2 ^ s) ^ 2 by rw [← pow_mul, mul_comm]]
  field_simp

/-- **The upper-matrix certificate from two `LDLᵀ` checks.** Let `U = M_U / 2^s` and
`V = M_V / 2^s`, and let `t_d > 0`. If the check of `M_U / 2^s` passes with a positive shift and
the check of the test matrix `t_n 2^{2s} M_U - t_d M_Uᵀ M_V M_U` passes with a nonnegative
shift, then `(U x)ᵀ V (U x) ≤ (t_n / t_d) xᵀ U x` for every `x`, and `U` is onto. These are the
two hypotheses on `U` and `V` of `dotProduct_mulVec_mulVec_le_of_upper`. No symmetry of `M_U` is
asked. -/
theorem upperCertificate_of_ldltCheck {MU MV LU LN : Fin n → Fin n → ℤ} {dU dN : Fin n → ℕ}
    {s sN tn td : ℕ} {τU τN : ℚ}
    (hU : ldltCheck MU LU dU s τU = true) (hτU : 0 < τU)
    (hN : ldltCheck (upperTestMatrix MU MV s tn td) LN dN sN τN = true) (hτN : 0 ≤ τN)
    (htd : 0 < td) :
    (∀ x : Fin n → ℝ,
      (dyadicMatrix MU s *ᵥ x) ⬝ᵥ dyadicMatrix MV s *ᵥ (dyadicMatrix MU s *ᵥ x) ≤
        (tn : ℝ) / td * (x ⬝ᵥ dyadicMatrix MU s *ᵥ x)) ∧
      Function.Surjective (dyadicMatrix MU s).mulVec := by
  constructor
  · intro x
    -- the form of the integer test matrix is nonnegative
    have hform := quadForm_ge_of_ldltCheck _ LN dN sN τN hN x
    have h0 : (0 : ℝ) ≤ ∑ i, ∑ j, (upperTestMatrix MU MV s tn td i j : ℝ) * x i * x j := by
      have hc : (0 : ℝ) < 2 ^ sN := by positivity
      have hτ : (0 : ℝ) ≤ (τN : ℝ) * ∑ i, x i ^ 2 :=
        mul_nonneg (by exact_mod_cast hτN) (sum_nonneg fun i _ ↦ sq_nonneg _)
      have e : ∑ i, ∑ j, ((upperTestMatrix MU MV s tn td i j : ℝ) / 2 ^ sN) * x i * x j =
          ((2 : ℝ) ^ sN)⁻¹ * ∑ i, ∑ j, (upperTestMatrix MU MV s tn td i j : ℝ) * x i * x j := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
      rw [e] at hform
      exact nonneg_of_mul_nonneg_right (hτ.trans hform) (inv_pos.mpr hc)
    rw [dotProduct_dyadicMatrix_test] at h0
    have htd' : (0 : ℝ) < td := by exact_mod_cast htd
    have h1 : (0 : ℝ) ≤ tn * (x ⬝ᵥ dyadicMatrix MU s *ᵥ x) -
        td * ((dyadicMatrix MU s *ᵥ x) ⬝ᵥ dyadicMatrix MV s *ᵥ (dyadicMatrix MU s *ᵥ x)) :=
      nonneg_of_mul_nonneg_right h0 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ htd']
    linarith
  · exact mulVec_surjective_of_ldltCheck hU hτU

/-- **The upper-matrix certificate from SymLean's sandwich check.** Let `U = M_U / 2^s` with
`M_U` symmetric and `V = M_V / 2^s`, and let `t_d > 0`. If the `LDLᵀ` check of `M_U` passes with
a positive shift and `sandwichCheck` passes for `t_d M_V` at the threshold `t_n`, with the
stored product `P = M_U (t_d M_V)`, then `(U x)ᵀ V (U x) ≤ (t_n / t_d) xᵀ U x` for every `x`,
and `U` is onto. -/
theorem upperCertificate_of_sandwichCheck {MU MV P LU LN : Fin n → Fin n → ℤ}
    {dU dN : Fin n → ℕ} {s tn td : ℕ} {τU τN : ℚ} (hsymm : ∀ i j, MU i j = MU j i)
    (hU : ldltCheck MU LU dU s τU = true) (hτU : 0 < τU)
    (hN : sandwichCheck (fun i j ↦ (td : ℤ) * MV i j) MU P LN dN tn s s 0 τN = true)
    (htd : 0 < td) :
    (∀ x : Fin n → ℝ,
      (dyadicMatrix MU s *ᵥ x) ⬝ᵥ dyadicMatrix MV s *ᵥ (dyadicMatrix MU s *ᵥ x) ≤
        (tn : ℝ) / td * (x ⬝ᵥ dyadicMatrix MU s *ᵥ x)) ∧
      Function.Surjective (dyadicMatrix MU s).mulVec := by
  obtain ⟨h, hτ⟩ := ldltCheck_upperTestMatrix_of_sandwichCheck hsymm hN
  exact upperCertificate_of_ldltCheck hU hτU h hτ htd

/-! ### Upper matrices from entrywise enclosures at a dyadic centre -/

/-- The dyadic matrix of a centre with a shift on the diagonal is the dyadic matrix of the
centre plus the shift times the identity. -/
theorem dyadicMatrix_add_diagonal (M : Fin n → Fin n → ℤ) (s w : ℕ) :
    dyadicMatrix (fun i j ↦ M i j + if i = j then (w : ℤ) else 0) s =
      dyadicMatrix M s + ((w : ℝ) / 2 ^ s) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext i j
  by_cases h : i = j <;> simp [dyadicMatrix, h, add_div]

/-- **An upper matrix from an entrywise enclosure.** If every entry of `A` is within `r` of the
dyadic centre `M / 2^s` and `n r + e ≤ w / 2^s`, then `xᵀ A x + e |x|² ≤ xᵀ ((M + w I) / 2^s) x`
for every `x`. The Schur test with equal weights bounds the form of `A - M / 2^s` by `n r |x|²`;
the number `e` is room for a further term of the form. -/
theorem dotProduct_mulVec_le_dyadicMatrix_add {A : Matrix (Fin n) (Fin n) ℝ}
    {M : Fin n → Fin n → ℤ} {s w : ℕ} {r e : ℝ}
    (hA : ∀ i j, |A i j - (M i j : ℝ) / 2 ^ s| ≤ r) (hw : n * r + e ≤ (w : ℝ) / 2 ^ s)
    (x : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ x + e * (x ⬝ᵥ x) ≤
      x ⬝ᵥ dyadicMatrix (fun i j ↦ M i j + if i = j then (w : ℤ) else 0) s *ᵥ x := by
  have h1 := dotProduct_mulVec_le_upperMatrix (A := A) (C := dyadicMatrix M s)
    (E := Matrix.of fun _ _ ↦ r) (p := fun _ ↦ (1 : ℝ)) (fun i j ↦ hA i j) (fun _ ↦ one_pos) x
  rw [upperMatrix, add_mulVec, dotProduct_add, dotProduct_diagonal_mulVec] at h1
  have hsw : ∀ i : Fin n, schurWeight (Matrix.of fun _ _ ↦ r) (fun _ ↦ (1 : ℝ)) i = n * r := by
    intro i
    simp only [schurWeight, Matrix.of_apply, mul_one, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  have h2 : ∑ i, schurWeight (Matrix.of fun _ _ ↦ r) (fun _ ↦ (1 : ℝ)) i * x i ^ 2 +
      e * (x ⬝ᵥ x) ≤ (w : ℝ) / 2 ^ s * (x ⬝ᵥ x) := by
    simp only [hsw]
    rw [← mul_sum, sum_sq_eq_dotProduct, ← add_mul]
    exact mul_le_mul_of_nonneg_right hw (dotProduct_self_star_nonneg x)
  rw [dyadicMatrix_add_diagonal, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul]
  linarith

/-! ### Reindexed matrices and block matrices on a sum type -/

section Reindex

variable {ι : Type*} [Fintype ι]

/-- **The upper-matrix certificate for reindexed matrices.** The conclusion of
`upperCertificate_of_ldltCheck` holds for the matrices `U` and `V` read through an equivalence
`e : ι ≃ Fin n`, for example for block matrices on a sum type. -/
theorem upperCertificate_submatrix_of_ldltCheck {MU MV LU LN : Fin n → Fin n → ℤ}
    {dU dN : Fin n → ℕ} {s sN tn td : ℕ} {τU τN : ℚ} (e : ι ≃ Fin n)
    (hU : ldltCheck MU LU dU s τU = true) (hτU : 0 < τU)
    (hN : ldltCheck (upperTestMatrix MU MV s tn td) LN dN sN τN = true) (hτN : 0 ≤ τN)
    (htd : 0 < td) :
    (∀ x : ι → ℝ,
      ((dyadicMatrix MU s).submatrix e e *ᵥ x) ⬝ᵥ
          (dyadicMatrix MV s).submatrix e e *ᵥ ((dyadicMatrix MU s).submatrix e e *ᵥ x) ≤
        (tn : ℝ) / td * (x ⬝ᵥ (dyadicMatrix MU s).submatrix e e *ᵥ x)) ∧
      Function.Surjective ((dyadicMatrix MU s).submatrix e e).mulVec := by
  obtain ⟨hc, hs⟩ := upperCertificate_of_ldltCheck (MV := MV) hU hτU hN hτN htd
  constructor
  · intro x
    have h := hc (x ∘ e.symm)
    have e1 : ((dyadicMatrix MU s *ᵥ (x ∘ e.symm)) ∘ e) ∘ e.symm =
        dyadicMatrix MU s *ᵥ (x ∘ e.symm) := by
      funext i
      simp only [Function.comp, Equiv.apply_symm_apply]
    simp only [submatrix_mulVec_equiv, e1]
    rw [comp_equiv_dotProduct_comp_equiv, ← comp_equiv_symm_dotProduct]
    exact h
  · intro y
    obtain ⟨z, hz⟩ := hs (y ∘ e.symm)
    refine ⟨z ∘ e, ?_⟩
    have e1 : (z ∘ e) ∘ e.symm = z := by
      funext i
      simp only [Function.comp, Equiv.apply_symm_apply]
    change (dyadicMatrix MU s).submatrix e e *ᵥ (z ∘ e) = y
    rw [submatrix_mulVec_equiv, e1]
    change dyadicMatrix MU s *ᵥ z = y ∘ e.symm at hz
    rw [hz]
    funext i
    simp only [Function.comp, Equiv.symm_apply_apply]

/-- **An upper matrix from an entrywise enclosure, with weights, for a reindexed centre.** Let
`A` be a matrix on `ι` whose entries are within `E` of the dyadic centre `M / 2^s` read through
`e : ι ≃ Fin n`, and let `p` be positive weights whose Schur weights of `E` are at most the
diagonal shifts `w / 2^s`. Then `xᵀ A x ≤ xᵀ U x` for the centre with the shifts added on the
diagonal, read through `e`. -/
theorem dotProduct_mulVec_le_submatrix_dyadicMatrix_add {A E : Matrix ι ι ℝ}
    {M : Fin n → Fin n → ℤ} {w : Fin n → ℕ} {s : ℕ} (e : ι ≃ Fin n) {p : ι → ℝ}
    (hp : ∀ k, 0 < p k) (hA : ∀ k l, |A k l - (M (e k) (e l) : ℝ) / 2 ^ s| ≤ E k l)
    (hw : ∀ k, schurWeight E p k ≤ (w (e k) : ℝ) / 2 ^ s) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤
      x ⬝ᵥ (dyadicMatrix (fun i j ↦ M i j + if i = j then (w i : ℤ) else 0) s).submatrix e e
        *ᵥ x := by
  classical
  have h1 := dotProduct_mulVec_le_upperMatrix (A := A) (C := (dyadicMatrix M s).submatrix e e)
    (E := E) (p := p) (fun k l ↦ hA k l) hp x
  rw [upperMatrix, add_mulVec, dotProduct_add, dotProduct_diagonal_mulVec] at h1
  have hU : (dyadicMatrix (fun i j ↦ M i j + if i = j then (w i : ℤ) else 0) s).submatrix e e =
      (dyadicMatrix M s).submatrix e e + diagonal fun k ↦ (w (e k) : ℝ) / 2 ^ s := by
    ext k l
    by_cases h : k = l
    · subst h
      simp [dyadicMatrix, add_div]
    · simp [dyadicMatrix, h, e.injective.ne h]
  rw [hU, add_mulVec, dotProduct_add, dotProduct_diagonal_mulVec]
  have h2 : ∑ k, schurWeight E p k * x k ^ 2 ≤ ∑ k, (w (e k) : ℝ) / 2 ^ s * x k ^ 2 :=
    sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hw k) (sq_nonneg _)
  linarith

end Reindex

/-- **An upper matrix of a block matrix from one radius for each block.** Let
`W = [[A, B], [Bᵀ, C]]` on `Fin m ⊕ Fin m`, and let the entries of `A`, `B`, `C` be within
`r₁₁`, `r₁₂`, `r₂₂` of the blocks of a dyadic centre `M / 2^s` on `Fin (m + m)` whose lower left
block is the transpose of the upper right one. Let `q > 0` be the weight of the second block in
the Schur test. If the diagonal shifts `w / 2^s` are at least `m (r₁₁ + r₁₂ q)` on the first
block and `m (r₁₂ + r₂₂ q) / q` on the second, then `xᵀ W x ≤ xᵀ U x` for the centre with the
shifts added on the diagonal. -/
theorem dotProduct_fromBlocks_mulVec_le_submatrix_dyadicMatrix_add {m s : ℕ}
    {A B C : Matrix (Fin m) (Fin m) ℝ} {M : Fin (m + m) → Fin (m + m) → ℤ}
    {w : Fin (m + m) → ℕ} {r₁₁ r₁₂ r₂₂ q : ℝ} (hq : 0 < q)
    (hA : ∀ i j, |A i j - (M (Fin.castAdd m i) (Fin.castAdd m j) : ℝ) / 2 ^ s| ≤ r₁₁)
    (hB : ∀ i j, |B i j - (M (Fin.castAdd m i) (Fin.natAdd m j) : ℝ) / 2 ^ s| ≤ r₁₂)
    (hM : ∀ i j, M (Fin.natAdd m i) (Fin.castAdd m j) = M (Fin.castAdd m j) (Fin.natAdd m i))
    (hC : ∀ i j, |C i j - (M (Fin.natAdd m i) (Fin.natAdd m j) : ℝ) / 2 ^ s| ≤ r₂₂)
    (hw₁ : ∀ i, m * (r₁₁ + r₁₂ * q) ≤ (w (Fin.castAdd m i) : ℝ) / 2 ^ s)
    (hw₂ : ∀ i, m * (r₁₂ + r₂₂ * q) ≤ q * ((w (Fin.natAdd m i) : ℝ) / 2 ^ s))
    (x : Fin m ⊕ Fin m → ℝ) :
    x ⬝ᵥ Matrix.fromBlocks A B Bᵀ C *ᵥ x ≤
      x ⬝ᵥ (dyadicMatrix (fun i j ↦ M i j + if i = j then (w i : ℤ) else 0) s).submatrix
        finSumFinEquiv finSumFinEquiv *ᵥ x := by
  refine dotProduct_mulVec_le_submatrix_dyadicMatrix_add finSumFinEquiv
    (E := Matrix.fromBlocks (Matrix.of fun _ _ ↦ r₁₁) (Matrix.of fun _ _ ↦ r₁₂)
      (Matrix.of fun _ _ ↦ r₁₂) (Matrix.of fun _ _ ↦ r₂₂))
    (p := Sum.elim (fun _ ↦ 1) (fun _ ↦ q)) ?_ ?_ ?_ x
  · rintro (i | i)
    · exact one_pos
    · exact hq
  · rintro (i | i) (j | j)
    · simpa using hA i j
    · simpa using hB i j
    · have h := hB j i
      rw [← hM i j] at h
      simpa using h
    · simpa using hC i j
  · rintro (i | i)
    · refine le_trans (le_of_eq ?_) (hw₁ i)
      simp only [schurWeight, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · have h := hw₂ i
      simp only [schurWeight, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        finSumFinEquiv_apply_right]
      rw [div_le_iff₀ (by positivity)]
      linarith

/-! ### The block `K = ½ [[0, 1], [1, 0]]` -/

/-- An index is the exchange of `k` exactly when the two differ by `m`. -/
theorem eq_swapIndex_iff (m : ℕ) (k l : Fin (m + m)) :
    l = swapIndex m k ↔ k.val + m = l.val ∨ l.val + m = k.val := by
  have hk := k.2
  have hl := l.2
  unfold swapIndex
  split_ifs with h
  · rw [Fin.ext_iff]
    change (l : ℕ) = (k : ℕ) + m ↔ _
    omega
  · rw [Fin.ext_iff]
    change (l : ℕ) = (k : ℕ) - m ↔ _
    omega

/-- The exchange of the two blocks is Mathlib's `finAddFlip` at equal sizes. -/
theorem swapIndex_eq_finAddFlip (m : ℕ) (k : Fin (m + m)) : swapIndex m k = finAddFlip k := by
  obtain ⟨k, hk⟩ := k
  unfold swapIndex
  split_ifs with h
  · rw [finAddFlip_apply_mk_left h]
    exact Fin.ext (Nat.add_comm _ _)
  · rw [finAddFlip_apply_mk_right (not_lt.mp h)]

/-- Row `k` of `swapMatrix` has one entry, `2^(s-1)` at the exchange of `k`. -/
theorem swapMatrix_apply (m s : ℕ) (k l : Fin (m + m)) :
    swapMatrix m s k l = if l = swapIndex m k then 2 ^ (s - 1) else 0 := by
  rw [swapMatrix]
  exact if_congr (eq_swapIndex_iff m k l).symm rfl rfl

/-- **The short test matrix of `ε K` is the test matrix**: `swapTestMatrix M_U s t_n t_d ε` is
`upperTestMatrix` at the integer matrix `ε` times `swapMatrix`, entry by entry. The inner sum of
`upperTestMatrix` has one term. -/
theorem swapTestMatrix_eq {m : ℕ} (MU : Fin (m + m) → Fin (m + m) → ℤ) (s tn td : ℕ) (ε : ℤ) :
    swapTestMatrix MU s tn td ε =
      upperTestMatrix MU (fun i j ↦ ε * swapMatrix m s i j) s tn td := by
  funext i j
  have h : ∀ k, ∑ l, ε * swapMatrix m s k l * MU l j =
      ε * 2 ^ (s - 1) * MU (swapIndex m k) j := by
    intro k
    simp only [swapMatrix_apply, mul_ite, ite_mul, mul_zero, zero_mul, sum_ite_eq', mem_univ,
      ↓reduceIte]
  have h2 : ∑ k, MU k i * (ε * 2 ^ (s - 1) * MU (swapIndex m k) j) =
      ε * 2 ^ (s - 1) * ∑ k, MU k i * MU (swapIndex m k) j := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  simp only [swapTestMatrix, upperTestMatrix, h, h2]
  ring

/-- The dyadic matrix of `swapMatrix`, read on the sum type, is `K = ½ [[0, 1], [1, 0]]`. -/
theorem submatrix_dyadicMatrix_swapMatrix (m : ℕ) {s : ℕ} (hs : 0 < s) :
    (dyadicMatrix (swapMatrix m s) s).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 := by
  have h2 : ((2 : ℝ) ^ (s - 1)) / 2 ^ s = 1 / 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ]
    field_simp
  ext (i | i) (j | j)
  · have hi := i.2
    have hj := j.2
    have hc : ¬((i : ℕ) + m = j ∨ (j : ℕ) + m = i) := by omega
    simp [dyadicMatrix, swapMatrix, hc]
  · by_cases hij : i = j
    · subst hij
      simp [dyadicMatrix, swapMatrix, h2]
    · have hv : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      have hi := i.2
      have hc : ¬(j : ℕ) + m + m = i := by omega
      simp [dyadicMatrix, swapMatrix, hij, hv, hc]
  · by_cases hij : i = j
    · subst hij
      simp [dyadicMatrix, swapMatrix, h2]
    · have hv : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
      have hj := j.2
      have hc : ¬(i : ℕ) + m + m = j := by omega
      have hv' : ¬(j : ℕ) = i := fun h ↦ hv h.symm
      simp [dyadicMatrix, swapMatrix, hij, hv', hc]
  · have hi := i.2
    have hj := j.2
    have hc : ¬(i : ℕ) + m = j := by omega
    have hc' : ¬(j : ℕ) + m = i := by omega
    simp [dyadicMatrix, swapMatrix, hc, hc']

/-- The dyadic matrix of `ε` times `swapMatrix`, read on the sum type, is `ε K`. -/
theorem submatrix_dyadicMatrix_mul_swapMatrix (m : ℕ) {s : ℕ} (hs : 0 < s) (ε : ℤ) :
    (dyadicMatrix (fun i j ↦ ε * swapMatrix m s i j) s).submatrix finSumFinEquiv
        finSumFinEquiv =
      (ε : ℝ) • Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 := by
  rw [← submatrix_dyadicMatrix_swapMatrix m hs]
  ext k l
  simp [dyadicMatrix, mul_div_assoc]

/-- **The two-sided test of the block `K = ½ [[0, 1], [1, 0]]`.** Let `W` be a symmetric matrix
on `Fin m ⊕ Fin m` with a nonnegative form, below the dyadic matrix `U = M_U / 2^s` in the order
of forms, with `s ≥ 1`, and let `t_d > 0`. If the `LDLᵀ` check of `M_U` passes with a positive
shift and the checks of the two test matrices of `K` and of `-K` at `t = t_n / t_d`
(`swapTestMatrix` at `1` and `-1`) pass with nonnegative shifts, then
`|(W y)ᵀ K (W y)| ≤ t yᵀ W y` for every `y`. This is the certificate of the numerical radius
`‖W^{1/2} K W^{1/2}‖ ≤ t` of Remark 8 of Hou, Wang and Yang, with both signs tested. -/
theorem abs_dotProduct_swap_mulVec_le_of_ldltCheck {m s sN tn td : ℕ}
    {MU LU LP LM : Fin (m + m) → Fin (m + m) → ℤ} {dU dP dM : Fin (m + m) → ℕ}
    {τU τP τM : ℚ} (hs : 0 < s)
    (hU : ldltCheck MU LU dU s τU = true) (hτU : 0 < τU)
    (hP : ldltCheck (swapTestMatrix MU s tn td 1) LP dP sN τP = true) (hτP : 0 ≤ τP)
    (hM : ldltCheck (swapTestMatrix MU s tn td (-1)) LM dM sN τM = true) (hτM : 0 ≤ τM)
    (htd : 0 < td)
    {W : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ} (hWsymm : W.IsSymm)
    (hW0 : ∀ x : Fin m ⊕ Fin m → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x)
    (hWU : ∀ x : Fin m ⊕ Fin m → ℝ, x ⬝ᵥ W *ᵥ x ≤
      x ⬝ᵥ (dyadicMatrix MU s).submatrix finSumFinEquiv finSumFinEquiv *ᵥ x)
    (y : Fin m ⊕ Fin m → ℝ) :
    |(W *ᵥ y) ⬝ᵥ Matrix.fromBlocks 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))
        ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 *ᵥ (W *ᵥ y)| ≤
      (tn : ℝ) / td * (y ⬝ᵥ W *ᵥ y) := by
  have ht : (0 : ℝ) ≤ (tn : ℝ) / td := by positivity
  rw [swapTestMatrix_eq] at hP hM
  obtain ⟨hcP, hsurj⟩ := upperCertificate_submatrix_of_ldltCheck (ι := Fin m ⊕ Fin m)
    (MV := fun i j ↦ 1 * swapMatrix m s i j) finSumFinEquiv hU hτU hP hτP htd
  obtain ⟨hcM, -⟩ := upperCertificate_submatrix_of_ldltCheck (ι := Fin m ⊕ Fin m)
    (MV := fun i j ↦ -1 * swapMatrix m s i j) finSumFinEquiv hU hτU hM hτM htd
  rw [submatrix_dyadicMatrix_mul_swapMatrix m hs] at hcP hcM
  simp only [Int.cast_one, one_smul] at hcP
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hcM
  have h1 := dotProduct_mulVec_mulVec_le_of_upper ht hWsymm hW0 hWU (fun _ ↦ le_rfl) hcP hsurj y
  have h2 := dotProduct_mulVec_mulVec_le_of_upper ht hWsymm hW0 hWU (fun _ ↦ le_rfl) hcM hsurj y
  rw [neg_mulVec, dotProduct_neg] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

end CAS.Numerics
