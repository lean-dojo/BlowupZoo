/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.CenterLDL
public import Mathlib.Algebra.BigOperators.Field

/-!
# The matrix inequality `U V U ⪯ t U` from a dense `LDLᵀ` check

## Motivation

The norm of a finite-rank map `f ↦ ∑ⱼ ⟨f, qⱼ⟩ Xⱼ` is at most `√t` when `U V U ⪯ t U` for
matrices `U`, `V` above the Gram matrices of the two families (Remark 8 of Hou, Wang and Yang,
arXiv:2509.25116v3, p. 33; their code tests exactly this). Which exact check certifies the
inequality for matrices with dyadic entries, and when is `U` onto, as the bound also needs?

## The idea

For `U = Uz / 2 ^ a`, `V = Vz / 2 ^ b` with integer matrices and `t = tn / td`, the matrix
`td (t U - U V U)` has integer entries on the scale `2 ^ (2 a + b)`. So the dense check runs on
it without any rounding, with shift `0`, and gives `0 ≤ xᵀ (t U - U V U) x`. For a symmetric
`U` the form `xᵀ U V U x` is `(U x)ᵀ V (U x)`. A passing check of `Uz` itself with a positive
shift gives `xᵀ U x ≥ τ |x|²`, so `U` is one to one, hence onto.

## Main results

All for every size `n` and all integer matrices (scope: all).

* `sandwichResidual Uz Vz a b tn td`: the integer matrix of `td (t U - U V U)`;
  `sandwichResidualN`: the same as a function of natural numbers, for `ldltProposal`.
* `dotProduct_mulVec_mulVec_le_of_ldltCheck`: `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x` from a
  passing check of the residual, for symmetric `Uz`.
* `mulVec_surjective_of_ldltCheck`: `x ↦ U x` is onto when the check of `Uz` passes with a
  positive shift.
* `floorUpper`, `dotProduct_mulVec_le_floorUpper` (all rational matrices, all `b`): an integer
  matrix on the grid `2 ^ (-b)` whose quadratic form is above that of a rational matrix, so that
  a rational upper matrix `V` can enter the check.

## Relations

The check is `ldltCheck` with `quadForm_ge_of_ldltCheck` (`CAS/Numerics/MatrixPositivity.lean`);
a factor for it can be computed by `ldltProposal` (`LDLProposal.lean`), or by `sandwichProposal`
(`SandwichProposal.lean`), which reads `U` and `V` once. The two conclusions are
the hypotheses `hcert` and `hsurj` of `PDE.Analysis.norm_sum_inner_smul_sq_le_of_upper` (staged,
`Upstream/PDEAtlas/Analysis/InnerProductSpace/FiniteRankNorms.lean`). `CenterLDL.lean` has the
check for a real matrix near an integer centre; here the matrices are exact, so no centre is
needed. The bound of `floorUpper` is the Schur test `dotProduct_mulVec_le_upperMatrix`
(`MatrixPerturbation.lean`) with the weights `1`.

## What stays open

`V` is not asked to be symmetric or positive. The entries of the residual have about
`2 a + b` more bits than those of `Uz`; the check is as heavy as that.
-/

@[expose] public section

open Finset Matrix CAS.Analysis.Matrix

namespace CAS.Numerics

/-- The integer matrix of `td (t U - U V U)` on the scale `2 ^ (2 a + b)`, for `t = tn / td`,
`U = Uz / 2 ^ a` and `V = Vz / 2 ^ b`. -/
def sandwichResidual {n : ℕ} (Uz Vz : Fin n → Fin n → ℤ) (a b : ℕ) (tn td : ℤ)
    (i j : Fin n) : ℤ :=
  tn * 2 ^ (a + b) * Uz i j - td * ∑ l, (∑ k, Uz i k * Vz k l) * Uz l j

/-- The integer matrix `sandwichResidual` as a function of natural numbers, zero outside
`n × n`: the form that a proposal of a factor reads (`ldltProposal`). -/
def sandwichResidualN {n : ℕ} (Uz Vz : Fin n → Fin n → ℤ) (a b : ℕ) (tn td : ℤ) (i j : ℕ) : ℤ :=
  if h : i < n ∧ j < n then sandwichResidual Uz Vz a b tn td ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- **`U V U ⪯ t U` from a dense `LDLᵀ` check.** For integer matrices `Uz` (symmetric) and `Vz`
with `U = Uz / 2 ^ a`, `V = Vz / 2 ^ b` and `t = tn / td`, `td > 0`: if the dense check of
`sandwichResidual Uz Vz a b tn td` passes with shift `0`, then
`(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`. -/
theorem dotProduct_mulVec_mulVec_le_of_ldltCheck {n : ℕ} {Uz Vz : Fin n → Fin n → ℤ} {a b : ℕ}
    {tn td : ℤ} (htd : 0 < td) (hsymm : ∀ i j, Uz i j = Uz j i) {L : Fin n → Fin n → ℤ}
    {d : Fin n → ℕ}
    (h : ldltCheck (sandwichResidual Uz Vz a b tn td) L d (2 * a + b) 0 = true)
    (x : Fin n → ℝ) :
    ((Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a) *ᵥ x) ⬝ᵥ
        (Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b) *ᵥ
          ((Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a) *ᵥ x) ≤
      (tn : ℝ) / td * (x ⬝ᵥ (Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a) *ᵥ x) := by
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a with hU
  set V : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Vz i j : ℝ) / 2 ^ b with hV
  have htdR : (0 : ℝ) < td := by exact_mod_cast htd
  have hUT : Uᵀ = U := by
    ext i j
    simp only [hU, Matrix.transpose_apply, Matrix.of_apply, hsymm j i]
  have key := quadForm_ge_of_ldltCheck _ L d (2 * a + b) 0 h x
  rw [Rat.cast_zero, zero_mul] at key
  have hM : (Matrix.of fun i j ↦ (sandwichResidual Uz Vz a b tn td i j : ℝ) / 2 ^ (2 * a + b)) =
      (tn : ℝ) • U - (td : ℝ) • (U * V * U) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, hU, hV,
      smul_eq_mul, sandwichResidual]
    push_cast
    have e : (2 : ℝ) ^ (2 * a + b) = 2 ^ a * 2 ^ b * 2 ^ a := by
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [e, sub_div, pow_add]
    congr 1
    · field_simp
    · rw [mul_div_assoc, sum_div]
      congr 1
      refine sum_congr rfl fun l _ ↦ ?_
      rw [sum_mul, sum_mul, sum_div]
      refine sum_congr rfl fun k _ ↦ ?_
      field_simp
  have hquad : ∑ i, ∑ j, ((sandwichResidual Uz Vz a b tn td i j : ℝ) / 2 ^ (2 * a + b)) *
      x i * x j = (tn : ℝ) * (x ⬝ᵥ U *ᵥ x) - (td : ℝ) * (x ⬝ᵥ (U * V * U) *ᵥ x) := by
    have e := sum_sum_mul_mul_eq_dotProduct_mulVec (Matrix.of fun i j ↦
      (sandwichResidual Uz Vz a b tn td i j : ℝ) / 2 ^ (2 * a + b)) x
    simp only [Matrix.of_apply] at e
    rw [e, hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hUVU : x ⬝ᵥ (U * V * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, hUT]
  rw [hquad, hUVU] at key
  rw [div_mul_eq_mul_div, le_div_iff₀ htdR]
  linarith

/-- **A matrix with a passing `LDLᵀ` check and a positive shift is onto.** For an integer matrix
`Uz` with `ldltCheck Uz L d a τ` and `τ > 0`, the map `x ↦ (Uz / 2 ^ a) x` is surjective. -/
theorem mulVec_surjective_of_ldltCheck {n : ℕ} {Uz L : Fin n → Fin n → ℤ} {d : Fin n → ℕ}
    {a : ℕ} {τ : ℚ} (h : ldltCheck Uz L d a τ = true) (hτ : 0 < τ) :
    Function.Surjective (Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a).mulVec := by
  set U : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ (Uz i j : ℝ) / 2 ^ a with hU
  have hτR : (0 : ℝ) < τ := by exact_mod_cast hτ
  have hinj : Function.Injective U.mulVec := by
    intro x y hxy
    have hz : U *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have key := quadForm_ge_of_ldltCheck Uz L d a τ h (x - y)
    have e := sum_sum_mul_mul_eq_dotProduct_mulVec U (x - y)
    simp only [hU, Matrix.of_apply] at e
    rw [e, ← hU, hz, dotProduct_zero] at key
    have hsq : ∑ i, (x - y) i ^ 2 = 0 := by
      have h0 : 0 ≤ ∑ i, (x - y) i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
      nlinarith
    funext i
    have hi := (sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg ((x - y) i)).mp hsq i (mem_univ i)
    have : (x - y) i = 0 := by simpa using hi
    simpa [sub_eq_zero] using this
  exact Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)

/-! ### An integer upper matrix of a rational matrix -/

/-- The entries of a rational matrix on the grid `2 ^ (-b)`, rounded down, with `n` units added
on the diagonal: an integer matrix whose quadratic form is above that of the rational one
(`dotProduct_mulVec_le_floorUpper`). -/
def floorUpper {n : ℕ} (Vq : Fin n → Fin n → ℚ) (b : ℕ) (i j : Fin n) : ℤ :=
  ⌊(2 ^ b : ℚ) * Vq i j⌋ + if i = j then (n : ℤ) else 0

/-- **The rounded matrix is above the rational one.** For every rational matrix `Vq` and every
`b`, `xᵀ Vq x ≤ xᵀ (floorUpper Vq b / 2 ^ b) x` for all `x`: rounding down moves each entry by
less than one unit, and `n` units on the diagonal pay for it by the Schur test. -/
theorem dotProduct_mulVec_le_floorUpper {n : ℕ} (Vq : Fin n → Fin n → ℚ) (b : ℕ)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (Matrix.of fun i j ↦ (Vq i j : ℝ)) *ᵥ x ≤
      x ⬝ᵥ (Matrix.of fun i j ↦ (floorUpper Vq b i j : ℝ) / 2 ^ b) *ᵥ x := by
  set C : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j ↦ ((⌊(2 ^ b : ℚ) * Vq i j⌋ : ℤ) : ℝ) / 2 ^ b with hC
  set E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ ↦ 1 / 2 ^ b with hE
  have hCE : ∀ i j, |(Matrix.of fun i j ↦ (Vq i j : ℝ)) i j - C i j| ≤ E i j := by
    intro i j
    obtain ⟨y, hy⟩ : ∃ y : ℚ, y = (2 ^ b : ℚ) * Vq i j := ⟨_, rfl⟩
    have h1 : ((⌊y⌋ : ℤ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast Int.floor_le y
    have h2 : (y : ℝ) < ((⌊y⌋ : ℤ) : ℝ) + 1 := by exact_mod_cast Int.lt_floor_add_one y
    have hyR : (y : ℝ) = 2 ^ b * (Vq i j : ℝ) := by
      rw [hy]
      push_cast
      ring
    have hid : (Matrix.of fun i j ↦ (Vq i j : ℝ)) i j - C i j =
        ((y : ℝ) - ((⌊y⌋ : ℤ) : ℝ)) / 2 ^ b := by
      simp only [hC, Matrix.of_apply]
      rw [← hy, hyR]
      field_simp
    rw [hid]
    simp only [hE, Matrix.of_apply]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ b)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [abs_le]
    constructor <;> linarith
  have h1 := dotProduct_mulVec_le_upperMatrix hCE (p := fun _ ↦ (1 : ℝ)) (fun _ ↦ one_pos) x
  refine h1.trans (le_of_eq ?_)
  have hw : schurWeight E (fun _ ↦ (1 : ℝ)) = fun _ ↦ (n : ℝ) / 2 ^ b := by
    funext i
    unfold schurWeight
    simp only [hE, Matrix.of_apply, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hU : (Matrix.of fun i j ↦ (floorUpper Vq b i j : ℝ) / 2 ^ b) =
      C + Matrix.diagonal fun _ : Fin n ↦ (n : ℝ) / 2 ^ b := by
    ext i j
    simp only [hC, floorUpper, Matrix.of_apply, Matrix.add_apply, Matrix.diagonal_apply]
    by_cases h : i = j
    · rw [ite_eq_left h, ite_eq_left h]
      push_cast
      ring
    · rw [ite_eq_right h, ite_eq_right h]
      push_cast
      ring
  rw [hU, upperMatrix, hw]


end CAS.Numerics
