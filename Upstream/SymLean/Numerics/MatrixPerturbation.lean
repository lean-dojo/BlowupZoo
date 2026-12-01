/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.Matrix.QuadraticFormBounds
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Field
import Mathlib.Tactic.Positivity.Finset

/-!
# Quadratic forms of a matrix known through a centre and a residue

## Motivation

A real matrix `A` is known only through a centre `C` with exact entries and a bound on `A - C`.
Which bound on the quadratic form of `C` carries over to `A`, and with which loss?

## The idea

The form of `A` is the form of `C` plus the form of `A - C`, so a bound `|xᵀ (A - C) x| ≤ r |x|²`
moves every bound on `C` to `A` with the loss `r`. Three bounds of the residue are used. The first
is the Frobenius norm of `A - C`. The second is an entrywise bound `|A - C| ≤ E` with a positive
vector `p`: since `2 |xᵢ xⱼ| ≤ (pⱼ / pᵢ) xᵢ² + (pᵢ / pⱼ) xⱼ²`, the form of the residue is at most
`∑ᵢ wᵢ xᵢ²` with the weights `wᵢ = (E p)ᵢ / pᵢ`. The third is the largest row sum of `E`, the
case `p = 1`. Adding the weights to the diagonal of `C` gives a matrix above `A` in the order of
quadratic forms, and subtracting them gives one below.

The same order gives a spectral certificate without square roots. Let `W` be symmetric and
positive semidefinite, `W ≤ U`, `K ≤ V` and `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`, with `U`
invertible and `t ≥ 0`. Then `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`. In the language of
eigenvalues this says `λmax(W^{1/2} K W^{1/2}) ≤ t`, also for singular `W` and indefinite `K`.

## Main results

* `abs_quadForm_le_schurWeight` (all matrices, all positive `p`): `|xᵀ D x| ≤ ∑ᵢ wᵢ xᵢ²` for
  `|D| ≤ E` entrywise.
* `dotProduct_mulVec_le_upperMatrix`, `lowerMatrix_dotProduct_mulVec_le`,
  `posSemidef_upperMatrix_sub` (all matrices): `C - diag(w) ≤ A ≤ C + diag(w)` as forms.
* `dotProduct_mulVec_ge_of_center`, `dotProduct_mulVec_le_of_center` (all matrices): a lower or
  upper bound `m` of the form of `C` and a residue bound `r` give the bound `m - r` or `m + r`
  for `A`.
* `posDef_of_center`, `posDef_of_center_abs_le` (all symmetric matrices): `A` is positive
  definite when `r < m`.
* `sq_dotProduct_mulVec_le` (all symmetric positive semidefinite forms): the Cauchy-Schwarz
  inequality `(xᵀ W y)² ≤ (xᵀ W x) (yᵀ W y)`.
* `dotProduct_mulVec_mulVec_le_of_upper` (all matrices as above): the spectral certificate
  `(W y)ᵀ K (W y) ≤ t yᵀ W y` from upper matrices.
* `dotProduct_mulVec_lt_of_posDef_smul_one_sub`, `quadFormLE_of_posSemidef_smul_one_sub` (all
  matrices): if `t I - A` is positive definite, every Rayleigh quotient of `A` is below `t`.

## Relations

The bounds of the residue by its Frobenius norm and by one entrywise constant are
`CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius` and `abs_quadForm_le_of_abs_le`; here they are
restated for `x ⬝ᵥ A *ᵥ x`, and the entrywise bound is refined to a matrix `E` of bounds.
`CAS.Analysis.Matrix.quadForm_ge_of_ldlt_add` is `dotProduct_mulVec_ge_of_center` for a centre of
the form `L D Lᵀ + τ I`. `CAS.Numerics.CenterLDL` feeds the centre bound from the exact `LDLᵀ`
checks, and `CAS.Numerics.MatrixEigenvalues` restates the conclusions for the eigenvalues of
Mathlib. In PDEAtlas, `PDE.Analysis.Operator.norm_sum_smul_sq_le_of_sandwich` is the certificate
`g B - B A B ⪰ 0` for the norm of a finite-rank map; `dotProduct_mulVec_mulVec_le_of_upper` is
the certificate `t U - Uᵀ V U ⪰ 0` in the other order, which also covers an indefinite `K`.

## What stays open

The upper-matrix certificate asks for an invertible `U`. For `U = W` singular the conclusion
still holds, by a limit `U = W + δ I`, which is not proved here. The statements are bounds of
quadratic forms. No statement here mentions a matrix square root.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, p. 33: the test of `K₆` by a
  numerical `LDLᵀ` decomposition with a small residue. <https://arxiv.org/abs/2509.25116v3>
* Siegfried M. Rump, "Verification methods: Rigorous results using floating-point arithmetic",
  *Acta Numerica* 19 (2010), pp. 287-449, <https://doi.org/10.1017/S096249291000005X>.
  Section 10.8: a factor of a shifted matrix with a bound on the residue.
-/

@[expose] public section

open Finset Matrix CAS.Analysis.Matrix

namespace CAS.Numerics

variable {ι : Type*} [Fintype ι]

/-! ### Forms of sums, differences and diagonal matrices -/

/-- A real vector that is not zero has a positive square sum `x ⬝ᵥ x`. -/
theorem dotProduct_self_pos_of_ne_zero {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have h0 : 0 ≤ x ⬝ᵥ x := by
    rw [← sum_sq_eq_dotProduct]
    exact sum_nonneg fun i _ ↦ sq_nonneg _
  exact lt_of_le_of_ne h0 fun h ↦ hx (dotProduct_self_eq_zero.mp h.symm)

/-- The difference of the quadratic forms of `A` and `C` is the form of the entries
`A i j - C i j`. -/
theorem dotProduct_mulVec_sub_dotProduct_mulVec (A C : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x = ∑ i, ∑ j, (A i j - C i j) * x i * x j := by
  rw [← sum_sum_mul_mul_eq_dotProduct_mulVec A x, ← sum_sum_mul_mul_eq_dotProduct_mulVec C x,
    ← sum_sub_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ ↦ by ring

/-- The quadratic form of a diagonal matrix is the weighted square sum `∑ i, w i * x i ^ 2`. -/
theorem dotProduct_diagonal_mulVec [DecidableEq ι] (w x : ι → ℝ) :
    x ⬝ᵥ diagonal w *ᵥ x = ∑ i, w i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ ↦ by ring

/-- For a symmetric matrix the bilinear form `y ⬝ᵥ W *ᵥ x` is symmetric in `x` and `y`. -/
theorem dotProduct_mulVec_comm_of_isSymm {W : Matrix ι ι ℝ} (hW : W.IsSymm) (x y : ι → ℝ) :
    y ⬝ᵥ W *ᵥ x = x ⬝ᵥ W *ᵥ y := by
  rw [← dotProduct_transpose_mulVec W x y, hW.eq]

/-! ### The Schur test with a positive vector -/

/-- The weight of row `i` in the Schur test of a matrix `E` of entrywise bounds with the
positive vector `p`: `(∑ j, (E i j + E j i) p j) / (2 p i)`. For symmetric `E` it is
`(E p) i / p i` (`schurWeight_eq_of_isSymm`). -/
noncomputable def schurWeight (E : Matrix ι ι ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  (∑ j, (E i j + E j i) * p j) / (2 * p i)

/-- For a symmetric matrix `E` of bounds the Schur weight of row `i` is `(E p) i / p i`. -/
theorem schurWeight_eq_of_isSymm {E : Matrix ι ι ℝ} (hE : E.IsSymm) (p : ι → ℝ) (i : ι) :
    schurWeight E p i = (E *ᵥ p) i / p i := by
  have h : ∑ j, (E i j + E j i) * p j = 2 * ∑ j, E i j * p j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by rw [hE.apply i j]; ring
  rw [schurWeight, h, mulVec_apply_eq_sum, mul_div_mul_left _ _ two_ne_zero]

/-- **Schur test.** If `|D i j| ≤ E i j` for all entries and `p` is a positive vector, the
quadratic form of `D` is at most `∑ i, w i * x i ^ 2` in absolute value, with the weights
`w i = schurWeight E p i`. The proof bounds each product `|x i| |x j|` by
`(p j / p i) x i ^ 2 / 2 + (p i / p j) x j ^ 2 / 2` and collects the squares. -/
theorem abs_quadForm_le_schurWeight {D E : Matrix ι ι ℝ} (hD : ∀ i j, |D i j| ≤ E i j)
    {p : ι → ℝ} (hp : ∀ i, 0 < p i) (x : ι → ℝ) :
    |∑ i, ∑ j, D i j * x i * x j| ≤ ∑ i, schurWeight E p i * x i ^ 2 := by
  -- each entry, with the weighted inequality of arithmetic and geometric means
  have hpt : ∀ i j, |D i j * x i * x j| ≤
      E i j * (p j / (2 * p i) * x i ^ 2 + p i / (2 * p j) * x j ^ 2) := by
    intro i j
    have hpi := hp i
    have hpj := hp j
    have hE : 0 ≤ E i j := (abs_nonneg _).trans (hD i j)
    have h0 : 0 ≤ (p j * |x i| - p i * |x j|) ^ 2 / (2 * p i * p j) := by positivity
    have e : (p j * |x i| - p i * |x j|) ^ 2 / (2 * p i * p j) =
        p j / (2 * p i) * |x i| ^ 2 + p i / (2 * p j) * |x j| ^ 2 - |x i| * |x j| := by
      field
    rw [e, sq_abs, sq_abs] at h0
    calc |D i j * x i * x j| = |D i j| * (|x i| * |x j|) := by
          rw [abs_mul, abs_mul, mul_assoc]
      _ ≤ E i j * (|x i| * |x j|) :=
          mul_le_mul_of_nonneg_right (hD i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ E i j * (p j / (2 * p i) * x i ^ 2 + p i / (2 * p j) * x j ^ 2) :=
          mul_le_mul_of_nonneg_left (by linarith) hE
  -- the two halves of the bound, the second with the indices exchanged
  have hswap : ∑ i, ∑ j, E i j * (p i / (2 * p j) * x j ^ 2) =
      ∑ i, ∑ j, E j i * (p j / (2 * p i) * x i ^ 2) := sum_comm
  have hsum : ∑ i, ∑ j, E i j * (p j / (2 * p i) * x i ^ 2 + p i / (2 * p j) * x j ^ 2) =
      ∑ i, schurWeight E p i * x i ^ 2 := by
    calc ∑ i, ∑ j, E i j * (p j / (2 * p i) * x i ^ 2 + p i / (2 * p j) * x j ^ 2)
        = ∑ i, ∑ j, E i j * (p j / (2 * p i) * x i ^ 2) +
            ∑ i, ∑ j, E i j * (p i / (2 * p j) * x j ^ 2) := by
          simp only [mul_add, sum_add_distrib]
      _ = ∑ i, ∑ j, E i j * (p j / (2 * p i) * x i ^ 2) +
            ∑ i, ∑ j, E j i * (p j / (2 * p i) * x i ^ 2) := by rw [hswap]
      _ = ∑ i, schurWeight E p i * x i ^ 2 := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun i _ ↦ ?_
          rw [← sum_add_distrib, schurWeight, sum_div, sum_mul]
          exact sum_congr rfl fun j _ ↦ by ring
  calc |∑ i, ∑ j, D i j * x i * x j| ≤ ∑ i, ∑ j, |D i j * x i * x j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, E i j * (p j / (2 * p i) * x i ^ 2 + p i / (2 * p j) * x j ^ 2) :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ hpt i j
    _ = ∑ i, schurWeight E p i * x i ^ 2 := hsum

/-! ### Upper and lower matrices -/

/-- The upper matrix `C + diag(w)` of a centre `C`, a matrix `E` of entrywise bounds and a
positive vector `p`, with `w i = schurWeight E p i`. Every `A` with `|A - C| ≤ E` lies below it
in the order of quadratic forms (`dotProduct_mulVec_le_upperMatrix`). -/
noncomputable def upperMatrix [DecidableEq ι] (C E : Matrix ι ι ℝ) (p : ι → ℝ) :
    Matrix ι ι ℝ :=
  C + diagonal (schurWeight E p)

/-- The lower matrix `C - diag(w)` of a centre `C`, a matrix `E` of entrywise bounds and a
positive vector `p`, with `w i = schurWeight E p i`. Every `A` with `|A - C| ≤ E` lies above it
in the order of quadratic forms (`lowerMatrix_dotProduct_mulVec_le`). -/
noncomputable def lowerMatrix [DecidableEq ι] (C E : Matrix ι ι ℝ) (p : ι → ℝ) :
    Matrix ι ι ℝ :=
  C - diagonal (schurWeight E p)

/-- **Upper matrix.** If `|A i j - C i j| ≤ E i j` for all entries and `p` is positive, then
`xᵀ A x ≤ xᵀ (C + diag(w)) x` for every `x`, by the Schur test for `A - C`. -/
theorem dotProduct_mulVec_le_upperMatrix [DecidableEq ι] {A C E : Matrix ι ι ℝ}
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ x ⬝ᵥ upperMatrix C E p *ᵥ x := by
  have h : |∑ i, ∑ j, (A i j - C i j) * x i * x j| ≤ ∑ i, schurWeight E p i * x i ^ 2 :=
    abs_quadForm_le_schurWeight (D := fun i j ↦ A i j - C i j) hE hp x
  have hsub := dotProduct_mulVec_sub_dotProduct_mulVec A C x
  rw [upperMatrix, add_mulVec, dotProduct_add, dotProduct_diagonal_mulVec]
  have h2 := (abs_le.mp h).2
  linarith

/-- **Lower matrix.** If `|A i j - C i j| ≤ E i j` for all entries and `p` is positive, then
`xᵀ (C - diag(w)) x ≤ xᵀ A x` for every `x`. -/
theorem lowerMatrix_dotProduct_mulVec_le [DecidableEq ι] {A C E : Matrix ι ι ℝ}
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i) (x : ι → ℝ) :
    x ⬝ᵥ lowerMatrix C E p *ᵥ x ≤ x ⬝ᵥ A *ᵥ x := by
  have h : |∑ i, ∑ j, (A i j - C i j) * x i * x j| ≤ ∑ i, schurWeight E p i * x i ^ 2 :=
    abs_quadForm_le_schurWeight (D := fun i j ↦ A i j - C i j) hE hp x
  have hsub := dotProduct_mulVec_sub_dotProduct_mulVec A C x
  rw [lowerMatrix, sub_mulVec, dotProduct_sub, dotProduct_diagonal_mulVec]
  have h1 := (abs_le.mp h).1
  linarith

/-- For symmetric `A` and `C` with `|A - C| ≤ E` entrywise and a positive vector `p`, the matrix
`C + diag(w) - A` is positive semidefinite. This is the upper matrix of the authors' code. -/
theorem posSemidef_upperMatrix_sub [DecidableEq ι] {A C E : Matrix ι ι ℝ} (hA : A.IsSymm)
    (hC : C.IsSymm) (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i) :
    (upperMatrix C E p - A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact isHermitian_iff_isSymm.mpr ((hC.add (isSymm_diagonal _)).sub hA)
  · rw [star_trivial, sub_mulVec, dotProduct_sub]
    exact sub_nonneg.mpr (dotProduct_mulVec_le_upperMatrix hE hp x)

/-! ### Bounds of the residue -/

/-- A residue `A - C` of Frobenius norm at most `e` changes the quadratic form by at most
`e |x|²`. This is `CAS.Analysis.Matrix.abs_quadForm_le_of_frobenius` for `x ⬝ᵥ A *ᵥ x`. -/
theorem abs_dotProduct_mulVec_sub_le_of_frobenius {A C : Matrix ι ι ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : ∑ i, ∑ j, (A i j - C i j) ^ 2 ≤ e ^ 2) (x : ι → ℝ) :
    |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ e * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_sub_dotProduct_mulVec, ← sum_sq_eq_dotProduct x]
  exact abs_quadForm_le_of_frobenius (R := fun i j ↦ A i j - C i j) he h x

/-- A residue with `|A i j - C i j| ≤ ε` for all entries changes the quadratic form by at most
`n ε |x|²`, with `n` the size of the matrix. This is
`CAS.Analysis.Matrix.abs_quadForm_le_of_abs_le` for `x ⬝ᵥ A *ᵥ x`. -/
theorem abs_dotProduct_mulVec_sub_le_of_abs_le_const {A C : Matrix ι ι ℝ} {ε : ℝ}
    (hE : ∀ i j, |A i j - C i j| ≤ ε) (x : ι → ℝ) :
    |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ Fintype.card ι * ε * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_sub_dotProduct_mulVec, ← sum_sq_eq_dotProduct x]
  exact abs_quadForm_le_of_abs_le (R := fun i j ↦ A i j - C i j) hE x

/-- A residue with `|A i j - C i j| ≤ E i j` whose Schur weights are at most `r` changes the
quadratic form by at most `r |x|²`. -/
theorem abs_dotProduct_mulVec_sub_le_of_abs_le {A C E : Matrix ι ι ℝ}
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {r : ℝ}
    (hr : ∀ i, schurWeight E p i ≤ r) (x : ι → ℝ) :
    |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x) := by
  rw [dotProduct_mulVec_sub_dotProduct_mulVec, ← sum_sq_eq_dotProduct x, mul_sum]
  refine (abs_quadForm_le_schurWeight (D := fun i j ↦ A i j - C i j) hE hp x).trans ?_
  exact sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)

/-- A residue with `|A i j - C i j| ≤ E i j` for a symmetric `E` whose row sums are at most `r`
changes the quadratic form by at most `r |x|²`. This is the Schur test with `p = 1`. -/
theorem abs_dotProduct_mulVec_sub_le_of_rowSum {A C E : Matrix ι ι ℝ} (hEsymm : E.IsSymm)
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {r : ℝ} (hr : ∀ i, ∑ j, E i j ≤ r) (x : ι → ℝ) :
    |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x) := by
  refine abs_dotProduct_mulVec_sub_le_of_abs_le hE (p := fun _ ↦ 1) (fun _ ↦ one_pos)
    (fun i ↦ ?_) x
  rw [schurWeight_eq_of_isSymm hEsymm, mulVec_apply_eq_sum, div_one]
  simpa only [mul_one] using hr i

/-! ### A bound at the centre and a small residue -/

/-- **Perturbation of a lower bound.** If `m |x|² ≤ xᵀ C x` and `|xᵀ A x - xᵀ C x| ≤ r |x|²`
for all `x`, then `(m - r) |x|² ≤ xᵀ A x`. The residue bound holds when the operator norm of
`A - C` is at most `r`. -/
theorem dotProduct_mulVec_ge_of_center {A C : Matrix ι ι ℝ} {m r : ℝ}
    (hC : ∀ x : ι → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x)
    (hR : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x)) (x : ι → ℝ) :
    (m - r) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have h1 := hC x
  have h2 := (abs_le.mp (hR x)).1
  linarith

/-- **Perturbation of an upper bound.** If `xᵀ C x ≤ m |x|²` and `|xᵀ A x - xᵀ C x| ≤ r |x|²`
for all `x`, then `xᵀ A x ≤ (m + r) |x|²`. For symmetric matrices this is Weyl's inequality
`λmax(A) ≤ λmax(C) + ‖A - C‖`. -/
theorem dotProduct_mulVec_le_of_center {A C : Matrix ι ι ℝ} {m r : ℝ}
    (hC : ∀ x : ι → ℝ, x ⬝ᵥ C *ᵥ x ≤ m * (x ⬝ᵥ x))
    (hR : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x)) (x : ι → ℝ) :
    x ⬝ᵥ A *ᵥ x ≤ (m + r) * (x ⬝ᵥ x) := by
  have h1 := hC x
  have h2 := (abs_le.mp (hR x)).2
  linarith

/-- **Positive definiteness from a centre.** A symmetric matrix `A` is positive definite if a
centre `C` has `m |x|² ≤ xᵀ C x` and the residue has `|xᵀ A x - xᵀ C x| ≤ r |x|²` with
`r < m`. The margin is `m - r` (`dotProduct_mulVec_ge_of_center`). -/
theorem posDef_of_center {A C : Matrix ι ι ℝ} (hA : A.IsSymm) {m r : ℝ} (hrm : r < m)
    (hC : ∀ x : ι → ℝ, m * (x ⬝ᵥ x) ≤ x ⬝ᵥ C *ᵥ x)
    (hR : ∀ x : ι → ℝ, |x ⬝ᵥ A *ᵥ x - x ⬝ᵥ C *ᵥ x| ≤ r * (x ⬝ᵥ x)) : A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hA) fun x hx ↦ ?_
  rw [star_trivial]
  have hpos := dotProduct_self_pos_of_ne_zero hx
  have h := dotProduct_mulVec_ge_of_center hC hR x
  have hm : 0 < (m - r) * (x ⬝ᵥ x) := mul_pos (sub_pos.mpr hrm) hpos
  linarith

/-- **A centre with entrywise bounds on the residue.** Let `m ∑ xᵢ² ≤ ∑ᵢⱼ C i j xᵢ xⱼ`, the
form in which the exact `LDLᵀ` checks state their result, and `|A i j - C i j| ≤ E i j` with
Schur weights at most `r`. Then `(m - r) |x|² ≤ xᵀ A x`. -/
theorem dotProduct_mulVec_ge_of_center_abs_le {A C E : Matrix ι ι ℝ} {m r : ℝ}
    (hC : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, C i j * x i * x j)
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, schurWeight E p i ≤ r) (x : ι → ℝ) :
    (m - r) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  dotProduct_mulVec_ge_of_center
    (fun y ↦ by
      rw [← sum_sq_eq_dotProduct y, ← sum_sum_mul_mul_eq_dotProduct_mulVec C y]
      exact hC y)
    (abs_dotProduct_mulVec_sub_le_of_abs_le hE hp hr) x

/-- **Positive definiteness from a centre with entrywise bounds.** A symmetric `A` with
`|A i j - C i j| ≤ E i j`, Schur weights of `E` at most `r` and a centre `C` whose form is at
least `m ∑ xᵢ²` with `r < m` is positive definite. This is the test of Hou, Wang and Yang,
p. 33: the form bound of `C` comes from a numerical `LDLᵀ` factor of a shifted centre, `m` is
the distance of its diagonal from zero and `r` the size of the residue. -/
theorem posDef_of_center_abs_le {A C E : Matrix ι ι ℝ} (hA : A.IsSymm) {m r : ℝ} (hrm : r < m)
    (hC : ∀ x : ι → ℝ, m * ∑ i, x i ^ 2 ≤ ∑ i, ∑ j, C i j * x i * x j)
    (hE : ∀ i j, |A i j - C i j| ≤ E i j) {p : ι → ℝ} (hp : ∀ i, 0 < p i)
    (hr : ∀ i, schurWeight E p i ≤ r) : A.PosDef :=
  posDef_of_center hA hrm
    (fun y ↦ by
      rw [← sum_sq_eq_dotProduct y, ← sum_sum_mul_mul_eq_dotProduct_mulVec C y]
      exact hC y)
    (abs_dotProduct_mulVec_sub_le_of_abs_le hE hp hr)

/-! ### The Cauchy-Schwarz inequality of a positive semidefinite form -/

/-- **Cauchy-Schwarz.** For a symmetric matrix `W` with a nonnegative quadratic form,
`(xᵀ W y)² ≤ (xᵀ W x) (yᵀ W y)`. The form of `x + s y` is a nonnegative quadratic polynomial in
`s`, so its discriminant is not positive. -/
theorem sq_dotProduct_mulVec_le {W : Matrix ι ι ℝ} (hW : W.IsSymm)
    (hW0 : ∀ z : ι → ℝ, 0 ≤ z ⬝ᵥ W *ᵥ z) (x y : ι → ℝ) :
    (x ⬝ᵥ W *ᵥ y) ^ 2 ≤ (x ⬝ᵥ W *ᵥ x) * (y ⬝ᵥ W *ᵥ y) := by
  have hs := dotProduct_mulVec_comm_of_isSymm hW x y
  have hquad : ∀ s : ℝ,
      0 ≤ (y ⬝ᵥ W *ᵥ y) * (s * s) + 2 * (x ⬝ᵥ W *ᵥ y) * s + x ⬝ᵥ W *ᵥ x := by
    intro s
    have h := hW0 (x + s • y)
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, hs] at h
    linarith
  have hd := discrim_le_zero hquad
  rw [discrim] at hd
  linarith

/-! ### A spectral certificate from upper matrices -/

/-- The quadratic form of `Uᵀ V U` at `x` is the form of `V` at `U x`, for a rectangular `U`. -/
theorem dotProduct_transpose_mul_mul_mulVec {κ : Type*} [Fintype κ] (U : Matrix ι κ ℝ)
    (V : Matrix ι ι ℝ) (x : κ → ℝ) :
    x ⬝ᵥ (Uᵀ * V * U) *ᵥ x = (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Uᵀ, vecMul_transpose]

/-- The quadratic form of `t U - Uᵀ V U`, the matrix of the upper-matrix certificate. -/
theorem dotProduct_smul_sub_transpose_mul_mul_mulVec (U V : Matrix ι ι ℝ) (t : ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ (t • U - Uᵀ * V * U) *ᵥ x =
      t * (x ⬝ᵥ U *ᵥ x) - (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_transpose_mul_mul_mulVec]

/-- **Spectral certificate from upper matrices.** Let `W` be symmetric with a nonnegative form,
`W ≤ U` and `K ≤ V` as forms, `(U x)ᵀ V (U x) ≤ t xᵀ U x` for all `x`, `t ≥ 0`, and let `U` be
onto. Then `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`. With square roots this reads
`λmax(W^{1/2} K W^{1/2}) ≤ t`. Neither `W` nor `K` needs to be definite, and `W` may be
singular.

The proof solves `U x = W y`. Then `q = xᵀ U x = xᵀ W y`, and the Cauchy-Schwarz inequality of
`W` with `W ≤ U` gives `q² ≤ q yᵀ W y`, so `q ≤ yᵀ W y`. The certificate bounds the form of `V`
at `U x = W y` by `t q`. -/
theorem dotProduct_mulVec_mulVec_le_of_upper {W U K V : Matrix ι ι ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hWsymm : W.IsSymm) (hW0 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x)
    (hWU : ∀ x : ι → ℝ, x ⬝ᵥ W *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hKV : ∀ x : ι → ℝ, x ⬝ᵥ K *ᵥ x ≤ x ⬝ᵥ V *ᵥ x)
    (hcert : ∀ x : ι → ℝ, (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) ≤ t * (x ⬝ᵥ U *ᵥ x))
    (hU : Function.Surjective U.mulVec) (y : ι → ℝ) :
    (W *ᵥ y) ⬝ᵥ K *ᵥ (W *ᵥ y) ≤ t * (y ⬝ᵥ W *ᵥ y) := by
  obtain ⟨x, hx⟩ := hU (W *ᵥ y)
  have hx' : U *ᵥ x = W *ᵥ y := hx
  have hq1 : x ⬝ᵥ U *ᵥ x = x ⬝ᵥ W *ᵥ y := by rw [hx']
  have hq0 : 0 ≤ x ⬝ᵥ U *ᵥ x := (hW0 x).trans (hWU x)
  have hYW := hW0 y
  -- `q² ≤ q yᵀ W y` for `q = xᵀ U x`
  have h2 : (x ⬝ᵥ U *ᵥ x) ^ 2 ≤ (x ⬝ᵥ U *ᵥ x) * (y ⬝ᵥ W *ᵥ y) := by
    have hcs := sq_dotProduct_mulVec_le hWsymm hW0 x y
    rw [← hq1] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (hWU x) hYW)
  have hqle : x ⬝ᵥ U *ᵥ x ≤ y ⬝ᵥ W *ᵥ y := by
    rcases hq0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact hYW
    · nlinarith
  calc (W *ᵥ y) ⬝ᵥ K *ᵥ (W *ᵥ y) ≤ (W *ᵥ y) ⬝ᵥ V *ᵥ (W *ᵥ y) := hKV _
    _ = (U *ᵥ x) ⬝ᵥ V *ᵥ (U *ᵥ x) := by rw [hx']
    _ ≤ t * (x ⬝ᵥ U *ᵥ x) := hcert x
    _ ≤ t * (y ⬝ᵥ W *ᵥ y) := mul_le_mul_of_nonneg_left hqle ht

/-- **Spectral certificate from upper matrices, as the authors' code tests it.** If `U` is
positive definite and `t U - Uᵀ V U` has a nonnegative form, with `W ≤ U`, `K ≤ V`, `t ≥ 0` and
`W` symmetric positive semidefinite, then `(W y)ᵀ K (W y) ≤ t yᵀ W y` for all `y`. -/
theorem dotProduct_mulVec_mulVec_le_of_upper_posDef {W U K V : Matrix ι ι ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hWsymm : W.IsSymm) (hW0 : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ W *ᵥ x)
    (hWU : ∀ x : ι → ℝ, x ⬝ᵥ W *ᵥ x ≤ x ⬝ᵥ U *ᵥ x)
    (hKV : ∀ x : ι → ℝ, x ⬝ᵥ K *ᵥ x ≤ x ⬝ᵥ V *ᵥ x) (hUpd : U.PosDef)
    (hcert : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (t • U - Uᵀ * V * U) *ᵥ x) (y : ι → ℝ) :
    (W *ᵥ y) ⬝ᵥ K *ᵥ (W *ᵥ y) ≤ t * (y ⬝ᵥ W *ᵥ y) := by
  classical
  exact dotProduct_mulVec_mulVec_le_of_upper ht hWsymm hW0 hWU hKV
    (fun x ↦ by
      have h := hcert x
      rw [dotProduct_smul_sub_transpose_mul_mul_mulVec] at h
      linarith)
    (mulVec_surjective_iff_isUnit.mpr hUpd.isUnit) y

/-! ### A shift of the identity -/

/-- **Rayleigh quotients below `t`.** If `t I - A` is positive definite, then
`xᵀ A x < t |x|²` for every `x ≠ 0`. This is the conclusion of the authors'
`verify_symmetric_spectrum`. -/
theorem dotProduct_mulVec_lt_of_posDef_smul_one_sub [DecidableEq ι] {A : Matrix ι ι ℝ} {t : ℝ}
    (h : (t • (1 : Matrix ι ι ℝ) - A).PosDef) {x : ι → ℝ} (hx : x ≠ 0) :
    x ⬝ᵥ A *ᵥ x < t * (x ⬝ᵥ x) := by
  have h1 := h.dotProduct_mulVec_pos hx
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  linarith

/-- If `t I - A` is positive semidefinite, then `xᵀ A x ≤ t |x|²` for every `x`. -/
theorem quadFormLE_of_posSemidef_smul_one_sub [DecidableEq ι] {A : Matrix ι ι ℝ} {t : ℝ}
    (h : (t • (1 : Matrix ι ι ℝ) - A).PosSemidef) : QuadFormLE A t := by
  intro x
  have h1 := h.dotProduct_mulVec_nonneg x
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
    smul_eq_mul] at h1
  linarith

/-- For a symmetric `A` with `xᵀ A x ≤ t |x|²` for every `x`, the matrix `t I - A` is positive
semidefinite. -/
theorem posSemidef_smul_one_sub_of_quadFormLE [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    {t : ℝ} (h : QuadFormLE A t) : (t • (1 : Matrix ι ι ℝ) - A).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · exact isHermitian_iff_isSymm.mpr ((isSymm_one.smul t).sub hA)
  · rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul,
      smul_eq_mul]
    exact sub_nonneg.mpr (h x)

end CAS.Numerics
