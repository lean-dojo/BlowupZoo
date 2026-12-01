/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.K6
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.K6
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Count
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Count
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Sums
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Sums
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Next
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Next
public import Upstream.PDEAtlas.Analysis.Matrix.DeflatedMaxMin
import FloatLib.Tactic.Interval

/-!
# (4.74), (4.75), (4.76) and the eigenvalues of Section 6.3

## Motivation

Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) state `K₆^U ≤ 0.449` in (4.74) and
`K₆^v ≤ 0.445` in (4.75): on the part of the trial space that is `Q`-orthogonal to the retained
eigenfunctions, the form of `Q` is at most `K₆` times the energy. Section 6.3 (p. 64) adds that
the retained eigenvalues of the matrix problem are at least `0.45` and the next ones are
`λ^U_19 ≈ 0.449` and `λ^v_26 ≈ 0.444`. Do the two bounds hold for the November data, are the
next eigenvalues below them, and how far below, and are the retained ones above `0.45`? And does
(4.76), `ε₃, ε₄ ≤ 2.8·10⁻⁷`, hold for the stored eigenvectors?

## The idea

By the test of p. 33 the bound follows when the deflated matrix
`K₆ B - A + (A C) Λ̄⁻¹ (A C)ᵀ` of the matrices of (6.6) and the stored eigenpairs has a
nonnegative form. The two certificates of this folder prove that for `K₆ = 449/1000` and
`445/1000`. The reduction `even_capture_le_of_center` is applied with the deflated matrix itself as
the centre, with margin and residue `0`. The same nonnegative form bounds the next eigenvalue:
a subspace of dimension `19` (or `26`) contains a nonzero vector that is `A`-orthogonal to the
`18` (or `25`) stored eigenvectors, and its quotient is at most `K₆`. For the retained
eigenvalues a second certificate shows that on the span of the stored eigenvectors the form of
`A - 0.45 B` is positive. Its Gram rows of the energies also bound the distance of `G_E = Cᵀ B C`
from the identity, which is one of the three numbers of (4.76) in each sector. The other two are
the Gram test and the residual test of the stored eigenvectors, two finite sums for each sector
that the kernel bounds in integers (`Even/Sums.lean`, `Odd/Sums.lean`); with them
`gram_errors_le_of_frobenius` gives (4.76). For the next eigenvalue from below, one more vector `x`
is added to the stored eigenvectors of each sector. The form of `A - δ B` is at least `1/10000` at
`x`, and its cross terms with the stored eigenvectors are at most `10⁻⁴`, because these are
nearly exact eigenvectors and `x` is nearly `B`-orthogonal to them (`Even/Next.lean`,
`Odd/Next.lean`). The margin `(1/100) ∑ λ̄ⱼ dⱼ²` of the form on the stored eigenvectors pays for
the cross terms, so the form is nonnegative on the span of all of them.

## Main results

All for one example, the November data. `even_capture_le`, `odd_capture_le`, `gram_errors_le`, the
two Gram defects and `gram_errors_le_of_sums` are given (4.70) and (4.72), which the settings of the
statements need; the other results need neither.

* `even_capture_le`: the statement (4.74), `K₆^U ≤ 0.449`.
* `odd_capture_le`: the statement (4.75), `K₆^v ≤ 0.445`.
* `exists_even_rayleigh_le`, `exists_odd_rayleigh_le`: in max-min form, the `19`th eigenvalue of
  the even matrix problem `A u = λ B u` is at most `0.449` and the `26`th of the odd one at most
  `0.445`. These two need neither (4.70) nor (4.72).
* `even_retained_rayleigh_ge`, `odd_retained_rayleigh_ge`: on the span of the stored eigenvectors,
  `uᵀ A u ≥ 0.45 uᵀ B u + (1/100) ∑ λ̄ⱼ dⱼ²` for `u = V d`. So the stored eigenvectors are linearly
  independent (`even_coeff_mulVec_eq_zero`, `odd_coeff_mulVec_eq_zero`).
* `exists_even_rayleigh_ge`, `exists_odd_rayleigh_ge`: in max-min form, at least `18` even and
  `25` odd eigenvalues are at least `0.45`: there is a subspace of dimension `18` (or `25`) on
  which `uᵀ A u ≥ 0.45 uᵀ B u`. None of these needs (4.70) or (4.72).
* `even_gramDefect_le`, `odd_gramDefect_le`: `‖I - G_E‖_F ≤ 1/5000` in both settings, the
  condition `‖I - G_E‖_F < 1` of (4.76); given (4.70) and (4.72).
* `exists_even_next_rayleigh_ge`, `exists_odd_next_rayleigh_ge`: in max-min form, the `19`th even
  eigenvalue is at least `7349/16384 = 0.4485…` and the `26`th odd one at least
  `7267/16384 = 0.4435…`: there is a subspace of dimension `19` (or `26`) on which
  `uᵀ A u ≥ δ uᵀ B u`. With the two bounds from above, `λ^U_19` lies in `[0.4485, 0.449]` and
  `λ^v_26` in `[0.4435, 0.445]`. The two `δ` are the least multiples of `2⁻¹⁴` that are at least
  `0.4485` and `0.4435`. These need neither (4.70) nor (4.72).
* `gram_errors_le_of_sums`: given (4.70) and (4.72), (4.76) follows from four finite sums, two in
  each sector. The sums are hypotheses of this theorem.
* `gram_errors_le`: the statement (4.76), `ε₃ ≤ 2.8·10⁻⁷` and `ε₄ ≤ 2.8·10⁻⁷` in both settings, with
  the four sums proved (`evenGramSum_le`, `evenResidueSum_le`, `oddGramSum_le`, `oddResidueSum_le`).

## Relations

`evenK6_nonneg`, `oddK6_nonneg` (`Even/K6.lean`, `Odd/K6.lean`); `even_capture_le_of_center`,
`odd_capture_le_of_center` (`Exact/Ball/MatrixProblem.lean`); the statements `EvenCaptureLe`,
`OddCaptureLe` (`Exact/Ball/NovemberSetting.lean`);
`exists_dotProduct_mulVec_le_of_deflatedMatrix_nonneg`,
`exists_submodule_le_dotProduct_mulVec_of_columns`
(`Upstream/PDEAtlas/Analysis/Matrix/DeflatedMaxMin.lean`); `evenRetained_gram`,
`oddRetained_gram` (`Even/Count.lean`, `Odd/Count.lean`) with `gramMatrix_signs_dotProduct`
(`Upstream/PDEAtlas/Analysis/Matrix/DeflatedSigns.lean`); `evenGramDefect_sq_le`,
`oddGramDefect_sq_le` (`Even/Count.lean`, `Odd/Count.lean`), `gram_errors_le_of_frobenius`
(`Exact/Ball/MatrixProblem.lean`) and the four sums `evenGramSum_le`, `evenResidueSum_le`,
`oddGramSum_le`, `oddResidueSum_le` (`Even/Sums.lean`, `Odd/Sums.lean`);
`exists_submodule_le_dotProduct_mulVec_of_columns_cons` (`DeflatedMaxMin.lean`) with
`evenNext_gap`, `evenNext_cross`, `oddNext_gap`, `oddNext_cross` (`Even/Next.lean`,
`Odd/Next.lean`), `evenMatrixQ_isSymm`, `oddMatrixQ_isSymm`, `evenEnergy_pos`, `oddEnergy_pos`
(`Even/Sums.lean`, `Odd/Sums.lean`) and the bound `9/20` of the stored eigenvalues
(`Data.Samples.evenValues_ge`, `oddValues_ge`); Mathlib's `Matrix.PosSemidef.diagonal` for the
form of `B`. Level 8 proves the bounds
`1089/2500` and `1113/2500` for its March data (`evenCapture_k6`, `oddCapture_k6`), with a mass
shift that (4.70) makes unnecessary here.

## What stays open

(4.70) and (4.72) are hypotheses of the three theorems here. They are theorems of
`ExactCert/Compensation/Instance.lean` (`November.compensation_nonneg`, `November.compensation_le`),
which this module does not import. The claims of p. 64 are proved as
enclosures: `λ^U_19` between `0.4485` and `0.449`, which rounds to the printed `0.449`, and
`λ^v_26` between `0.4435` and `0.445`. The second interval contains the printed `0.444` but also
numbers that round to `0.445`: a bound `0.4445` from above needs a second deflated certificate.
The two bounds from below are not the best that the two vectors give: the margins `1/10000`,
`10⁻⁶` and `10⁻⁴` are round numbers. The eigenvalues are not defined as numbers; the statements
are in max-min form.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open PDE.Analysis.Matrix Matrix

/-- **(4.74), p. 43, given (4.70) and (4.72)**: `K₆^U ≤ 0.449` for the November data. The
constant bounds the form of `Q` by the energy on the `Q`-orthogonal complement of the `18`
retained even modes, which is what the finite-rank estimate of Section 4.2.1 uses. The proof
is the test of p. 33 on the deflated matrix, whose form is nonnegative by the certificate
`evenK6_nonneg`. -/
theorem even_capture_le (h70 : CompensationNonneg) (h72 : CompensationLe) : EvenCaptureLe h70 h72 :=
  even_capture_le_of_center h70 h72 (margin := 0) (residue := 0)
    (fun x ↦ by rw [zero_mul]; exact evenK6_nonneg x)
    (fun x ↦ by rw [sub_self, abs_zero, zero_mul]) le_rfl

/-- **(4.75), p. 43, given (4.70) and (4.72)**: `K₆^v ≤ 0.445` for the November data, for the
`25` retained odd modes. The proof is that of (4.74) with the certificate `oddK6_nonneg`. -/
theorem odd_capture_le (h70 : CompensationNonneg) (h72 : CompensationLe) : OddCaptureLe h70 h72 :=
  odd_capture_le_of_center h70 h72 (margin := 0) (residue := 0)
    (fun x ↦ by rw [zero_mul]; exact oddK6_nonneg x)
    (fun x ↦ by rw [sub_self, abs_zero, zero_mul]) le_rfl

/-- **The next even eigenvalue is at most `0.449`** ("`λ^U_19 ≈ 0.449`", p. 64), in max-min
form: every subspace of dimension at least `19` of the coordinates of the `1257` even modes
contains a nonzero `u` with `uᵀ A u ≤ 0.449 uᵀ B u`, for the matrices `A`, `B` of (6.6). So at
most `18` eigenvalues of `A u = λ B u` exceed `0.449`. The proof takes `u` in the subspace that
is `A`-orthogonal to the `18` stored eigenvectors and applies the nonnegative form of the
deflated matrix. -/
theorem exists_even_rayleigh_le (W : Submodule ℝ (Fin 1257 → ℝ))
    (hW : 18 < Module.finrank ℝ W) :
    ∃ u ∈ W, u ≠ 0 ∧ u ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ u ≤
      449 / 1000 * (u ⬝ᵥ diagonal (evenEigenTable.energyDiag eta2) *ᵥ u) :=
  exists_dotProduct_mulVec_le_of_deflatedMatrix_nonneg (ι := Fin 1257) (κ := Fin 18)
    evenK6_nonneg W (by rw [Fintype.card_fin]; exact hW)

/-- **The next odd eigenvalue is at most `0.445`** ("`λ^v_26 ≈ 0.444`", p. 64), in max-min
form: every subspace of dimension at least `26` of the coordinates of the `1260` odd modes
contains a nonzero `u` with `uᵀ A u ≤ 0.445 uᵀ B u`. So at most `25` eigenvalues of
`A u = λ B u` exceed `0.445`. The proof is that of the even sector. -/
theorem exists_odd_rayleigh_le (W : Submodule ℝ (Fin 1260 → ℝ))
    (hW : 25 < Module.finrank ℝ W) :
    ∃ u ∈ W, u ≠ 0 ∧ u ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ u ≤
      445 / 1000 * (u ⬝ᵥ diagonal (oddEigenTable.energyDiag eta2) *ᵥ u) :=
  exists_dotProduct_mulVec_le_of_deflatedMatrix_nonneg (ι := Fin 1260) (κ := Fin 25)
    oddK6_nonneg W (by rw [Fintype.card_fin]; exact hW)

/-- **On the span of the stored even eigenvectors the quotient is at least `0.45`** ("all
eigenvalues `λ ≥ 0.45`", p. 64): for every combination `u = V d` of the `18` stored even
eigenvectors,
`uᵀ A u ≥ 0.45 uᵀ B u + (1/100) ∑ λ̄ⱼ dⱼ²`, with the matrices `A`, `B` of (6.6). The proof is the
certificate `evenRetained_gram` for the pairing matrix, with the signs of the raw modes moved
from the eigenvectors into the matrix. -/
theorem even_retained_rayleigh_ge (d : Fin 18 → ℝ) :
    9 / 20 * ((Matrix.of evenEigenTable.coeff *ᵥ d) ⬝ᵥ
        diagonal (evenEigenTable.energyDiag eta2) *ᵥ (Matrix.of evenEigenTable.coeff *ᵥ d)) +
      1 / 100 * ∑ j, evenEigenTable.eigenvalue j * d j ^ 2 ≤
    (Matrix.of evenEigenTable.coeff *ᵥ d) ⬝ᵥ
      evenEigenTable.matrixQ QBall *ᵥ (Matrix.of evenEigenTable.coeff *ᵥ d) := by
  have key := gramMatrix_signs_dotProduct (Matrix.of evenPairing) evenEnergy
    (Matrix.of fun (k : Fin 1257) (j : Fin 18) ↦ evenEigenTable.coeff k j)
    evenEigenTable.eigenvalue (29 / 64) (1 / 100) (fun p : Fin 1257 ↦ evenEigenTable.sign p)
    evenSign_sq d
  have h := (evenRetained_gram d).trans_eq key
  rw [← evenMatrixQ_eq_signed] at h
  have hB := (PosSemidef.diagonal (d := evenEnergy) fun k ↦
    (evenEnergy_pos k).le).dotProduct_mulVec_nonneg
      ((Matrix.of fun (k : Fin 1257) (j : Fin 18) ↦ evenEigenTable.coeff k j) *ᵥ d)
  rw [star_trivial] at hB
  have arith : ∀ {a b c : ℝ}, 0 ≤ a - 29 / 64 * b - 1 / 100 * c → 0 ≤ b →
      9 / 20 * b + 1 / 100 * c ≤ a := fun h1 h2 ↦ by linarith
  exact arith h hB

/-- The `18` stored even eigenvectors are linearly independent: a combination that vanishes has
all coefficients `0`. With `even_retained_rayleigh_ge` their span is a subspace of dimension
`18` on which the quotient `uᵀ A u / uᵀ B u` is at least `0.45`. -/
theorem even_coeff_mulVec_eq_zero {d : Fin 18 → ℝ}
    (h : Matrix.of evenEigenTable.coeff *ᵥ d = 0) : d = 0 := by
  have hd := even_retained_rayleigh_ge d
  rw [h] at hd
  simp only [zero_dotProduct, mul_zero, zero_add] at hd
  have hsum : ∑ j, evenEigenTable.eigenvalue j * d j ^ 2 ≤ 0 := by linarith
  have hterm : ∀ j, 0 ≤ evenEigenTable.eigenvalue j * d j ^ 2 := fun j ↦
    mul_nonneg (evenEigenTable_eigenvalue_pos j).le (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp
    (le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ hterm j))
  funext j
  have hj := hz j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with h0 | h0
  · exact absurd h0 (evenEigenTable_eigenvalue_pos j).ne'
  · exact pow_eq_zero_iff (by norm_num) |>.mp h0

/-- **At least `18` even eigenvalues are at least `0.45`** ("all eigenvalues `λ ≥ 0.45`", p. 64),
in max-min form: there is a subspace of dimension `18` of the coordinates of the `1257` even
modes on which `uᵀ A u ≥ 0.45 uᵀ B u`. With `exists_even_rayleigh_le` this separates the `18`
retained eigenvalues of `A u = λ B u` from the others at `0.45` and `0.449`. The subspace is
the span of the stored eigenvectors. -/
theorem exists_even_rayleigh_ge :
    ∃ W : Submodule ℝ (Fin 1257 → ℝ), Module.finrank ℝ W = 18 ∧
      ∀ u ∈ W, 9 / 20 * (u ⬝ᵥ diagonal (evenEigenTable.energyDiag eta2) *ᵥ u) ≤
        u ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ u := by
  have h := exists_submodule_le_dotProduct_mulVec_of_columns (ι := Fin 1257) (κ := Fin 18)
    (A := evenEigenTable.matrixQ QBall) (B := diagonal (evenEigenTable.energyDiag eta2))
    (V := Matrix.of evenEigenTable.coeff) (τ := 9 / 20)
    (fun d hd ↦ even_coeff_mulVec_eq_zero hd)
    (fun d ↦ le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (evenEigenTable_eigenvalue_pos j).le (sq_nonneg _))))
      (even_retained_rayleigh_ge d))
  rwa [Fintype.card_fin] at h

/-- **On the span of the stored odd eigenvectors the quotient is at least `0.45`**: for every
combination `u = V d` of the `25` stored odd eigenvectors,
`uᵀ A u ≥ 0.45 uᵀ B u + (1/100) ∑ λ̄ⱼ dⱼ²`. The proof is that of the even sector. -/
theorem odd_retained_rayleigh_ge (d : Fin 25 → ℝ) :
    9 / 20 * ((Matrix.of oddEigenTable.coeff *ᵥ d) ⬝ᵥ
        diagonal (oddEigenTable.energyDiag eta2) *ᵥ (Matrix.of oddEigenTable.coeff *ᵥ d)) +
      1 / 100 * ∑ j, oddEigenTable.eigenvalue j * d j ^ 2 ≤
    (Matrix.of oddEigenTable.coeff *ᵥ d) ⬝ᵥ
      oddEigenTable.matrixQ QBall *ᵥ (Matrix.of oddEigenTable.coeff *ᵥ d) := by
  have key := gramMatrix_signs_dotProduct (Matrix.of oddPairing) oddEnergy
    (Matrix.of fun (k : Fin 1260) (j : Fin 25) ↦ oddEigenTable.coeff k j)
    oddEigenTable.eigenvalue (29 / 64) (1 / 100) (fun p : Fin 1260 ↦ oddEigenTable.sign p)
    oddSign_sq d
  have h := (oddRetained_gram d).trans_eq key
  rw [← oddMatrixQ_eq_signed] at h
  have hB := (PosSemidef.diagonal (d := oddEnergy) fun k ↦
    (oddEnergy_pos k).le).dotProduct_mulVec_nonneg
      ((Matrix.of fun (k : Fin 1260) (j : Fin 25) ↦ oddEigenTable.coeff k j) *ᵥ d)
  rw [star_trivial] at hB
  have arith : ∀ {a b c : ℝ}, 0 ≤ a - 29 / 64 * b - 1 / 100 * c → 0 ≤ b →
      9 / 20 * b + 1 / 100 * c ≤ a := fun h1 h2 ↦ by linarith
  exact arith h hB

/-- The `25` stored odd eigenvectors are linearly independent, as the even ones. -/
theorem odd_coeff_mulVec_eq_zero {d : Fin 25 → ℝ}
    (h : Matrix.of oddEigenTable.coeff *ᵥ d = 0) : d = 0 := by
  have hd := odd_retained_rayleigh_ge d
  rw [h] at hd
  simp only [zero_dotProduct, mul_zero, zero_add] at hd
  have hsum : ∑ j, oddEigenTable.eigenvalue j * d j ^ 2 ≤ 0 := by linarith
  have hterm : ∀ j, 0 ≤ oddEigenTable.eigenvalue j * d j ^ 2 := fun j ↦
    mul_nonneg (oddEigenTable_eigenvalue_pos j).le (sq_nonneg _)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp
    (le_antisymm hsum (Finset.sum_nonneg fun j _ ↦ hterm j))
  funext j
  have hj := hz j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hj with h0 | h0
  · exact absurd h0 (oddEigenTable_eigenvalue_pos j).ne'
  · exact pow_eq_zero_iff (by norm_num) |>.mp h0

/-- **At least `25` odd eigenvalues are at least `0.45`**, in max-min form: there is a subspace
of dimension `25` of the coordinates of the `1260` odd modes on which `uᵀ A u ≥ 0.45 uᵀ B u`.
With `exists_odd_rayleigh_le` this separates the `25` retained eigenvalues from the others at
`0.45` and `0.445`. The subspace is the span of the stored eigenvectors. -/
theorem exists_odd_rayleigh_ge :
    ∃ W : Submodule ℝ (Fin 1260 → ℝ), Module.finrank ℝ W = 25 ∧
      ∀ u ∈ W, 9 / 20 * (u ⬝ᵥ diagonal (oddEigenTable.energyDiag eta2) *ᵥ u) ≤
        u ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ u := by
  have h := exists_submodule_le_dotProduct_mulVec_of_columns (ι := Fin 1260) (κ := Fin 25)
    (A := oddEigenTable.matrixQ QBall) (B := diagonal (oddEigenTable.energyDiag eta2))
    (V := Matrix.of oddEigenTable.coeff) (τ := 9 / 20)
    (fun d hd ↦ odd_coeff_mulVec_eq_zero hd)
    (fun d ↦ le_trans (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ ↦
        mul_nonneg (oddEigenTable_eigenvalue_pos j).le (sq_nonneg _))))
      (odd_retained_rayleigh_ge d))
  rwa [Fintype.card_fin] at h

/-- **The Gram defect of (4.76) in the even setting, given (4.70) and (4.72)**:
`‖I - G_E‖_F ≤ 1/5000` for the Gram matrix `G_E` of the `18` retained even modes in the energy
inner product. (4.76) needs `‖I - G_E‖_F < 1`, and `ε₄` of Lemma 2 is the residue number
divided by `√(1 - ‖I - G_E‖_F)`. The bound comes from the width of level 8's table of the
energies, by which the method gives about `1.4·10⁻⁴` here; in floating point the defect is
below `10⁻¹²`. The proof is the sum `evenGramDefect_sq_le`. -/
theorem even_gramDefect_le (h70 : CompensationNonneg) (h72 : CompensationLe) :
    (evenSetting h70 h72).gramDefect ≤ 1 / 5000 :=
  evenEigenTable.setting_gramDefect_le_of_frobenius QBall _ _ _ _ _ (by norm_num)
    evenGramDefect_sq_le

/-- **The Gram defect of (4.76) in the odd setting, given (4.70) and (4.72)**:
`‖I - G_E‖_F ≤ 1/5000` for the `25` retained odd modes, as in the even setting. -/
theorem odd_gramDefect_le (h70 : CompensationNonneg) (h72 : CompensationLe) :
    (oddSetting h70 h72).gramDefect ≤ 1 / 5000 :=
  oddEigenTable.setting_gramDefect_le_of_frobenius QBall _ _ _ _ _ (by norm_num)
    oddGramDefect_sq_le

/-- **(4.76) from four finite sums, given (4.70) and (4.72).** Of the six sums of
`gram_errors_le_of_frobenius` the two Gram defects are proved (`evenGramDefect_sq_le`,
`oddGramDefect_sq_le`). Four remain, two in each sector, for `G_Q = Cᵀ A C` and
`P = A C - B C Λ̄`:

* `∑ᵢⱼ (G_Q i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ (2.8·10⁻⁷)²`,
* `∑ⱼₖ (P k j)² / B k k / λ̄ⱼ² ≤ ρ²` with `0 ≤ ρ` and `ρ / √(1 - 1/5000) ≤ 2.8·10⁻⁷`.

The statement has the row vectors `Cⱼᵀ A`, which are the columns of `A C` because `A` is
symmetric. The four sums are hypotheses here; `gram_errors_le` applies this theorem to the sums that
the kernel has bounded. -/
theorem gram_errors_le_of_sums (h70 : CompensationNonneg) (h72 : CompensationLe) {ρU ρv : ℝ}
    (hρU0 : 0 ≤ ρU) (hρUle : ρU / √(1 - 1 / 5000) ≤ 28 / 10 ^ 8)
    (hρv0 : 0 ≤ ρv) (hρvle : ρv / √(1 - 1 / 5000) ≤ 28 / 10 ^ 8)
    (hQU : ∑ i, ∑ j, (((fun k ↦ evenEigenTable.coeff k i) ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ
        fun k ↦ evenEigenTable.coeff k j) - if i = j then evenEigenTable.eigenvalue i else 0) ^ 2 /
      (evenEigenTable.eigenvalue i * evenEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2)
    (hPU : ∑ j, (∑ k, (((fun p ↦ evenEigenTable.coeff p j) ᵥ* evenEigenTable.matrixQ QBall) k -
        evenEigenTable.eigenvalue j * (evenEigenTable.energyDiag eta2 k *
          evenEigenTable.coeff k j)) ^ 2 / evenEigenTable.energyDiag eta2 k) /
      evenEigenTable.eigenvalue j ^ 2 ≤ ρU ^ 2)
    (hQv : ∑ i, ∑ j, (((fun k ↦ oddEigenTable.coeff k i) ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ
        fun k ↦ oddEigenTable.coeff k j) - if i = j then oddEigenTable.eigenvalue i else 0) ^ 2 /
      (oddEigenTable.eigenvalue i * oddEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2)
    (hPv : ∑ j, (∑ k, (((fun p ↦ oddEigenTable.coeff p j) ᵥ* oddEigenTable.matrixQ QBall) k -
        oddEigenTable.eigenvalue j * (oddEigenTable.energyDiag eta2 k *
          oddEigenTable.coeff k j)) ^ 2 / oddEigenTable.energyDiag eta2 k) /
      oddEigenTable.eigenvalue j ^ 2 ≤ ρv ^ 2) :
    GramErrorsLe h70 h72 :=
  gram_errors_le_of_frobenius h70 h72 (by interval) (by interval) hρU0 hρUle (by interval)
    (by interval) hρv0 hρvle hQU evenGramDefect_sq_le hPU hQv oddGramDefect_sq_le hPv

/-- **(4.76), p. 43, given (4.70) and (4.72)**: `ε₃ ≤ 2.8·10⁻⁷`, `‖I - G_E‖_F < 1` and
`ε₄ ≤ 2.8·10⁻⁷` for the November data, in the even and in the odd setting. The numbers `ε₃`,
`ε₄` measure how far the stored eigenvectors are from exact eigenvectors of the matrix problem
(6.6), and Lemma 2 needs them this small. The proof is `gram_errors_le_of_sums` with the Gram test
and the residual test of each sector, whose sums the kernel has bounded by `(2.8·10⁻⁷)²` and
`(2.799·10⁻⁷)²` in integers (`evenGramSum_le`, `evenResidueSum_le`, `oddGramSum_le`,
`oddResidueSum_le`). FloatLib's `interval` checks that `2.799·10⁻⁷ / √(1 - 1/5000) ≤ 2.8·10⁻⁷`,
the factor of the Gram defect. -/
theorem gram_errors_le (h70 : CompensationNonneg) (h72 : CompensationLe) : GramErrorsLe h70 h72 :=
  gram_errors_le_of_sums h70 h72 (ρU := 2799 / 10 ^ 10) (ρv := 2799 / 10 ^ 10) (by interval)
    (by interval) (by interval) (by interval) evenGramSum_le evenResidueSum_le oddGramSum_le
    oddResidueSum_le

/-- **The next even eigenvalue is at least `7349/16384 = 0.44854…`** ("`λ^U_19 ≈ 0.449`", p. 64),
in max-min form: there is a subspace of dimension `19` of the coordinates of the `1257` even modes
on which `uᵀ A u ≥ (7349/16384) uᵀ B u`, for the matrices `A`, `B` of (6.6). With
`exists_even_rayleigh_le` the `19`th eigenvalue of `A u = λ B u` lies between `0.4485` and `0.449`,
so it rounds to the printed `0.449`. `7349/16384` is the least multiple of `2⁻¹⁴` that is at least
`0.4485`. The subspace is spanned by the `18` stored eigenvectors and one more vector `x` with
`xᵀ (A - δ B) x ≥ 1/10000` (`evenNext_gap`) and `|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for every stored
eigenvector (`evenNext_cross`), both from kernel checks on integers. The margin `(1/100) ∑ λ̄ⱼ dⱼ²`
of `even_retained_rayleigh_ge` pays for the cross terms: with `λ̄ⱼ ≥ 9/20`
(`Data.Samples.evenValues_ge`), `∑ⱼ (10⁻⁴)² / ((1/100) λ̄ⱼ) ≤ 18/400000 < 1/10000`, which is the
last hypothesis of `exists_submodule_le_dotProduct_mulVec_of_columns_cons`. -/
theorem exists_even_next_rayleigh_ge :
    ∃ W : Submodule ℝ (Fin 1257 → ℝ), Module.finrank ℝ W = 19 ∧
      ∀ u ∈ W, 7349 / 16384 * (u ⬝ᵥ diagonal (evenEigenTable.energyDiag eta2) *ᵥ u) ≤
        u ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ u := by
  have hB : ∀ u : Fin 1257 → ℝ, 0 ≤ u ⬝ᵥ diagonal evenEnergy *ᵥ u := fun u ↦ by
    have h := (PosSemidef.diagonal (d := evenEnergy) fun k ↦
      (evenEnergy_pos k).le).dotProduct_mulVec_nonneg u
    rwa [star_trivial] at h
  have hlam : ∀ j, (9 / 20 : ℝ) ≤ evenEigenTable.eigenvalue j := fun j ↦ by
    have h := (Rat.cast_le (K := ℝ)).mpr (Data.Samples.evenValues_ge j)
    push_cast at h
    exact h
  have arith : ∀ {a b : ℝ} (d : Fin 18 → ℝ),
      9 / 20 * b + 1 / 100 * ∑ j, evenEigenTable.eigenvalue j * d j ^ 2 ≤ a → 0 ≤ b →
      7349 / 16384 * b + ∑ j, 1 / 100 * evenEigenTable.eigenvalue j * d j ^ 2 ≤ a :=
    fun d h1 h2 ↦ by
      rw [Finset.mul_sum] at h1
      simp only [← mul_assoc] at h1
      linarith
  have h := exists_submodule_le_dotProduct_mulVec_of_columns_cons (ι := Fin 1257) (κ := Fin 18)
    (A := evenEigenTable.matrixQ QBall) (B := diagonal (evenEigenTable.energyDiag eta2))
    (V := Matrix.of evenEigenTable.coeff) (x := evenNextVec)
    (w := fun j ↦ 1 / 100 * evenEigenTable.eigenvalue j) (c := fun _ ↦ 1 / 10 ^ 4)
    (τ := 7349 / 16384) (μ := 1 / 10000)
    (evenMatrixQ_isSymm.sub ((isSymm_diagonal _).smul _))
    (fun j ↦ mul_pos (by interval) (evenEigenTable_eigenvalue_pos j))
    (fun d ↦ arith d (even_retained_rayleigh_ge d) (hB (Matrix.of evenEigenTable.coeff *ᵥ d)))
    evenNext_cross evenNext_gap ?_
  · rwa [Fintype.card_fin] at h
  · calc ∑ j : Fin 18, (1 / 10 ^ 4 : ℝ) ^ 2 / (1 / 100 * evenEigenTable.eigenvalue j)
        ≤ ∑ _j : Fin 18, (1 / 400000 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have h9 := hlam j
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ < 1 / 10000 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          interval

/-- **The next odd eigenvalue is at least `7267/16384 = 0.44354…`** ("`λ^v_26 ≈ 0.444`", p. 64), in
max-min form: there is a subspace of dimension `26` of the coordinates of the `1260` odd modes on
which `uᵀ A u ≥ (7267/16384) uᵀ B u`, for the matrices `A`, `B` of (6.6). With
`exists_odd_rayleigh_le` the `26`th eigenvalue of `A u = λ B u` lies between `0.4435` and `0.445`,
an interval that contains the printed `0.444`. `7267/16384` is the least multiple of `2⁻¹⁴` that is
at least `0.4435`. The subspace is spanned by the `25` stored eigenvectors and one more vector `x`
with `xᵀ (A - δ B) x ≥ 1/10000` (`oddNext_gap`) and `|C_jᵀ (A - δ B) x| ≤ 10⁻⁴` for every stored
eigenvector (`oddNext_cross`), both from kernel checks on integers. The margin `(1/100) ∑ λ̄ⱼ dⱼ²`
of `odd_retained_rayleigh_ge` pays for the cross terms: with `λ̄ⱼ ≥ 9/20`
(`Data.Samples.oddValues_ge`), `∑ⱼ (10⁻⁴)² / ((1/100) λ̄ⱼ) ≤ 25/400000 < 1/10000`, which is the
last hypothesis of `exists_submodule_le_dotProduct_mulVec_of_columns_cons`. -/
theorem exists_odd_next_rayleigh_ge :
    ∃ W : Submodule ℝ (Fin 1260 → ℝ), Module.finrank ℝ W = 26 ∧
      ∀ u ∈ W, 7267 / 16384 * (u ⬝ᵥ diagonal (oddEigenTable.energyDiag eta2) *ᵥ u) ≤
        u ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ u := by
  have hB : ∀ u : Fin 1260 → ℝ, 0 ≤ u ⬝ᵥ diagonal oddEnergy *ᵥ u := fun u ↦ by
    have h := (PosSemidef.diagonal (d := oddEnergy) fun k ↦
      (oddEnergy_pos k).le).dotProduct_mulVec_nonneg u
    rwa [star_trivial] at h
  have hlam : ∀ j, (9 / 20 : ℝ) ≤ oddEigenTable.eigenvalue j := fun j ↦ by
    have h := (Rat.cast_le (K := ℝ)).mpr (Data.Samples.oddValues_ge j)
    push_cast at h
    exact h
  have arith : ∀ {a b : ℝ} (d : Fin 25 → ℝ),
      9 / 20 * b + 1 / 100 * ∑ j, oddEigenTable.eigenvalue j * d j ^ 2 ≤ a → 0 ≤ b →
      7267 / 16384 * b + ∑ j, 1 / 100 * oddEigenTable.eigenvalue j * d j ^ 2 ≤ a :=
    fun d h1 h2 ↦ by
      rw [Finset.mul_sum] at h1
      simp only [← mul_assoc] at h1
      linarith
  have h := exists_submodule_le_dotProduct_mulVec_of_columns_cons (ι := Fin 1260) (κ := Fin 25)
    (A := oddEigenTable.matrixQ QBall) (B := diagonal (oddEigenTable.energyDiag eta2))
    (V := Matrix.of oddEigenTable.coeff) (x := oddNextVec)
    (w := fun j ↦ 1 / 100 * oddEigenTable.eigenvalue j) (c := fun _ ↦ 1 / 10 ^ 4)
    (τ := 7267 / 16384) (μ := 1 / 10000)
    (oddMatrixQ_isSymm.sub ((isSymm_diagonal _).smul _))
    (fun j ↦ mul_pos (by interval) (oddEigenTable_eigenvalue_pos j))
    (fun d ↦ arith d (odd_retained_rayleigh_ge d) (hB (Matrix.of oddEigenTable.coeff *ᵥ d)))
    oddNext_cross oddNext_gap ?_
  · rwa [Fintype.card_fin] at h
  · calc ∑ j : Fin 25, (1 / 10 ^ 4 : ℝ) ^ 2 / (1 / 100 * oddEigenTable.eigenvalue j)
        ≤ ∑ _j : Fin 25, (1 / 400000 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          have h9 := hlam j
          rw [div_le_iff₀ (by positivity)]
          linarith
      _ < 1 / 10000 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          interval

end NavierStokes.Nonuniqueness.Exact.November
