/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.MatrixPerturbation
public import CAS.Numerics.MatrixPositivity
public import CAS.Numerics.PackedLDL

/-!
# Exact positivity checks at a centre, for a matrix known up to a residue

## Motivation

The exact checks of this folder certify a matrix with integer or rational entries. The matrix
of an analytic problem has real entries, known through such a centre and a bound on the
difference. What do the checks at the centre give for the real matrix?

## The idea

A check at the centre `C` gives `m |x|² ≤ xᵀ C x`. An entrywise bound `|A - C| ≤ E` gives
`|xᵀ (A - C) x| ≤ r |x|²` with `r` a bound of the Schur weights of `E`. So `A` has the lower
bound `m - r`, and a symmetric `A` is positive definite when `r < m`. This is the test that
Hou, Wang and Yang describe for the constant `K₆`: a numerical `LDLᵀ` decomposition, a small
residue, and diagonal entries away from zero. Here the factor is the one of the shifted centre
`C - m I`, so that `m` is the distance from zero, and the residue is `A - C` together with the
exact residual of the factor, which the check bounds itself.

For `3 × 3` matrices the check at the centre is Sylvester's criterion, and the residue is a
single constant `ε` for all entries, with the loss `3 ε`.

## Main results

* `posDef_of_ldltCheck_center`, `dotProduct_mulVec_ge_of_ldltCheck_center` (all sizes, the dense
  check): a passing `ldltCheck M L d s τ` and `|A - M / 2 ^ s| ≤ E` give `A ⪰ (τ - r) I`.
* `posDef_of_ldltRowCheck_center`, `dotProduct_mulVec_ge_of_ldltRowCheck_center` (all sizes, the
  packed check): the same from the packed row checks of `PackedLDL`.
* `quadForm_le_of_sylvester3` (all rational symmetric `3 × 3` matrices): Sylvester's test of
  `m I - C` gives the upper bound `m` of the form.
* `dotProduct_mulVec_ge_of_sylvester3_center`, `dotProduct_mulVec_le_of_sylvester3_center` (all
  real `3 × 3` matrices within `ε` of a rational symmetric centre): the bounds `m - 3 ε` and
  `m + 3 ε` of the form.

## Relations

The checks are `ldltCheck` and `sylvester3Check` of `CAS.Numerics.MatrixPositivity` and
`ldltRowCheck` of `CAS.Numerics.PackedLDL`, with their soundness theorems
`quadForm_ge_of_ldltCheck`, `quadForm_ge_of_sylvester3` and `quadForm_ge_of_ldltRowCheck_div`.
The step from the centre to the real matrix is `posDef_of_center_abs_le` of
`CAS.Numerics.MatrixPerturbation`. For a centre with rational entries and an exact factor,
`CAS.Analysis.Matrix.quadForm_ge_of_ldlCheck` feeds the same theorem. In PDEAtlas,
`PDE.Analysis.Matrix.capture_form_nonneg_of_center` treats the capture matrix, whose entries
are quadratic in the uncertain matrix, with a finer residue.

## What stays open

The checks need the centre and the bounds `E` as data. Nothing here produces them.

## References

* T. Y. Hou, Y. Wang and C. Yang, "Nonuniqueness of Leray-Hopf solutions to the unforced
  incompressible 3D Navier-Stokes Equation", arXiv:2509.25116v3, p. 33 and Section 7.4.
  <https://arxiv.org/abs/2509.25116v3>
-/

@[expose] public section

open Finset Matrix CAS.Analysis.Matrix

namespace CAS.Numerics

/-! ### The dense check -/

/-- **Dense `LDLᵀ` check at a centre, with margin.** If `ldltCheck M L d s τ` passes and the
real matrix `A` has `|A i j - M i j / 2 ^ s| ≤ E i j` with Schur weights of `E` at most `r`,
then `(τ - r) |x|² ≤ xᵀ A x`. -/
theorem dotProduct_mulVec_ge_of_ldltCheck_center {n : ℕ} {M L : Fin n → Fin n → ℤ}
    {d : Fin n → ℕ} {s : ℕ} {τ : ℚ} (h : ldltCheck M L d s τ = true)
    {A E : Matrix (Fin n) (Fin n) ℝ} (hE : ∀ i j, |A i j - (M i j : ℝ) / 2 ^ s| ≤ E i j)
    {p : Fin n → ℝ} (hp : ∀ i, 0 < p i) {r : ℝ} (hr : ∀ i, schurWeight E p i ≤ r)
    (x : Fin n → ℝ) : ((τ : ℝ) - r) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  dotProduct_mulVec_ge_of_center_abs_le (C := Matrix.of fun i j ↦ (M i j : ℝ) / 2 ^ s)
    (quadForm_ge_of_ldltCheck M L d s τ h) hE hp hr x

/-- **Dense `LDLᵀ` check at a centre.** If `ldltCheck M L d s τ` passes and the symmetric real
matrix `A` has `|A i j - M i j / 2 ^ s| ≤ E i j` with Schur weights of `E` at most `r < τ`, then
`A` is positive definite. -/
theorem posDef_of_ldltCheck_center {n : ℕ} {M L : Fin n → Fin n → ℤ} {d : Fin n → ℕ} {s : ℕ}
    {τ : ℚ} (h : ldltCheck M L d s τ = true) {A E : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hE : ∀ i j, |A i j - (M i j : ℝ) / 2 ^ s| ≤ E i j) {p : Fin n → ℝ} (hp : ∀ i, 0 < p i)
    {r : ℝ} (hr : ∀ i, schurWeight E p i ≤ r) (hrτ : r < τ) : A.PosDef :=
  posDef_of_center_abs_le (C := Matrix.of fun i j ↦ (M i j : ℝ) / 2 ^ s) hA hrτ
    (quadForm_ge_of_ldltCheck M L d s τ h) hE hp hr

/-! ### The packed check -/

/-- The packed row checks bound the form of the centre `M / q`, as a matrix, from below by
`τ`: `quadForm_ge_of_ldltRowCheck_div` with the entries read through `Matrix.of`. -/
private theorem quadForm_ge_of_ldltRowCheck_center (p : PackedLDLParams) (Mrow Urow d : ℕ → ℕ)
    (hp : p.valid = true) (hrows : ∀ i < p.size, ldltRowCheck p Mrow Urow d i = true)
    {q τ : ℝ} (hscale : 0 < p.scale) (hq : 0 < q)
    (hτ : p.scale * q * τ + p.size * slotBias p.residualBits ≤ p.shift) (y : Fin p.size → ℝ) :
    τ * ∑ i, y i ^ 2 ≤ ∑ i, ∑ j,
      (Matrix.of fun i j : Fin p.size ↦ (signedSlot p.width j.val (Mrow i.val) : ℝ) / q) i j *
        y i * y j :=
  quadForm_ge_of_ldltRowCheck_div p Mrow Urow d hp hrows hscale hq hτ y

/-- **Packed `LDLᵀ` check at a centre, with margin.** If the packed row checks pass for the
centre `M / q` with shift `τ` (`quadForm_ge_of_ldltRowCheck_div`) and the real matrix `A` has
`|A i j - M i j / q| ≤ E i j` with Schur weights of `E` at most `r`, then
`(τ - r) |x|² ≤ xᵀ A x`. -/
theorem dotProduct_mulVec_ge_of_ldltRowCheck_center (p : PackedLDLParams)
    (Mrow Urow d : ℕ → ℕ) (hp : p.valid = true)
    (hrows : ∀ i < p.size, ldltRowCheck p Mrow Urow d i = true) {q τ : ℝ}
    (hscale : 0 < p.scale) (hq : 0 < q)
    (hτ : p.scale * q * τ + p.size * slotBias p.residualBits ≤ p.shift)
    {A E : Matrix (Fin p.size) (Fin p.size) ℝ}
    (hE : ∀ i j, |A i j - (signedSlot p.width j.val (Mrow i.val) : ℝ) / q| ≤ E i j)
    {w : Fin p.size → ℝ} (hw : ∀ i, 0 < w i) {r : ℝ} (hr : ∀ i, schurWeight E w i ≤ r)
    (x : Fin p.size → ℝ) : (τ - r) * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x :=
  dotProduct_mulVec_ge_of_center_abs_le
    (quadForm_ge_of_ldltRowCheck_center p Mrow Urow d hp hrows hscale hq hτ) hE hw hr x

/-- **Packed `LDLᵀ` check at a centre.** If the packed row checks pass for the centre `M / q`
with shift `τ` and the symmetric real matrix `A` has `|A i j - M i j / q| ≤ E i j` with Schur
weights of `E` at most `r < τ`, then `A` is positive definite. This is the test of `K₆` of Hou,
Wang and Yang, p. 33, for a matrix of the size of the trial space. -/
theorem posDef_of_ldltRowCheck_center (p : PackedLDLParams) (Mrow Urow d : ℕ → ℕ)
    (hp : p.valid = true) (hrows : ∀ i < p.size, ldltRowCheck p Mrow Urow d i = true)
    {q τ : ℝ} (hscale : 0 < p.scale) (hq : 0 < q)
    (hτ : p.scale * q * τ + p.size * slotBias p.residualBits ≤ p.shift)
    {A E : Matrix (Fin p.size) (Fin p.size) ℝ} (hA : A.IsSymm)
    (hE : ∀ i j, |A i j - (signedSlot p.width j.val (Mrow i.val) : ℝ) / q| ≤ E i j)
    {w : Fin p.size → ℝ} (hw : ∀ i, 0 < w i) {r : ℝ} (hr : ∀ i, schurWeight E w i ≤ r)
    (hrτ : r < τ) : A.PosDef :=
  posDef_of_center_abs_le hA hrτ
    (quadForm_ge_of_ldltRowCheck_center p Mrow Urow d hp hrows hscale hq hτ) hE hw hr

/-! ### Sylvester's test at a vertex -/

/-- **Sylvester's test, upper form.** A symmetric rational `3 × 3` matrix `C` whose reflected
shift `m I - C` passes `sylvester3Check` has quadratic upper bound `m`. It is
`quadForm_ge_of_sylvester3` for `-C` and `-m`. -/
theorem quadForm_le_of_sylvester3 (C : Matrix (Fin 3) (Fin 3) ℚ) (hC : C.IsSymm) (m : ℚ)
    (h : sylvester3Check (-C) (-m) = true) (v : Fin 3 → ℝ) :
    ∑ i, ∑ j, (C i j : ℝ) * v i * v j ≤ (m : ℝ) * ∑ i, v i ^ 2 := by
  have h1 := quadForm_ge_of_sylvester3 (-C) hC.neg (-m) h v
  simp only [Matrix.neg_apply, Rat.cast_neg, neg_mul, sum_neg_distrib] at h1
  linarith

/-- **Sylvester's test at a centre, lower form.** If `sylvester3Check C m` passes for a
symmetric rational centre `C` and the real matrix `A` is within `ε` of `C` in every entry, then
`(m - 3 ε) |v|² ≤ vᵀ A v`. For symmetric `A` this says `λmin(A) ≥ m - 3 ε`. -/
theorem dotProduct_mulVec_ge_of_sylvester3_center (C : Matrix (Fin 3) (Fin 3) ℚ)
    (hC : C.IsSymm) (m : ℚ) (h : sylvester3Check C m = true) {A : Matrix (Fin 3) (Fin 3) ℝ}
    {ε : ℝ} (hA : ∀ i j, |A i j - (C i j : ℝ)| ≤ ε) (v : Fin 3 → ℝ) :
    ((m : ℝ) - 3 * ε) * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  have hc : ∀ x : Fin 3 → ℝ, (m : ℝ) * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (Matrix.of fun i j ↦ (C i j : ℝ)) *ᵥ x := fun x ↦ by
    rw [← sum_sq_eq_dotProduct x, ← sum_sum_mul_mul_eq_dotProduct_mulVec]
    exact quadForm_ge_of_sylvester3 C hC m h x
  have h2 := dotProduct_mulVec_ge_of_center hc (abs_dotProduct_mulVec_sub_le_of_abs_le_const hA) v
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h2
  exact h2

/-- **Sylvester's test at a centre, upper form.** If `sylvester3Check (-C) (-m)` passes for a
symmetric rational centre `C` and the real matrix `A` is within `ε` of `C` in every entry, then
`vᵀ A v ≤ (m + 3 ε) |v|²`. For symmetric `A` this says `λmax(A) ≤ m + 3 ε`: the bound of the
eigenvalues at a grid node of Hou, Wang and Yang, Section 7.4. -/
theorem dotProduct_mulVec_le_of_sylvester3_center (C : Matrix (Fin 3) (Fin 3) ℚ)
    (hC : C.IsSymm) (m : ℚ) (h : sylvester3Check (-C) (-m) = true)
    {A : Matrix (Fin 3) (Fin 3) ℝ} {ε : ℝ} (hA : ∀ i j, |A i j - (C i j : ℝ)| ≤ ε)
    (v : Fin 3 → ℝ) : v ⬝ᵥ A *ᵥ v ≤ ((m : ℝ) + 3 * ε) * (v ⬝ᵥ v) := by
  have hc : ∀ x : Fin 3 → ℝ,
      x ⬝ᵥ (Matrix.of fun i j ↦ (C i j : ℝ)) *ᵥ x ≤ (m : ℝ) * (x ⬝ᵥ x) :=
    fun x ↦ by
      rw [← sum_sq_eq_dotProduct x, ← sum_sum_mul_mul_eq_dotProduct_mulVec]
      exact quadForm_le_of_sylvester3 C hC m h x
  have h2 := dotProduct_mulVec_le_of_center hc (abs_dotProduct_mulVec_sub_le_of_abs_le_const hA) v
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h2
  exact h2

end CAS.Numerics
