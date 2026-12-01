/-
Authors: Levent Alpöge, Tristan Buckmaster

The lemmas of this file come from modules of the Lean package of the paper
"Finite-time blow-up for the Navier–Stokes equations"
(https://github.com/tristanbuckmaster/navier-stokes, folder lean/, commit ad53419), where each was proved in
several modules. They are included here with the permission of the authors (20 November 2026).
-/
module

public import Mathlib
public import NavierStokes.Unforced.FracCell.StatementDefs
public import NavierStokes.Unforced.Space.Coord
public import PDE.Analysis.Complex.NormSq
public import PDE.Analysis.LinearAlgebra.InnerProduct
public import PDE.Analysis.Scalar.TriangularPolynomials

/-!
# Basic lemmas on the definitions of `FracCell/StatementDefs.lean`: general part

Small facts about the entries and the curl of a linear map of `ℝ³`, the cylindrical frame and real
quadratic forms are proved once here. The one used most is
`Breakdown.CellCert.CellAnalysis.frameMat_abs_le`: each entry of the matrix of a continuous linear
map `M` of `ℝ³` in the cylindrical frame at the angle `θ` satisfies `|frameMat θ M a b| ≤ ‖M‖`.
`Breakdown.CellCert.Finite.quad_add` says that `quadValue M x = x ⬝ᵥ (M *ᵥ x)` is additive in the
matrix. `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis` and
`NavierStokes.Unforced.FracCell.ModelFormParts` use the most of them.

## Motivation

Which basic facts about the definitions of `NavierStokes.Unforced.FracCell.StatementDefs`
(Definitions of the fractional cell system: data, cell calculus and the twelve conditions) do the
proofs of the library use again and again? This module proves each of them once. The statement
module holds its definitions in the order of the statement file and has no lemma of this kind, so
they are collected here (question `unforced`). This part holds the lemmas whose statement is about a
definition of the namespaces not named below.

## The idea

Each lemma is a short consequence of a definition: it unfolds the definition and closes the goal by
`simp`, `positivity`, `fun_prop` or a measurability argument, or by a computation of a few lines.
The definitions that occur most often in the statements are `Breakdown.CellCert.entry`,
`Breakdown.CellCert.Finite.quadValue`, `Breakdown.CellCert.CellAnalysis.CellBases`,
`Breakdown.CellCert.curlGradMatrix`, `Breakdown.CellCert.CellEnergy.basisFn` and
`Breakdown.CellCert.CellAnalysis.frameMat`.

## Main results

* **general lemma** `Breakdown.CellCert.CellAnalysis.frameMat_abs_le`: each entry of the matrix of a
  continuous linear map `M` of `ℝ³` in the cylindrical frame at the angle `θ` is bounded by the
  operator norm: `|frameMat θ M a b| ≤ ‖M‖` (used in 12 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.inner_unit_bound`: for every `u` in `ℝ³` and
  every angle `θ`, the inner product of `u` with each of the vectors `radialUnit θ`,
  `angularUnit θ`, `axialUnit` has absolute value at most `‖u‖` (used in 10 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.unit_norm`: each of the three vectors
  `radialUnit θ`, `angularUnit θ`, `axialUnit` of the cylindrical frame has norm at most one (used
  in 10 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.frameMat_cont`: each entry `frameMat θ M a b`
  of the matrix of a continuous linear map `M` of `ℝ³` in the cylindrical frame at the angle `θ` is
  continuous as a function of the pair `(θ, M)` (used in 7 modules).
* **general lemma** `Breakdown.CellCert.CellAnalysis.unit_cont`: each of the three vectors
  `radialUnit θ`, `angularUnit θ`, `axialUnit` of the cylindrical frame is a continuous function of
  the angle `θ` (used in 7 modules).
* **general lemma** `Breakdown.CellCert.Finite.quad_add`: the value `quadValue M x = x ⬝ᵥ (M *ᵥ x)`
  of a real matrix on a finite index type is additive in the matrix:
  `quadValue (A + B) x = quadValue A x + quadValue B x` (used in 7 modules).
* **general lemma** `Breakdown.CellCert.apply_sum`: a continuous linear map `M` of `ℝ³` acts through
  its entries `entry M a b = M (unitVector b) a`: for every `w` in `ℝ³` and every index `a`,
  `M w a = ∑ b, entry M a b * w b` (used in 6 modules).
* **general lemma** `Breakdown.CellCert.curl_apply`: the coordinate `i` of the vector `curlOf M` of
  a continuous linear map `M` of `ℝ³` is `∑ j, ∑ l, permSign i j l * entry M l j` (used in 6
  modules).

There are 55 further lemmas of the same kind. Each has its own docstring.

* **definition** `Breakdown.CellCert.CellEnergy.basisC`, `Breakdown.CellCert.curlRow`,
  `Breakdown.CellCert.GivenModel.rowProfileSum`; **general lemma**
  `Breakdown.continuous_heightDeriv`, `Breakdown.CellCert.curlOf_sq_le`,
  `Breakdown.CellCert.CellEnergy.sum_curlArray_mul`,
  `Breakdown.CellCert.CellEnergy.continuous_basisC`,
  `Breakdown.CellCert.CellEnergy.sum_unitArray_mul` and 5 more, in the last section of the file:
  definitions and basic facts that several modules use. Each has its own docstring.

## Relations

The module imports `NavierStokes.Unforced.FracCell.StatementDefs`,
`NavierStokes.Unforced.Space.Coord`, `PDE.Analysis.Complex.NormSq`,
`PDE.Analysis.LinearAlgebra.InnerProduct` and `PDE.Analysis.Scalar.TriangularPolynomials`. 84 modules of the library use at least one of its lemmas;
those that use the most are `NavierStokes.Unforced.FracCell.StatementDefsLemmas.CellAnalysis`,
`NavierStokes.Unforced.FracCell.ModelFormParts` and `NavierStokes.Unforced.CertCell.CertPivotCount`.

## What stays open

Nothing is left unproved. The lemmas are specific to the definitions of the statement module and
have no use outside this library.
-/

open PDE.Analysis

@[expose] public section

noncomputable section

namespace Breakdown.CellCert

section

open MeasureTheory

/-- The permutation sign `permSign i j l`, as a complex number, has norm at most one. -/
theorem sign_norm_le (i j l : Fin 3) : ‖(permSign i j l : ℂ)‖ ≤ 1 := by
  unfold permSign
  split_ifs <;> simp

/-- The cross product `crossVec a b` of two vectors of `ℝ³` is continuous as a function of the pair
`(a, b)`. -/
theorem cross_cont : Continuous fun q : Space × Space => crossVec q.1 q.2 := by
  simp only [crossVec, single_eq]
  fun_prop

end

open MeasureTheory in
open scoped ContDiff in
/-- For a continuous bilinear map `H` on `ℝ³` with values in `ℝ³`, the diagonal entry `(i, i)` of
`curlGradMatrix H` is `∑ b, ∑ q, permSign i b q * H (unitVector i) (unitVector b) q`. -/
theorem diag_entry (H : Space →L[ℝ] Space →L[ℝ] Space) (i : Fin 3) :
    entry (curlGradMatrix H) i i =
      ∑ b : Fin 3, ∑ q : Fin 3, permSign i b q * H (unitVector i) (unitVector b) q := by
  simp only [entry, curlGradMatrix, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  simp [unitVector, EuclideanSpace.inner_single_left, Fin.sum_univ_three]
  fin_cases i <;> simp

section

open MeasureTheory
open scoped ContDiff ENNReal

/-- The map `curlGradMatrix`, from `Space →L[ℝ] Space →L[ℝ] Space` to the continuous linear maps of
`ℝ³`, is continuous. -/
theorem curlGradMatrix_cont : Continuous curlGradMatrix := by
  unfold curlGradMatrix
  fun_prop

/-- The symmetric part `symPart M = (1 / 2) • (M + adjoint M)` is a continuous function of the
continuous linear map `M` of `ℝ³`. The adjoint is an isometry, hence continuous. -/
theorem symPart_cont : Continuous symPart := by
  unfold symPart
  exact (continuous_const (y := (1 / 2 : ℝ))).smul (continuous_id.add
    (ContinuousLinearMap.adjoint : (Space →L[ℝ] Space) ≃ₗᵢ⋆[ℝ] (Space →L[ℝ] Space)).continuous)

/-- The symmetric part of a continuous linear map `M` of `ℝ³` has operator norm at most that of `M`:
`‖symPart M‖ ≤ ‖M‖`. By the triangle inequality, since the adjoint has the same norm as `M`. -/
theorem symPart_le (M : Space →L[ℝ] Space) : ‖symPart M‖ ≤ ‖M‖ := by
  unfold symPart
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have h := norm_add_le M (ContinuousLinearMap.adjoint M)
  rw [LinearIsometryEquiv.norm_map] at h
  linarith

/-- The coordinate `i` of the vector `curlOf M` of a continuous linear map `M` of `ℝ³` is
`∑ j, ∑ l, permSign i j l * entry M l j`. -/
theorem curl_apply (M : Space →L[ℝ] Space) (i : Fin 3) :
    curlOf M i = ∑ j : Fin 3, ∑ l : Fin 3, permSign i j l * entry M l j := by
  fin_cases i <;> simp [curlOf, unitVector, Fin.sum_univ_three]

end

open MeasureTheory ComplexConjugate in
/-- The permutation sign `permSign i j l` of three indices in `Fin 3`, with the values `1`, `-1` and
`0`, has absolute value at most one. -/
theorem sign_abs_le (i j l : Fin 3) : |permSign i j l| ≤ 1 := by
  unfold permSign; split_ifs <;> norm_num

section

open MeasureTheory Matrix
open scoped ENNReal

/-- For a real `3 × 3` array `z`, `∑ i, (∑ j, ∑ l, permSign i j l * z j l) ^ 2` is at most
`2 * ∑ j, ∑ l, z j l ^ 2`. Each of the three inner sums is a difference `z j l - z l j`, and
`(x - y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2)`. -/
theorem sign_sum_sq_le (z : Fin 3 → Fin 3 → ℝ) :
    ∑ i : Fin 3, (∑ j : Fin 3, ∑ l : Fin 3, permSign i j l * z j l) ^ 2 ≤ 2 * ∑ j : Fin 3, ∑ l : Fin 3, z j l ^ 2 := by
  simp [Fin.sum_univ_three, permSign]
  nlinarith [sq_nonneg (z 1 2 + z 2 1), sq_nonneg (z 2 0 + z 0 2), sq_nonneg (z 0 1 + z 1 0),
    sq_nonneg (z 0 0), sq_nonneg (z 1 1), sq_nonneg (z 2 2)]

/-- For a continuous linear map `D` of `ℝ³`, the sum `SteadyCert.entrySq D` of the squared norms of
the three vectors `D (unitVector i)` is the sum of the squares of the nine entries:
`SteadyCert.entrySq D = ∑ i, ∑ l, entry D i l ^ 2`. -/
theorem entrySq_eq (D : Space →L[ℝ] Space) : SteadyCert.entrySq D = ∑ i : Fin 3, ∑ l : Fin 3, entry D i l ^ 2 := by
  simp only [SteadyCert.entrySq, norm_sq_three, entry, Fin.sum_univ_three]
  ring

end

open MeasureTheory Matrix Polynomial in
open scoped ContDiff ENNReal in
/-- The map `curlOf`, from the continuous linear maps of `ℝ³` to `ℝ³`, is continuous. -/
theorem continuous_curlOf : Continuous (curlOf : (Space →L[ℝ] Space) → Space) := by
  unfold curlOf entry
  fun_prop

section

open MeasureTheory Real

/-- A continuous linear map `M` of `ℝ³` acts through its entries `entry M a b = M (unitVector b) a`:
for every `w` in `ℝ³` and every index `a`, `M w a = ∑ b, entry M a b * w b`. The vector `w` is
expanded in the standard basis. -/
theorem apply_sum (M : Space →L[ℝ] Space) (w : Space) (a : Fin 3) :
    M w a = ∑ b : Fin 3, entry M a b * w b := by
  have hw : w = ∑ b : Fin 3, w b • Breakdown.unitVector b := by
    ext i; fin_cases i <;> simp [Breakdown.unitVector, Fin.sum_univ_three]
  conv_lhs => rw [hw]
  simp only [map_sum, map_smul, entry]
  simp [Fin.sum_univ_three, mul_comm]

/-- Each entry `entry M a b = M (unitVector b) a` of a continuous linear map `M` of `ℝ³` has
absolute value at most the operator norm `‖M‖`. A coordinate is at most the norm, and
`unitVector b` has norm one. -/
theorem entry_abs_le (M : Space →L[ℝ] Space) (a b : Fin 3) : |CellCert.entry M a b| ≤ ‖M‖ := by
  have h1 : |CellCert.entry M a b| ≤ ‖M (Breakdown.unitVector b)‖ := by
    rw [← Real.norm_eq_abs]; exact PiLp.norm_apply_le (M (Breakdown.unitVector b)) a
  have h2 : ‖M (Breakdown.unitVector b)‖ ≤ ‖M‖ * ‖Breakdown.unitVector b‖ := M.le_opNorm _
  have h3 : ‖Breakdown.unitVector b‖ = 1 := by simp [Breakdown.unitVector]
  rw [h3, mul_one] at h2
  exact h1.trans h2

end

end Breakdown.CellCert

namespace Breakdown.CellCert.CellAnalysis

open MeasureTheory in
/-- The entry pairing `entryPairing s t = ∑ a, ∑ b, s a b * conj (t a b)` of a complex `3 × 3` array
`W` with itself has the real part `∑ a, ∑ b, ‖W a b‖ ^ 2`. -/
theorem ep_self (W : Fin 3 → Fin 3 → ℂ) : (entryPairing W W).re = ∑ a : Fin 3, ∑ b : Fin 3, ‖W a b‖ ^ 2 := by
  unfold entryPairing
  simp only [Complex.re_sum, sq_norm_eq_re_mul_conj]

section

open MeasureTheory ComplexConjugate

/-- The Fourier coefficients in the angle of the frame matrix of a field `G` of continuous linear
maps of `ℝ³` change sign with the field: `modeMat m n (-G) r z = -modeMat m n G r z`. -/
theorem modeMat_negField (m : ℕ) (n : ℤ) (G : Space → (Space →L[ℝ] Space)) (r z : ℝ) :
    modeMat m n (-G) r z = -modeMat m n G r z := by
  funext a b
  simp only [modeMat, frameMat, Pi.neg_apply, _root_.neg_apply, inner_neg_left, Complex.ofReal_neg,
    mul_neg, intervalIntegral.integral_neg]

/-- The Fourier coefficients in the angle of the frame components of a field `H` of continuous
bilinear maps on `ℝ³` change sign with the field:
`modeThird m n (-H) a b c = -modeThird m n H a b c`. -/
theorem modeThird_negField (m : ℕ) (n : ℤ) (H : Space → (Space →L[ℝ] Space →L[ℝ] Space)) (a b c : Fin 3) :
    modeThird m n (-H) a b c = -modeThird m n H a b c := by
  funext p
  simp only [modeThird, frameThird, Pi.neg_apply, _root_.neg_apply, inner_neg_left, Complex.ofReal_neg,
    mul_neg, intervalIntegral.integral_neg]

end

section

open MeasureTheory Real Set

/-- For every real `θ`, the vector `angularUnit θ` of `ℝ³`, with the coordinates
`(-sin θ, cos θ, 0)`, is `(-sin θ) • unitVector 0 + cos θ • unitVector 1`. -/
theorem angularUnit_eq (θ : ℝ) : angularUnit θ = (-Real.sin θ) • unitVector 0 + Real.cos θ • unitVector 1 := by
  ext i; fin_cases i <;> simp [angularUnit, unitVector]

/-- For every real `θ`, the vector `radialUnit θ` of `ℝ³`, with the coordinates
`(cos θ, sin θ, 0)`, is `cos θ • unitVector 0 + sin θ • unitVector 1`. -/
theorem radialUnit_eq (θ : ℝ) : radialUnit θ = Real.cos θ • unitVector 0 + Real.sin θ • unitVector 1 := by
  ext i; fin_cases i <;> simp [radialUnit, unitVector]

end

section

open MeasureTheory Set Real

/-- The angular unit vector `angularUnit θ = (-sin θ, cos θ, 0)` of `ℝ³` is a continuous function of
the angle `θ`. -/
theorem angularUnit_cont : Continuous CellAnalysis.angularUnit := by
  have e : CellAnalysis.angularUnit = fun θ => (-Real.sin θ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.cos θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext θ; simp only [CellAnalysis.angularUnit]; rw [euclideanSpace_single_eq_smul_single_one 0, euclideanSpace_single_eq_smul_single_one 1]
  rw [e]; fun_prop

/-- The radial unit vector `radialUnit θ = (cos θ, sin θ, 0)` of `ℝ³` is a continuous function of
the angle `θ`. -/
theorem radialUnit_cont : Continuous CellAnalysis.radialUnit := by
  have e : CellAnalysis.radialUnit = fun θ => Real.cos θ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      Real.sin θ • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    funext θ; simp only [CellAnalysis.radialUnit]; rw [euclideanSpace_single_eq_smul_single_one 0, euclideanSpace_single_eq_smul_single_one 1]
  rw [e]; fun_prop

/-- Each of the three vectors `radialUnit θ`, `angularUnit θ`, `axialUnit` of the cylindrical frame
has norm at most one. -/
theorem unit_norm (θ : ℝ) (b : Fin 3) : ‖![radialUnit θ, angularUnit θ, axialUnit] b‖ ≤ 1 := by
  fin_cases b <;> simp [radialUnit, angularUnit, axialUnit, EuclideanSpace.norm_eq, Fin.sum_univ_three]

end

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellCoordinates

open MeasureTheory in
/-- For a list `parts` of pairs of an index in `Fin n` and a real number, and a function `f` on
`Fin n`, `∑ i, rowEntries parts i * f i` is the sum over the list of the products `p.2 * f p.1`.
By induction on the list. -/
theorem sum_rowEntries {n : ℕ} (parts : List (Fin n × ℝ)) (f : Fin n → ℝ) :
    ∑ i, rowEntries parts i * f i = (parts.map (fun p => p.2 * f p.1)).sum := by
  induction parts with
  | nil => simp [rowEntries]
  | cons p ps ih =>
    simp only [rowEntries, List.map_cons, List.sum_cons] at ih ⊢
    rw [Finset.sum_congr rfl (fun i _ => add_mul _ _ _), Finset.sum_add_distrib, ih]
    simp [ite_mul, Finset.sum_ite_eq]

end Breakdown.CellCert.CellCoordinates

namespace Breakdown.CellCert.CellEnergy

section

open MeasureTheory Matrix

/-- Each function `basisFn B j l`, the product of a polynomial in `p.1` and a polynomial in `p.2`,
is continuous on `ℝ × ℝ`. -/
theorem basis_continuous (B : CellAnalysis.CellBases) (j l : ℕ) : Continuous (fun p : ℝ × ℝ => basisFn B j l p) := by
  unfold basisFn CellAnalysis.CellBases.radialPoly CellAnalysis.CellBases.heightPoly
  fun_prop

/-- For a low index `I`, a complex matrix `Gm` on the pairs of a mode and a slot, and a vector `u`,
the value `quadFormValue (formOfRows (slotRow I) Gm) u` is the real part of
`∑ σ, ∑ σ', conj (u (slotIndex I σ.1 σ.2)) * Gm σ σ' * u (slotIndex I σ'.1 σ'.2)`. Each slot row
is the indicator of one index, so the sums over the indices collapse. -/
theorem quad_slot {D : Type} [Fintype D] [DecidableEq D] {modes : Finset ℤ} {Q q : ℕ}
    (I : LowIndex D modes Q q) (Gm : Matrix (modes × CellEnergy.LowSlot Q) (modes × CellEnergy.LowSlot Q) ℂ) (u : D → ℂ) :
    CellFormula.quadFormValue (formOfRows (slotRow I) Gm) u =
      (∑ σ, ∑ σ', (starRingEnd ℂ) (u (slotIndex I σ.1 σ.2)) * Gm σ σ' * u (slotIndex I σ'.1 σ'.2)).re := by
  unfold CellFormula.quadFormValue formOfRows
  congr 1
  have hr : ∀ σ σ' : modes × CellEnergy.LowSlot Q, ∑ d, ∑ d', (starRingEnd ℂ) (u d) *
      ((starRingEnd ℂ) (slotRow I σ d) * Gm σ σ' * slotRow I σ' d' * u d') =
      (starRingEnd ℂ) (u (slotIndex I σ.1 σ.2)) * Gm σ σ' * u (slotIndex I σ'.1 σ'.2) := by
    intro σ σ'
    simp only [slotRow, apply_ite (starRingEnd ℂ), map_one, map_zero, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hl : star u ⬝ᵥ ((fun d d' => ∑ σ, ∑ σ', (starRingEnd ℂ) (slotRow I σ d) * Gm σ σ' * slotRow I σ' d') *ᵥ u) =
      ∑ d, ∑ d', ∑ σ, ∑ σ', (starRingEnd ℂ) (u d) *
        ((starRingEnd ℂ) (slotRow I σ d) * Gm σ σ' * slotRow I σ' d' * u d') := by
    simp only [dotProduct, mulVec, Pi.star_apply, RCLike.star_def, Finset.mul_sum, Finset.sum_mul]
  rw [hl]
  refine ((Finset.sum_congr rfl fun d _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun σ _ => Finset.sum_comm)).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun σ _ => Finset.sum_comm))).trans ?_
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun σ' _ => hr σ σ'

end

section

open MeasureTheory Matrix
open scoped ComplexOrder

/-- The form built from rows is a product of three matrices: for `rows : ι → D → ℂ` and a complex
matrix `M` on a finite type `ι`, `formOfRows rows M = (Matrix.of rows)ᴴ * M * Matrix.of rows`. -/
theorem formOfRows_eq {D ι : Type} [Fintype D] [DecidableEq D] [Fintype ι] (rows : ι → D → ℂ)
    (M : Matrix ι ι ℂ) : formOfRows rows M = (Matrix.of rows)ᴴ * M * Matrix.of rows := by
  ext d d'
  simp only [formOfRows, Matrix.mul_apply, conjTranspose_apply, of_apply, Finset.sum_mul, RCLike.star_def]
  rw [Finset.sum_comm]

/-- For every pair `i` of indices at most `Q`, the function `basisFn B i.1 i.2`, the product of the
radial polynomial `B.radialPoly i.1` in `p.1` and the height polynomial `B.heightPoly i.2` in
`p.2`, lies in the real span of the monomials `p.1 ^ a * p.2 ^ b` with `a ≤ Q` and `b ≤ Q`. The
product of the two sums of powers is expanded. -/
theorem basis_in_mono (B : CellAnalysis.CellBases) (Q : ℕ) (i : Fin (Q + 1) × Fin (Q + 1)) :
    CellEnergy.basisFn B i.1 i.2 ∈ Submodule.span ℝ (Set.range (fun k : Fin (Q + 1) × Fin (Q + 1) => monomial k.1 k.2)) := by
  have heq : CellEnergy.basisFn B i.1 i.2 = ∑ a ∈ Finset.range (i.1 + 1), ∑ b ∈ Finset.range (i.2 + 1),
      (B.radialCoef i.1 a * B.heightCoef i.2 b) • monomial a b := by
    funext p
    simp only [CellEnergy.basisFn, CellAnalysis.CellBases.radialPoly, CellAnalysis.CellBases.heightPoly, Finset.sum_mul_sum, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, monomial]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [heq]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  have ha' := Finset.mem_range.mp ha
  have hb' := Finset.mem_range.mp hb
  exact Submodule.subset_span ⟨(⟨a, by omega⟩, ⟨b, by omega⟩), rfl⟩

/-- If `IsCellBases K B` holds, the functions `basisFn B j l` are orthonormal on the rectangle
`K.rect` for the weight `K.lineWeight p.1`: the integral over `K.rect` of
`K.lineWeight p.1 * basisFn B j' l' p * basisFn B j l p` is `1` if `j' = j` and `l' = l`, and
`0` otherwise. It is the product of a radial and a height integral, given by the hypothesis. -/
theorem orth2 (K : CellAnalysis.CellBox) (B : CellAnalysis.CellBases) (hB : CellAnalysis.IsCellBases K B) (j l j' l' : ℕ) :
    ∫ p in K.rect, K.lineWeight p.1 * CellEnergy.basisFn B j' l' p * CellEnergy.basisFn B j l p =
      if j' = j ∧ l' = l then 1 else 0 := by
  have : ∫ p in K.rect, K.lineWeight p.1 * CellEnergy.basisFn B j' l' p * CellEnergy.basisFn B j l p =
      ∫ p in K.rect, (K.lineWeight p.1 * B.radialPoly j' p.1 * B.radialPoly j p.1) *
        (B.heightPoly l' p.2 * B.heightPoly l p.2) := by
    congr 1; funext p; unfold CellEnergy.basisFn; ring
  rw [this]
  unfold CellAnalysis.CellBox.rect
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (fun r => K.lineWeight r * B.radialPoly j' r * B.radialPoly j r)
      (fun z => B.heightPoly l' z * B.heightPoly l z), hB.radial_orthonormal, hB.height_orthonormal]
  by_cases h1 : j' = j <;> by_cases h2 : l' = l <;> simp [h1, h2]

/-- If `IsCellBases K B` holds, `i ≤ Q` and `k ≤ Q`, then the monomial `p.1 ^ i * p.2 ^ k` lies in
the real span of the functions `basisFn B j l` with `j ≤ Q` and `l ≤ Q`. Each power is a
combination of the polynomials of one variable, whose leading coefficients are positive, and the
two combinations are multiplied. -/
theorem mono_span (K : CellAnalysis.CellBox) (B : CellAnalysis.CellBases) (hB : CellAnalysis.IsCellBases K B) (Q i k : ℕ) (hi : i ≤ Q)
    (hk : k ≤ Q) :
    monomial i k ∈ Submodule.span ℝ (Set.range (fun jl : Fin (Q + 1) × Fin (Q + 1) => basisFn B jl.1 jl.2)) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (pow_mem_span_of_triangular (fun j r => B.radialPoly j r) B.radialCoef (fun j r => rfl) (fun j => (hB.radial_leading j).ne') Q i hi)
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (pow_mem_span_of_triangular (fun j r => B.heightPoly j r) B.heightCoef (fun j r => rfl) (fun j => (hB.height_leading j).ne') Q k hk)
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨fun jl => c jl.1 * d jl.2, ?_⟩
  funext p
  have h1 := congrFun hc p.1
  have h2 := congrFun hd p.2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [Fintype.sum_prod_type]
  simp only [monomial, basisFn]
  rw [← h1, ← h2, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

end

end Breakdown.CellCert.CellEnergy

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory

/-- The height strip moment at two zero functions is zero:
`heightStripMoment c o lo hi wt (fun _ => 0) (fun _ => 0) t = 0`. -/
theorem heightStrip_zero (c o lo hi : ℝ) (wt t : ℝ → ℝ) :
    heightStripMoment c o lo hi wt (fun _ => 0) (fun _ => 0) t = 0 := by
  simp [heightStripMoment]

/-- If `F p = F' p` for almost every `p` in `ℝ × ℝ`, then
`S.moment w F dFr dFz d = S.moment w F' dFr dFz d` for every face segment `S`, flag `w` and
index `d`. The moment is an integral over a rectangle, and the integrands agree almost
everywhere. -/
theorem segMoment_congr_ae (S : FaceSegment) (w : Bool) {F F' : ℝ × ℝ → ℂ} (dFr dFz : ℝ × ℝ → ℂ)
    (h : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), F p = F' p) (d : ℕ) :
    S.moment w F dFr dFz d = S.moment w F' dFr dFz d := by
  unfold FaceSegment.moment radialStripMoment heightStripMoment
  split_ifs
  all_goals
    congr 1
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with p hp
    rw [hp]

end

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.Finite

section

open Matrix

/-- The quadratic form of the zero matrix is zero: `quadValue 0 x = 0` for every real vector `x` on
a finite index type. -/
theorem quad_zero {ι : Type*} [Fintype ι] (x : ι → ℝ) : quadValue (0 : Matrix ι ι ℝ) x = 0 := by
  simp [quadValue]

/-- The value `quadValue M x = x ⬝ᵥ (M *ᵥ x)` of a real matrix on a finite index type is additive in
the matrix: `quadValue (A + B) x = quadValue A x + quadValue B x`. -/
theorem quad_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (A + B) x = quadValue A x + quadValue B x := by
  simp [quadValue, Matrix.add_mulVec, dotProduct_add]

/-- For real matrices `M`, `N` on a finite index type and a vector `x`,
`quadValue (M - N) x = quadValue M x - quadValue N x`. -/
theorem quad_sub_forms {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (M - N) x = quadValue M x - quadValue N x := by
  simp [quadValue, sub_mulVec, dotProduct_sub]

/-- The quadratic form of the rank one matrix `vecMulVec c c`, with the entries `c i * c j`, is the
square of a linear form: `quadValue (vecMulVec c c) x = (c ⬝ᵥ x) ^ 2`. -/
theorem quad_outer_form {ι : Type*} [Fintype ι] (c x : ι → ℝ) :
    quadValue (vecMulVec c c) x = (c ⬝ᵥ x) ^ 2 := by
  simp only [quadValue, vecMulVec_mulVec]
  simp [dotProduct_smul, dotProduct_comm x c, sq]

/-- The quadratic form of a real diagonal matrix is a weighted sum of squares:
`quadValue (diagonal d) x = ∑ j, d j * x j ^ 2`. -/
theorem quad_diagonal_form {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) :
    quadValue (diagonal d) x = ∑ j, d j * x j ^ 2 := by
  simp only [quadValue, dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl (fun j _ => by ring)

end

end Breakdown.CellCert.Finite

namespace Breakdown.CellCert.GivenFields

open MeasureTheory in
/-- The height ratio `heightRatio y = y 2 / ‖y‖` is a measurable function on `ℝ³`. -/
theorem heightRatio_measurable : Measurable heightRatio := by
  show Measurable (fun y : Space => y 2 / ‖y‖)
  exact (continuous_coord 2).measurable.div measurable_norm

section

open MeasureTheory
open scoped ContDiff

/-- If `f t (-x) = σ * f t x` for every `x ≠ 0`, at a fixed `t` and with `σ` in `ℂ`, then the
derivative in the second variable satisfies `heightDeriv f t (-x) = -σ * heightDeriv f t x` for
every `x ≠ 0`. Near `-x` the function `f t` equals `x' ↦ σ * f t (-x')`, and the chain rule
gives the sign. -/
theorem heightDeriv_parity {f : ℝ → ℝ → ℂ} {σ : ℂ} (t : ℝ)
    (hf : ∀ x, x ≠ 0 → f t (-x) = σ * f t x) {x : ℝ} (hx : x ≠ 0) :
    heightDeriv f t (-x) = -σ * heightDeriv f t x := by
  unfold heightDeriv
  have hev : (fun x' => f t x') =ᶠ[nhds (-x)] fun x' => σ * f t (-x') := by
    filter_upwards [eventually_ne_nhds (neg_ne_zero.2 hx)] with x' hx'
    have := hf (-x') (neg_ne_zero.2 hx')
    rwa [neg_neg] at this
  rw [hev.deriv_eq, deriv_const_mul_field']
  beta_reduce
  rw [deriv_comp_neg (f := f t), neg_neg]
  ring

/-- For `x ≠ 0`, the value of a spline satisfies
`S.eval odd t (-x) = (if odd then -1 else 1) * S.eval odd t x`: it is odd in `x` if the flag
`odd` is true and even otherwise. Only the sign factor of `S.eval` depends on the sign of `x`. -/
theorem spline_eval_neg (S : Spline) (odd : Bool) (t x : ℝ) (hx : x ≠ 0) :
    S.eval odd t (-x) = (if odd then -1 else 1) * S.eval odd t x := by
  unfold Spline.eval
  rw [abs_neg]
  rcases lt_or_gt_of_ne hx with h | h
  · have h' : ¬ (-x < 0) := by linarith
    cases odd <;> simp [h, h']
  · have h' : -x < 0 := by linarith
    have h'' : ¬ x < 0 := by linarith
    cases odd <;> simp [h', h'']

/-- If `f t' (-x) = σ * f t' x` for every `t'`, at a fixed `x`, then
`radialScale f t (-x) = σ * radialScale f t x` for every `t`. Here `radialScale f t x` is
`t * (1 - t)` times the derivative of `f` in its first variable at `(t, x)`. -/
theorem radialScale_parity {f : ℝ → ℝ → ℂ} {σ : ℂ} {x : ℝ} (hf : ∀ t', f t' (-x) = σ * f t' x) (t : ℝ) :
    radialScale f t (-x) = σ * radialScale f t x := by
  unfold radialScale
  rw [show (fun t' => f t' (-x)) = fun t' => σ * f t' x from funext hf, deriv_const_mul_field']
  beta_reduce
  ring

end

end Breakdown.CellCert.GivenFields

namespace Breakdown.CellCert.GivenModel

section

open MeasureTheory

/-- The value `evalPoly P r z = ∑ j, ∑ l, P j l * r ^ j * z ^ l` of a cell polynomial `P` is
continuous as a function of the pair `(r, z)` in `ℝ × ℝ`. -/
theorem evalPoly_cont' {d : ℕ} (P : CellPoly d) : Continuous (fun x : ℝ × ℝ => evalPoly P x.1 x.2) := by
  unfold evalPoly
  fun_prop

/-- The piece `M.piece K` of a cell mesh, the solid of the box `K` minus the solids of the boxes of
smaller index, is contained in the solid `(M.box K).solid`. -/
theorem piece_sub (M : CellMesh) (K : Fin M.cellCount) : M.piece K ⊆ (M.box K).solid := Set.sdiff_subset

/-- If two points `y`, `y'` of `ℝ³` satisfy `cylRadius y = cylRadius y'` and
`|cylHeight y| = |cylHeight y'|`, then `y` lies in the piece `M.piece K` of a cell mesh if and
only if `y'` does. -/
theorem piece_iff (M : CellMesh) (K : Fin M.cellCount) {y y' : Space} (h1 : CellAnalysis.cylRadius y = CellAnalysis.cylRadius y')
    (h2 : |CellAnalysis.cylHeight y| = |CellAnalysis.cylHeight y'|) : y ∈ M.piece K ↔ y' ∈ M.piece K := by
  simp only [CellMesh.piece, CellAnalysis.CellBox.solid, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_iUnion, h1, h2]

/-- For a cell polynomial `P` and real `r`, `z`, the function `s ↦ evalPoly P (r + s) z` has the
derivative `polyDr P r z` at `s = 0`. Each monomial `P j l * r ^ j * z ^ l` is differentiated in
`r`, and the finite sum term by term. -/
theorem rs_deriv_eval_r {d : ℕ} (P : CellPoly d) (r z : ℝ) :
    HasDerivAt (fun s : ℝ => evalPoly P (r + s) z) (polyDr P r z) 0 := by
  unfold evalPoly polyDr
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_
  have h1 := (hasDerivAt_pow (j : ℕ) (r + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add r)
  rw [add_zero, mul_one] at h1
  have h2 := ((h1.ofReal_comp).const_mul (P j l)).mul_const (((z : ℂ)) ^ (l : ℕ))
  refine (h2.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp

/-- If the coefficients `P 0 l` of a cell polynomial `P` are zero for all `l`, then
`evalPoly P 0 z = 0` for every real `z`. The terms with `j = 0` vanish by hypothesis and the
others contain the factor `0 ^ j`. -/
theorem rs_eval_axis {d : ℕ} (P : CellPoly d) (hP : ∀ l, P 0 l = 0) (z : ℝ) : evalPoly P 0 z = 0 := by
  unfold evalPoly
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  by_cases hj : (j : ℕ) = 0
  · have : j = 0 := Fin.ext hj
    subst this
    simp [hP]
  · simp [zero_pow hj]

/-- For a cell polynomial `P` and real `r`, `z`, the function `s ↦ evalPoly P r (z + s)` has the
derivative `polyDz P r z` at `s = 0`. Each monomial `P j l * r ^ j * z ^ l` is differentiated in
`z`, and the finite sum term by term. -/
theorem rs_deriv_eval_z {d : ℕ} (P : CellPoly d) (r z : ℝ) :
    HasDerivAt (fun s : ℝ => evalPoly P r (z + s)) (polyDz P r z) 0 := by
  unfold evalPoly polyDz
  refine HasDerivAt.fun_sum fun j _ => HasDerivAt.fun_sum fun l _ => ?_
  have h1 := (hasDerivAt_pow (l : ℕ) (z + 0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add z)
  rw [add_zero, mul_one] at h1
  have h2 := (h1.ofReal_comp).const_mul (P j l * ((r : ℂ)) ^ (j : ℕ))
  refine (h2.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  simp

end

end Breakdown.CellCert.GivenModel

namespace Breakdown.CellCert.Reduction

/-- For a nonzero integer `n`, the angular weight `K.angularWeight n` of a cell box `K` equals
`angularConst K`, its value at `n = 1`. -/
theorem ang_eq (K : CellAnalysis.CellBox) {n : ℤ} (hn : n ≠ 0) : CellAnalysis.CellBox.angularWeight K n = angularConst K := by
  unfold angularConst CellAnalysis.CellBox.angularWeight
  simp [hn]

end Breakdown.CellCert.Reduction

namespace Breakdown.CellCert.Spectral

open MeasureTheory in
open scoped ContDiff in
/-- The radial coordinate `radialCoord y = √(y 0 ^ 2 + y 1 ^ 2)` is a continuous function on `ℝ³`.
-/
theorem radial_cont : Continuous radialCoord := by
  unfold radialCoord
  fun_prop

open MeasureTheory Polynomial in
open scoped Interval in
/-- For `μ ≠ 0` and a real polynomial `p`, the polynomial
`evenSeries μ p = ∑ i ∈ range (p.natDegree + 1), (μ ^ i)⁻¹ • derivative^[2 * i] p` has the
second derivative `μ • (evenSeries μ p - p)`. Two derivatives shift the index by one, and the
derivative of `p` of order `2 * (p.natDegree + 1)` is zero. -/
theorem evenSeries_second (μ : ℝ) (hμ : μ ≠ 0) (p : ℝ[X]) :
    derivative (derivative (evenSeries μ p)) = μ • (evenSeries μ p - p) := by
  unfold evenSeries
  have hz : derivative^[2 * (p.natDegree + 1)] p = 0 := iterate_derivative_eq_zero (by omega)
  have hdd : ∀ i : ℕ, derivative (derivative (derivative^[2 * i] p)) = derivative^[2 * (i + 1)] p := by
    intro i
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
  simp only [map_sum, map_smul, hdd]
  rw [Finset.sum_range_succ, hz, smul_zero, add_zero]
  rw [Finset.sum_range_succ' (fun i => (μ ^ i)⁻¹ • derivative^[2 * i] p)]
  simp only [pow_zero, inv_one, one_smul, mul_zero, Function.iterate_zero, id]
  rw [add_sub_cancel_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]
  congr 1
  rw [pow_succ]
  field_simp

end Breakdown.CellCert.Spectral

namespace Breakdown.CellCert

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a continuous bilinear map `H` on `ℝ³` with values in `ℝ³`, the operator norm of
`curlGradMatrix H` is at most `81 * ‖H‖`. Each of its nine coefficients is a sum of nine terms
of absolute value at most `‖H‖`, and each of the nine rank one maps has norm at most one. -/
theorem curlGrad_norm (H : Space →L[ℝ] Space →L[ℝ] Space) : ‖curlGradMatrix H‖ ≤ 81 * ‖H‖ := by
  have hc : ∀ j l : Fin 3, |∑ b : Fin 3, ∑ q : Fin 3, CellCert.permSign j b q * H (Breakdown.unitVector l) (Breakdown.unitVector b) q| ≤ 9 * ‖H‖ := by
    intro j l
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ b q : Fin 3, |CellCert.permSign j b q * H (Breakdown.unitVector l) (Breakdown.unitVector b) q| ≤ ‖H‖ := by
      intro b q
      rw [abs_mul]
      have e1 : |H (Breakdown.unitVector l) (Breakdown.unitVector b) q| ≤ ‖H‖ := by
        have := PiLp.norm_apply_le (H (Breakdown.unitVector l) (Breakdown.unitVector b)) q
        rw [Real.norm_eq_abs] at this
        refine this.trans ?_
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_unitVector, mul_one]
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [norm_unitVector, mul_one]
      nlinarith [sign_abs_le j b q, abs_nonneg (CellCert.permSign j b q), abs_nonneg (H (Breakdown.unitVector l) (Breakdown.unitVector b) q)]
    calc ∑ b : Fin 3, |∑ q : Fin 3, CellCert.permSign j b q * H (Breakdown.unitVector l) (Breakdown.unitVector b) q|
        ≤ ∑ b : Fin 3, ∑ q : Fin 3, ‖H‖ :=
          Finset.sum_le_sum fun b _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ => h1 b q)
      _ = 9 * ‖H‖ := by simp; ring
  unfold curlGradMatrix
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j : Fin 3, ‖∑ l : Fin 3, (∑ b : Fin 3, ∑ q : Fin 3, CellCert.permSign j b q * H (Breakdown.unitVector l) (Breakdown.unitVector b) q)
        • (innerSL ℝ (Breakdown.unitVector l)).smulRight (Breakdown.unitVector j)‖
      ≤ ∑ j : Fin 3, ∑ l : Fin 3, 9 * ‖H‖ := by
        refine Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [norm_smul, Real.norm_eq_abs]
        have hn : ‖(innerSL ℝ (Breakdown.unitVector l)).smulRight (Breakdown.unitVector j)‖ ≤ 1 := by
          refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
          rw [innerSL_apply_norm, norm_unitVector, norm_unitVector, one_mul]
        have := hc j l
        nlinarith [norm_nonneg ((innerSL ℝ (Breakdown.unitVector l)).smulRight (Breakdown.unitVector j)), abs_nonneg
          (∑ b : Fin 3, ∑ q : Fin 3, CellCert.permSign j b q * H (Breakdown.unitVector l) (Breakdown.unitVector b) q), norm_nonneg H]
    _ = 81 * ‖H‖ := by simp; ring

open MeasureTheory in
open scoped ENNReal in
/-- If the bilinear map `H` on `ℝ³` is symmetric, `H u w = H w u` for all `u` and `w`, then the
trace of `curlGradMatrix H` is zero: `∑ i, entry (curlGradMatrix H) i i = 0`. The terms cancel
in pairs, since the permutation sign is antisymmetric and `H` is symmetric. -/
theorem curlGrad_trace (H : Space →L[ℝ] Space →L[ℝ] Space) (hH : ∀ u w, H u w = H w u) :
    ∑ i : Fin 3, entry (curlGradMatrix H) i i = 0 := by
  simp only [diag_entry]
  simp [Fin.sum_univ_three, permSign]
  rw [hH (unitVector 1) (unitVector 0), hH (unitVector 2) (unitVector 0), hH (unitVector 2) (unitVector 1)]
  ring

end Breakdown.CellCert

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory Set Real

/-- Each of the three vectors `radialUnit θ`, `angularUnit θ`, `axialUnit` of the cylindrical frame
is a continuous function of the angle `θ`. -/
theorem unit_cont (b : Fin 3) : Continuous (fun θ => ![radialUnit θ, angularUnit θ, axialUnit] b) := by
  fin_cases b
  · simpa using radialUnit_cont
  · simpa using angularUnit_cont
  · simpa using (continuous_const : Continuous fun _ : ℝ => axialUnit)

/-- For every `u` in `ℝ³` and every angle `θ`, the inner product of `u` with each of the vectors
`radialUnit θ`, `angularUnit θ`, `axialUnit` has absolute value at most `‖u‖`. By
Cauchy-Schwarz, since these vectors have norm at most one. -/
theorem inner_unit_bound (θ : ℝ) (u : Space) (a : Fin 3) :
    |inner ℝ u (![radialUnit θ, angularUnit θ, axialUnit] a)| ≤ ‖u‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_left (unit_norm θ a) (norm_nonneg u)

end

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellFormula

section

open MeasureTheory ComplexConjugate

/-- The gradient modes of a cell layout change sign with the field tuple:
`L.gradModeOf n (-x) a b = -L.gradModeOf n x a b`. -/
theorem gradModeOf_negField (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : ℤ) (a b : Fin 3) : L.gradModeOf n (-x) a b = -L.gradModeOf n x a b := by
  funext p
  simp only [CellLayout.gradModeOf, CellAnalysis.gradMode, Prod.snd_neg, Prod.fst_neg, CellAnalysis.modeMat_negField, Pi.neg_apply]

/-- The modes of the second derivative of a cell layout change sign with the field tuple:
`L.secondModeOf n (-x) a b c = -L.secondModeOf n x a b c`. -/
theorem secondModeOf_negField (L : CellLayout) {k : ℕ} (x : Assembly.FieldTuple k) (n : ℤ) (a b c : Fin 3) :
    L.secondModeOf n (-x) a b c = -L.secondModeOf n x a b c := by
  simp only [CellLayout.secondModeOf, Prod.snd_neg, Prod.fst_neg, CellAnalysis.modeThird_negField]

end

end Breakdown.CellCert.CellFormula

namespace Breakdown.CellCert.Finite

open Matrix in
/-- The value of a real quadratic form commutes with finite sums of matrices:
`quadValue (∑ k ∈ s, M k) x = ∑ k ∈ s, quadValue (M k) x`. By induction on the finite set `s`. -/
theorem quad_sum {ι κ : Type*} [Fintype ι] (s : Finset κ) (M : κ → Matrix ι ι ℝ) (x : ι → ℝ) :
    quadValue (∑ k ∈ s, M k) x = ∑ k ∈ s, quadValue (M k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad_zero]
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, quad_add, ih]

end Breakdown.CellCert.Finite

namespace Breakdown.CellCert.GivenFields

open MeasureTheory in
open scoped ContDiff in
/-- If `f t' (-x) = σ * f t' x` for every `t'`, at a fixed `x`, then
`twistedScale P n β f t (-x) = σ * twistedScale P n β f t x` for every `t`. The twisted scale is
`radialScale f t x` plus `f t x` times a factor that does not depend on `x`. -/
theorem twistedScale_parity (P : ChartParams) (n : ℤ) (β : ℝ) {f : ℝ → ℝ → ℂ} {σ : ℂ}
    {x : ℝ} (hf : ∀ t', f t' (-x) = σ * f t' x) (t : ℝ) :
    twistedScale P n β f t (-x) = σ * twistedScale P n β f t x := by
  unfold twistedScale
  rw [radialScale_parity hf, hf t]
  ring

end Breakdown.CellCert.GivenFields

namespace Breakdown.CellCert.Spectral

open MeasureTheory in
open scoped ContDiff in
/-- For a cell block `g` and each `s` in `Fin 2`, the solid `cellSolid g s` is a measurable subset
of `ℝ³`. It is closed: it is defined by four inequalities between constants and the continuous
functions `radialCoord y` and `y 2` (or `-y 2`). -/
theorem solid_meas (g : CellBlock) (s : Fin 2) : MeasurableSet (cellSolid g s) := by
  have hz : Continuous fun y : Breakdown.Space => if s = 0 then y 2 else -y 2 := by
    split_ifs
    · exact continuous_coord 2
    · exact (continuous_coord 2).neg
  exact ((isClosed_le continuous_const radial_cont).inter ((isClosed_le radial_cont continuous_const).inter
    ((isClosed_le continuous_const hz).inter (isClosed_le hz continuous_const)))).measurableSet

end Breakdown.CellCert.Spectral

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory Set Real

/-- Each entry `frameMat θ M a b` of the matrix of a continuous linear map `M` of `ℝ³` in the
cylindrical frame at the angle `θ` is continuous as a function of the pair `(θ, M)`. -/
theorem frameMat_cont (a b : Fin 3) :
    Continuous (fun q : ℝ × (Space →L[ℝ] Space) => frameMat q.1 q.2 a b) := by
  unfold frameMat
  exact (continuous_snd.clm_apply ((unit_cont b).comp continuous_fst)).inner ((unit_cont a).comp continuous_fst)

/-- Each entry of the matrix of a continuous linear map `M` of `ℝ³` in the cylindrical frame at the
angle `θ` is bounded by the operator norm: `|frameMat θ M a b| ≤ ‖M‖`. By Cauchy-Schwarz and
`‖M v‖ ≤ ‖M‖ * ‖v‖`, since the frame vectors have norm at most one. -/
theorem frameMat_abs_le (θ : ℝ) (M : Space →L[ℝ] Space) (a b : Fin 3) : |frameMat θ M a b| ≤ ‖M‖ := by
  unfold frameMat
  refine (inner_unit_bound θ _ a).trans ?_
  refine (M.le_opNorm _).trans ?_
  simpa using mul_le_mul_of_nonneg_left (unit_norm θ b) (norm_nonneg M)

end

end Breakdown.CellCert.CellAnalysis

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory Set

/-- For `F : ℝ × ℝ → ℂ` of class `C¹` and every point `p`, the derivative in the second variable
`CellBox.heightDeriv F p` is `fderiv ℝ F p (0, 1)`. By the chain rule along `z ↦ (p.1, z)`. -/
theorem heightDeriv_eq_fderiv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    CellBox.heightDeriv F p = fderiv ℝ F p (0, 1) := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) := (hF.differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasDerivAt (fun z : ℝ => (p.1, z)) ((0 : ℝ), (1 : ℝ)) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact (h1.comp_hasDerivAt p.2 h2).deriv

/-- For `F : ℝ × ℝ → ℂ` of class `C¹` and every point `p`, the derivative in the first variable
`CellBox.radialDeriv F p` is `fderiv ℝ F p (1, 0)`. By the chain rule along `r ↦ (r, p.2)`. -/
theorem radialDeriv_eq_fderiv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) (p : ℝ × ℝ) :
    CellBox.radialDeriv F p = fderiv ℝ F p (1, 0) := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) (p.1, p.2) := (hF.differentiable one_ne_zero p).hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => (r, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact (h1.comp_hasDerivAt p.1 h2).deriv

end

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.GivenModel

open MeasureTheory in
/-- The profile of the row `a` of the row data `RD` in the component `i` at the point `p = (r, z)`:
the sum over the rows `b` of the mixing coefficient `RD.mix a b` times the value at `(r, z)` of
the polynomial `RD.profile b i`. -/
def rowProfileSum {M : CellMesh} {N : ℕ} (RD : RowData M N) (a : Fin N) (i : Fin 3) (p : ℝ × ℝ) : ℂ :=
  ∑ b, (RD.mix a b : ℂ) * evalPoly (RD.profile b i) p.1 p.2

end Breakdown.CellCert.GivenModel

namespace Breakdown

section

open MeasureTheory Set

/-- If `F : ℝ × ℝ → ℂ` is of class `C¹`, its derivative in the second variable,
`CellBox.heightDeriv F`, is continuous on `ℝ × ℝ`. -/
theorem continuous_heightDeriv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) : Continuous (CellCert.CellAnalysis.CellBox.heightDeriv F) := by
  have e : CellCert.CellAnalysis.CellBox.heightDeriv F = fun p => fderiv ℝ F p (0, 1) := funext (CellCert.CellAnalysis.heightDeriv_eq_fderiv hF)
  rw [e]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- If `F : ℝ × ℝ → ℂ` is of class `C¹`, its derivative in the first variable,
`CellBox.radialDeriv F`, is continuous on `ℝ × ℝ`. -/
theorem continuous_radialDeriv {F : ℝ × ℝ → ℂ} (hF : ContDiff ℝ 1 F) : Continuous (CellCert.CellAnalysis.CellBox.radialDeriv F) := by
  have e : CellCert.CellAnalysis.CellBox.radialDeriv F = fun p => fderiv ℝ F p (1, 0) := funext (CellCert.CellAnalysis.radialDeriv_eq_fderiv hF)
  rw [e]
  exact (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const

end

end Breakdown

namespace Breakdown.CellCert

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- For a continuous linear map `M : ℝ³ → ℝ³`, `‖curlOf M‖ ^ 2 ≤ 2 * entrySq M`. -/
theorem curlOf_sq_le (M : Space →L[ℝ] Space) : ‖curlOf M‖ ^ 2 ≤ 2 * SteadyCert.entrySq M := by
  rw [entrySq_eq, norm_sq_three]
  simp [curlOf, Fin.sum_univ_three, permSign, unitVector]
  nlinarith [sq_nonneg (entry M 2 1 + entry M 1 2), sq_nonneg (entry M 0 2 + entry M 2 0),
    sq_nonneg (entry M 1 0 + entry M 0 1)]

end Breakdown.CellCert

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert

open MeasureTheory in
open scoped ContDiff ENNReal in
/-- The component `i` of the curl of a field whose matrix of partial derivatives is `g` (`g l j` is
the derivative of the component `l` in the direction `j`):
`curlRow g i = ∑ j, ∑ l, permSign i j l * g l j`. -/
def curlRow (g : Fin 3 → Fin 3 → ℝ) (i : Fin 3) : ℝ := ∑ j : Fin 3, ∑ l : Fin 3, permSign i j l * g l j

end Breakdown.CellCert

namespace Breakdown.CellCert.CellEnergy

open MeasureTheory in
/-- The basis function `basisFn B j l` of the cell, as a function with complex values. -/
def basisC (B : CellAnalysis.CellBases) (j l : ℕ) : ℝ × ℝ → ℂ := fun p => ((basisFn B j l p : ℝ) : ℂ)

end Breakdown.CellCert.CellEnergy

/-! ### Lemmas shared by several modules -/

namespace Breakdown.CellCert.CellAnalysis

section

open MeasureTheory

/-- The inner radius of a cell box is positive. -/
theorem innerRadius_pos (K : CellBox) (hK : IsCellBox K) : 0 < K.innerRadius := by
  unfold CellBox.innerRadius
  split_ifs with h
  · exact one_pos
  · exact lt_of_le_of_ne hK.r_order.1 (Ne.symm h)

end

end Breakdown.CellCert.CellAnalysis

namespace Breakdown.CellCert.CellEnergy

section

open MeasureTheory

/-- Summing `curlArray i a b * f a b` over `a` and `b` gives the component `i` of the curl of the
array `f`, `CellAnalysis.curlComp f i`. -/
theorem sum_curlArray_mul (i : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    ∑ a : Fin 3, ∑ b : Fin 3, curlArray i a b * f a b = CellAnalysis.curlComp f i := by
  unfold CellAnalysis.curlComp curlArray
  rw [Finset.sum_comm]

/-- The form `matrixSesq M` is additive in its first argument:
`matrixSesq M (U + U') V = matrixSesq M U V + matrixSesq M U' V`. -/
theorem matrixSesq_add_left (M : Matrix (Fin 12) (Fin 12) ℂ) (U U' V : Fin 12 → ℂ) :
    matrixSesq M (U + U') V = matrixSesq M U V + matrixSesq M U' V := by
  simp only [matrixSesq, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Each complex basis function `basisC B j l` of the cell bases `B` is continuous on `ℝ × ℝ`. -/
theorem continuous_basisC (B : CellAnalysis.CellBases) (j l : ℕ) : Continuous (basisC B j l) := by
  unfold basisC basisFn CellAnalysis.CellBases.radialPoly CellAnalysis.CellBases.heightPoly
  fun_prop

end

open MeasureTheory Matrix in
/-- Summing `unitArray a b a' b' * F a' b'` over `a'` and `b'` gives the entry `F a b`. -/
theorem sum_unitArray_mul (a b : Fin 3) (F : Fin 3 → Fin 3 → ℂ) :
    ∑ a' : Fin 3, ∑ b' : Fin 3, unitArray a b a' b' * F a' b' = F a b := by
  fin_cases a <;> fin_cases b <;> simp [unitArray, Fin.sum_univ_three]

end Breakdown.CellCert.CellEnergy
