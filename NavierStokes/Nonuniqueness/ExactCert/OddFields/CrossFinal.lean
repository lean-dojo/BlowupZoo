/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Candidates.OddGram
public import NavierStokes.Nonuniqueness.Exact.OddFields.MassFamily
public import NavierStokes.Nonuniqueness.Exact.Transport.ForcingEven
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CoefficientSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFields
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.MassSums
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.InteractionTables
public import PDE.Analysis.Lp.Functions
public import Upstream.SymLean.Numerics.StoredMultiple

/-!
# The masses of the odd inverse fields along the eigenfunction, and the mass of the eigenfunction

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) is a bound for the
gradients of the fields `φ_j = -(Φ_j - b_j v̄)` with `b_j = ⟨Φ_j, v̄⟩` and `v̄ = v_raw / ‖v_raw‖`,
and the tests of (4.78) and of `Θ_s^v` use the numbers `b_j` too. The kernel has checked the 76
batches of the mass pairings of the 25 odd inverse fields `Φ_j` with the stored eigenfunction
`v_raw`, and of `v_raw` with itself. What do the stored values say about `b_j` and about
`‖v_raw‖²`?

## The idea

The eigenfunction is a 26th field of the mass programs: the family `crossField` is the 25 fields
with one more field at the end (`Fin.snoc`), and its rows `crossRow` are `snocRow 25` of the
rows of the 25 fields and the row of the eigenfunction. Its rounded rows are on the grid `2⁻⁵²`
of the rows of the 25 fields, and every table of every field at every node of the mass rule is
within `crossDelta` of the node value of the rounded rows: `2·10⁻¹¹` for the 25 fields and
`1.72·10⁻¹¹` for the eigenfunction. That is the rounding of the rows, `1.7053·10⁻¹¹`, and the
error of the 64-bit words times the sum of the absolute values of the stored numerators, which
the kernel adds (`CoefficientSums.lean`). The bound of one pairing of a family from both sides
(`abs_integral_inner_sub_rowSumOf_le`, `Exact/OddFields/MassFamily.lean`) then gives, for every
pair `i`, `j` of the 26 fields,

`|∫ ⟨v_i, v_j⟩ - 4π 22³ · π/(606 · 2⁶⁵ · 2¹⁹³ (2⁵²)²) · R_ij| ≤ 4π 22³ · E`,

where `R_ij` is the integer row sum `rowSumOf` of the pair and `E` is small if the diagonal row
sums `R_ii`, `R_jj` are bounded. A row sum is within `76 · 2²⁷²` of `2²⁷²` times the sum of the
stored values of the 76 batches: the column of the eigenfunction by the checks of the cross
family, the diagonal of the 25 fields by the checks of the mass family, whose rows are the same.
The factor in front of a stored unit is `4π 22³ π / (606 · 2⁹⁰)`, about `5.6·10⁻²⁵`.

The kernel reads the stored totals: the 25 totals of the pairings with the eigenfunction are at
most `2⁴⁴` in absolute value, the total of the eigenfunction with itself is between
`1784614·10¹⁸` and `1784615·10¹⁸`, and the 25 stored diagonals of the mass family are at most
`4828·10²⁴`. With `3.141592 < π < 3.141593` this gives `|⟨Φ_i, v_raw⟩| ≤ 1.47·10⁻⁵` and
`0.999998 ≤ ‖v_raw‖² ≤ 1.000002`, so `|b_i| ≤ 1.9·10⁻⁵`.

## Main results

All for one example, the November data.

* `crossField`, `crossField_scale`, `crossRow_eq_snocRow`, `crossRow_of_lt`, `crossRow_of_le`,
  `crossDelta`, `abs_massNodeValue_sub_roundedPartV_crossRow_le` (all 26 fields, all tables, all
  nodes): the family, its rows and its node errors, as cases of the statements for a family
  with one more field.
* `abs_crossSum_sub_le` (all stored values that pass the 76 checks `crossCheck`, all `i < 26`):
  the row sum of the pair `(i, 25)` against the stored total.
* `abs_integral_inner_crossField_sub_le` (all pairs of the 26 fields, all bounds `Bᵢ`, `Bⱼ`, `S`
  that meet the hypotheses): one pairing from both sides, with the row sum, the case of
  `abs_integral_inner_sub_rowSumOf_le` for this family.
* `crossBound`, `crossLower`, `crossUpper`, `massDiagBound` with the kernel checks
  `crossTotals_check`, `crossEigenTotal_check`, `massDiag_check`: the stored values of the two
  families.
* `crossFieldB`, `crossEigenB`, `crossFactor_mul_rowSumOf_field_add_le`,
  `crossFactor_mul_rowSumOf_eigen_add_le`: the diagonal node Gram numbers of the 26 fields are
  at most `0.1425²` (the 25 fields) and `0.00274²` (the eigenfunction).
* `abs_integral_inner_rawInverseOdd_rawEigenfunction_le` (the 25 fields):
  `|∫ ⟨Φ_i, v_raw⟩| ≤ 1.47·10⁻⁵`.
* `abs_integral_inner_rawEigenfunction_sub_le`, `le_integral_inner_rawEigenfunction`,
  `integral_inner_rawEigenfunction_le`: the mass of `v_raw` against its row sum, and
  `0.999998 ≤ ∫ |v_raw|² ≤ 1.000002`.
* `November.integral_inner_vbar_eq_inv_mul` (all functions `f`): `∫ ⟨f, v̄⟩` is `∫ ⟨f, v_raw⟩`
  over `‖v_raw‖`.
* `abs_massPhiVbar_le` (the 25 fields): `|massPhiVbar i| ≤ 1.9·10⁻⁵`.

## Relations

Uses `abs_integral_inner_sub_rowSumOf_le`, `abs_massNodeValue_sub_roundedPartV_snoc_le`,
`snocRow_of_lt`, `snocRow_of_le`, `crossFactor`, `crossMatrixTerm`, `crossS`,
`sum_massOmega_le_sq`, `crossFactor_mul_le`, `abs_crossFactor_mul_le`
(`Exact/OddFields/MassFamily.lean`), `snocRow` (`Exact/OddFields/MassFamilyPrograms.lean`),
`FiniteRank.rowSumOf_congr`, `abs_le_of_abs_sub_four_pi_mul_le` and
`le_of_abs_sub_four_pi_mul_le` (`Exact/OddFields/MassCross.lean`), the node errors
`abs_massNodeValue_sub_roundedPartV_rawInverseOdd_le` and
`abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le` (`CoefficientSums.lean`), the staged
`CAS.Numerics.abs_sum_sub_mul_sum_le`, `mul_sub_le_and_le_mul_add_of_abs_sub_le`,
`abs_le_mul_add_of_abs_sub_le` (`Upstream/SymLean/Numerics/StoredMultiple.lean`), `crossRow`,
`crossPartial`, `crossCheck` (`CrossPrograms.lean`), `crossSums`, `crossRows_check`
(`CrossSums.lean`), `massSums`, `massRows_check` (`MassSums.lean`), `massCheck_eq`
(`MassFinal.lean`), the general `rowSumOf`, `storedGramOf`, `abs_rowSumOf_sub_le`
(`Exact/Trial/MassFinal.lean`), `rowPartialOf_eq_sum` (`Exact/Trial/MassRows.lean`), level 8's
`sum_range_303_eq_ranges`, `sum_massOmega_eq`, `wordsSound_trigTableLiteral606`,
`November.sqrt_le_rawNorm` (`Exact/Candidates/RawSup.lean`) and `November.massPhiVbar`
(`Exact/Candidates/OddGram.lean`).

`abs_massPhiVbar_le` and `le_integral_inner_rawEigenfunction` are used by
`OddMatrix.grad_amplification_le` and `OddMatrix.gradVbarSq_le_two`
(`ExactCert/OddMatrix/GradientTest.lean`). `abs_massPhiVbar_le` is the bound of `b` in
`OddMatrix.thetaSBound` and
`OddMatrix.residual_le_of_radii` (`ExactCert/OddMatrix/Enclosures.lean`).
`abs_integral_inner_crossField_sub_le` at pairs of the 25 fields gives the enclosure of the
matrix `H` (`ExactCert/OddMatrix/MassEnclosure.lean`). `AuxiliaryMassFinal.lean` is the twin
instance, the trial of (4.87) with the eigenfunction; it uses the diagonal number of the
eigenfunction (`crossFactor_mul_rowSumOf_eigen_add_le`), the lower bound of its mass and
`November.integral_inner_vbar_eq_inv_mul` of this module.

## What stays open

Read from the stored values, which is not a proof, the 25 pairings are below `10⁻¹¹` and the
mass of `v_raw` is `1` to twelve digits. The proved bounds are larger because of the node
errors of the rounded rows: the rows are rounded to the grid `2⁻⁵²`, and that rounding is
nearly all of the bound of `b`. Rows on a finer grid would need a new family of batches. The
bound of `‖∇v̄‖²` is not in this module.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass (sum_massOmega_eq)
open NavierStokes.Nonuniqueness.Exact.November (rawInverseOdd rawInverseOdd_scale
  rawEigenfunction rawEigenfunction_scale rawNorm rawNorm_pos vbar massPhiVbar sqrt_le_rawNorm)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open scoped RealInnerProductSpace

/-! ### The 26 fields -/

/-- The 26 fields of the cross family: the 25 odd inverse fields `Φ_j` for `j < 25`, and the
stored eigenfunction `v_raw` for `j = 25`. It is the family of the 25 fields with one more
field at the end. -/
def crossField : Fin 26 → CandidateCoefficients 300 150 :=
  Fin.snoc (α := fun _ ↦ CandidateCoefficients 300 150) rawInverseOdd rawEigenfunction

/-- The field `j < 25` of the cross family is the odd inverse field `j`. -/
theorem crossField_of_lt {j : Fin 26} (h : (j : ℕ) < 25) :
    crossField j = rawInverseOdd ⟨j, h⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ CandidateCoefficients 300 150) rawEigenfunction rawInverseOdd
    ⟨j, h⟩

/-- The last field of the cross family is the stored eigenfunction. -/
theorem crossField_of_not_lt {j : Fin 26} (h : ¬(j : ℕ) < 25) :
    crossField j = rawEigenfunction := by
  have hj : j = Fin.last 25 := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
  rw [hj]
  exact Fin.snoc_last (α := fun _ ↦ CandidateCoefficients 300 150) rawEigenfunction rawInverseOdd

/-- All 26 fields of the cross family have the scale `22`. -/
theorem crossField_scale (j : Fin 26) : (crossField j).scale = 22 := by
  by_cases h : (j : ℕ) < 25
  · rw [crossField_of_lt h]
    exact rawInverseOdd_scale _
  · rw [crossField_of_not_lt h]
    exact rawEigenfunction_scale

/-! ### The rows -/

/-- **The rows of the cross family are the rows of the 25 fields with the row of the
eigenfunction at the end**: `crossRow` is `snocRow 25` of `massRow` and the first stage of the
eigenfunction in slots of 202 bits rounded by `2⁷⁵`. Both sides have the same definition. -/
theorem crossRow_eq_snocRow :
    crossRow = snocRow 25 massRow
      (rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) 0) :=
  rfl

/-- The check of a batch of the mass rows of the 25 odd inverse fields is the general check of
a family, at `n = 25` and the rows `massRow`. -/
example : massCheck = massCheckOf 25 massRow := rfl

/-- The row of the field `j < 25` of the cross family is the row `massRow` of the odd inverse
field `j`, for every component and every `β` row (`snocRow_of_lt`). -/
theorem crossRow_of_lt {j : ℕ} (hj : j < 25) (c a : ℕ) : crossRow j c a = massRow j c a := by
  rw [crossRow_eq_snocRow]
  exact snocRow_of_lt hj _ _ c a

/-- The row of a field `j ≥ 25` of the cross family is the row of the eigenfunction, the first
stage in slots of 202 bits rounded by `2⁷⁵`, for every component and every `β` row
(`snocRow_of_le`). -/
theorem crossRow_of_le {j : ℕ} (hj : 25 ≤ j) (c a : ℕ) :
    crossRow j c a =
      rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) 0 c a := by
  rw [crossRow_eq_snocRow]
  exact snocRow_of_le hj _ _ c a

/-! ### The node errors -/

/-- A bound of the node errors of the rounded rows of the 26 fields: `2·10⁻¹¹` for the 25 odd
inverse fields (data on the grid `2⁻¹¹¹`, rounded by `2⁵⁹`), `1.72·10⁻¹¹` for the eigenfunction
(data on the grid `2⁻¹²⁷`, rounded by `2⁷⁵`). Both are close to the rounding of the rows on the
grid `2⁻⁵²`, `150 · 2¹⁰ / 2⁵³ = 1.7053·10⁻¹¹`; the rest is the error of the 64-bit words, which
the sums of the absolute values of the stored numerators bound. -/
def crossDelta : Fin 26 → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 25 ↦ 2 / 10 ^ 11) (172 / 10 ^ 13)

/-- The bound of the node errors of a field `j < 25`. -/
theorem crossDelta_of_lt {j : Fin 26} (h : (j : ℕ) < 25) : crossDelta j = 2 / 10 ^ 11 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) (172 / 10 ^ 13) (fun _ : Fin 25 ↦ 2 / 10 ^ 11) ⟨j, h⟩

/-- The bound of the node errors of the eigenfunction. -/
theorem crossDelta_of_not_lt {j : Fin 26} (h : ¬(j : ℕ) < 25) :
    crossDelta j = 172 / 10 ^ 13 := by
  have hj : j = Fin.last 25 := Fin.ext (by have := j.isLt; rw [Fin.val_last]; omega)
  rw [hj]
  exact Fin.snoc_last (α := fun _ ↦ ℝ) (172 / 10 ^ 13) (fun _ : Fin 25 ↦ 2 / 10 ^ 11)

/-- The bounds of the node errors are not negative. -/
theorem crossDelta_nonneg (j : Fin 26) : 0 ≤ crossDelta j := by
  by_cases h : (j : ℕ) < 25
  · rw [crossDelta_of_lt h]
    norm_num
  · rw [crossDelta_of_not_lt h]
    norm_num

/-- **The six tables of the 26 fields at the nodes of the mass rule, from the rounded rows
`crossRow`.** For every field `j` of the cross family, every table `p` and every node `(a, b)`,
`massNodeValue` is within `crossDelta j` of the node value `roundedPartV 52 crossRow`. It is the
statement for a family with one more field (`abs_massNodeValue_sub_roundedPartV_snoc_le`) at
the node errors of the 25 fields and of the eigenfunction,
`abs_massNodeValue_sub_roundedPartV_rawInverseOdd_le` and
`abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le` (`CoefficientSums.lean`: the node
errors from the kernel checks of the sums of the stored numerators). This is the hypothesis
`hδ` of the bound of a pairing from rounded rows. -/
theorem abs_massNodeValue_sub_roundedPartV_crossRow_le (j : Fin 26) (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |(crossField j).massNodeValue p a b - roundedPartV 52 crossRow j p a b| ≤ crossDelta j := by
  rw [crossRow_eq_snocRow]
  exact abs_massNodeValue_sub_roundedPartV_snoc_le (g := 52) (X := massRow)
    (X' := rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw))
    (j' := (⟨0, Nat.one_pos⟩ : Fin 1)) abs_massNodeValue_sub_roundedPartV_rawInverseOdd_le
    abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le j p a b

/-! ### The row sums against the stored values -/

/-- A passing check of a batch of the cross family bounds the distance of each of its 26
partial sums from `2²⁷²` times the stored value, for every batch, every stored value and every
`i < 26`. -/
theorem abs_crossPartial_sub_le {t S : ℕ} (h : crossCheck t S = true) {i : ℕ} (hi : i < 26) :
    |crossPartial t i - 2 ^ 272 * signedSlot 128 i S| ≤ 2 ^ 272 := by
  unfold crossCheck at h
  exact of_decide_eq_true (natAll_spec h hi)

/-- **The row sum of a field with the eigenfunction against the stored total.** If every one of
the 76 batches passes its check `crossCheck`, the row sum of the pair `(i, 25)` is within
`76 · 2²⁷²` of `2²⁷²` times the sum of the stored values of the batches, for every `i < 26`. The
row sum is the sum of the 76 partial sums, and the distances of the batches add up
(`CAS.Numerics.abs_sum_sub_mul_sum_le`). -/
theorem abs_crossSum_sub_le {sums : ℕ → ℕ} (h : ∀ t < 76, crossCheck t (sums t) = true) {i : ℕ}
    (hi : i < 26) :
    |rowSumOf trigTableLiteral606 crossRow massCol i 25 -
        2 ^ 272 * ∑ t ∈ range 76, signedSlot 128 i (sums t)| ≤ 76 * 2 ^ 272 := by
  have hs := sum_range_303_eq_ranges (fun a ↦ (massRowWeight trigTableLiteral606 a : ℤ) *
    rowGramOf (fun j k ↦ crossRow j k a) massCol i 25)
  rw [rowSumOf, hs]
  refine (abs_sum_sub_mul_sum_le (u := 2 ^ 272) fun t ht ↦ ?_).trans_eq
    (by rw [Nat.cast_ofNat])
  rw [← rowPartialOf_eq_sum]
  exact abs_crossPartial_sub_le (h t ht) hi

/-! ### One pairing of the cross family from both sides -/

/-- **One mass pairing of the cross family from both sides.** For every pair `i`, `j` of the 26
fields and numbers `Bᵢ, Bⱼ, S ≥ 0` with `∑ₐ Ωₐ ≤ S²` for the weights `Ω` of the mass rule and
`crossFactor · R_ii + crossMatrixTerm S ≤ Bᵢ²`, the same for `j`, where `R` is the row sum
`rowSumOf` of the rows `crossRow`,

`|∫ ⟨v_i, v_j⟩ - 4π 22³ · crossFactor · R_ij| ≤ 4π 22³ (2⁻⁴⁰ Bᵢ Bⱼ + S (Δᵢ Bⱼ + Δⱼ Bᵢ) + S² Δᵢ Δⱼ +
crossMatrixTerm S)` with `Δ = 49/20 · crossDelta`. It is `abs_integral_inner_sub_rowSumOf_le`
(`Exact/OddFields/MassFamily.lean`) for the family `crossField` of scale `22` with the rows
`crossRow` and the node errors `abs_massNodeValue_sub_roundedPartV_crossRow_le`. -/
theorem abs_integral_inner_crossField_sub_le (i j : Fin 26) {Bi Bj S : ℝ} (hBi : 0 ≤ Bi)
    (hBj : 0 ≤ Bj) (hS : 0 ≤ S)
    (hNi : crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol i i : ℝ) +
      crossMatrixTerm S ≤ Bi ^ 2)
    (hNj : crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol j j : ℝ) +
      crossMatrixTerm S ≤ Bj ^ 2)
    (hSum : ∑ a : Fin 304, massOmega trigTableLiteral606 a ≤ S ^ 2) :
    |(∫ x, ⟪(crossField i).cartesianVelocity x, (crossField j).cartesianVelocity x⟫) -
        4 * Real.pi * 22 ^ 3 *
          (crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol i j : ℝ))| ≤
      4 * Real.pi * 22 ^ 3 * (1 / 2 ^ 40 * (Bi * Bj) +
        S * (49 / 20 * crossDelta i * Bj + 49 / 20 * crossDelta j * Bi) +
        S ^ 2 * (49 / 20 * crossDelta i * (49 / 20 * crossDelta j)) + crossMatrixTerm S) :=
  abs_integral_inner_sub_rowSumOf_le (by norm_num) crossField_scale crossRow crossDelta_nonneg
    abs_massNodeValue_sub_roundedPartV_crossRow_le i j hBi hBj hS hNi hNj hSum

/-! ### The stored totals, read by the kernel -/

/-- A bound of the 25 stored totals of the pairings of the odd inverse fields with the
eigenfunction: `2⁴⁴`. -/
def crossBound : ℤ := 17592186044416

/-- A lower bound of the stored total of the eigenfunction with itself: `1784614·10¹⁸`. -/
def crossLower : ℤ := 1784614000000000000000000

/-- An upper bound of the stored total of the eigenfunction with itself: `1784615·10¹⁸`. -/
def crossUpper : ℤ := 1784615000000000000000000

/-- A bound of the 25 stored diagonal entries of the mass family: `4828·10²⁴`. -/
def massDiagBound : ℤ := 4828000000000000000000000000

/-- A bound of the square root of the diagonal node Gram number of an odd inverse field:
`0.1425`. -/
def crossFieldB : ℝ := 57 / 400

/-- A bound of the square root of the diagonal node Gram number of the eigenfunction:
`0.00274`. -/
def crossEigenB : ℝ := 137 / 50000

/-- **The stored totals of the 25 pairings with the eigenfunction are at most `crossBound` in
absolute value**: a kernel check of the stored values of the 76 batches of the cross family. -/
theorem crossTotals_check : natAll 25 (fun i ↦
    decide (|∑ t ∈ range 76, signedSlot 128 i (crossSums t)| ≤ crossBound)) = true := by
  cega

/-- **The stored total of the eigenfunction with itself is between `crossLower` and
`crossUpper`**: a kernel check of the stored values of the 76 batches of the cross family. -/
theorem crossEigenTotal_check :
    crossLower ≤ ∑ t ∈ range 76, signedSlot 128 25 (crossSums t) ∧
      ∑ t ∈ range 76, signedSlot 128 25 (crossSums t) ≤ crossUpper := by
  cega

/-- **The 25 stored diagonal entries of the mass family are at most `massDiagBound`**: a kernel
check of the stored values of the 76 batches of the mass rows. -/
theorem massDiag_check : natAll 25 (fun i ↦
    decide (storedGramOf 25 massSums i i ≤ massDiagBound)) = true := by
  cega

/-! ### The diagonal row sums -/

/-- **The diagonal node Gram number of an odd inverse field is at most `crossFieldB²`**, for every
`i < 25`: the diagonal row sum of `crossRow` is that of the mass rows (`rowSumOf_congr`), which
is at most `2²⁷² (massDiagBound + 76)` by the 76 checks of the mass family and the kernel check
of the stored diagonals. -/
theorem crossFactor_mul_rowSumOf_field_add_le {i : ℕ} (hi : i < 25) :
    crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol i i : ℝ) +
      crossMatrixTerm crossS ≤ crossFieldB ^ 2 := by
  have hchecks := fun t ht ↦ (massCheck_eq t (massSums t)).symm.trans (massRows_check t ht)
  have hrow : rowSumOf trigTableLiteral606 crossRow massCol i i =
      rowSumOf trigTableLiteral606 (rowStage 186 59 trigTableLiteral606 rad sw) massCol i i :=
    rowSumOf_congr (X := crossRow) (X' := rowStage 186 59 trigTableLiteral606 rad sw) (i := i)
      (j := i) (i' := i) (j' := i) (fun c a ↦ crossRow_of_lt hi c a)
      (fun c a ↦ crossRow_of_lt hi c a)
  have hD : storedGramOf 25 massSums i i ≤ massDiagBound :=
    of_decide_eq_true (natAll_spec massDiag_check hi)
  have hρ := (mul_sub_le_and_le_mul_add_of_abs_sub_le (abs_rowSumOf_sub_le hchecks hi hi)
    (m := 76) (by norm_num) le_rfl hD).2
  rw [← hrow] at hρ
  exact (add_le_add (crossFactor_mul_le hρ (by norm_num [massDiagBound])) le_rfl).trans
    (by norm_num [massDiagBound, crossMatrixTerm, crossS, crossFieldB])

/-- **The row sum of the eigenfunction with itself is between `2²⁷² (crossLower - 76)` and
`2²⁷² (crossUpper + 76)`**, by the 76 checks of the cross family and the kernel check of the
stored total. -/
theorem le_rowSumOf_eigen_and_le :
    (2 : ℝ) ^ 272 * ((crossLower : ℝ) - 76) ≤
        (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ) ∧
      (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ) ≤
        2 ^ 272 * ((crossUpper : ℝ) + 76) :=
  mul_sub_le_and_le_mul_add_of_abs_sub_le
    (abs_crossSum_sub_le crossRows_check (i := 25) (by norm_num)) (m := 76) (by norm_num)
    crossEigenTotal_check.1 crossEigenTotal_check.2

/-- **The diagonal node Gram number of the eigenfunction is at most `crossEigenB²`**: its row sum
is at most `2²⁷² (crossUpper + 76)` (`le_rowSumOf_eigen_and_le`). -/
theorem crossFactor_mul_rowSumOf_eigen_add_le :
    crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ) +
      crossMatrixTerm crossS ≤ crossEigenB ^ 2 :=
  (add_le_add (crossFactor_mul_le le_rowSumOf_eigen_and_le.2 (by norm_num [crossUpper]))
    le_rfl).trans (by norm_num [crossUpper, crossMatrixTerm, crossS, crossEigenB])

/-! ### The two conclusions -/

/-- **The pairings of the 25 odd inverse fields with the stored eigenfunction are small**:
`|∫ ⟨Φ_i, v_raw⟩| ≤ 1.47·10⁻⁵` for every `i`. The pairing is within `4π 22³ · E` of
`4π 22³ · crossFactor` times the row sum of the pair `(i, 25)`
(`abs_integral_inner_crossField_sub_le` with `Bᵢ = crossFieldB`, `B₂₅ = crossEigenB`,
`S = crossS`), and the row sum is at most `2²⁷² (crossBound + 76)` in absolute value by the 76
checks of the cross family and the kernel check of the stored totals. The rest is arithmetic
with `π < 3.141593`. -/
theorem abs_integral_inner_rawInverseOdd_rawEigenfunction_le (i : Fin 25) :
    |∫ x, ⟪(rawInverseOdd i).cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫| ≤
      147 / 10 ^ 7 := by
  obtain ⟨i', hi'⟩ : ∃ i' : Fin 26, (i' : ℕ) = (i : ℕ) :=
    ⟨⟨i, i.isLt.trans (by norm_num)⟩, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin 26, (e : ℕ) = 25 := ⟨⟨25, by norm_num⟩, rfl⟩
  have hi25 : (i' : ℕ) < 25 := by
    rw [hi']
    exact i.isLt
  have he25 : ¬(e : ℕ) < 25 := by omega
  have hFi : crossField i' = rawInverseOdd i :=
    (crossField_of_lt hi25).trans (congrArg rawInverseOdd (Fin.ext hi'))
  have hNe : crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol e e : ℝ) +
      crossMatrixTerm crossS ≤ crossEigenB ^ 2 := by
    rw [he]
    exact crossFactor_mul_rowSumOf_eigen_add_le
  have key := abs_integral_inner_crossField_sub_le i' e (by norm_num [crossFieldB])
    (by norm_num [crossEigenB]) (by norm_num [crossS])
    (crossFactor_mul_rowSumOf_field_add_le hi25) hNe sum_massOmega_le_sq
  rw [hFi, crossField_of_not_lt he25, he, crossDelta_of_lt hi25, crossDelta_of_not_lt he25]
    at key
  have hτ : |∑ t ∈ range 76, signedSlot 128 (i' : ℕ) (crossSums t)| ≤ crossBound :=
    of_decide_eq_true (natAll_spec crossTotals_check hi25)
  have hρ := abs_crossFactor_mul_le (abs_le_mul_add_of_abs_sub_le
    (abs_crossSum_sub_le crossRows_check i'.isLt) (m := 76) (by norm_num) hτ)
  refine (abs_le_of_abs_sub_four_pi_mul_le (q := 22 ^ 3) (by norm_num) key hρ).trans ?_
  norm_num [crossBound, crossMatrixTerm, crossS, crossFieldB, crossEigenB]

/-- **The mass of the stored eigenfunction against its row sum.** The mass `∫ |v_raw|²` is within
`4π 22³ · E` of `4π 22³ · crossFactor` times the row sum of the eigenfunction with itself, with
`E = 2⁻⁴⁰ B² + 2 S Δ B + S² Δ² + crossMatrixTerm S` for `B = crossEigenB`, `S = crossS` and
`Δ = 49/20 · 1.72·10⁻¹¹`. It is `abs_integral_inner_crossField_sub_le` at the pair `(25, 25)`. -/
theorem abs_integral_inner_rawEigenfunction_sub_le :
    |(∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫) -
        4 * Real.pi * 22 ^ 3 *
          (crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ))| ≤
      4 * Real.pi * 22 ^ 3 * (1 / 2 ^ 40 * (crossEigenB * crossEigenB) +
        crossS * (49 / 20 * (172 / 10 ^ 13) * crossEigenB +
          49 / 20 * (172 / 10 ^ 13) * crossEigenB) +
        crossS ^ 2 * (49 / 20 * (172 / 10 ^ 13) * (49 / 20 * (172 / 10 ^ 13))) +
        crossMatrixTerm crossS) := by
  obtain ⟨e, he⟩ : ∃ e : Fin 26, (e : ℕ) = 25 := ⟨⟨25, by norm_num⟩, rfl⟩
  have he25 : ¬(e : ℕ) < 25 := by omega
  have hNe : crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol e e : ℝ) +
      crossMatrixTerm crossS ≤ crossEigenB ^ 2 := by
    rw [he]
    exact crossFactor_mul_rowSumOf_eigen_add_le
  have key := abs_integral_inner_crossField_sub_le e e (by norm_num [crossEigenB])
    (by norm_num [crossEigenB]) (by norm_num [crossS]) hNe hNe sum_massOmega_le_sq
  rw [crossField_of_not_lt he25, he, crossDelta_of_not_lt he25] at key
  exact key

/-- **The mass of the stored eigenfunction is at least `0.999998`**: `999998/10⁶ ≤ ∫ |v_raw|²`.
The mass is within `4π 22³ · E` of `4π 22³ · crossFactor` times the row sum of the eigenfunction
with itself (`abs_integral_inner_rawEigenfunction_sub_le`), and the row sum is at least
`2²⁷² (crossLower - 76)` (`le_rowSumOf_eigen_and_le`). The rest is arithmetic with
`3.141592 < π < 3.141593`. Read from the stored values, the mass is `1` to twelve digits. -/
theorem le_integral_inner_rawEigenfunction :
    999998 / 10 ^ 6 ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ := by
  have h0 : (0 : ℝ) ≤ (crossLower : ℝ) - 76 := by norm_num [crossLower]
  have hy := (le_crossFactor_mul_two_pow_and_le h0).1.trans
    (mul_le_mul_of_nonneg_left le_rowSumOf_eigen_and_le.1 crossFactor_nonneg)
  refine le_trans ?_ (le_of_abs_sub_four_pi_mul_le (q := 22 ^ 3) (by norm_num)
    abs_integral_inner_rawEigenfunction_sub_le hy (by norm_num [crossLower]))
  norm_num [crossLower, crossMatrixTerm, crossS, crossEigenB]

/-- **The mass of the stored eigenfunction is at most `1.000002`**: `∫ |v_raw|² ≤ 1000002/10⁶`.
The row sum of the eigenfunction with itself is not negative and at most
`2²⁷² (crossUpper + 76)` (`le_rowSumOf_eigen_and_le`); the rest is as in
`le_integral_inner_rawEigenfunction`, with `π < 3.141593`. -/
theorem integral_inner_rawEigenfunction_le :
    (∫ x, ⟪rawEigenfunction.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫) ≤
      1000002 / 10 ^ 6 := by
  have h0 : (0 : ℝ) ≤ (crossLower : ℝ) - 76 := by norm_num [crossLower]
  have hX : (0 : ℝ) ≤ (crossUpper : ℝ) + 76 := by norm_num [crossUpper]
  have hρ : (0 : ℝ) ≤ (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ) :=
    (mul_nonneg (by positivity) h0).trans le_rowSumOf_eigen_and_le.1
  have hy : |crossFactor * (rowSumOf trigTableLiteral606 crossRow massCol 25 25 : ℝ)| ≤
      3.141593 / (606 * 2 ^ 90) * ((crossUpper : ℝ) + 76) := by
    rw [abs_of_nonneg (mul_nonneg crossFactor_nonneg hρ)]
    exact crossFactor_mul_le le_rowSumOf_eigen_and_le.2 hX
  refine (le_abs_self _).trans ((abs_le_of_abs_sub_four_pi_mul_le (q := 22 ^ 3) (by norm_num)
    abs_integral_inner_rawEigenfunction_sub_le hy).trans ?_)
  norm_num [crossUpper, crossMatrixTerm, crossS, crossEigenB]

/-! ### The norm of the stored eigenfunction -/

/-- **The squared norm of the stored eigenfunction is its mass**: `‖v_raw‖² = ∫ |v_raw|²`, for
the `L²` norm `rawNorm`. The square of the `L²` seminorm is the lower integral of the squared
norm (`PDE.Analysis.sq_eLpNorm_two`), and for a square integrable field that is the integral of
`⟪v_raw, v_raw⟫` (`November.lintegral_sq_eq_ofReal_integral_inner`). The lower bound
`November.sqrt_le_rawNorm` (`Exact/Candidates/RawSup.lean`) and the upper bound
`November.rawNorm_le_sqrt` are its two halves. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.November.rawNorm_sq_eq_integral_inner :
    rawNorm ^ 2 = ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ := by
  have hI : (0 : ℝ) ≤ ∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ :=
    integral_nonneg fun x ↦ real_inner_self_nonneg
  have h : eLpNorm rawEigenfunction.cartesianVelocity 2 volume ^ 2 =
      ENNReal.ofReal (∫ x, ⟪rawEigenfunction.cartesianVelocity x,
        rawEigenfunction.cartesianVelocity x⟫) := by
    rw [PDE.Analysis.sq_eLpNorm_two _ _ November.memLp_rawEigenfunction.aestronglyMeasurable,
      ← November.lintegral_sq_eq_ofReal_integral_inner November.memLp_rawEigenfunction]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [rawNorm, ← ENNReal.toReal_pow, h, ENNReal.toReal_ofReal hI]

/-- An upper bound of the integral of `|v_raw|²` is an upper bound of the squared norm of the
raw eigenfunction: `‖v_raw‖_{L²} ≤ √m`, for every `m`. Twin of `November.sqrt_le_rawNorm`; it is
`November.rawNorm_sq_eq_integral_inner` and the monotonicity of the square root. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.November.rawNorm_le_sqrt {m : ℝ}
    (hmass : (∫ x, ⟪rawEigenfunction.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫) ≤ m) : rawNorm ≤ Real.sqrt m :=
  Real.le_sqrt_of_sq_le (November.rawNorm_sq_eq_integral_inner.trans_le hmass)

/-- The lower bound `November.sqrt_le_rawNorm` (`Exact/Candidates/RawSup.lean`) is the other
half of `November.rawNorm_sq_eq_integral_inner`. -/
example : type_of% @sqrt_le_rawNorm := by
  intro m hmass
  exact (Real.sqrt_le_left rawNorm_pos.le).mpr
    (hmass.trans_eq November.rawNorm_sq_eq_integral_inner.symm)

/-- **The inverse norm of the stored eigenfunction is within `2.001·10⁻⁶` of `1`**:
`|‖v_raw‖⁻¹ - 1| ≤ 2001/10⁹`. The mass is between `0.999998` and `1.000002`
(`le_integral_inner_rawEigenfunction`, `integral_inner_rawEigenfunction_le`), so
`0.999998 ≤ ‖v_raw‖ ≤ 1.000001` by `November.sqrt_le_rawNorm` and `November.rawNorm_le_sqrt`,
and the inverse is between `1000000/1000001` and `1000000/999998`. The pairings with
`v̄ = v_raw / ‖v_raw‖` differ from those with `v_raw` by this factor
(`November.integral_inner_vbar_eq_inv_mul`). -/
theorem abs_inv_rawNorm_sub_one_le : |rawNorm⁻¹ - 1| ≤ 2001 / 10 ^ 9 := by
  have hlo : (999998 / 10 ^ 6 : ℝ) ≤ rawNorm := by
    have h := sqrt_le_rawNorm (m := (999998 / 10 ^ 6) ^ 2)
      ((by norm_num : ((999998 : ℝ) / 10 ^ 6) ^ 2 ≤ 999998 / 10 ^ 6).trans
        le_integral_inner_rawEigenfunction)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 999998 / 10 ^ 6)] at h
  have hup : rawNorm ≤ (1000001 / 10 ^ 6 : ℝ) := by
    have h := November.rawNorm_le_sqrt (m := (1000001 / 10 ^ 6) ^ 2)
      (integral_inner_rawEigenfunction_le.trans
        (by norm_num : (1000002 : ℝ) / 10 ^ 6 ≤ (1000001 / 10 ^ 6) ^ 2))
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000001 / 10 ^ 6)] at h
  have h1 : (1000000 : ℝ) / 1000001 ≤ rawNorm⁻¹ :=
    (by norm_num : (1000000 : ℝ) / 1000001 = (1000001 / 10 ^ 6)⁻¹).trans_le
      (inv_anti₀ rawNorm_pos hup)
  have h2 : rawNorm⁻¹ ≤ (1000000 : ℝ) / 999998 :=
    (inv_anti₀ (by norm_num) hlo).trans_eq (by norm_num)
  rw [abs_le]
  constructor <;> linarith

/-- **A pairing with the normalized eigenfunction is the pairing with the stored one over its
norm**: `∫ ⟨f, v̄⟩ = ‖v_raw‖⁻¹ ∫ ⟨f, v_raw⟩` for every function `f`, since `v̄ = v_raw / ‖v_raw‖`
at every point. No integrability is asked. The step `hb` of `OddFields.abs_massPhiVbar_le` is
the case `f = Φ_i`; the statement belongs in `Exact/Candidates/Normalization.lean`. -/
theorem _root_.NavierStokes.Nonuniqueness.Exact.November.integral_inner_vbar_eq_inv_mul
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    ∫ x, ⟪f x, vbar x⟫ = rawNorm⁻¹ * ∫ x, ⟪f x, rawEigenfunction.cartesianVelocity x⟫ := by
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    simp only [vbar, real_inner_smul_right])

/-- **The masses of the 25 odd inverse fields along the eigenfunction are small**:
`|b_i| ≤ 1.9·10⁻⁵` for `b_i = massPhiVbar i = ∫ ⟨Φ_i, v̄⟩`, for every `i`. Since
`v̄ = v_raw / ‖v_raw‖`, `b_i` is `∫ ⟨Φ_i, v_raw⟩ / ‖v_raw‖`; the pairing is at most `1.47·10⁻⁵`
(`abs_integral_inner_rawInverseOdd_rawEigenfunction_le`) and `‖v_raw‖ ≥ 0.999998` by
`le_integral_inner_rawEigenfunction` and `November.sqrt_le_rawNorm`. This is the bound of `b`
that the tests of (4.78) and of `Θ_s^v` of arXiv:2509.25116v3 use
(`OddMatrix.thetaSBound_of_enclosures`, `residual_le_of_enclosures`), and it is sharper than the
`1/100` that the test of (4.82) needs. -/
theorem abs_massPhiVbar_le (i : Fin 25) : |massPhiVbar i| ≤ 19 / 10 ^ 6 := by
  have hI := abs_integral_inner_rawInverseOdd_rawEigenfunction_le i
  have hn : (999998 / 10 ^ 6 : ℝ) ≤ rawNorm := by
    have h := sqrt_le_rawNorm (m := (999998 / 10 ^ 6) ^ 2)
      ((by norm_num : ((999998 : ℝ) / 10 ^ 6) ^ 2 ≤ 999998 / 10 ^ 6).trans
        le_integral_inner_rawEigenfunction)
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 999998 / 10 ^ 6)] at h
  have hb : massPhiVbar i = rawNorm⁻¹ * ∫ x, ⟪(rawInverseOdd i).cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ := by
    rw [massPhiVbar, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      simp only [vbar, real_inner_smul_right])
  rw [hb, abs_mul, abs_of_pos (inv_pos.mpr rawNorm_pos), inv_mul_eq_div,
    div_le_iff₀ rawNorm_pos]
  linarith [hI, hn]

end NavierStokes.Nonuniqueness.Exact.OddFields
