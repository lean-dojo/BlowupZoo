/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryMassSums
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenGradientFinal

/-!
# The pairing of the trial of (4.87) with the eigenfunction

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) projects the trial `w̄`
of the authors' file `up_w.mat` off the normalized eigenfunction, `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄`, and the
bound `‖∇w⊥‖² ≤ 89.4` uses `|⟨w̄, v̄⟩| ≤ 0.005`
(`OddMatrix.integral_sum_norm_sq_fderiv_auxiliaryPerp_le`). The kernel has checked the 76
batches of the mass pairings of the trial with the stored eigenfunction
`v_raw`. What do the stored values say about `⟨w̄, v̄⟩`?

## The idea

The trial and the eigenfunction are a family of two fields: the family of the one field `w̄`
with one more field at the end (`auxiliaryPair`), with the rows `auxiliaryMassRow`. Every table
of the trial at every node of the mass rule is within `1.78·10⁻¹¹` of the node value of its
rounded rows, and every table of the eigenfunction within `1.72·10⁻¹¹`
(`CoefficientSums.lean`). The bound of one pairing of a family from both sides
(`abs_integral_inner_sub_rowSumOf_le`) then gives

`|∫ ⟨w̄, v_raw⟩ - 4π 22³ · crossFactor · R₀₁| ≤ 4π 22³ · E`,

where `R₀₁` is the integer row sum of the pair and `E` is small if the diagonal row sums are
bounded. The kernel reads the stored totals of the 76 batches: the total of the pairing is
`117843240433091683666` and the total of the trial with itself is
`1010605896002966226594006648`. The factor in front of a stored unit is
`4π 22³ π / (606 · 2⁹⁰)`, about `5.6·10⁻²⁵`, so the centre of the pairing is `6.6033·10⁻⁵` and the
mass of the trial is about `566.29`; the two products are computed outside Lean and are not
proved. The diagonal number of the eigenfunction is the one of the
family of the 26 fields: its row is the same, so the row sum is the same integer. With
`π < 3.141593` this gives `|∫ ⟨w̄, v_raw⟩| ≤ 7.3·10⁻⁵`, and since `‖v_raw‖² ≥ 0.999998`,
`|⟨w̄, v̄⟩| ≤ 7.4·10⁻⁵`.

## Main results

All for one example, the trial and the eigenfunction of the November data.

* `auxiliaryPair`, `auxiliaryPair_scale`, `auxiliaryDelta`,
  `abs_massNodeValue_sub_roundedPartV_auxiliaryMassRow_le` (both fields, all tables, all nodes):
  the family and its node errors, a case of the statement for a family with one more field.
* `auxiliaryMassTotals_check`: the two stored totals, a kernel check.
* `auxiliaryB`, `crossFactor_mul_rowSumOf_auxiliary_add_le`,
  `crossFactor_mul_rowSumOf_auxiliaryEigen_add_le`: the diagonal node Gram numbers of the two
  fields are at most `0.0651²` (the trial) and `0.00274²` (the eigenfunction).
* `abs_integral_inner_rawAuxiliary_rawEigenfunction_le`: `|∫ ⟨w̄, v_raw⟩| ≤ 7.3·10⁻⁵`.
* `integral_inner_rawAuxiliary_le`: the mass of the trial, `∫ |w̄|² ≤ 566.29`. No hypothesis.
* `abs_integral_inner_rawAuxiliary_vbar_le`: `|∫ ⟨w̄, v̄⟩| ≤ 7.4·10⁻⁵`. No hypothesis.

## Relations

Uses `abs_integral_inner_sub_rowSumOf_le`, `abs_massNodeValue_sub_roundedPartV_snoc_le`,
`abs_rowSumOf_sub_storedGramOf_le`, `snocRow_of_le`, `crossFactor_mul_le`,
`abs_crossFactor_mul_le`, `sum_massOmega_le_sq` (`Exact/OddFields/MassFamily.lean`), the node
errors `abs_massNodeValue_sub_roundedPartV_rawAuxiliary_le` and
`abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le` (`CoefficientSums.lean`),
`auxiliaryMassRow` (`AuxiliaryMassPrograms.lean`), `auxiliaryMassSums`,
`auxiliaryMassRows_check` (`AuxiliaryMassSums.lean`), `crossRow_of_le`,
`crossFactor_mul_rowSumOf_eigen_add_le`, `le_integral_inner_rawEigenfunction`,
`November.integral_inner_vbar_eq_inv_mul` (`CrossFinal.lean`),
`November.inv_rawNorm_sq_le_of_mass` (`EigenGradientFinal.lean`), `FiniteRank.rowSumOf_congr`
and `abs_le_of_abs_sub_four_pi_mul_le` (`Exact/OddFields/MassCross.lean`), and the staged
`CAS.Numerics.mul_sub_le_and_le_mul_add_of_abs_sub_le`, `abs_le_mul_add_of_abs_sub_le`. The twin
instance, the 25 odd inverse fields with the eigenfunction, is `CrossFinal.lean`.

`abs_integral_inner_rawAuxiliary_vbar_le` gives `‖∇w⊥‖² ≤ 89.4` with no hypothesis
(`OddMatrix.integral_sum_norm_sq_fderiv_auxiliaryPerp_le`, `ExactCert/OddMatrix/Enclosures.lean`),
and `integral_inner_rawAuxiliary_le` reduces a bound of `‖Z‖²` to a bound of the residual of the
solve of the trial (`OddMatrix.integral_norm_sq_auxiliaryResidual_le`, the same module). The
upper twin for the eigenfunction is `integral_inner_rawEigenfunction_le` (`CrossFinal.lean`).

## What stays open

Nothing for the pairing. The planner's float value of the pairing is `6.6·10⁻⁵`; the stored
total gives the same number, and the proved bound adds the node errors of the rounded rows,
`6.8·10⁻⁶`. Of the mass of the trial only the upper bound is stated; the lower one follows in the
same way and no bound uses it. The batches compute the mass of the eigenfunction a second time,
and this module does not read that total.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open MeasureTheory CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.Exact.November (rawAuxiliary rawAuxiliary_scale rawEigenfunction
  rawEigenfunction_scale rawNorm vbar integral_inner_vbar_eq_inv_mul inv_rawNorm_sq_le_of_mass)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open scoped RealInnerProductSpace

/-! ### The two fields -/

/-- The two fields of the family: the trial `w̄` of (4.87) for `j = 0`, and the stored
eigenfunction `v_raw` for `j = 1`. It is the family of the one field `w̄` with one more field
at the end. -/
def auxiliaryPair : Fin 2 → CandidateCoefficients 300 150 :=
  Fin.snoc (α := fun _ ↦ CandidateCoefficients 300 150) (fun _ : Fin 1 ↦ rawAuxiliary)
    rawEigenfunction

/-- The first field of the family is the trial. -/
theorem auxiliaryPair_zero : auxiliaryPair 0 = rawAuxiliary :=
  Fin.snoc_castSucc (α := fun _ ↦ CandidateCoefficients 300 150) rawEigenfunction
    (fun _ : Fin 1 ↦ rawAuxiliary) 0

/-- The last field of the family is the stored eigenfunction. -/
theorem auxiliaryPair_one : auxiliaryPair 1 = rawEigenfunction :=
  Fin.snoc_last (α := fun _ ↦ CandidateCoefficients 300 150) rawEigenfunction
    (fun _ : Fin 1 ↦ rawAuxiliary)

/-- Both fields of the family have the scale `22`. -/
theorem auxiliaryPair_scale : ∀ j : Fin 2, (auxiliaryPair j).scale = 22 :=
  Fin.forall_fin_two.mpr ⟨auxiliaryPair_zero ▸ rawAuxiliary_scale,
    auxiliaryPair_one ▸ rawEigenfunction_scale⟩

/-! ### The node errors -/

/-- A bound of the node errors of the rounded rows of the two fields: `1.78·10⁻¹¹` for the
trial (data on the grid `2⁻¹¹¹`, rounded by `2⁵⁹`), `1.72·10⁻¹¹` for the eigenfunction (data on
the grid `2⁻¹²⁷`, rounded by `2⁷⁵`). -/
def auxiliaryDelta : Fin 2 → ℝ :=
  Fin.snoc (α := fun _ ↦ ℝ) (fun _ : Fin 1 ↦ 178 / 10 ^ 13) (172 / 10 ^ 13)

/-- The bound of the node errors of the trial. -/
theorem auxiliaryDelta_zero : auxiliaryDelta 0 = 178 / 10 ^ 13 :=
  Fin.snoc_castSucc (α := fun _ ↦ ℝ) (172 / 10 ^ 13) (fun _ : Fin 1 ↦ 178 / 10 ^ 13) 0

/-- The bound of the node errors of the eigenfunction. -/
theorem auxiliaryDelta_one : auxiliaryDelta 1 = 172 / 10 ^ 13 :=
  Fin.snoc_last (α := fun _ ↦ ℝ) (172 / 10 ^ 13) (fun _ : Fin 1 ↦ 178 / 10 ^ 13)

/-- The bounds of the node errors are not negative. -/
theorem auxiliaryDelta_nonneg : ∀ j : Fin 2, 0 ≤ auxiliaryDelta j :=
  Fin.forall_fin_two.mpr ⟨by rw [auxiliaryDelta_zero]; norm_num,
    by rw [auxiliaryDelta_one]; norm_num⟩

/-- **The six tables of the two fields at the nodes of the mass rule, from the rounded rows
`auxiliaryMassRow`.** For both fields, every table `p` and every node `(a, b)`, `massNodeValue`
is within `auxiliaryDelta j` of the node value `roundedPartV 52 auxiliaryMassRow`. It is the
statement for a family with one more field (`abs_massNodeValue_sub_roundedPartV_snoc_le`) at
the node errors of the trial and of the eigenfunction (`CoefficientSums.lean`). -/
theorem abs_massNodeValue_sub_roundedPartV_auxiliaryMassRow_le (j : Fin 2) (p : Fin 2 × Fin 3)
    (a : Fin 304) (b : Fin 613) :
    |(auxiliaryPair j).massNodeValue p a b - roundedPartV 52 auxiliaryMassRow j p a b| ≤
      auxiliaryDelta j :=
  abs_massNodeValue_sub_roundedPartV_snoc_le (g := 52)
    (X := fun _ ↦
      rowStage 186 59 trigTableLiteral606 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) 0)
    (X' := rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw))
    (j' := (⟨0, Nat.one_pos⟩ : Fin 1))
    (fun _ p a b ↦ abs_massNodeValue_sub_roundedPartV_rawAuxiliary_le p a b)
    abs_massNodeValue_sub_roundedPartV_rawEigenfunction_le j p a b

/-! ### The stored totals, read by the kernel -/

/-- **The stored totals of the trial with itself and of the trial with the eigenfunction**:
the kernel reads the signed slots `0` and `1` of the stored values of the 76 batches and adds
them. In the unit `4π 22³ π / (606 · 2⁹⁰)` they are about `566.29` and `6.6033·10⁻⁵`; the two
products are computed outside Lean and are not proved. -/
theorem auxiliaryMassTotals_check :
    storedGramOf 2 auxiliaryMassSums 0 0 = 1010605896002966226594006648 ∧
      storedGramOf 2 auxiliaryMassSums 0 1 = 117843240433091683666 := by
  cega [fast]

/-! ### The diagonal row sums -/

/-- A bound of the square root of the diagonal node Gram number of the trial: `0.0651`. -/
def auxiliaryB : ℝ := 651 / 10000

/-- **The diagonal node Gram number of the trial is at most `auxiliaryB²`**: its row sum is at
most `2²⁷² (1010605896002966226594006648 + 76)` by the 76 checks of the family and the kernel
check of the stored total. -/
theorem crossFactor_mul_rowSumOf_auxiliary_add_le :
    crossFactor * (rowSumOf trigTableLiteral606 auxiliaryMassRow massCol 0 0 : ℝ) +
      crossMatrixTerm crossS ≤ auxiliaryB ^ 2 := by
  have hρ := (mul_sub_le_and_le_mul_add_of_abs_sub_le
    (abs_rowSumOf_sub_storedGramOf_le auxiliaryMassRows_check (i := 0) (j := 0) (by norm_num)
      (by norm_num)) (m := 76) (by norm_num) le_rfl auxiliaryMassTotals_check.1.le).2
  exact (add_le_add (crossFactor_mul_le hρ (by norm_num)) le_rfl).trans
    (by norm_num [crossMatrixTerm, crossS, auxiliaryB])

/-- **The diagonal node Gram number of the eigenfunction in this family is at most
`crossEigenB²`**: the row of the last field is the row of the eigenfunction in the family of the
26 fields, so the row sum is the same integer (`rowSumOf_congr`), and the bound is
`crossFactor_mul_rowSumOf_eigen_add_le`. -/
theorem crossFactor_mul_rowSumOf_auxiliaryEigen_add_le :
    crossFactor * (rowSumOf trigTableLiteral606 auxiliaryMassRow massCol 1 1 : ℝ) +
      crossMatrixTerm crossS ≤ crossEigenB ^ 2 := by
  have hrow : ∀ c a, auxiliaryMassRow 1 c a = crossRow 25 c a := fun c a ↦
    (snocRow_of_le (le_refl 1) _ _ c a).trans (crossRow_of_le (le_refl 25) c a).symm
  rw [rowSumOf_congr (X' := crossRow) (i' := 25) (j' := 25) hrow hrow]
  exact crossFactor_mul_rowSumOf_eigen_add_le

/-! ### The pairing -/

/-- **The pairing of the trial of (4.87) with the stored eigenfunction is small**:
`|∫ ⟨w̄, v_raw⟩| ≤ 7.3·10⁻⁵`. The pairing is within `4π 22³ · E` of `4π 22³ · crossFactor` times
the row sum of the pair `(0, 1)` (`abs_integral_inner_sub_rowSumOf_le` for the family of two
fields, with `B₀ = auxiliaryB`, `B₁ = crossEigenB`, `S = crossS`), and the row sum is at most
`2²⁷² (117843240433091683666 + 76)` in absolute value by the 76 checks of the family and the
kernel check of the stored total. The rest is arithmetic with `π < 3.141593`: the centre is
`6.6033·10⁻⁵` and the error `6.8·10⁻⁶`; the two numbers are computed outside Lean, and Lean
proves that their sum is at most `7.3·10⁻⁵`. -/
theorem abs_integral_inner_rawAuxiliary_rawEigenfunction_le :
    |∫ x, ⟪rawAuxiliary.cartesianVelocity x, rawEigenfunction.cartesianVelocity x⟫| ≤
      73 / 10 ^ 6 := by
  have key := abs_integral_inner_sub_rowSumOf_le (by norm_num) auxiliaryPair_scale
    auxiliaryMassRow auxiliaryDelta_nonneg abs_massNodeValue_sub_roundedPartV_auxiliaryMassRow_le
    0 1 (by norm_num [auxiliaryB]) (by norm_num [crossEigenB]) (by norm_num [crossS])
    crossFactor_mul_rowSumOf_auxiliary_add_le crossFactor_mul_rowSumOf_auxiliaryEigen_add_le
    sum_massOmega_le_sq
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 2) : ℕ) = 1 := rfl
  rw [auxiliaryPair_zero, auxiliaryPair_one, auxiliaryDelta_zero, auxiliaryDelta_one, h0, h1]
    at key
  have hτ : |storedGramOf 2 auxiliaryMassSums 0 1| ≤ 117843240433091683666 := by
    rw [auxiliaryMassTotals_check.2]
    norm_num
  have hρ := abs_crossFactor_mul_le (abs_le_mul_add_of_abs_sub_le
    (abs_rowSumOf_sub_storedGramOf_le auxiliaryMassRows_check (i := 0) (j := 1) (by norm_num)
      (by norm_num)) (m := 76) (by norm_num) hτ)
  refine (abs_le_of_abs_sub_four_pi_mul_le (q := 22 ^ 3) (by norm_num) key hρ).trans ?_
  norm_num [crossMatrixTerm, crossS, auxiliaryB, crossEigenB]

/-- **The mass of the trial of (4.87) is at most `566.29`**: `∫ |w̄|² ≤ 566.29`. The mass is
within `4π 22³ · E` of `4π 22³ · crossFactor` times the row sum of the trial with itself
(`abs_integral_inner_sub_rowSumOf_le` for the family of two fields, at the pair `(0, 0)`), and
the row sum is not negative and at most `2²⁷² (1010605896002966226594006648 + 76)` by the 76
checks of the family and the kernel check of the stored total. The rest is arithmetic with
`π < 3.141593`: the bound is `566.28816` (computed outside Lean, not a proof), of which
`1.4·10⁻⁵` is the error `E`. The bound of `‖Z‖²` in (4.87) of arXiv:2509.25116v3 (p. 43) uses
it through `η² ‖w̄‖²` (`OddMatrix.integral_norm_sq_auxiliaryResidual_le`). -/
theorem integral_inner_rawAuxiliary_le :
    (∫ x, ⟪rawAuxiliary.cartesianVelocity x, rawAuxiliary.cartesianVelocity x⟫) ≤
      56629 / 100 := by
  have key := abs_integral_inner_sub_rowSumOf_le (by norm_num) auxiliaryPair_scale
    auxiliaryMassRow auxiliaryDelta_nonneg abs_massNodeValue_sub_roundedPartV_auxiliaryMassRow_le
    0 0 (by norm_num [auxiliaryB]) (by norm_num [auxiliaryB]) (by norm_num [crossS])
    crossFactor_mul_rowSumOf_auxiliary_add_le crossFactor_mul_rowSumOf_auxiliary_add_le
    sum_massOmega_le_sq
  have h0 : ((0 : Fin 2) : ℕ) = 0 := rfl
  rw [auxiliaryPair_zero, auxiliaryDelta_zero, h0] at key
  -- the row sum of the trial with itself, from both sides
  obtain ⟨hl, hu⟩ := mul_sub_le_and_le_mul_add_of_abs_sub_le
    (abs_rowSumOf_sub_storedGramOf_le auxiliaryMassRows_check (i := 0) (j := 0) (by norm_num)
      (by norm_num)) (m := 76) (by norm_num) auxiliaryMassTotals_check.1.ge
    auxiliaryMassTotals_check.1.le
  have hρ : (0 : ℝ) ≤ (rowSumOf trigTableLiteral606 auxiliaryMassRow massCol 0 0 : ℝ) :=
    (mul_nonneg (by positivity) (by norm_num)).trans hl
  have hy : |crossFactor * (rowSumOf trigTableLiteral606 auxiliaryMassRow massCol 0 0 : ℝ)| ≤
      3.141593 / (606 * 2 ^ 90) * (((1010605896002966226594006648 : ℤ) : ℝ) + 76) := by
    rw [abs_of_nonneg (mul_nonneg crossFactor_nonneg hρ)]
    exact crossFactor_mul_le hu (by norm_num)
  refine (le_abs_self _).trans ((abs_le_of_abs_sub_four_pi_mul_le (q := 22 ^ 3) (by norm_num)
    key hy).trans ?_)
  norm_num [crossMatrixTerm, crossS, auxiliaryB]

/-- **The pairing of the trial of (4.87) with the normalized eigenfunction is small**:
`|∫ ⟨w̄, v̄⟩| ≤ 7.4·10⁻⁵`, with no hypothesis. Since `v̄ = v_raw / ‖v_raw‖`, the pairing is
`∫ ⟨w̄, v_raw⟩ / ‖v_raw‖` (`November.integral_inner_vbar_eq_inv_mul`); the numerator is at most
`7.3·10⁻⁵` (`abs_integral_inner_rawAuxiliary_rawEigenfunction_le`) and `‖v_raw‖⁻² ≤ 1/0.999998`
by `le_integral_inner_rawEigenfunction` and `November.inv_rawNorm_sq_le_of_mass`. This is the
number that the bound of `‖∇w⊥‖²` in (4.87) of arXiv:2509.25116v3 needs; `0.005` would do. -/
theorem abs_integral_inner_rawAuxiliary_vbar_le :
    |∫ x, ⟪rawAuxiliary.cartesianVelocity x, vbar x⟫| ≤ 74 / 10 ^ 6 := by
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x, ⟪rawAuxiliary.cartesianVelocity x,
      rawEigenfunction.cartesianVelocity x⟫ := ⟨_, rfl⟩
  have hI' : |I| ≤ 73 / 10 ^ 6 := by
    rw [hI]
    exact abs_integral_inner_rawAuxiliary_rawEigenfunction_le
  have hm : rawNorm⁻¹ ^ 2 ≤ 1 / (999998 / 10 ^ 6) :=
    inv_rawNorm_sq_le_of_mass (by norm_num) le_integral_inner_rawEigenfunction
  rw [integral_inner_vbar_eq_inv_mul, ← hI]
  refine abs_le_of_sq_le_sq ?_ (by norm_num)
  have hsq : I ^ 2 ≤ (73 / 10 ^ 6) ^ 2 := sq_le_sq' (abs_le.mp hI').1 (abs_le.mp hI').2
  calc (rawNorm⁻¹ * I) ^ 2 = rawNorm⁻¹ ^ 2 * I ^ 2 := mul_pow _ _ 2
    _ ≤ 1 / (999998 / 10 ^ 6) * (73 / 10 ^ 6) ^ 2 :=
        mul_le_mul hm hsq (sq_nonneg I) (by norm_num)
    _ ≤ (74 / 10 ^ 6) ^ 2 := by norm_num

end NavierStokes.Nonuniqueness.Exact.OddFields
