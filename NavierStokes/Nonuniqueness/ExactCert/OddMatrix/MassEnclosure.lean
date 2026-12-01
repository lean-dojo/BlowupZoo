/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CrossFinal
public import NavierStokes.Nonuniqueness.ExactCert.OddMatrix.Data
public import FloatLib.Numerics.Enclosure.Interval.Bounds

/-!
# The Gram matrix `H` of the odd inverse fields of the November data, enclosed

## Motivation

The bound `Θ_s^v ≤ 33.6` of Hou, Wang and Yang (arXiv:2509.25116v3, pp. 40 and 46, with the
matrix tests of Section 4.5.1, pp. 43-44) follows from enclosures of three Gram matrices
(`thetaSBound_of_enclosures`). One of them asks that every entry of the Gram matrix
`H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 odd inverse fields is within `0.0099` of its stored centre
`centerH i j / 2^30`. The kernel has checked the 76 batches of the mass rows of the 25 fields.
Do the stored values of these batches give that enclosure?

## The idea

The bound of one mass pairing from both sides (`abs_integral_inner_crossField_sub_le`) gives,
for two of the 25 fields,

`|∫ ⟨Φ_i, Φ_j⟩ - 4π 22³ · crossFactor · R_ij| ≤ 4π 22³ · E`,

where `R_ij` is the integer row sum of the pair and `E` collects the node errors of the rounded
rows and the rounding of the integer matrices. With the diagonal bound `crossFieldB`, the node
errors `2·10⁻¹¹` and `π < 3.141593`, the right side is at most `10⁻⁴`.

The row sum is within `76 · 2²⁷²` of `2²⁷²` times the stored integer `T` of the pair, by the 76
checks of the mass family. So `4π 22³ · crossFactor · R_ij` is a product `p · t`: the factor of
a stored unit `p = 4π² 22³ / (606 · 2⁹⁰)` lies between two rational numbers, by the bounds of
`π` with six digits, and `t = R_ij / 2²⁷²` lies between `T - 76` and `T + 76`. A product of two
numbers in intervals lies between the smallest and the largest of the four corner products.
The kernel compares the four corner products with the centre, for all 625 entries: each is
within `0.0098`. The two distances add up to at most `0.0099`.

## Main results

All for one example, the November data.

* `massCornerLo`, `massCornerHi`, `massCornerLo_le_and_le_massCornerHi`: two rational numbers
  below and above the factor `4π² 22³ / (606 · 2⁹⁰)` of a stored unit.
* `massCorners_check` (all 625 entries): the four corner products of the two rational factors
  and of `T ± 76` are within `98/10⁴` of `centerH i j / 2^30`, a comparison of rational numbers
  by the kernel.
* `gramPhiRawOdd_enclosure` (all 625 entries): every entry of `H` is within `99/10⁴` of
  `centerH i j / 2^30`, with no hypothesis. It is the hypothesis `hH` of
  `thetaSBound_of_enclosures`.

## Relations

Uses `abs_integral_inner_crossField_sub_le`, `crossFactor_mul_rowSumOf_field_add_le`,
`sum_massOmega_le_sq`, `crossFactor_mul_two_pow`, `crossField_of_lt`, `crossRow_of_lt`,
`crossDelta_of_lt` (`ExactCert/OddFields/CrossFinal.lean`), `massSums`, `massRows_check`
(`ExactCert/OddFields/MassSums.lean`), `massCheck_eq` (`ExactCert/OddFields/MassFinal.lean`),
`FiniteRank.rowSumOf_congr` (`Exact/OddFields/MassCross.lean`), `FiniteRank.abs_rowSumOf_sub_le`,
`storedGramOf` (`Exact/Trial/MassFinal.lean`),
`CAS.Numerics.mul_sub_le_and_le_mul_add_of_abs_sub_le`
(`Upstream/SymLean/Numerics/StoredMultiple.lean`), FloatLib's corner rule
`FloatLib.Numerics.Interval.mul_bounds_Icc` and Mathlib's `Real.pi_gt_d6`, `Real.pi_lt_d6`. The
centres are `centerH` (`Data.lean`), the matrix is `November.gramPhiRawOdd`
(`Exact/Candidates/OddGram.lean`). The twin for the matrix `GQ` is `November.gramQOdd_enclosure`
(`ExactCert/OddQGram/Bound.lean`); `thetaSBound_of_enclosures` is in `BlockBounds.lean`, and
`thetaSBound` (`Enclosures.lean`) applies it with this enclosure.

The centres are floating-point values of a quadrature in Python, rounded to the grid `2⁻³⁰`.
They are not trusted: the check `massCorners_check` compares them with the stored values of the
kernel family.

## What stays open

Nothing for `Θ_s^v`: the enclosure of the cross matrix `X` is a theorem too
(`November.crossQPhi_enclosure`, `ExactCert/OddCross/Bound.lean`), and `thetaSBound`
(`Enclosures.lean`) has no hypothesis. The entries of `H` are enclosed, not computed: the radius
`0.0099` is the one that `thetaSBound_of_enclosures` asks for, and the stored values would give
a smaller one.
-/

@[expose] public section

-- the kernel check of the corners is evaluated in this thread, before the theorems that use it
set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddMatrix

open MeasureTheory CAS.Numerics NavierStokes.Nonuniqueness.Exact.OddFields
open NavierStokes.Nonuniqueness.FiniteRank (rowSumOf storedGramOf abs_rowSumOf_sub_le
  rowSumOf_congr)
open NavierStokes.Nonuniqueness.Exact.November (gramPhiRawOdd rawInverseOdd)
open NavierStokes.SpectralProfile (trigTableLiteral606)
open scoped RealInnerProductSpace

/-! ### The factor of a stored unit -/

/-- A rational number below the factor `4π² 22³ / (606 · 2⁹⁰)` of a stored unit of the mass
family: the factor with `3.141592` in the place of `π`. -/
def massCornerLo : ℚ := 4 * (3141592 / 10 ^ 6) ^ 2 * 22 ^ 3 / (606 * 2 ^ 90)

/-- A rational number above the factor `4π² 22³ / (606 · 2⁹⁰)` of a stored unit of the mass
family: the factor with `3.141593` in the place of `π`. -/
def massCornerHi : ℚ := 4 * (3141593 / 10 ^ 6) ^ 2 * 22 ^ 3 / (606 * 2 ^ 90)

/-- **The factor of a stored unit lies between the two corner factors**:
`massCornerLo ≤ 4π 22³ · π / (606 · 2⁹⁰) ≤ massCornerHi`. The factor is
`4 · 22³ / (606 · 2⁹⁰) · π²`, and `3.141592 < π < 3.141593`. -/
theorem massCornerLo_le_and_le_massCornerHi :
    (massCornerLo : ℝ) ≤ 4 * Real.pi * 22 ^ 3 * (Real.pi / (606 * 2 ^ 90)) ∧
      4 * Real.pi * 22 ^ 3 * (Real.pi / (606 * 2 ^ 90)) ≤ (massCornerHi : ℝ) := by
  have e : 4 * Real.pi * 22 ^ 3 * (Real.pi / (606 * 2 ^ 90)) =
      4 * 22 ^ 3 / (606 * 2 ^ 90) * Real.pi ^ 2 := by ring
  have hLo : (massCornerLo : ℝ) = 4 * 22 ^ 3 / (606 * 2 ^ 90) * (3141592 / 10 ^ 6) ^ 2 := by
    rw [massCornerLo]
    push_cast
    ring
  have hHi : (massCornerHi : ℝ) = 4 * 22 ^ 3 / (606 * 2 ^ 90) * (3141593 / 10 ^ 6) ^ 2 := by
    rw [massCornerHi]
    push_cast
    ring
  have h1 : (3141592 / 10 ^ 6 : ℝ) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d6.le
  have h2 : Real.pi ≤ (3141593 / 10 ^ 6 : ℝ) := le_trans Real.pi_lt_d6.le (by norm_num)
  rw [e, hLo, hHi]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h1 2) (by positivity),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Real.pi_pos.le h2 2) (by positivity)⟩

/-! ### The stored values against the centres, read by the kernel -/

/-- **The four corner products are within `98/10⁴` of the stored centres** of `H`, for all 625
entries: with the stored integer `T = storedGramOf 25 massSums i j` of the pair, the products
of `massCornerLo` and of `massCornerHi` with `T - 76` and with `T + 76` lie between
`centerH i j / 2^30 - 98/10⁴` and `centerH i j / 2^30 + 98/10⁴`. A comparison of rational numbers
by the kernel, on the stored values of the 76 batches of the mass rows. -/
theorem massCorners_check : ∀ i j : Fin 25, ∀ a ∈ [massCornerLo, massCornerHi],
    ((centerH i j : ℚ) / 2 ^ 30 - 98 / 10 ^ 4 ≤
        a * ((storedGramOf 25 massSums i j : ℚ) - 76) ∧
      a * ((storedGramOf 25 massSums i j : ℚ) - 76) ≤
        (centerH i j : ℚ) / 2 ^ 30 + 98 / 10 ^ 4) ∧
    ((centerH i j : ℚ) / 2 ^ 30 - 98 / 10 ^ 4 ≤
        a * ((storedGramOf 25 massSums i j : ℚ) + 76) ∧
      a * ((storedGramOf 25 massSums i j : ℚ) + 76) ≤
        (centerH i j : ℚ) / 2 ^ 30 + 98 / 10 ^ 4) := by
  cega

/-! ### The enclosure -/

/-- **The enclosure of `H` at the stored centres**, for the November data: every entry
`H i j = ∫ ⟨Φ_i, Φ_j⟩` of the Gram matrix of the 25 odd inverse fields is within `99/10⁴` of
`centerH i j / 2^30`. It is the hypothesis on `H` of the bound of `Θ_s^v`
(`thetaSBound_of_enclosures`). The pairing is within `4π 22³ · E ≤ 10⁻⁴` of
`4π 22³ · crossFactor` times the row sum of the pair (`abs_integral_inner_crossField_sub_le` with
`B = crossFieldB`, `S = crossS` and the node errors `crossDelta`). That number is a product
`p · t` with `massCornerLo ≤ p ≤ massCornerHi` and `T - 76 ≤ t ≤ T + 76` for the stored integer
`T` of the pair, by the 76 checks of the mass family. A product of two numbers in intervals
lies between the four corner products (`FloatLib.Numerics.Interval.mul_bounds_Icc`), and the
kernel has compared the corners with the centre (`massCorners_check`). -/
theorem gramPhiRawOdd_enclosure (i j : Fin 25) :
    |gramPhiRawOdd i j - (centerH i j : ℝ) / 2 ^ 30| ≤ 99 / 10 ^ 4 := by
  change |(∫ x, ⟪(rawInverseOdd i).cartesianVelocity x,
    (rawInverseOdd j).cartesianVelocity x⟫) - (centerH i j : ℝ) / 2 ^ 30| ≤ 99 / 10 ^ 4
  obtain ⟨i', hi'⟩ : ∃ i' : Fin 26, (i' : ℕ) = (i : ℕ) :=
    ⟨⟨i, i.isLt.trans (by norm_num)⟩, rfl⟩
  obtain ⟨j', hj'⟩ : ∃ j' : Fin 26, (j' : ℕ) = (j : ℕ) :=
    ⟨⟨j, j.isLt.trans (by norm_num)⟩, rfl⟩
  have hi25 : (i' : ℕ) < 25 := by
    rw [hi']
    exact i.isLt
  have hj25 : (j' : ℕ) < 25 := by
    rw [hj']
    exact j.isLt
  have hFi : crossField i' = rawInverseOdd i :=
    (crossField_of_lt hi25).trans (congrArg rawInverseOdd (Fin.ext hi'))
  have hFj : crossField j' = rawInverseOdd j :=
    (crossField_of_lt hj25).trans (congrArg rawInverseOdd (Fin.ext hj'))
  -- the pairing against the row sum of the pair
  have key := abs_integral_inner_crossField_sub_le i' j' (by norm_num [crossFieldB])
    (by norm_num [crossFieldB]) (by norm_num [crossS])
    (crossFactor_mul_rowSumOf_field_add_le hi25) (crossFactor_mul_rowSumOf_field_add_le hj25)
    sum_massOmega_le_sq
  rw [hFi, hFj, crossDelta_of_lt hi25, crossDelta_of_lt hj25, hi', hj'] at key
  -- the row sum against the stored integer
  have hchecks := fun t ht ↦ (massCheck_eq t (massSums t)).symm.trans (massRows_check t ht)
  have hrow : rowSumOf trigTableLiteral606 crossRow massCol i j =
      rowSumOf trigTableLiteral606 (rowStage 186 59 trigTableLiteral606 rad sw) massCol i j :=
    rowSumOf_congr (X := crossRow) (X' := rowStage 186 59 trigTableLiteral606 rad sw) (i := i)
      (j := j) (i' := i) (j' := j) (fun c a ↦ crossRow_of_lt i.isLt c a)
      (fun c a ↦ crossRow_of_lt j.isLt c a)
  have hρ := mul_sub_le_and_le_mul_add_of_abs_sub_le
    (abs_rowSumOf_sub_le hchecks i.isLt j.isLt) (m := 76) (by norm_num) le_rfl le_rfl
  rw [← hrow] at hρ
  have hchk := massCorners_check i j
  -- the stored integer, the row sum and the row sum in stored units are named
  obtain ⟨T, hT⟩ : ∃ T : ℤ, T = storedGramOf 25 massSums i j := ⟨_, rfl⟩
  obtain ⟨ρ, hρ'⟩ : ∃ ρ : ℝ, ρ = (rowSumOf trigTableLiteral606 crossRow massCol i j : ℝ) :=
    ⟨_, rfl⟩
  rw [← hT, ← hρ'] at hρ
  rw [← hρ'] at key
  rw [← hT] at hchk
  have hpow : (0 : ℝ) < 2 ^ 272 := pow_pos (by norm_num : (0 : ℝ) < 2) 272
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ρ / 2 ^ 272 := ⟨_, rfl⟩
  have ht1 : (T : ℝ) - 76 ≤ t := by
    rw [ht]
    exact (le_div_iff₀' hpow).mpr hρ.1
  have ht2 : t ≤ (T : ℝ) + 76 := by
    rw [ht]
    exact (div_le_iff₀' hpow).mpr hρ.2
  have hcancel : (2 : ℝ) ^ 272 * (ρ / 2 ^ 272) = ρ :=
    (mul_comm _ _).trans (div_mul_cancel₀ _ hpow.ne')
  have hy := crossFactor_mul_two_pow (ρ / 2 ^ 272)
  rw [hcancel, ← ht] at hy
  -- the factor of a stored unit
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 4 * Real.pi * 22 ^ 3 * (Real.pi / (606 * 2 ^ 90)) :=
    ⟨_, rfl⟩
  have hpb := massCornerLo_le_and_le_massCornerHi
  rw [← hp] at hpb
  have hA : 4 * Real.pi * 22 ^ 3 * (crossFactor * ρ) = p * t := by
    rw [hy, hp]
    ring
  -- the four corner products, in the real numbers
  have hcast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ (y : ℝ) := fun h ↦ Rat.cast_le.mpr h
  have hcorner : ∀ a ∈ [massCornerLo, massCornerHi],
      ((centerH i j : ℝ) / 2 ^ 30 - 98 / 10 ^ 4 ≤ (a : ℝ) * ((T : ℝ) - 76) ∧
        (a : ℝ) * ((T : ℝ) - 76) ≤ (centerH i j : ℝ) / 2 ^ 30 + 98 / 10 ^ 4) ∧
      ((centerH i j : ℝ) / 2 ^ 30 - 98 / 10 ^ 4 ≤ (a : ℝ) * ((T : ℝ) + 76) ∧
        (a : ℝ) * ((T : ℝ) + 76) ≤ (centerH i j : ℝ) / 2 ^ 30 + 98 / 10 ^ 4) := by
    intro a ha
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hchk a ha
    have h1' := hcast h1
    have h2' := hcast h2
    have h3' := hcast h3
    have h4' := hcast h4
    push_cast at h1' h2' h3' h4'
    exact ⟨⟨by linarith only [h1'], by linarith only [h2']⟩, by linarith only [h3'],
      by linarith only [h4']⟩
  obtain ⟨⟨a1, a2⟩, b1, b2⟩ := hcorner massCornerLo (by simp)
  obtain ⟨⟨c1, c2⟩, d1, d2⟩ := hcorner massCornerHi (by simp)
  -- the product lies between the corner products
  have hbox := Set.mem_Icc.mp (FloatLib.Numerics.Interval.mul_bounds_Icc (massCornerLo : ℝ)
    (massCornerHi : ℝ) ((T : ℝ) - 76) ((T : ℝ) + 76) p t (Set.mem_Icc.mpr hpb)
    (Set.mem_Icc.mpr ⟨ht1, ht2⟩))
  have hlo : (centerH i j : ℝ) / 2 ^ 30 - 98 / 10 ^ 4 ≤ p * t :=
    (le_min (le_min a1 b1) (le_min c1 d1)).trans hbox.1
  have hhi : p * t ≤ (centerH i j : ℝ) / 2 ^ 30 + 98 / 10 ^ 4 :=
    hbox.2.trans (max_le (max_le a2 b2) (max_le c2 d2))
  have hAc : |4 * Real.pi * 22 ^ 3 * (crossFactor * ρ) - (centerH i j : ℝ) / 2 ^ 30| ≤
      98 / 10 ^ 4 := by
    rw [hA]
    exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
  -- the error of the pairing, with `π < 3.141593`
  have hP : (0 : ℝ) < 4 * Real.pi * 22 ^ 3 := by positivity
  have hπ4 : 4 * Real.pi * 22 ^ 3 ≤ 4 * 3.141593 * 22 ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (by norm_num))
      (by norm_num)
  have hE : _ ≤ (1 : ℝ) / 10 ^ 4 := (PDE.Analysis.abs_sub_mul_le_mul_of_le hP hπ4 key).trans
    (by norm_num [crossMatrixTerm, crossS, crossFieldB])
  exact (abs_sub_le _ _ _).trans ((add_le_add hE hAc).trans (by norm_num))

end NavierStokes.Nonuniqueness.Exact.OddMatrix
