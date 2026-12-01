/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.SupTables
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.NodeVars

/-!
# The two moment bounds of the cover of (4.68) for the November eigenfunction

## Motivation

The cover of the quadrant by cells takes two numbers `A` and `C` that are at least PDEAtlas's
moment bounds `sqSumβBound`, `sqSumθBound` of the three tables of the cover. Which numbers hold
for the November eigenfunction?

## The idea

`A = 605` and `C = 195`. The moment bounds are `2 ∑_k (μ₁₀² + μ₀₀ μ₂₀)` and
`2 ∑_k (μ₀₁² + μ₀₀ μ₀₂)` in the moments `μ_ab = ∑ |c| k^a l^b` of the three tables `supTable k`,
`cos β` times the sum of the first modes and the later tables. The moments of the later tables
are at most the bounds `oddNormSum` of their shapes. For twelve of the fifteen shapes these are
bounds of the (4.66) certificate, already rounded to three digits in the table
`eigenNodeBound`. The three shapes with two derivatives in `θ` are new: the kernel adds their
weighted sums here. The moments of the first modes come from the three integer norms of the
rows of column 0. The rest is arithmetic with decimals: the fifteen moments are at most the
entries of the table `supMoment`, and the two sums of their products are `600.44` and `194.01`.

## Main results

All for one example, the November eigenfunction.

* `supNorm_radial`, `supNorm_polar`, `supNorm_swirl`, `supDelta_radial`, `supDelta_polar`,
  `supDelta_swirl`: the kernel sums of the three shapes `(array, 0, 2)`.
* `moment_laterVelocityTrig_november_le`, `moment_laterVelocityTrig_le_nodeBound`: the moments
  of the later tables from the numbers of a shape.
* `supMoment`, `moments_supTable_november`: decimal bounds of the fifteen moments of the three
  tables of the cover.
* `sqSumβBound_supTable_le`, `sqSumθBound_supTable_le`: `A = 605` and `C = 195`.

## Relations

Uses `supTable_moments_le`, `moment_laterVelocityTrig_le_of_rows`,
`moment_columnModes_le_of_rows` (`EigenResidual.SupTables`), the checked sums
`eigenNormBounds_check`, `eigenDeltaBounds_check` (`EigenResidual.Norms`, `Deltas`),
`eigenNode_later` (`EigenResidual.NodeVars`), `eigenA0_normSums`, `eigenB0_normSums`
(`EigenResidual.FirstNorms`), the arrays of `EigenResidual.EigenArrays`, and the staged
`PDE.Analysis.TrigPoly2.sqSumβBound_le_of_moment_le`, `sqSumθBound_le_of_moment_le`.
`EigenResidual.SupBound` uses the two bounds. Level 8 has the same step for its even fields
(`Profile/FiniteRank/EvenSup/MomentChecks.lean`).

## What stays open

Nothing here. Three pairs of values are in play. The exact sums of the stored rows give
`598.8` and `193.6` (an evaluation of the Lean sums outside the kernel, not a theorem). The
decimals of `supMoment` give `600.44` and `194.01`; the three-digit bounds of the (4.66)
certificate cost the difference. The theorems state `605` and `195`. The six literals of the
kernel sums are the values of that evaluation, the four long ones rounded up to 40 bits; the
stage `norms` of the generator does not write them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.EigenResidual

open PDE.Analysis PDE.Analysis.TrigPoly2 CAS.Numerics CAS.Analysis Finset
open NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.Exact.Residual

/-! ### The shapes with two derivatives in `θ` -/

/-- The weighted sum of the absolute data slots of the radial rows with the weights of the
shape `(radial, 0, 2)`, added by the kernel. -/
theorem supNorm_radial :
    oddNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr .radial 0 2 ≤
      626591583803 * 2 ^ 688 := by
  cega

/-- The weighted sum of the absolute data slots of the polar rows with the weights of the shape
`(polar, 0, 2)`, added by the kernel. -/
theorem supNorm_polar :
    oddNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr .polar 0 2 ≤
      940895501120 * 2 ^ 686 := by
  cega

/-- The weighted sum of the absolute data slots of the swirl rows with the weights of the shape
`(swirl, 0, 2)`, added by the kernel. -/
theorem supNorm_swirl :
    oddNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr .swirl 0 2 ≤
      3906666171483265004278432595472968200 := by
  cega

/-- The product of the sums of the weights of the shape `(radial, 0, 2)`. -/
theorem supDelta_radial : oddNormDelta 150 300 eigenAngNum .radial 0 2 ≤
    694648320000 * 2 ^ 590 := by
  cega

/-- The product of the sums of the weights of the shape `(polar, 0, 2)`. -/
theorem supDelta_polar : oddNormDelta 150 300 eigenAngNum .polar 0 2 ≤
    1041639963623 * 2 ^ 597 := by
  cega

/-- The product of the sums of the weights of the shape `(swirl, 0, 2)`. -/
theorem supDelta_swirl : oddNormDelta 150 300 eigenAngNum .swirl 0 2 ≤ 1363530000 := by
  cega

/-! ### The later tables -/

/-- **The moments of the later tables of the November eigenfunction from the numbers of a
shape.** For every component `k` and all orders `(a, b)`: if `Nk` is at least the weighted sum
of the data rows of the shape `(laterArray k, a, b)` and `Dk` at least the product of its sums
of weights, the moment of the later table `k` is at most `Nk` over `2^(120 + shift)` plus the
distance of the stored array from its rows times `Dk` over `2^shift`. -/
theorem moment_laterVelocityTrig_november_le (k : Fin 3) (a b : ℕ) {Nk Dk : ℕ}
    (hN : oddNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr (laterArray k)
      a b ≤ Nk)
    (hD : oddNormDelta 150 300 eigenAngNum (laterArray k) a b ≤ Dk) :
    (November.rawEigenfunction.laterVelocityTrig k).moment a b ≤
      (Nk : ℝ) / 2 ^ (120 + oddNormShift 150 (laterArray k)) +
        oddNormEta (1 / 2 ^ 120) (26 / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) (laterArray k) *
          (Dk : ℝ) / 2 ^ oddNormShift 150 (laterArray k) :=
  moment_laterVelocityTrig_le_of_rows November.rawEigenfunction rawEigenfunction_laterRadial
    rawEigenfunction_laterPolar rawEigenfunction_swirl eigenAngNum_spec eigenRad eigenPol
    eigenSw eigenPr (by positivity) (by positivity) (by positivity) (by positivity)
    abs_eigenRadArray_sub_le abs_eigenPolArray_sub_le abs_eigenSwArray_sub_le k a b hN hD

/-- **The moments of the later tables at the shapes of the (4.66) certificate.** If the factor
`t < 29` of the node formula has the shape `(laterArray k, a, b)`, the moment of order `(a, b)`
of the later table `k` of the November eigenfunction is at most the decimal bound
`eigenNodeBound (laterVar t)` of the size of its node variable. -/
theorem moment_laterVelocityTrig_le_nodeBound (k : Fin 3) (a b : ℕ) {t : ℕ} (ht : t < 29)
    (hshape : eigenNormShape t = (laterArray k, a, b)) :
    (November.rawEigenfunction.laterVelocityTrig k).moment a b ≤
      (eigenNodeBound (laterVar t) : ℝ) := by
  have hN : oddNormNumerator 150 300 eigenAngNum eigenRad eigenPol eigenSw eigenPr
      (eigenNormShape t).1 (eigenNormShape t).2.1 (eigenNormShape t).2.2 ≤ eigenNormBound t :=
    eigenNormBounds_check ⟨t, ht⟩
  have hD : oddNormDelta 150 300 eigenAngNum (eigenNormShape t).1 (eigenNormShape t).2.1
      (eigenNormShape t).2.2 ≤ eigenDeltaBound t := eigenDeltaBounds_check ⟨t, ht⟩
  rw [hshape] at hN hD
  have h := moment_laterVelocityTrig_november_le k a b hN hD
  have e : (eigenNormBound t : ℝ) / 2 ^ (120 + oddNormShift 150 (laterArray k)) +
      oddNormEta (1 / 2 ^ 120) (26 / 2 ^ 120) (1 / 2 ^ 120) (1 / 2 ^ 120) (laterArray k) *
        (eigenDeltaBound t : ℝ) / 2 ^ oddNormShift 150 (laterArray k) =
      eigenν t + eigenνΔRows t := by
    unfold eigenν eigenνΔRows eigenνΔ eigenNormShift eigenNormEta
    rw [hshape]
  rw [e] at h
  have h0 : 0 ≤ eigenν t * (2 / 2 ^ 62 + 1 / 2 ^ 124) + eigenνΔRows t + 1 / 2 ^ 153 := by
    have h1 := eigenν_nonneg t
    have h2 : 0 ≤ eigenνΔRows t := eigenνΔ_nonneg (by positivity) (by positivity)
      (by positivity) (by positivity) t
    positivity
  linarith [(eigenNode_later ht).2]

/-! ### The fifteen moments -/

/-- Decimal bounds of the moments of the table `k < 3` of the cover (radial, polar, swirl), for
`j < 5`: the orders `(0, 0)`, `(1, 0)`, `(2, 0)`, `(0, 1)`, `(0, 2)`. Each entry is the sum of
the decimal bounds of the first modes and of the later table that enter it. -/
def supMoment (k j : ℕ) : ℚ :=
  List.getD
    [35042 / 10 ^ 5, 912609 / 10 ^ 5, 40278566 / 10 ^ 5, 578142 / 10 ^ 5, 14590142 / 10 ^ 5,
     137465 / 10 ^ 6, 5548365 / 10 ^ 6, 327319265 / 10 ^ 6, 2216465 / 10 ^ 6,
     54776465 / 10 ^ 6, 231 / 10 ^ 5, 5871 / 10 ^ 5, 303511 / 10 ^ 5, 654 / 10 ^ 4,
     294 / 10 ^ 2] (5 * k + j) 0

-- The bounds of the three new shapes are natural numbers over `2^720`, an exponent above 256,
-- the default limit up to which `norm_num` evaluates a power.
set_option exponentiation.threshold 2000 in
/-- **The moments of the three tables of the cover of the November eigenfunction.** For the
radial, the polar and the swirl table `supTable k`, the moments of the orders `(0, 0)`,
`(1, 0)`, `(2, 0)`, `(0, 1)`, `(0, 2)` are at most the entries `supMoment k 0` to
`supMoment k 4`. -/
theorem moments_supTable_november (k : Fin 3) :
    (supTable November.rawEigenfunction k).moment 0 0 ≤ (supMoment k 0 : ℝ) ∧
      (supTable November.rawEigenfunction k).moment 1 0 ≤ (supMoment k 1 : ℝ) ∧
      (supTable November.rawEigenfunction k).moment 2 0 ≤ (supMoment k 2 : ℝ) ∧
      (supTable November.rawEigenfunction k).moment 0 1 ≤ (supMoment k 3 : ℝ) ∧
      (supTable November.rawEigenfunction k).moment 0 2 ≤ (supMoment k 4 : ℝ) := by
  have e0 : (fun m : ℕ ↦ (2 * m + 1) ^ 0) = fun _ ↦ 1 := funext fun m ↦ pow_zero _
  have e1 : (fun m : ℕ ↦ (2 * m + 1) ^ 1) = fun m ↦ 2 * m + 1 := funext fun m ↦ pow_one _
  -- the later tables at the twelve shapes of the (4.66) certificate
  have v := fun (k : Fin 3) (a b t : ℕ) (ht : t < 29)
      (hs : eigenNormShape t = (laterArray k, a, b)) ↦
    moment_laterVelocityTrig_le_nodeBound k a b ht hs
  fin_cases k
  · -- the radial table
    obtain ⟨n0, n1, n2⟩ := eigenA0_normSums
    rw [← e0] at n0
    rw [← e1] at n1
    have f : ∀ (i b : ℕ) {K : ℕ}, firstNormSum 300 eigenA0 (fun m ↦ (2 * m + 1) ^ i) ≤ K →
        (firstModes November.rawEigenfunction 0).moment i b ≤
          (K : ℝ) / 2 ^ 120 + 1 / 2 ^ 120 * ((300 * (2 * 300) ^ i : ℕ) : ℝ) :=
      fun i b K hK ↦ by
        rw [firstModes_zero]
        exact moment_columnModes_le_of_rows 0 (Nat.le_succ 300)
          November.rawEigenfunction.radial (by norm_num) eigenA0 (by positivity)
          (abs_rawEigenfunction_radial_zero_sub_firstData_le (by norm_num)) i b hK
    obtain ⟨h0, h1, h2, h3, h4⟩ := supTable_moments_le November.rawEigenfunction 0
      (F0 := 142 / 10 ^ 5) (F1 := 2567 / 10 ^ 5) (F2 := 8839 / 10 ^ 4)
      (V00 := 349 / 10 ^ 3) (V10 := 875 / 10 ^ 2) (V20 := 384) (V01 := 578 / 10 ^ 2)
      (V02 := 1459 / 10)
      (fun b ↦ (f 0 b n0).trans (by norm_num)) ((f 1 0 n1).trans (by norm_num))
      ((f 2 0 n2).trans (by norm_num))
      ((v 0 0 0 0 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 0 1 0 1 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 0 2 0 2 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 0 0 1 3 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((moment_laterVelocityTrig_november_le 0 0 2 supNorm_radial supDelta_radial).trans
        (by norm_num [oddNormShift, oddNormEta, laterArray]))
    exact ⟨h0.trans (by norm_num [supMoment]), h1.trans (by norm_num [supMoment]),
      h2.trans (by norm_num [supMoment]), h3.trans (by norm_num [supMoment]),
      h4.trans (by norm_num [supMoment])⟩
  · -- the polar table
    obtain ⟨n0, n1, n2⟩ := eigenB0_normSums
    rw [← e0] at n0
    rw [← e1] at n1
    have f : ∀ (i b : ℕ) {K : ℕ},
        firstNormSum (300 + 1) eigenB0 (fun m ↦ (2 * m + 1) ^ i) ≤ K →
        (firstModes November.rawEigenfunction 1).moment i b ≤ (K : ℝ) / 2 ^ 120 +
          152 / 2 ^ 120 * (((300 + 1) * (2 * (300 + 1)) ^ i : ℕ) : ℝ) :=
      fun i b K hK ↦ by
        rw [firstModes_one]
        exact moment_columnModes_le_of_rows 1 (le_refl (300 + 1))
          November.rawEigenfunction.overwrittenPolar (by norm_num) eigenB0 (by positivity)
          (abs_rawEigenfunction_overwrittenPolar_zero_sub_firstData_le (by norm_num)) i b hK
    obtain ⟨h0, h1, h2, h3, h4⟩ := supTable_moments_le November.rawEigenfunction 1
      (F0 := 6465 / 10 ^ 6) (F1 := 2209 / 10 ^ 4) (F2 := 1136 / 10 ^ 2)
      (V00 := 131 / 10 ^ 3) (V10 := 519 / 10 ^ 2) (V20 := 305) (V01 := 221 / 10 ^ 2)
      (V02 := 5477 / 10 ^ 2)
      (fun b ↦ (f 0 b n0).trans (by norm_num)) ((f 1 0 n1).trans (by norm_num))
      ((f 2 0 n2).trans (by norm_num))
      ((v 1 0 0 8 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 1 1 0 9 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 1 2 0 10 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 1 0 1 11 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((moment_laterVelocityTrig_november_le 1 0 2 supNorm_polar supDelta_polar).trans
        (by norm_num [oddNormShift, oddNormEta, laterArray]))
    exact ⟨h0.trans (by norm_num [supMoment]), h1.trans (by norm_num [supMoment]),
      h2.trans (by norm_num [supMoment]), h3.trans (by norm_num [supMoment]),
      h4.trans (by norm_num [supMoment])⟩
  · -- the swirl table
    have f : ∀ i b, (firstModes November.rawEigenfunction 2).moment i b ≤ 0 := fun i b ↦
      (moment_firstModes_two November.rawEigenfunction i b).le
    obtain ⟨h0, h1, h2, h3, h4⟩ := supTable_moments_le November.rawEigenfunction 2
      (V00 := 231 / 10 ^ 5) (V10 := 564 / 10 ^ 4) (V20 := 292 / 10 ^ 2) (V01 := 654 / 10 ^ 4)
      (V02 := 294 / 10 ^ 2) (f 0) (f 1 0) (f 2 0)
      ((v 2 0 0 15 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 2 1 0 16 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 2 2 0 17 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((v 2 0 1 18 (by norm_num) rfl).trans (by norm_num [eigenNodeBound, laterVar]))
      ((moment_laterVelocityTrig_november_le 2 0 2 supNorm_swirl supDelta_swirl).trans
        (by norm_num [oddNormShift, oddNormEta, laterArray]))
    exact ⟨h0.trans (by norm_num [supMoment]), h1.trans (by norm_num [supMoment]),
      h2.trans (by norm_num [supMoment]), h3.trans (by norm_num [supMoment]),
      h4.trans (by norm_num [supMoment])⟩

/-! ### The two bounds of second derivatives -/

/-- **The bound of the second derivative in `β`**: PDEAtlas's `sqSumβBound` of the three tables
of the cover of the November eigenfunction is at most `605`. With the decimals of `supMoment`
the sum is `600.44`. -/
theorem sqSumβBound_supTable_le :
    sqSumβBound (supTable November.rawEigenfunction) ≤ 605 :=
  (sqSumβBound_le_of_moment_le (m₀ := fun k : Fin 3 ↦ (supMoment k 0 : ℝ))
    (m₁ := fun k : Fin 3 ↦ (supMoment k 1 : ℝ)) (m₂ := fun k : Fin 3 ↦ (supMoment k 2 : ℝ))
    (fun k ↦ (moments_supTable_november k).1) (fun k ↦ (moments_supTable_november k).2.1)
    (fun k ↦ (moments_supTable_november k).2.2.1)).trans
    (by norm_num [Fin.sum_univ_three, supMoment])

/-- **The bound of the second derivative in `θ`**: PDEAtlas's `sqSumθBound` of the three tables
of the cover of the November eigenfunction is at most `195`. With the decimals of `supMoment`
the sum is `194.01`. -/
theorem sqSumθBound_supTable_le :
    sqSumθBound (supTable November.rawEigenfunction) ≤ 195 :=
  (sqSumθBound_le_of_moment_le (m₀ := fun k : Fin 3 ↦ (supMoment k 0 : ℝ))
    (m₁ := fun k : Fin 3 ↦ (supMoment k 3 : ℝ)) (m₂ := fun k : Fin 3 ↦ (supMoment k 4 : ℝ))
    (fun k ↦ (moments_supTable_november k).1) (fun k ↦ (moments_supTable_november k).2.2.2.1)
    (fun k ↦ (moments_supTable_november k).2.2.2.2)).trans
    (by norm_num [Fin.sum_univ_three, supMoment])

end NavierStokes.Nonuniqueness.Exact.EigenResidual
