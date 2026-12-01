/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.Count
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumT0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumT1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumT2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumG0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumG1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumG2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumP0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumP1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumP2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumCol
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Even.SumQ
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Even.All
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Sums
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Limbs
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Envelope
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RateClass
public import Upstream.PDEAtlas.Analysis.Matrix.SignedTests

/-!
# The two sums of (4.76) for the even sector

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. By `gram_errors_le_of_sums` this needs, for the even sector, the Gram test and the
residual test of the `18` stored eigenvectors against the matrices `A`, `B` of (6.6). Do the two
sums hold for the November data?

## The idea

The matrix `A` is the pairing matrix with the signs of the raw modes, and the pairing matrix lies
within three rank-one terms of the integer centre of `Rows.lean`: the entry error of the pairing
certificate with the remainder constants of the rate classes. On the centre the two tests are
exact integer computations: the products of the centre with the eigenvectors (`SumT*`), their Gram
matrix (`SumG*`) and the residual with the energies of the narrow table (`SumP*`). The envelope
adds products of three weighted sums of the absolute values of each eigenvector (`SumCol`). The
kernel checks the two resulting inequalities between natural numbers (`SumQ`), and
`Tables.gram_sum_le`, `Tables.residue_sum_le` turn them into the two sums.

## Main results

All for one example, the even sector and the November data, with no hypothesis.

* `abs_evenPairing_sub_le_class`: the entry error of the pairings with the constants of the rate
  classes, as products of frame scales.
* `evenCenter_limbRow`: the exact product of the centre with a column, in two limbs.
* `evenSumT_eq`, `evenSumG0_eq`: the exact products and Gram entries of the centre.
* `evenSum_tables`: the hypotheses of the two tests.
* `evenSumEnergy_mem`: the diagonal of `B` between two integers over `200 * 2 ^ 202`.
* `evenGramSum_le`: the first sum, at most `(28·10⁻⁸)²`.
* `evenResidueSum_le`: the second sum, at most `(2799·10⁻¹⁰)²`.
* `evenMatrixQ`, `evenStoredVector`: the matrix `A` and the stored eigenvectors on the coordinates
  `Fin 1257` (definitions), with `evenMatrixQ_isSymm` and `evenEnergy_pos`: `A` is symmetric and
  the diagonal of `B` is positive.

## Relations

`Tables`, `Tables.gram_sum_le`, `Tables.residue_sum_le` (`Exact/Ball/Capture/Sums.lean`);
`abs_sub_center_le_of_class` (`Capture/Envelope.lean`); `signedSlot_limbRow`, `natAbs_limbs_le`
(`Capture/Limbs.lean`); `Sector.Certificate.mem_of_class` (`Pairing/RateClass.lean`);
`evenCenter_entry`, `evenCenter_gamma` (`Center.lean`); `evenSignedCoeff_eq`, `evenEigenvalue_eq`,
`evenMatrixQ_eq_signed` (`K6.lean`); `evenEnergyDiag_mem_narrow`
(`ExactCert/BallNorms/Even/All.lean`); `dotProduct_signed_mulVec`, `sq_vecMul_signed_sub`
(`Upstream/PDEAtlas/Analysis/Matrix/SignedTests.lean`). `abs_evenPairing_sub_le_class` is the
error of `abs_evenMatrixQ_sub_le_class` (`Exact/Ball/PairingTable.lean`) for the pairing without
the signs, with the weight bound `2⁶⁵`. Level 8 bounds its `ε₃` and `ε₄` for the March data
through the norm of the error matrix (`evenCapture_eps3`, `evenCapture_eps4`), which gives larger
numbers than (4.76) prints. `ExactCert/Capture/Final.lean` concludes (4.76) from the sums of both
sectors.

## What stays open

Nothing here. (4.76) itself is about the settings, which exist because (4.70) and (4.72) hold:
they are `November.compensation_nonneg` and `compensation_le`
(`ExactCert/Compensation/Instance.lean`). Written by `Computation/Exact/generate-ball-capture.py`;
do not edit.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness Matrix PDE.Analysis.Matrix Finset
open NavierStokes.Nonuniqueness.Ball
open NavierStokes.Nonuniqueness.Exact.Ball NavierStokes.Nonuniqueness.Exact.Ball.Capture
open NavierStokes.Nonuniqueness.Exact.Ball.Pairing MeasureTheory PDE.Fluid.Stokes.Ball
open scoped RealInnerProductSpace

/-- The certified pairings as products of frame scales, with the node weight error
`311 / 2 ^ 48`, the weight bound `2 ^ 65` and the remainder constants of the rate classes of the
two modes: the entry error of `abs_sub_center_le_of_class` for the November `Q`. -/
theorem abs_evenPairing_sub_le_class (a b : Fin 1257) :
    |evenPairing a b - evenRho a * evenRho b * ((evenModes.entry evenTileLit a b : ℝ) / 2 ^ 35)| ≤
      evenRho a * evenRho b * (3072 * (311 / 2 ^ 48) * ((evenNodeMag a : ℝ) / 2 ^ 48) *
          ((evenNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ rateExponent (evenRateClass a) (evenRateClass b) * ((evenAmp a : ℝ) / 2 ^ 20) *
          ((evenAmp b : ℝ) / 2 ^ 20) +
        ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 *
          ((evenNodeMag a : ℝ) / 2 ^ 48 + (evenNodeMag b : ℝ) / 2 ^ 48) +
        (((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have cert : evenModes.Certificate compensation.angular gNode evenTileLit (2 ^ 65) :=
    Sector.Certificate.of_tiles (𝒮 := evenModes) evenTile_cert
      fun n hn ↦ (evenTileWeight_le ⟨n, hn⟩).trans evenWeight_le
  have h := cert.mem_of_class evenModes_valid budgets_compensation_rate4
    budgets_compensation_rate6 budgets_compensation_rate8 budgets_compensation_rate10
    budgets_compensation (fun a ↦ evenRateClass a) evenRate_le_class a b
  rw [evenModes.value_eq_rho, evenModes_valid.errorAt_eq_rho] at h
  have ea : ∀ c : Fin 1257, ((evenModes.amp c : ℚ) : ℝ) = (evenAmp c : ℝ) / 2 ^ 20 := fun c ↦ by
    change ((evenQAmp c : ℚ) : ℝ) = _
    rw [evenQAmp, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have hw : (((2 ^ 65 : ℕ) : ℝ)) = 2 ^ 65 := by norm_num
  rw [ea a, ea b, hw] at h
  exact h

/-- All `36` limb rows are the exact packed products. -/
theorem evenSumT_check (r : Fin 36) :
    slot (104 * 1257) r.val evenSumTLit = evenSumTRow r.val := by
  rcases Nat.lt_or_ge r.val 12 with h0 | h0
  · exact evenSumT_check_0 r (Nat.zero_le _) h0
  rcases Nat.lt_or_ge r.val 24 with h1 | h1
  · exact evenSumT_check_1 r h0 h1
  exact evenSumT_check_2 r h1 r.isLt

/-- **The exact product of the centre with a column, in two limbs**: for a column `z` of integers
with `|z l| ≤ 2 ^ 100`, slot `k` of the high limb row times `2 ^ 50` plus slot `k` of the low limb
row is `∑ l, c_kl · z l`, for the integer centre `c` of `Rows.lean`. This is `signedSlot_limbRow`
with the guards of the centre rows; the stored eigenvectors and the new vector of `Next.lean` are
its two uses. -/
theorem evenCenter_limbRow {z : ℕ → ℤ} (hz : ∀ l < 1257, (z l).natAbs ≤ 2 ^ (2 * 50))
    (k : Fin 1257) :
    signedSlot 104 k (limbRow 104 1257 50 1 evenCenterRows.getNat z) * 2 ^ 50 +
        signedSlot 104 k (limbRow 104 1257 50 0 evenCenterRows.getNat z) =
      ∑ l : Fin 1257, signedSlot 104 k (evenCenterRows.getNat l) * z l := by
  rw [signedSlot_limbRow (w := 104) (N := 1257) (BA := slotBias 43) (L := 50)
    (Arow := evenCenterRows.getNat) (z := z) k.isLt
    (fun l hl ↦ lt_of_signedGuardCheck (evenCenterRows_guard ⟨l, hl⟩))
    (fun l hl k' hk' ↦ natAbs_signedSlot_le_of_signedGuardCheck (by norm_num)
      (evenCenterRows_guard ⟨l, hl⟩) hk')
    hz (by simp only [slotBias_eq]; norm_num), Finset.sum_range]
  exact sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The scaled numerators of the eigenvectors are at most `2 ^ 100` in absolute value. -/
theorem evenSumCt_natAbs_le (l : Fin 1257) (j : Fin 18) :
    (evenSumCt l j).natAbs ≤ 2 ^ (2 * 50) :=
  Nat.le_of_ble_eq_true (natAll_spec (evenSumCt_le l) j.isLt)

/-- **The exact products of the centre with the scaled eigenvectors**: `evenSumT k j` is
`∑ l, c_kl · Cnum l j · 2 ^ p_l` for the integer centre `c` of `Rows.lean`. -/
theorem evenSumT_eq (k : Fin 1257) (j : Fin 18) :
    evenSumT k j = ∑ l : Fin 1257,
      signedSlot 104 k (evenCenterRows.getNat l) * (evenSumCn l j * 2 ^ evenCapP l) := by
  have h0 := evenSumT_check ⟨2 * j.val, by omega⟩
  have h1 := evenSumT_check ⟨2 * j.val + 1, by omega⟩
  have e1 : (2 * j.val + 1) % 2 = 1 := by omega
  have e2 : (2 * j.val + 1) / 2 = j.val := by omega
  have e3 : 2 * j.val % 2 = 0 := by omega
  have e4 : 2 * j.val / 2 = j.val := by omega
  have key := evenCenter_limbRow (z := fun l ↦ evenSumCt l j.val)
    (fun l hl ↦ evenSumCt_natAbs_le ⟨l, hl⟩ j) k
  unfold evenSumT
  rw [h0, h1]
  unfold evenSumTRow
  rw [e1, e2, e3, e4]
  have hc : ((2 ^ 50 : ℕ) : ℤ) = 2 ^ 50 := by norm_num
  rw [hc, key]
  rfl

/-- All `18` Gram rows are the exact packed products. -/
theorem evenSumG_check (i : Fin 18) : evenSumGRows i.val = packedMatMulRow 267
    (fun (i : Fin 18) (k : Fin 1257) ↦ evenSumCt k i)
    (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) i := by
  rcases Nat.lt_or_ge i.val 1 with h0 | h0
  · exact evenSumG_check_00 i (Nat.zero_le _) h0
  rcases Nat.lt_or_ge i.val 2 with h1 | h1
  · exact evenSumG_check_01 i h0 h1
  rcases Nat.lt_or_ge i.val 3 with h2 | h2
  · exact evenSumG_check_02 i h1 h2
  rcases Nat.lt_or_ge i.val 4 with h3 | h3
  · exact evenSumG_check_03 i h2 h3
  rcases Nat.lt_or_ge i.val 5 with h4 | h4
  · exact evenSumG_check_04 i h3 h4
  rcases Nat.lt_or_ge i.val 6 with h5 | h5
  · exact evenSumG_check_05 i h4 h5
  rcases Nat.lt_or_ge i.val 7 with h6 | h6
  · exact evenSumG_check_06 i h5 h6
  rcases Nat.lt_or_ge i.val 8 with h7 | h7
  · exact evenSumG_check_07 i h6 h7
  rcases Nat.lt_or_ge i.val 9 with h8 | h8
  · exact evenSumG_check_08 i h7 h8
  rcases Nat.lt_or_ge i.val 10 with h9 | h9
  · exact evenSumG_check_09 i h8 h9
  rcases Nat.lt_or_ge i.val 11 with h10 | h10
  · exact evenSumG_check_10 i h9 h10
  rcases Nat.lt_or_ge i.val 12 with h11 | h11
  · exact evenSumG_check_11 i h10 h11
  rcases Nat.lt_or_ge i.val 13 with h12 | h12
  · exact evenSumG_check_12 i h11 h12
  rcases Nat.lt_or_ge i.val 14 with h13 | h13
  · exact evenSumG_check_13 i h12 h13
  rcases Nat.lt_or_ge i.val 15 with h14 | h14
  · exact evenSumG_check_14 i h13 h14
  rcases Nat.lt_or_ge i.val 16 with h15 | h15
  · exact evenSumG_check_15 i h14 h15
  rcases Nat.lt_or_ge i.val 17 with h16 | h16
  · exact evenSumG_check_16 i h15 h16
  exact evenSumG_check_17 i h16 i.isLt

set_option exponentiation.threshold 4096 in
/-- **The Gram entries of the centre on the scaled eigenvectors**:
`evenSumG0 i j = ∑ k, Cnum k i · 2 ^ p_k · evenSumT k j`. -/
theorem evenSumG0_eq (i j : Fin 18) :
    evenSumG0 i j = ∑ k : Fin 1257, evenSumCn k i * 2 ^ evenCapP k * evenSumT k j :=
  signedSlot_eq_gram_of_rows (fun (k : Fin 1257) (i : Fin 18) ↦ evenSumCt k i)
    (fun (k : Fin 1257) (j : Fin 18) ↦ evenSumT k j) evenSumCt_natAbs_le
    (fun k j ↦ natAbs_limbs_le 104 50 k _ _) (w := 267) (by norm_num) evenSumG_check i j

/-- The numerators of the stored eigenvalues, as natural numbers. -/
theorem evenSumLam_eq (j : Fin 18) : ((evenSumLam j : ℕ) : ℤ) = evenK6Lam j := by
  have h : 0 ≤ signedSlot 59 j.val evenValLit := (evenK6Lam_pos j).le
  unfold evenSumLam evenK6Lam
  exact Int.toNat_of_nonneg h

/-- **The entries of the even pairing matrix within three rank-one terms of the integer
centre**: the envelope of `abs_sub_center_le_of_class` for the November `Q`, the centre of
`Rows.lean` and level 8's tables of the modes. -/
theorem evenSum_entry (a b : Fin 1257) :
    |evenPairing a b - ((2 ^ evenCapP a : ℕ) : ℝ) *
        ((signedSlot 104 a (evenCenterRows.getNat b) : ℤ) : ℝ) * ((2 ^ evenCapP b : ℕ) : ℝ) /
      2 ^ (40 + 2 * 3)| ≤
      ((955393 : ℕ) : ℝ) / 2 ^ 48 * ((evenSumW1 a : ℝ) / 2 ^ 110) *
        ((evenSumW1 b : ℝ) / 2 ^ 110) +
      ((2 : ℕ) : ℝ) * ((evenSumW2 a : ℝ) / 2 ^ 113) * ((evenSumW2 b : ℝ) / 2 ^ 113) +
      1 / 2 ^ 40 * (((2 ^ evenCapP a : ℕ) : ℝ) / 2 ^ 3) *
        (((2 ^ evenCapP b : ℕ) : ℝ) / 2 ^ 3) :=
  abs_sub_center_le_of_class (ρ := evenRho) (σ := evenCapSigma)
    (E := fun a b ↦ evenModes.entry evenTileLit a b) (R := evenCapR) (Mg := evenNodeMag)
    (Am := evenAmp) (cls := evenRateClass) (Γ := 1 / 2 ^ 41 + (slotBias 43 : ℝ) / 2 ^ 40)
    (cI := fun k l ↦ signedSlot 104 k (evenCenterRows.getNat l)) (p := evenCapP)
    evenRho_nonneg abs_evenPairing_sub_le_class (fun _ ↦ rfl) evenCapRho_rel
    (fun a b ↦ by
      have h := evenCenter_entry a b
      rwa [ite_self, add_zero] at h)
    evenCenter_gamma (by norm_num [slotBias_eq]) (fun _ ↦ rfl) (fun _ ↦ rfl) a b

/-- The signed stored even eigenvectors are the numerators over `2 ^ 97`. -/
theorem evenSum_coeff (k : Fin 1257) (j : Fin 18) :
    evenSignedCoeff k j = (evenSumCn k j : ℝ) / 2 ^ 97 := by
  rw [evenSignedCoeff_eq, one_mul, evenSumCn, extendMatrix_of_lt]

/-- The stored even eigenvalues are the natural numerators over `2 ^ 54`. -/
theorem evenSum_eigenvalue (j : Fin 18) :
    evenEigenTable.eigenvalue j = (evenSumLam j : ℝ) / 2 ^ 54 := by
  rw [evenEigenvalue_eq, ← evenSumLam_eq, Int.cast_natCast]

/-- The numerators of the stored even eigenvalues are positive. -/
theorem evenSumLam_pos (j : Fin 18) : 0 < evenSumLam j := by
  have h := evenK6Lam_pos j
  rw [← evenSumLam_eq] at h
  exact_mod_cast h

/-- The first weighted sums of the columns, as sums over the modes. -/
theorem evenSumIM_eq (j : Fin 18) :
    evenSumIM j = ∑ a : Fin 1257, (evenSumCn a j).natAbs * evenSumW1 a := by
  rw [evenSumIM_check j, absColumnSum_eq]

/-- The second weighted sums of the columns, as sums over the modes. -/
theorem evenSumIA_eq (j : Fin 18) :
    evenSumIA j = ∑ a : Fin 1257, (evenSumCn a j).natAbs * evenSumW2 a := by
  rw [evenSumIA_check j, absColumnSum_eq]

/-- The third weighted sums of the columns, as sums over the modes. -/
theorem evenSumIL_eq (j : Fin 18) :
    evenSumIL j = ∑ a : Fin 1257, (evenSumCn a j).natAbs * 2 ^ evenCapP a := by
  rw [evenSumIL_check j, absColumnSum_eq]

/-- **The tables of the even sector satisfy the hypotheses of the two tests**: the pairing matrix
of the November `Q` with the integer centre of `Rows.lean` and the envelope of
`abs_sub_center_le_of_class`, the signed stored eigenvectors and eigenvalues, the exact products
and the three weighted column sums. -/
theorem evenSum_tables : Tables 1257 18 evenPairing (fun k j ↦ evenSignedCoeff k j)
    evenEigenTable.eigenvalue 40 3 97 110 113 54 48 40 955393 2
    (fun k l ↦ signedSlot 104 k (evenCenterRows.getNat l)) evenCapP evenSumW1 evenSumW2
    evenSumCn evenSumT evenSumLam evenSumIM evenSumIA evenSumIL :=
  ⟨⟨evenSum_entry, evenSum_coeff, evenSumT_eq, evenSumIM_eq, evenSumIA_eq, evenSumIL_eq⟩,
    evenSum_eigenvalue, evenSumLam_pos⟩

/-- The pairing matrix of the even modes is symmetric. -/
theorem evenPairing_comm (a b : Fin 1257) : evenPairing a b = evenPairing b a :=
  Sector.Certificate.integral_comm evenModes compensation a b

/-- The matrix `A` of (6.6) of the even sector on the coordinates `Fin 1257`. The index type of
`evenEigenTable.matrixQ QBall` is `Fin evenSpectralData.N`, which is `Fin 1257` only after
unfolding; a statement with vectors on `Fin 1257` that is to be rewritten needs this type. -/
def evenMatrixQ : Matrix (Fin 1257) (Fin 1257) ℝ := evenEigenTable.matrixQ QBall

/-- The stored eigenvector `j` of the even sector, as a vector on `Fin 1257`. -/
def evenStoredVector (j : Fin 18) (i : Fin 1257) : ℝ := evenEigenTable.coeff i j

/-- The matrix `A` of (6.6) of the even sector is symmetric, because the pairing matrix is. -/
theorem evenMatrixQ_isSymm : evenMatrixQ.IsSymm := by
  unfold evenMatrixQ
  rw [evenMatrixQ_eq_signed]
  exact Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    rw [evenPairing_comm j i]
    ring

/-- The energies of the even modes, the diagonal of `B`, are positive. -/
theorem evenEnergy_pos (k : Fin 1257) : 0 < evenEnergy k :=
  evenEigenTable.energyDiag_pos (by norm_num [eta2]) k

/-- **The first sum of (4.76) for the even sector**: for the matrix `A` of (6.6), the stored
eigenvectors `C` and the stored eigenvalues `λ̄` of the November data,
`∑ᵢⱼ ((Cᵀ A C) i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ (28·10⁻⁸)²`. This is the hypothesis of
`gram_errors_le_of_sums` for `ε₃` in this sector. The proof is `Tables.gram_sum_le` with the kernel
check `evenSumQ_check`; the signs of the raw modes go into the eigenvectors. -/
theorem evenGramSum_le :
    ∑ i, ∑ j, (((fun k ↦ evenEigenTable.coeff k i) ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ
        fun k ↦ evenEigenTable.coeff k j) - if i = j then evenEigenTable.eigenvalue i else 0) ^ 2 /
      (evenEigenTable.eigenvalue i * evenEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2 := by
  have h := evenSum_tables.gram_sum_le (G0 := evenSumG0) evenSumG0_eq (a := 222) (b := 0)
    (c := 42) (d := 222) (Z := 462) (s := 16) (εn := 28) (εd := 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (evenSumQ_check 0)
  have e : ∀ i j : Fin 18, ((fun k ↦ evenEigenTable.coeff k i) ⬝ᵥ evenEigenTable.matrixQ QBall *ᵥ
      fun k ↦ evenEigenTable.coeff k j) =
      ∑ k, ∑ l, evenSignedCoeff k i * evenPairing k l * evenSignedCoeff l j := fun i j ↦ by
    rw [evenMatrixQ_eq_signed]
    exact dotProduct_signed_mulVec evenPairing (fun k j ↦ evenEigenTable.coeff k j)
      (fun p ↦ evenEigenTable.sign p) i j
  simp only [e]
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **The energies of the even modes between the two integer bounds**: the diagonal of the
matrix `B` of (6.6) lies between `evenSumElO k` and `evenSumEhI k` over `200 * 2 ^ 202`, by the
narrow table of the squared norms. -/
theorem evenSumEnergy_mem (k : Fin 1257) :
    (evenSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤ evenEnergy k ∧
      evenEnergy k ≤ (evenSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := evenEnergyDiag_mem_narrow k
  have he : eta2 = 1 / 200 := by norm_num [eta2]
  have key : ∀ n lo : ℕ, (((n : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) * ((lo : ℝ) / 2 ^ 64) =
      (((n ^ 2 * 200 + 2 ^ 138) * lo : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := fun n lo ↦ by
    rw [he]
    exact energy_bound_eq n lo
  rw [key] at hlo
  rw [← Nat.cast_add_one, key] at hhi
  exact ⟨hlo, hhi⟩

/-- All `18` column sums of the residual test are the stored ones. -/
theorem evenSumP_check (j : Fin 18) :
    evenSumSP j.val = residueColumn 1257 300 evenSumResEntry evenSumElO j.val := by
  rcases Nat.lt_or_ge j.val 1 with h0 | h0
  · exact evenSumP_check_00 j (Nat.zero_le _) h0
  rcases Nat.lt_or_ge j.val 2 with h1 | h1
  · exact evenSumP_check_01 j h0 h1
  rcases Nat.lt_or_ge j.val 3 with h2 | h2
  · exact evenSumP_check_02 j h1 h2
  rcases Nat.lt_or_ge j.val 4 with h3 | h3
  · exact evenSumP_check_03 j h2 h3
  rcases Nat.lt_or_ge j.val 5 with h4 | h4
  · exact evenSumP_check_04 j h3 h4
  rcases Nat.lt_or_ge j.val 6 with h5 | h5
  · exact evenSumP_check_05 j h4 h5
  rcases Nat.lt_or_ge j.val 7 with h6 | h6
  · exact evenSumP_check_06 j h5 h6
  rcases Nat.lt_or_ge j.val 8 with h7 | h7
  · exact evenSumP_check_07 j h6 h7
  rcases Nat.lt_or_ge j.val 9 with h8 | h8
  · exact evenSumP_check_08 j h7 h8
  rcases Nat.lt_or_ge j.val 10 with h9 | h9
  · exact evenSumP_check_09 j h8 h9
  rcases Nat.lt_or_ge j.val 11 with h10 | h10
  · exact evenSumP_check_10 j h9 h10
  rcases Nat.lt_or_ge j.val 12 with h11 | h11
  · exact evenSumP_check_11 j h10 h11
  rcases Nat.lt_or_ge j.val 13 with h12 | h12
  · exact evenSumP_check_12 j h11 h12
  rcases Nat.lt_or_ge j.val 14 with h13 | h13
  · exact evenSumP_check_13 j h12 h13
  rcases Nat.lt_or_ge j.val 15 with h14 | h14
  · exact evenSumP_check_14 j h13 h14
  rcases Nat.lt_or_ge j.val 16 with h15 | h15
  · exact evenSumP_check_15 j h14 h15
  rcases Nat.lt_or_ge j.val 17 with h16 | h16
  · exact evenSumP_check_16 j h15 h16
  exact evenSumP_check_17 j h16 j.isLt

/-- **The second sum of (4.76) for the even sector**: for the matrices `A`, `B` of (6.6), the
stored eigenvectors `C` and the stored eigenvalues `λ̄` of the November data,
`∑ⱼ (∑ₖ ((A C) k j - λ̄ⱼ B k k C k j)² / B k k) / λ̄ⱼ² ≤ (2799·10⁻¹⁰)²`. The statement has the row
vector `Cⱼᵀ A`, which is the column `(A C)ⱼ` because `A` is symmetric. This is the hypothesis of
`gram_errors_le_of_sums` for `ε₄` in this sector, with `ρ = 2799·10⁻¹⁰`. The proof is
`Tables.residue_sum_le` with the kernel checks `evenSumP_check` and `evenSumR_check`; the pairing
matrix is symmetric and the signs of the raw modes go into the eigenvectors. -/
theorem evenResidueSum_le :
    ∑ j, (∑ k, (((fun p ↦ evenEigenTable.coeff p j) ᵥ* evenEigenTable.matrixQ QBall) k -
        evenEigenTable.eigenvalue j * (evenEigenTable.energyDiag eta2 k *
          evenEigenTable.coeff k j)) ^ 2 / evenEigenTable.energyDiag eta2 k) /
      evenEigenTable.eigenvalue j ^ 2 ≤ (2799 / 10 ^ 10 : ℝ) ^ 2 := by
  have h := evenSum_tables.residue_sum_le (e := evenEnergy) (ElO := evenSumElO) (EhI := evenSumEhI)
    (dE := 200 * 2 ^ 202) (by norm_num) (fun k ↦ evenSumElO_pos k) (fun k ↦ (evenSumEnergy_mem k).1)
    (fun k ↦ (evenSumEnergy_mem k).2) (x := 168) (a := 0) (b := 42) (c := 222)
    (Y := 300) (s := 16) (ρn := 2799) (ρd := 10 ^ 10) (SP := evenSumSP) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun j ↦ (evenSumP_check j).ge) (evenSumR_check 0)
  have e : ∀ (j : Fin 18) (k : Fin 1257),
      (((fun p ↦ evenEigenTable.coeff p j) ᵥ* evenEigenTable.matrixQ QBall) k -
        evenEigenTable.eigenvalue j * (evenEigenTable.energyDiag eta2 k *
          evenEigenTable.coeff k j)) ^ 2 =
      ((∑ l, evenPairing k l * evenSignedCoeff l j) -
        evenEigenTable.eigenvalue j * (evenEnergy k * evenSignedCoeff k j)) ^ 2 := fun j k ↦ by
    rw [evenMatrixQ_eq_signed]
    exact sq_vecMul_signed_sub evenPairing evenPairing_comm (fun k j ↦ evenEigenTable.coeff k j)
      (fun p ↦ evenEigenTable.sign p) evenSign_sq _ _ k j
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) (h.trans (le_of_eq ?_))
  · refine congrArg (· / evenEigenTable.eigenvalue j ^ 2) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [e j k]
    rfl
  · norm_num

end NavierStokes.Nonuniqueness.Exact.November
