/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.Count
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumT0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumT1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumT2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumG0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumG1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumG2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumP0
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumP1
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumP2
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumCol
public import NavierStokes.Nonuniqueness.ExactCert.Capture.Odd.SumQ
public import NavierStokes.Nonuniqueness.ExactCert.BallNorms.Odd.All
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Sums
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Limbs
public import NavierStokes.Nonuniqueness.Exact.Ball.Capture.Envelope
public import NavierStokes.Nonuniqueness.Exact.Ball.Pairing.RateClass
public import Upstream.PDEAtlas.Analysis.Matrix.SignedTests

/-!
# The two sums of (4.76) for the odd sector

## Motivation

The display (4.76) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43) bounds `ε₃` and `ε₄` by
`2.8·10⁻⁷`. By `gram_errors_le_of_sums` this needs, for the odd sector, the Gram test and the
residual test of the `25` stored eigenvectors against the matrices `A`, `B` of (6.6). Do the two
sums hold for the November data?

## The idea

The matrix `A` is the pairing matrix with the signs of the raw modes, and the pairing matrix lies
within three rank-one terms of the integer centre of `Rows.lean`: the entry error of the pairing
certificate with the remainder constants of the rate classes. On the centre the two tests are
exact integer computations: the products of the centre with the eigenvectors (`SumT*`), their Gram
matrix (`SumG*`) and the residual with the energies of the narrow table (`SumP*`) (for `e_z` its
closed form with `20` digits of `π`). The envelope adds products of three weighted sums of the
absolute values of each eigenvector (`SumCol`). The kernel checks the two resulting inequalities
between natural numbers (`SumQ`), and `Tables.gram_sum_le`, `Tables.residue_sum_le` turn them into
the two sums.

## Main results

All for one example, the odd sector and the November data, with no hypothesis.

* `abs_oddPairing_sub_le_class`: the entry error of the pairings with the constants of the rate
  classes, as products of frame scales.
* `oddCenter_limbRow`: the exact product of the centre with a column, in two limbs.
* `oddSumT_eq`, `oddSumG0_eq`: the exact products and Gram entries of the centre.
* `oddSum_tables`: the hypotheses of the two tests.
* `oddSumEnergy_mem`: the diagonal of `B` between two integers over `200 * 2 ^ 202`.
* `oddGramSum_le`: the first sum, at most `(28·10⁻⁸)²`.
* `oddResidueSum_le`: the second sum, at most `(2799·10⁻¹⁰)²`.
* `oddMatrixQ`, `oddStoredVector`: the matrix `A` and the stored eigenvectors on the coordinates
  `Fin 1260` (definitions), with `oddMatrixQ_isSymm` and `oddEnergy_pos`: `A` is symmetric and the
  diagonal of `B` is positive.

## Relations

`Tables`, `Tables.gram_sum_le`, `Tables.residue_sum_le` (`Exact/Ball/Capture/Sums.lean`);
`abs_sub_center_le_of_class` (`Capture/Envelope.lean`); `signedSlot_limbRow`, `natAbs_limbs_le`
(`Capture/Limbs.lean`); `Sector.Certificate.mem_of_class` (`Pairing/RateClass.lean`);
`oddCenter_entry`, `oddCenter_gamma` (`Center.lean`); `oddSignedCoeff_eq`, `oddEigenvalue_eq`,
`oddMatrixQ_eq_signed` (`K6.lean`); `oddEnergyDiag_mem_narrow`
(`ExactCert/BallNorms/Odd/All.lean`), `oddEnergyDiag_zero`, `Real.pi_gt_d20`, `Real.pi_lt_d20`;
`dotProduct_signed_mulVec`, `sq_vecMul_signed_sub`
(`Upstream/PDEAtlas/Analysis/Matrix/SignedTests.lean`). `abs_oddPairing_sub_le_class` is the error
of `abs_oddMatrixQ_sub_le_class` (`Exact/Ball/PairingTable.lean`) for the pairing without the
signs, with the weight bound `2⁶⁵`. Level 8 bounds its `ε₃` and `ε₄` for the March data through
the norm of the error matrix (`oddCapture_eps3`, `oddCapture_eps4`), which gives larger numbers
than (4.76) prints. `ExactCert/Capture/Final.lean` concludes (4.76) from the sums of both sectors.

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
theorem abs_oddPairing_sub_le_class (a b : Fin 1260) :
    |oddPairing a b - oddRho a * oddRho b * ((oddModes.entry oddTileLit a b : ℝ) / 2 ^ 35)| ≤
      oddRho a * oddRho b * (3072 * (311 / 2 ^ 48) * ((oddNodeMag a : ℝ) / 2 ^ 48) *
          ((oddNodeMag b : ℝ) / 2 ^ 48) +
        1 / 2 ^ rateExponent (oddRateClass a) (oddRateClass b) * ((oddAmp a : ℝ) / 2 ^ 20) *
          ((oddAmp b : ℝ) / 2 ^ 20) +
        ((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 *
          ((oddNodeMag a : ℝ) / 2 ^ 48 + (oddNodeMag b : ℝ) / 2 ^ 48) +
        (((2 ^ 65 : ℝ) / 2 ^ 48 + 3072 * (311 / 2 ^ 48)) / 2 ^ 48 / 2 ^ 48 + 1 / 2 ^ 36)) := by
  have cert : oddModes.Certificate compensation.angular gNode oddTileLit (2 ^ 65) :=
    Sector.Certificate.of_tiles (𝒮 := oddModes) oddTile_cert
      fun n hn ↦ (oddTileWeight_le ⟨n, hn⟩).trans oddWeight_le
  have h := cert.mem_of_class oddModes_valid budgets_compensation_rate4
    budgets_compensation_rate6 budgets_compensation_rate8 budgets_compensation_rate10
    budgets_compensation (fun a ↦ oddRateClass a) oddRate_le_class a b
  rw [oddModes.value_eq_rho, oddModes_valid.errorAt_eq_rho] at h
  have ea : ∀ c : Fin 1260, ((oddModes.amp c : ℚ) : ℝ) = (oddAmp c : ℝ) / 2 ^ 20 := fun c ↦ by
    change ((oddQAmp c : ℚ) : ℝ) = _
    rw [oddQAmp, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have hw : (((2 ^ 65 : ℕ) : ℝ)) = 2 ^ 65 := by norm_num
  rw [ea a, ea b, hw] at h
  exact h

/-- All `50` limb rows are the exact packed products. -/
theorem oddSumT_check (r : Fin 50) :
    slot (107 * 1260) r.val oddSumTLit = oddSumTRow r.val := by
  rcases Nat.lt_or_ge r.val 17 with h0 | h0
  · exact oddSumT_check_0 r (Nat.zero_le _) h0
  rcases Nat.lt_or_ge r.val 33 with h1 | h1
  · exact oddSumT_check_1 r h0 h1
  exact oddSumT_check_2 r h1 r.isLt

/-- **The exact product of the centre with a column, in two limbs**: for a column `z` of integers
with `|z l| ≤ 2 ^ 98`, slot `k` of the high limb row times `2 ^ 49` plus slot `k` of the low limb
row is `∑ l, c_kl · z l`, for the integer centre `c` of `Rows.lean`. This is `signedSlot_limbRow`
with the guards of the centre rows; the stored eigenvectors and the new vector of `Next.lean` are
its two uses. -/
theorem oddCenter_limbRow {z : ℕ → ℤ} (hz : ∀ l < 1260, (z l).natAbs ≤ 2 ^ (2 * 49))
    (k : Fin 1260) :
    signedSlot 107 k (limbRow 107 1260 49 1 oddCenterRows.getNat z) * 2 ^ 49 +
        signedSlot 107 k (limbRow 107 1260 49 0 oddCenterRows.getNat z) =
      ∑ l : Fin 1260, signedSlot 107 k (oddCenterRows.getNat l) * z l := by
  rw [signedSlot_limbRow (w := 107) (N := 1260) (BA := slotBias 46) (L := 49)
    (Arow := oddCenterRows.getNat) (z := z) k.isLt
    (fun l hl ↦ lt_of_signedGuardCheck (oddCenterRows_guard ⟨l, hl⟩))
    (fun l hl k' hk' ↦ natAbs_signedSlot_le_of_signedGuardCheck (by norm_num)
      (oddCenterRows_guard ⟨l, hl⟩) hk')
    hz (by simp only [slotBias_eq]; norm_num), Finset.sum_range]
  exact sum_congr rfl fun l _ ↦ mul_comm _ _

/-- The scaled numerators of the eigenvectors are at most `2 ^ 98` in absolute value. -/
theorem oddSumCt_natAbs_le (l : Fin 1260) (j : Fin 25) :
    (oddSumCt l j).natAbs ≤ 2 ^ (2 * 49) :=
  Nat.le_of_ble_eq_true (natAll_spec (oddSumCt_le l) j.isLt)

/-- **The exact products of the centre with the scaled eigenvectors**: `oddSumT k j` is
`∑ l, c_kl · Cnum l j · 2 ^ p_l` for the integer centre `c` of `Rows.lean`. -/
theorem oddSumT_eq (k : Fin 1260) (j : Fin 25) :
    oddSumT k j = ∑ l : Fin 1260,
      signedSlot 107 k (oddCenterRows.getNat l) * (oddSumCn l j * 2 ^ oddCapP l) := by
  have h0 := oddSumT_check ⟨2 * j.val, by omega⟩
  have h1 := oddSumT_check ⟨2 * j.val + 1, by omega⟩
  have e1 : (2 * j.val + 1) % 2 = 1 := by omega
  have e2 : (2 * j.val + 1) / 2 = j.val := by omega
  have e3 : 2 * j.val % 2 = 0 := by omega
  have e4 : 2 * j.val / 2 = j.val := by omega
  have key := oddCenter_limbRow (z := fun l ↦ oddSumCt l j.val)
    (fun l hl ↦ oddSumCt_natAbs_le ⟨l, hl⟩ j) k
  unfold oddSumT
  rw [h0, h1]
  unfold oddSumTRow
  rw [e1, e2, e3, e4]
  have hc : ((2 ^ 49 : ℕ) : ℤ) = 2 ^ 49 := by norm_num
  rw [hc, key]
  rfl

/-- All `25` Gram rows are the exact packed products. -/
theorem oddSumG_check (i : Fin 25) : oddSumGRows i.val = packedMatMulRow 267
    (fun (i : Fin 25) (k : Fin 1260) ↦ oddSumCt k i)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) i := by
  rcases Nat.lt_or_ge i.val 1 with h0 | h0
  · exact oddSumG_check_00 i (Nat.zero_le _) h0
  rcases Nat.lt_or_ge i.val 2 with h1 | h1
  · exact oddSumG_check_01 i h0 h1
  rcases Nat.lt_or_ge i.val 3 with h2 | h2
  · exact oddSumG_check_02 i h1 h2
  rcases Nat.lt_or_ge i.val 4 with h3 | h3
  · exact oddSumG_check_03 i h2 h3
  rcases Nat.lt_or_ge i.val 5 with h4 | h4
  · exact oddSumG_check_04 i h3 h4
  rcases Nat.lt_or_ge i.val 6 with h5 | h5
  · exact oddSumG_check_05 i h4 h5
  rcases Nat.lt_or_ge i.val 7 with h6 | h6
  · exact oddSumG_check_06 i h5 h6
  rcases Nat.lt_or_ge i.val 8 with h7 | h7
  · exact oddSumG_check_07 i h6 h7
  rcases Nat.lt_or_ge i.val 9 with h8 | h8
  · exact oddSumG_check_08 i h7 h8
  rcases Nat.lt_or_ge i.val 10 with h9 | h9
  · exact oddSumG_check_09 i h8 h9
  rcases Nat.lt_or_ge i.val 11 with h10 | h10
  · exact oddSumG_check_10 i h9 h10
  rcases Nat.lt_or_ge i.val 12 with h11 | h11
  · exact oddSumG_check_11 i h10 h11
  rcases Nat.lt_or_ge i.val 13 with h12 | h12
  · exact oddSumG_check_12 i h11 h12
  rcases Nat.lt_or_ge i.val 14 with h13 | h13
  · exact oddSumG_check_13 i h12 h13
  rcases Nat.lt_or_ge i.val 15 with h14 | h14
  · exact oddSumG_check_14 i h13 h14
  rcases Nat.lt_or_ge i.val 16 with h15 | h15
  · exact oddSumG_check_15 i h14 h15
  rcases Nat.lt_or_ge i.val 17 with h16 | h16
  · exact oddSumG_check_16 i h15 h16
  rcases Nat.lt_or_ge i.val 18 with h17 | h17
  · exact oddSumG_check_17 i h16 h17
  rcases Nat.lt_or_ge i.val 19 with h18 | h18
  · exact oddSumG_check_18 i h17 h18
  rcases Nat.lt_or_ge i.val 20 with h19 | h19
  · exact oddSumG_check_19 i h18 h19
  rcases Nat.lt_or_ge i.val 21 with h20 | h20
  · exact oddSumG_check_20 i h19 h20
  rcases Nat.lt_or_ge i.val 22 with h21 | h21
  · exact oddSumG_check_21 i h20 h21
  rcases Nat.lt_or_ge i.val 23 with h22 | h22
  · exact oddSumG_check_22 i h21 h22
  rcases Nat.lt_or_ge i.val 24 with h23 | h23
  · exact oddSumG_check_23 i h22 h23
  exact oddSumG_check_24 i h23 i.isLt

set_option exponentiation.threshold 4096 in
/-- **The Gram entries of the centre on the scaled eigenvectors**:
`oddSumG0 i j = ∑ k, Cnum k i · 2 ^ p_k · oddSumT k j`. -/
theorem oddSumG0_eq (i j : Fin 25) :
    oddSumG0 i j = ∑ k : Fin 1260, oddSumCn k i * 2 ^ oddCapP k * oddSumT k j :=
  signedSlot_eq_gram_of_rows (fun (k : Fin 1260) (i : Fin 25) ↦ oddSumCt k i)
    (fun (k : Fin 1260) (j : Fin 25) ↦ oddSumT k j) oddSumCt_natAbs_le
    (fun k j ↦ natAbs_limbs_le 107 49 k _ _) (w := 267) (by norm_num) oddSumG_check i j

/-- The numerators of the stored eigenvalues, as natural numbers. -/
theorem oddSumLam_eq (j : Fin 25) : ((oddSumLam j : ℕ) : ℤ) = oddK6Lam j := by
  have h : 0 ≤ signedSlot 61 j.val oddValLit := (oddK6Lam_pos j).le
  unfold oddSumLam oddK6Lam
  exact Int.toNat_of_nonneg h

/-- **The entries of the odd pairing matrix within three rank-one terms of the integer
centre**: the envelope of `abs_sub_center_le_of_class` for the November `Q`, the centre of
`Rows.lean` and level 8's tables of the modes. -/
theorem oddSum_entry (a b : Fin 1260) :
    |oddPairing a b - ((2 ^ oddCapP a : ℕ) : ℝ) *
        ((signedSlot 107 a (oddCenterRows.getNat b) : ℤ) : ℝ) * ((2 ^ oddCapP b : ℕ) : ℝ) /
      2 ^ (40 + 2 * 0)| ≤
      ((955393 : ℕ) : ℝ) / 2 ^ 48 * ((oddSumW1 a : ℝ) / 2 ^ 110) *
        ((oddSumW1 b : ℝ) / 2 ^ 110) +
      ((2 : ℕ) : ℝ) * ((oddSumW2 a : ℝ) / 2 ^ 113) * ((oddSumW2 b : ℝ) / 2 ^ 113) +
      1 / 2 ^ 40 * (((2 ^ oddCapP a : ℕ) : ℝ) / 2 ^ 0) *
        (((2 ^ oddCapP b : ℕ) : ℝ) / 2 ^ 0) :=
  abs_sub_center_le_of_class (ρ := oddRho) (σ := oddCapSigma)
    (E := fun a b ↦ oddModes.entry oddTileLit a b) (R := oddCapR) (Mg := oddNodeMag)
    (Am := oddAmp) (cls := oddRateClass) (Γ := 1 / 2 ^ 41 + (slotBias 46 : ℝ) / 2 ^ 40)
    (cI := fun k l ↦ signedSlot 107 k (oddCenterRows.getNat l)) (p := oddCapP)
    oddRho_nonneg abs_oddPairing_sub_le_class (fun _ ↦ rfl) oddCapRho_rel
    (fun a b ↦ by
      have h := oddCenter_entry a b
      rwa [ite_self, add_zero] at h)
    oddCenter_gamma (by norm_num [slotBias_eq]) (fun _ ↦ rfl) (fun _ ↦ rfl) a b

/-- The signed stored odd eigenvectors are the numerators over `2 ^ 98`. -/
theorem oddSum_coeff (k : Fin 1260) (j : Fin 25) :
    oddSignedCoeff k j = (oddSumCn k j : ℝ) / 2 ^ 98 := by
  rw [oddSignedCoeff_eq, one_mul, oddSumCn, extendMatrix_of_lt]

/-- The stored odd eigenvalues are the natural numerators over `2 ^ 54`. -/
theorem oddSum_eigenvalue (j : Fin 25) :
    oddEigenTable.eigenvalue j = (oddSumLam j : ℝ) / 2 ^ 54 := by
  rw [oddEigenvalue_eq, ← oddSumLam_eq, Int.cast_natCast]

/-- The numerators of the stored odd eigenvalues are positive. -/
theorem oddSumLam_pos (j : Fin 25) : 0 < oddSumLam j := by
  have h := oddK6Lam_pos j
  rw [← oddSumLam_eq] at h
  exact_mod_cast h

/-- The first weighted sums of the columns, as sums over the modes. -/
theorem oddSumIM_eq (j : Fin 25) :
    oddSumIM j = ∑ a : Fin 1260, (oddSumCn a j).natAbs * oddSumW1 a := by
  rw [oddSumIM_check j, absColumnSum_eq]

/-- The second weighted sums of the columns, as sums over the modes. -/
theorem oddSumIA_eq (j : Fin 25) :
    oddSumIA j = ∑ a : Fin 1260, (oddSumCn a j).natAbs * oddSumW2 a := by
  rw [oddSumIA_check j, absColumnSum_eq]

/-- The third weighted sums of the columns, as sums over the modes. -/
theorem oddSumIL_eq (j : Fin 25) :
    oddSumIL j = ∑ a : Fin 1260, (oddSumCn a j).natAbs * 2 ^ oddCapP a := by
  rw [oddSumIL_check j, absColumnSum_eq]

/-- **The tables of the odd sector satisfy the hypotheses of the two tests**: the pairing matrix
of the November `Q` with the integer centre of `Rows.lean` and the envelope of
`abs_sub_center_le_of_class`, the signed stored eigenvectors and eigenvalues, the exact products
and the three weighted column sums. -/
theorem oddSum_tables : Tables 1260 25 oddPairing (fun k j ↦ oddSignedCoeff k j)
    oddEigenTable.eigenvalue 40 0 98 110 113 54 48 40 955393 2
    (fun k l ↦ signedSlot 107 k (oddCenterRows.getNat l)) oddCapP oddSumW1 oddSumW2
    oddSumCn oddSumT oddSumLam oddSumIM oddSumIA oddSumIL :=
  ⟨⟨oddSum_entry, oddSum_coeff, oddSumT_eq, oddSumIM_eq, oddSumIA_eq, oddSumIL_eq⟩,
    oddSum_eigenvalue, oddSumLam_pos⟩

/-- The pairing matrix of the odd modes is symmetric. -/
theorem oddPairing_comm (a b : Fin 1260) : oddPairing a b = oddPairing b a :=
  Sector.Certificate.integral_comm oddModes compensation a b

/-- The matrix `A` of (6.6) of the odd sector on the coordinates `Fin 1260`. The index type of
`oddEigenTable.matrixQ QBall` is `Fin oddSpectralData.N`, which is `Fin 1260` only after
unfolding; a statement with vectors on `Fin 1260` that is to be rewritten needs this type. -/
def oddMatrixQ : Matrix (Fin 1260) (Fin 1260) ℝ := oddEigenTable.matrixQ QBall

/-- The stored eigenvector `j` of the odd sector, as a vector on `Fin 1260`. -/
def oddStoredVector (j : Fin 25) (i : Fin 1260) : ℝ := oddEigenTable.coeff i j

/-- The matrix `A` of (6.6) of the odd sector is symmetric, because the pairing matrix is. -/
theorem oddMatrixQ_isSymm : oddMatrixQ.IsSymm := by
  unfold oddMatrixQ
  rw [oddMatrixQ_eq_signed]
  exact Matrix.IsSymm.ext fun i j ↦ by
    simp only [Matrix.of_apply]
    rw [oddPairing_comm j i]
    ring

/-- The energies of the odd modes, the diagonal of `B`, are positive. -/
theorem oddEnergy_pos (k : Fin 1260) : 0 < oddEnergy k :=
  oddEigenTable.energyDiag_pos (by norm_num [eta2]) k

/-- **The first sum of (4.76) for the odd sector**: for the matrix `A` of (6.6), the stored
eigenvectors `C` and the stored eigenvalues `λ̄` of the November data,
`∑ᵢⱼ ((Cᵀ A C) i j - δᵢⱼ λ̄ᵢ)² / (λ̄ᵢ λ̄ⱼ) ≤ (28·10⁻⁸)²`. This is the hypothesis of
`gram_errors_le_of_sums` for `ε₃` in this sector. The proof is `Tables.gram_sum_le` with the kernel
check `oddSumQ_check`; the signs of the raw modes go into the eigenvectors. -/
theorem oddGramSum_le :
    ∑ i, ∑ j, (((fun k ↦ oddEigenTable.coeff k i) ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ
        fun k ↦ oddEigenTable.coeff k j) - if i = j then oddEigenTable.eigenvalue i else 0) ^ 2 /
      (oddEigenTable.eigenvalue i * oddEigenTable.eigenvalue j) ≤ (28 / 10 ^ 8 : ℝ) ^ 2 := by
  have h := oddSum_tables.gram_sum_le (G0 := oddSumG0) oddSumG0_eq (a := 228) (b := 0)
    (c := 42) (d := 228) (Z := 464) (s := 16) (εn := 28) (εd := 10 ^ 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (oddSumQ_check 0)
  have e : ∀ i j : Fin 25, ((fun k ↦ oddEigenTable.coeff k i) ⬝ᵥ oddEigenTable.matrixQ QBall *ᵥ
      fun k ↦ oddEigenTable.coeff k j) =
      ∑ k, ∑ l, oddSignedCoeff k i * oddPairing k l * oddSignedCoeff l j := fun i j ↦ by
    rw [oddMatrixQ_eq_signed]
    exact dotProduct_signed_mulVec oddPairing (fun k j ↦ oddEigenTable.coeff k j)
      (fun p ↦ oddEigenTable.sign p) i j
  simp only [e]
  refine h.trans (le_of_eq ?_)
  norm_num

/-- **The energies of the odd modes between the two integer bounds**: the diagonal of the
matrix `B` of (6.6) lies between `oddSumElO k` and `oddSumEhI k` over `200 * 2 ^ 202`. For `e_z` the
energy is `η₂ · 4π · 32³ / 3` and the bounds come from `20` digits of `π`; for the other modes
they come from the narrow table of the squared norms. -/
theorem oddSumEnergy_mem (k : Fin 1260) :
    (oddSumElO k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤ oddEnergy k ∧
      oddEnergy k ≤ (oddSumEhI k : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
  have he : eta2 = 1 / 200 := by norm_num [eta2]
  rcases eq_or_ne k 0 with rfl | hk
  · have h1 := Real.pi_gt_d20
    have h2 := Real.pi_lt_d20
    have e0 : oddEnergy 0 = 1 / 200 * (4 * Real.pi * 32 ^ 3 / 3) := by
      rw [oddEnergy, oddEnergyDiag_zero, he]
    have hlo : ((oddSumEz0 : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) ≤
        1 / 200 * (4 * 3.14159265358979323846 * 32 ^ 3 / 3) := by
      norm_num [oddSumEz0]
    have hhi : 1 / 200 * (4 * 3.14159265358979323847 * 32 ^ 3 / 3) ≤
        ((oddSumEz1 : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := by
      norm_num [oddSumEz1]
    rw [e0]
    exact ⟨hlo.trans (by gcongr), le_trans (by gcongr) hhi⟩
  · have hb : Nat.beq k.val 0 = false := by
      rw [← Bool.not_eq_true, Nat.beq_eq]
      exact fun h ↦ hk (Fin.ext h)
    obtain ⟨hlo, hhi⟩ := oddEnergyDiag_mem_narrow hk
    have key : ∀ n lo : ℕ, (((n : ℝ) / 2 ^ 64 / 32) ^ 2 + eta2) * ((lo : ℝ) / 2 ^ 64) =
        (((n ^ 2 * 200 + 2 ^ 138) * lo : ℕ) : ℝ) / ((200 * 2 ^ 202 : ℕ) : ℝ) := fun n lo ↦ by
      rw [he]
      exact energy_bound_eq n lo
    rw [key] at hlo
    rw [← Nat.cast_add_one, key] at hhi
    unfold oddSumElO oddSumEhI
    rw [hb, Bool.cond_false, Bool.cond_false]
    exact ⟨hlo, hhi⟩

/-- All `25` column sums of the residual test are the stored ones. -/
theorem oddSumP_check (j : Fin 25) :
    oddSumSP j.val = residueColumn 1260 300 oddSumResEntry oddSumElO j.val := by
  rcases Nat.lt_or_ge j.val 1 with h0 | h0
  · exact oddSumP_check_00 j (Nat.zero_le _) h0
  rcases Nat.lt_or_ge j.val 2 with h1 | h1
  · exact oddSumP_check_01 j h0 h1
  rcases Nat.lt_or_ge j.val 3 with h2 | h2
  · exact oddSumP_check_02 j h1 h2
  rcases Nat.lt_or_ge j.val 4 with h3 | h3
  · exact oddSumP_check_03 j h2 h3
  rcases Nat.lt_or_ge j.val 5 with h4 | h4
  · exact oddSumP_check_04 j h3 h4
  rcases Nat.lt_or_ge j.val 6 with h5 | h5
  · exact oddSumP_check_05 j h4 h5
  rcases Nat.lt_or_ge j.val 7 with h6 | h6
  · exact oddSumP_check_06 j h5 h6
  rcases Nat.lt_or_ge j.val 8 with h7 | h7
  · exact oddSumP_check_07 j h6 h7
  rcases Nat.lt_or_ge j.val 9 with h8 | h8
  · exact oddSumP_check_08 j h7 h8
  rcases Nat.lt_or_ge j.val 10 with h9 | h9
  · exact oddSumP_check_09 j h8 h9
  rcases Nat.lt_or_ge j.val 11 with h10 | h10
  · exact oddSumP_check_10 j h9 h10
  rcases Nat.lt_or_ge j.val 12 with h11 | h11
  · exact oddSumP_check_11 j h10 h11
  rcases Nat.lt_or_ge j.val 13 with h12 | h12
  · exact oddSumP_check_12 j h11 h12
  rcases Nat.lt_or_ge j.val 14 with h13 | h13
  · exact oddSumP_check_13 j h12 h13
  rcases Nat.lt_or_ge j.val 15 with h14 | h14
  · exact oddSumP_check_14 j h13 h14
  rcases Nat.lt_or_ge j.val 16 with h15 | h15
  · exact oddSumP_check_15 j h14 h15
  rcases Nat.lt_or_ge j.val 17 with h16 | h16
  · exact oddSumP_check_16 j h15 h16
  rcases Nat.lt_or_ge j.val 18 with h17 | h17
  · exact oddSumP_check_17 j h16 h17
  rcases Nat.lt_or_ge j.val 19 with h18 | h18
  · exact oddSumP_check_18 j h17 h18
  rcases Nat.lt_or_ge j.val 20 with h19 | h19
  · exact oddSumP_check_19 j h18 h19
  rcases Nat.lt_or_ge j.val 21 with h20 | h20
  · exact oddSumP_check_20 j h19 h20
  rcases Nat.lt_or_ge j.val 22 with h21 | h21
  · exact oddSumP_check_21 j h20 h21
  rcases Nat.lt_or_ge j.val 23 with h22 | h22
  · exact oddSumP_check_22 j h21 h22
  rcases Nat.lt_or_ge j.val 24 with h23 | h23
  · exact oddSumP_check_23 j h22 h23
  exact oddSumP_check_24 j h23 j.isLt

/-- **The second sum of (4.76) for the odd sector**: for the matrices `A`, `B` of (6.6), the
stored eigenvectors `C` and the stored eigenvalues `λ̄` of the November data,
`∑ⱼ (∑ₖ ((A C) k j - λ̄ⱼ B k k C k j)² / B k k) / λ̄ⱼ² ≤ (2799·10⁻¹⁰)²`. The statement has the row
vector `Cⱼᵀ A`, which is the column `(A C)ⱼ` because `A` is symmetric. This is the hypothesis of
`gram_errors_le_of_sums` for `ε₄` in this sector, with `ρ = 2799·10⁻¹⁰`. The proof is
`Tables.residue_sum_le` with the kernel checks `oddSumP_check` and `oddSumR_check`; the pairing
matrix is symmetric and the signs of the raw modes go into the eigenvectors. -/
theorem oddResidueSum_le :
    ∑ j, (∑ k, (((fun p ↦ oddEigenTable.coeff p j) ᵥ* oddEigenTable.matrixQ QBall) k -
        oddEigenTable.eigenvalue j * (oddEigenTable.energyDiag eta2 k *
          oddEigenTable.coeff k j)) ^ 2 / oddEigenTable.energyDiag eta2 k) /
      oddEigenTable.eigenvalue j ^ 2 ≤ (2799 / 10 ^ 10 : ℝ) ^ 2 := by
  have h := oddSum_tables.residue_sum_le (e := oddEnergy) (ElO := oddSumElO) (EhI := oddSumEhI)
    (dE := 200 * 2 ^ 202) (by norm_num) (fun k ↦ oddSumElO_pos k) (fun k ↦ (oddSumEnergy_mem k).1)
    (fun k ↦ (oddSumEnergy_mem k).2) (x := 174) (a := 0) (b := 42) (c := 228)
    (Y := 300) (s := 16) (ρn := 2799) (ρd := 10 ^ 10) (SP := oddSumSP) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun j ↦ (oddSumP_check j).ge) (oddSumR_check 0)
  have e : ∀ (j : Fin 25) (k : Fin 1260),
      (((fun p ↦ oddEigenTable.coeff p j) ᵥ* oddEigenTable.matrixQ QBall) k -
        oddEigenTable.eigenvalue j * (oddEigenTable.energyDiag eta2 k *
          oddEigenTable.coeff k j)) ^ 2 =
      ((∑ l, oddPairing k l * oddSignedCoeff l j) -
        oddEigenTable.eigenvalue j * (oddEnergy k * oddSignedCoeff k j)) ^ 2 := fun j k ↦ by
    rw [oddMatrixQ_eq_signed]
    exact sq_vecMul_signed_sub oddPairing oddPairing_comm (fun k j ↦ oddEigenTable.coeff k j)
      (fun p ↦ oddEigenTable.sign p) oddSign_sq _ _ k j
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) (h.trans (le_of_eq ?_))
  · refine congrArg (· / oddEigenTable.eigenvalue j ^ 2) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [e j k]
    rfl
  · norm_num

end NavierStokes.Nonuniqueness.Exact.November
