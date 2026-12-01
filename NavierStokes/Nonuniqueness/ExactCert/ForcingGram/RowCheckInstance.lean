/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Transport.RowSizesPairing
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Instance
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.RowKernel
public import NavierStokes.Nonuniqueness.ExactCert.ForcingGram.MomentCheck

/-!
# A passed check of a forcing row of the November data, in the entries of the parts

## Motivation

The kernel tests every row of the Gram matrix of the 18 fields `F_j^U` of (4.83) of Hou, Wang
and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) with `forcingRowCheckAt a S`
(`ExactCert/ForcingGram/RowKernel.lean`). The soundness of a row
(`Exact/Transport/RowSound.lean`) is stated for integer entries: it needs the entries of the
moment form of the forcing rows within `2⁵⁶` of `2⁵⁶` times the stored slots, the trace against
column `0` below its stored slot, and every entry of a forcing row at most `2⁴⁵`. Does a passed
check give these three facts for the programs of the November data?

## The idea

Yes, by `forcingRowCheck_spec_of_sizes` (`Exact/Transport/RowSizesPairing.lean`) and closed
arithmetic. The program of the even fields is level 8's with another mesh and another second
shift, so it is valid (`forcingKernel_valid`). The guards of the check bound the parts: `2⁵⁷` for
the even fields and `2⁵⁵` for the columns `l ≥ 1` of the eigenfunction. The words are slots of 64
bits, so `|ρa|, |ρb| ≤ 2⁶⁵` and `|cb| ≤ 2⁶³`. The stored moment row is level 8's moment row on
the grid `2⁻⁵⁰` in 2,417 slots, and the sum of its slots is at most `2⁵⁰` (two kernel facts of
`ExactCert/ForcingGram/MomentCheck.lean`). With parts of column `0` of at most `2⁷⁰` every bound
that a step needs is below `2¹⁵⁶`, in slots of 160 bits (the limit of a signed slot is `2¹⁵⁹`):
the largest is the bound of the sum of the two transports before it is rounded.

## Main results

All for the November data (one example).

* `forcingKernel_valid`: the program of the even fields on the mesh `1212` is valid.
* `forcingMoment_lt`, `forcingMoment_sum_le`: the stored moment row fits its slots, and the sum
  of its slots is at most `2⁵⁰`.
* `forcingGuard_le`, `eigenGuard_le`: the guard widths of the parts are at most `58` and `56`.
* `forcingRowCheckAt_spec`: from `forcingRowCheckAt a S = true`, for a valid program of the
  eigenfunction and packed parts `ε₀` of column `0` with entries at most `2^cF`, `cF ≤ 70`: the
  entries against the whole eigenfunction, the trace against column `0`, and the bound `2⁴⁵` of
  the forcing rows (the hypotheses `hent`, `htr` and the field `guard` of `ForcingRowParts` of
  `Exact/Transport/RowSound.lean`).

## Relations

`forcingRowCheck_spec_of_sizes`, `LaurentKernel.abs_cosPartVal_le_of_partGuards`,
`abs_sinW_le_pow`, `abs_cosW_le_pow` (`Exact/Transport/RowSizesPairing.lean`);
`forcingRowCheck_entries` (`Exact/Transport/RowCheckSpec.lean`); `LaurentKernel.parts_isPack`
(`Exact/Transport/RowSpec.lean`); `Interaction.kernel_valid`
(`ExactCert/Interaction/Instance.lean`); `forcingMomentLit_check`, `forcingMomentLit_sum_le`
(`ExactCert/ForcingGram/MomentCheck.lean`); the programs `forcingKernel`, `eigenKernel`,
`forcingFirst`, `forcingLayout` (`Exact/Transport/NovemberPrograms.lean`).

## What stays open

Two hypotheses of `forcingRowCheckAt_spec` are not proved here. Both are theorems elsewhere: the
validity of the program of the eigenfunction is `forcingEigenKernel_valid eigenRowsFit`
(`EigenBridge.lean`, `EigenSizes.lean`); the packed form of the parts of column `0` is
`forcingFirst_isPack` (`Exact/Transport/FirstBridge.lean`), and their entries are at most `2⁵⁵`
(`abs_forcingFirstVals_le_two_pow`, `EigenParts.lean`). Nothing here says that a row is checked:
the checks are the generated modules `ExactCert/ForcingGram/Rows*.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.Laurent
open NavierStokes.Nonuniqueness.Ball (abs_zShift_le_pow)

/-! ### The programs and the moment row -/

-- The data rows have `186 · 2700` bits, and comparing the two statements of `data_lt` evaluates
-- that power of two once.
set_option exponentiation.threshold 1000000 in
/-- **The program of the 18 even fields on the mesh `1212` is valid**, with the bounds of
`Exact.Interaction.kernel`: it has the same data rows and coefficient rows, and its second shift
`52` is below the slot width `160`. -/
theorem forcingKernel_valid : forcingKernel.Valid Interaction.dataBound (2 ^ 64) where
  hw₁ := Interaction.kernel_valid.hw₁
  hW := Interaction.kernel_valid.hW
  hr₁ := Interaction.kernel_valid.hr₁
  hr₂ := by decide
  data_lt := Interaction.kernel_valid.data_lt
  data_bound := Interaction.kernel_valid.data_bound
  stage_fit := Interaction.kernel_valid.stage_fit
  lam_lt := Interaction.kernel_valid.lam_lt
  lam_bound := Interaction.kernel_valid.lam_bound
  row_fit := Interaction.kernel_valid.row_fit

-- The moment row has `160 · 2417` bits, and the `change` evaluates that power of two once.
set_option exponentiation.threshold 1000000 in
/-- The stored moment row of the program of the pairing fits its `2 · 1209 - 1` slots of 160
bits. -/
theorem forcingMoment_lt :
    (eigenKernel forcingLamLit forcingMomentLit).moment <
      2 ^ ((eigenKernel forcingLamLit forcingMomentLit).Wp *
        (2 * (eigenKernel forcingLamLit forcingMomentLit).qp - 1)) := by
  change forcingMomentLit < 2 ^ (160 * (2 * 1209 - 1))
  rw [forcingMomentLit_check]
  exact packSlots_lt fun k _ ↦ (laurentMoment_le 50 1209 k).trans_lt (by norm_num)

/-- The sum of the stored moments of the program of the pairing is at most `2⁵⁰`. -/
theorem forcingMoment_sum_le :
    ∑ r ∈ range (2 * (eigenKernel forcingLamLit forcingMomentLit).qp - 1),
      (eigenKernel forcingLamLit forcingMomentLit).momentVal r ≤ 2 ^ 50 := by
  have h := forcingMomentLit_sum_le
  rw [natSum_eq_sum] at h
  exact h

/-- The guard widths of the cosine parts of the even fields are at most `58` bits. -/
theorem forcingGuard_le : ∀ v < 10, forcingGuard v ≤ 57 + 1 := by decide

/-- The guard widths of the cosine parts of the eigenfunction are at most `56` bits. -/
theorem eigenGuard_le : ∀ v < 10, eigenGuard v ≤ 55 + 1 := by decide

/-! ### A passed check -/

/-- **A passed check of the row of the node `a`, in the entries of the parts.** Let the program
of the eigenfunction be valid, and let the parts of column `0` at the node be packed rows of the
entries `ε₀` with `|ε₀ v i| ≤ 2^cF`, `cF ≤ 70`. If `forcingRowCheckAt a S = true`, then with the
words `ρa`, `ρb`, `cb` of the node, the parts `φ i` of the 18 even fields and the parts
`e = e₁ + ε₀` of the eigenfunction (`e₁` the parts of its columns `l ≥ 1`):

* every entry of the moment form of the forcing rows of the fields `i`, `i'` against `e` is
  within `2⁵⁶` of `2⁵⁶` times the signed slot `18 i + i'` of `S`;
* the sum of the diagonal entries against `ε₀` is at most `2⁵⁶` times the signed slot `324`;
* every entry of the forcing rows against `e` and against `ε₀` is at most `2⁴⁵` in absolute
  value. -/
theorem forcingRowCheckAt_spec {a S Dv Lv cF : ℕ} {ε₀ : ℕ → ℕ → ℤ}
    (hKv : (eigenKernel forcingLamLit forcingMomentLit).Valid Dv Lv)
    (hfirst : (forcingFirst a).IsPack 160 (2 * 300 + 1) ε₀)
    (hε₀ : ∀ v i, |ε₀ v i| ≤ 2 ^ cF) (hcF : cF ≤ 70) (h : forcingRowCheckAt a S = true) :
    (∀ i < 18, ∀ i' < 18,
      |forcingEntryVal (eigenKernel forcingLamLit forcingMomentLit)
          (pairXVal (2 * 300 + 1) 52 74
            (zShift 124 (sinW 1212 trigTableLiteral1212 a *
              (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
            (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
              cosW 1212 trigTableLiteral1212 a))
            (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i q)
            fun v q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q + ε₀ v q)
          (pairYVal (2 * 300 + 1) 52 74
            (zShift 124 (sinW 1212 trigTableLiteral1212 a *
              (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
            (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
              cosW 1212 trigTableLiteral1212 a))
            (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i' q)
            fun v q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q + ε₀ v q) -
        2 ^ 56 * signedSlot 128 (18 * i + i') S| ≤ 2 ^ 56) ∧
      ∑ i ∈ range 18, forcingEntryVal (eigenKernel forcingLamLit forcingMomentLit)
          (pairXVal (2 * 300 + 1) 52 74
            (zShift 124 (sinW 1212 trigTableLiteral1212 a *
              (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
            (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
              cosW 1212 trigTableLiteral1212 a))
            (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i q) ε₀)
          (pairYVal (2 * 300 + 1) 52 74
            (zShift 124 (sinW 1212 trigTableLiteral1212 a *
              (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
            (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
              cosW 1212 trigTableLiteral1212 a))
            (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i q) ε₀) ≤
        2 ^ 56 * signedSlot 128 324 S ∧
      (∀ i < 18, ∀ k < 3, ∀ q,
        |forcingVal (2 * 300 + 1) 52 74
          (zShift 124 (sinW 1212 trigTableLiteral1212 a *
            (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
          (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
            cosW 1212 trigTableLiteral1212 a))
          (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i q)
          (fun v q ↦ (eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 q + ε₀ v q)
          k q| ≤ 2 ^ 45) ∧
      ∀ i < 18, ∀ k < 3, ∀ q,
        |forcingVal (2 * 300 + 1) 52 74
          (zShift 124 (sinW 1212 trigTableLiteral1212 a *
            (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a)))
          (zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
            cosW 1212 trigTableLiteral1212 a))
          (cosW 1212 trigTableLiteral1212 a) (fun v q ↦ forcingKernel.cosPartVal a v i q) ε₀
          k q| ≤ 2 ^ 45 := by
  -- the check, with the moment row read from the program of the pairing
  have h' : forcingRowCheck forcingKernel (eigenKernel forcingLamLit forcingMomentLit)
      forcingLayout forcingGuard eigenGuard forcingStageGuard eigenStageGuard (forcingFirst a)
      (zMoment (eigenKernel forcingLamLit forcingMomentLit).Wp
        (eigenKernel forcingLamLit forcingMomentLit).qp
        (eigenKernel forcingLamLit forcingMomentLit).c0
        (eigenKernel forcingLamLit forcingMomentLit).moment)
      (sinW 1212 trigTableLiteral1212 a) (cosW 1212 trigTableLiteral1212 a) a S = true := h
  obtain ⟨-, hgΦ, -, hgv, -, -, -⟩ := forcingRowCheck_entries h'
  -- the sizes of the parts, from their guards
  have hA : ∀ j < forcingKernel.F, ∀ v, ∀ i < 2 * forcingKernel.T + 1,
      |forcingKernel.cosPartVal a v j i| ≤ 2 ^ 57 := fun j hj v i hi ↦
    LaurentKernel.abs_cosPartVal_le_of_partGuards forcingKernel_valid forcingGuard_le
      (by decide) hj (hgΦ j hj) v hi
  have hE : ∀ v, ∀ i < 2 * forcingKernel.T + 1,
      |(eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 i| ≤ 2 ^ 55 :=
    fun v i hi ↦
      LaurentKernel.abs_cosPartVal_le_of_partGuards hKv eigenGuard_le (by decide) (by decide)
        hgv v hi
  have hcF' : (2 : ℤ) ^ cF ≤ 2 ^ 70 := pow_le_pow_right₀ (by norm_num) hcF
  have e71 : (2 : ℤ) ^ 55 + 2 ^ 70 ≤ 2 ^ 71 := by norm_num
  have hB : ∀ v, ∀ i < 2 * forcingKernel.T + 1,
      |(eigenKernel forcingLamLit forcingMomentLit).cosPartVal a v 0 i + ε₀ v i| ≤ 2 ^ 71 :=
    fun v i hi ↦ by
      obtain ⟨h1l, h1u⟩ := abs_le.mp (hE v i hi)
      obtain ⟨h2l, h2u⟩ := abs_le.mp (hε₀ v i)
      rw [abs_le]
      constructor <;> linarith
  have hB₀ : ∀ v, ∀ i < 2 * forcingKernel.T + 1, |ε₀ v i| ≤ 2 ^ 71 := fun v i _ ↦
    (hε₀ v i).trans (hcF'.trans (by norm_num))
  -- the words
  have hsb := abs_sinW_le_pow 1212 trigTableLiteral1212 a
  have hcb := abs_cosW_le_pow 1212 trigTableLiteral1212 a
  have hρa : |zShift 124 (sinW 1212 trigTableLiteral1212 a *
      (cosW 1212 trigTableLiteral1212 a * cosW 1212 trigTableLiteral1212 a))| ≤ 2 ^ 65 :=
    abs_zShift_le_pow (by norm_num)
      ((abs_mul_le_of_abs_le hsb (abs_mul_le_of_abs_le hcb hcb)).trans (by norm_num))
  have hρb : |zShift 124 (sinW 1212 trigTableLiteral1212 a * sinW 1212 trigTableLiteral1212 a *
      cosW 1212 trigTableLiteral1212 a)| ≤ 2 ^ 65 :=
    abs_zShift_le_pow (by norm_num)
      ((abs_mul_le_of_abs_le (abs_mul_le_of_abs_le hsb hsb) hcb).trans (by norm_num))
  -- the closed inequalities: parts of 601 slots, shifts 52 and 74, slots of 160 bits, the guard
  -- 46 of the forcing rows, 1209 slots of the pairing, the moments on the grid 2⁻⁵⁰
  have hsize₁ : ((2 * 300 + 1 : ℕ) : ℤ) * (2 ^ 57 * 2 ^ 71) + 2 ^ (52 - 1) < 2 ^ (160 - 1) := by
    norm_num
  have hP : ((2 * 300 + 1 : ℕ) : ℤ) * (2 ^ 57 * 2 ^ 71) ≤ 2 ^ 86 * 2 ^ 52 := by norm_num
  have hsize₂ : 2 * ((8 * 2 ^ 65 + 12 * 2 ^ 63) * (2 ^ 86 + 1)) + 2 ^ (74 - 1) <
      (2 : ℤ) ^ (160 - 1) := by norm_num
  have hsize₃ : ((1209 : ℕ) : ℤ) *
      (4 * 2 ^ (46 - 1) * (((2 ^ 50 : ℕ) : ℤ) + ((2 ^ 50 : ℕ) : ℤ))) ≤ 2 ^ 157 := by norm_num
  have hsize₄ : ((1209 : ℕ) : ℤ) *
      (2 ^ (46 - 1) * (4 * 2 ^ (46 - 1) * (((2 ^ 50 : ℕ) : ℤ) + ((2 ^ 50 : ℕ) : ℤ)))) ≤
      2 ^ 157 := by norm_num
  have key := forcingRowCheck_spec_of_sizes (KΦ := forcingKernel)
    (Kv := eigenKernel forcingLamLit forcingMomentLit) (Λ := forcingLayout)
    (by decide) (by decide) (by decide) forcingMoment_lt forcingMoment_sum_le (by decide)
    (by decide) (by decide) (by decide)
    (fun j hj ↦ LaurentKernel.parts_isPack forcingKernel_valid a hj)
    (LaurentKernel.parts_isPack hKv a (by decide)) hfirst hA hB hB₀ hρa hρb hcb hsize₁ hP
    hsize₂ (by decide) hsize₃ hsize₄ h'
  exact key

end NavierStokes.Nonuniqueness.Exact.November
