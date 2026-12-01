/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowsAll
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamRows
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LamSizes
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.PressWords
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.MomentCheck
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MomentRowSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorCheckSpec
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.MeshWords1410
public import NavierStokes.Nonuniqueness.Exact.Candidates.ResidualSplit
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.Instance
public import NavierStokes.Nonuniqueness.Profile.Certificates.AngularConversionRows

/-!
# The record of the operator rows of the November data: what its stored rows are

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) reads stored
rows: the words of the mesh, the data rows of the 18 even inverse fields and of their pressure,
two tables of central binomial coefficients, the angular rows of twenty families and a row of
moments. Each has its own kernel check. What do the checks say, in the terms of the record
that the theorems about the program take?

## The idea

`opKernel` is the record with the literals of this family. Its fields unfold to the stored
literals, so each statement here is one kernel check of the family, or of the certificates of
(4.85) and (4.65) whose rows the record shares, rewritten for a field of the record: the entries
of the angular rows are the integers `angEntry`, with a bound of their size that makes them fit
their slots; the moment row is the packed row of the integers `quarterMoment`; the pressure of
`operatorEven j` is minus a slot over `2^103`; the two tables hold the central binomial
coefficients; the velocity rows are those of the interaction program.

## Main results

One example (the November data).

* `opKernel`: the record.
* `opBinomField_eq`, `opBinomProfile_eq`: the two tables hold `Nat.centralBinom`.
* `natAbs_angEntry_field_le`, `natAbs_angEntry_profile_le`: the sizes of the entries.
* `signedSlot_opKernel_lam`, `signedSlot_opKernel_plam`: the signed slots of the stored angular
  rows are the entries `angEntry` of the program.
* `opKernel_moment`: the moment row is the packed row of `quarterMoment 80 |k - 2002|`.
* `operatorEven_pressure`: the pressure coefficients of `operatorEven j` from the stored rows.
* `opKernel_fieldData`, `opKernel_wordsSound`: the velocity rows and the words of the mesh.
* `opKernel_check`, `opKernel_stored`, `opKernel_sizeGuards`, `opKernel_scalarGuards`: every
  row of the mesh `1410` passes the check with its stored value, and what the check gives for
  the forms, the leaves, the rows and the scalars.

## Relations

`operatorKernelOf` (`Exact/InverseResidual/NovemberOperator.lean`); the checks `opRow_check`
(`RowsAll.lean`) with `OperatorKernel.opRowCheck_stored`, `sizeGuards_spec`, `scalarGuards_spec`
(`Exact/InverseResidual/OperatorCheckSpec.lean`), `opLamF_row`,
`opLamP_row` (`LamRows.lean`), `opMomentLit_eq` (`MomentCheck.lean`), `opPress_value`
(`PressWords.lean`); `signedSlot_angRow`, the bounds `natAbs_angEntry_zero_le` to
`natAbs_angEntry_twelve_le` (`Exact/InverseResidual/AngularRowSizes.lean`,
`AngularRowExact.lean`), `signedSlot_momentRow` (`MomentRowSound.lean`);
`Interaction.kernel_fieldData` (`ExactCert/Interaction/Instance.lean`);
`centralBinomLiteral_check` (`Profile/Certificates/AngularConversionRows.lean`),
`Residual.binomLit_spec` (`ExactCert/Residual/Binomials.lean`);
`Residual.wordsSound_trigTableLiteral1410` (`Exact/InverseResidual/MeshWords1410.lean`).

## What stays open

Nothing for these statements. They feed the theorems about the first stages, the leaves and
the forms of the program, from which `EvenResidualBound.lean` proves (4.77); the rows of the profile
and of the tables are not restated here.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics PDE.Analysis NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.FiniteRank (WordsSound)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased zOfBiased_eq_zPack)
open NavierStokes.Nonuniqueness.Determinant (tDist)

/-- The record of the row program of the November data with the stored literals of the
family. -/
def opKernel : OperatorKernel := operatorKernelOf opLamF opLamP opPressLit opMomentLit

/-- The check of a row of the family is the check of `opKernel`. -/
theorem opRowCheckAt_eq (a S : ℕ) : opRowCheckAt a S = opKernel.opRowCheck a S := rfl

/-! ### The tables of central binomial coefficients -/

/-- The table of the fields holds the central binomial coefficients, for `k ≤ 302`. -/
theorem opBinomField_eq {k : ℕ} (hk : k < 303) : opBinomField k = Nat.centralBinom k :=
  (NavierStokes.SpectralProfile.centralBinomLiteral_check ⟨k, hk⟩).trans (centralBinomRec_eq k)

/-- The table of the profile holds the central binomial coefficients, for `k ≤ 700`. -/
theorem opBinomProfile_eq {k : ℕ} (hk : k < 701) : opBinomProfile k = Nat.centralBinom k :=
  (Residual.binomLit_spec k hk).trans (centralBinomRec_eq k)

/-! ### The angular rows -/

/-- **The size of the entries of the angular rows of the fields**, for the 13 families and the
150 columns: at most `90300 · 2^80` in absolute value (the largest factor is `2L (2L + 1)` of
the family `2`). -/
theorem natAbs_angEntry_field_le {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) (i : ℕ) :
    (angEntry opBinomField 80 150 κ l i).natAbs ≤ 90300 * 2 ^ 80 := by
  have hcb : ∀ k ≤ 2 * 150, opBinomField k = Nat.centralBinom k := fun k hk ↦
    opBinomField_eq (by omega)
  interval_cases κ
  · exact (natAbs_angEntry_zero_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_one_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_two_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_three_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_four_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_five_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_six_le opBinomField 80 150 l i).trans (by norm_num)
  · exact (natAbs_angEntry_seven_le opBinomField 80 hl i).trans (by norm_num)
  · exact (natAbs_angEntry_eight_le opBinomField 80 150 l i).trans (by norm_num)
  · exact (natAbs_angEntry_nine_le opBinomField 80 hl i).trans (by norm_num)
  · exact (natAbs_angEntry_ten_le opBinomField 80 150 l i).trans (by norm_num)
  · exact (natAbs_angEntry_eleven_le opBinomField 80 150 l i).trans (by norm_num)
  · exact (natAbs_angEntry_twelve_le opBinomField 80 hl i).trans (by norm_num)

/-- **The size of the entries of the angular rows of the profile**, for the 7 families and the
350 columns: at most `245000 · 2^80` in absolute value (the largest factor is `2 L²` of the
family `3`). -/
theorem natAbs_angEntry_profile_le {f l : ℕ} (hf : f < 7) (hl : l < 350) (i : ℕ) :
    (angEntry opBinomProfile 80 350 (opProfileKind f) l i).natAbs ≤ 245000 * 2 ^ 80 := by
  have hcb : ∀ k ≤ 2 * 350, opBinomProfile k = Nat.centralBinom k := fun k hk ↦
    opBinomProfile_eq (by omega)
  interval_cases f
  · exact (natAbs_angEntry_zero_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_one_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_thirteen_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_fourteen_le hcb 80 ⟨l, hl⟩ i).trans (by norm_num)
  · exact (natAbs_angEntry_six_le opBinomProfile 80 350 l i).trans (by norm_num)
  · exact (natAbs_angEntry_seven_le opBinomProfile 80 hl i).trans (by norm_num)
  · exact (natAbs_angEntry_eight_le opBinomProfile 80 350 l i).trans (by norm_num)

/-- **The stored angular rows of the fields hold the entries of the program**, for the 13
families, the 150 columns and the 601 slots. -/
theorem signedSlot_opKernel_lam {κ l i : ℕ} (hκ : κ < 13) (hl : l < 150) (hi : i < 601) :
    signedSlot 224 i (opKernel.lam κ l) = angEntry opBinomField 80 150 κ l i := by
  have h : opKernel.lam κ l = angRow opBinomField 224 80 150 κ l := opLamF_row hκ hl
  rw [h]
  exact signedSlot_angRow (by omega)
    (fitsSlot_of_natAbs_le (natAbs_angEntry_field_le hκ hl i) (by norm_num))

/-- **The stored angular rows of the profile hold the entries of the program**, for the 7
families, the 350 columns and the 1401 slots. -/
theorem signedSlot_opKernel_plam {f l i : ℕ} (hf : f < 7) (hl : l < 350) (hi : i < 1401) :
    signedSlot 224 i (opKernel.plam f l) =
      angEntry opBinomProfile 80 350 (opProfileKind f) l i := by
  have h : opKernel.plam f l = angRow opBinomProfile 224 80 350 (opProfileKind f) l :=
    opLamP_row hf hl
  rw [h]
  exact signedSlot_angRow (by omega)
    (fitsSlot_of_natAbs_le (natAbs_angEntry_profile_le hf hl i) (by norm_num))

/-! ### The moment row -/

-- The fit of a moment in its slot compares `2^81` with `2^640`, above the default limit `256`
-- up to which a power is evaluated.
set_option exponentiation.threshold 1024 in
/-- **The moment row of the record is the packed row of the rounded moments**: at the slot
`k ≤ 4004` the integer `quarterMoment 80 |k - 2002|`. -/
theorem opKernel_moment :
    opKernel.moment = zPack 640 4005 fun k ↦ quarterMoment 80 (tDist 2002 k) := by
  have h : opKernel.moment = zOfBiased 640 4005 (momentRow 640 80 2002) := by
    change zOfBiased 640 4005 opMomentLit = _
    rw [opMomentLit_eq]
  have hx : momentRow 640 80 2002 < 2 ^ (640 * 4005) := biasedPack_lt 640 4005 _
  rw [h, zOfBiased_eq_zPack (by norm_num) hx]
  have hW : 2 * 2 ^ 80 < 2 ^ 640 := by norm_num
  exact zPack_congr fun k hk ↦ signedSlot_momentRow (by omega) hW

/-! ### The pressure, the velocity rows and the words -/

/-- **The pressure coefficients of `operatorEven j` from the stored pressure rows**: minus the
signed slot `150 j + l` of the row `m` over `2^103`. -/
theorem operatorEven_pressure (j : Fin 18) (m : Fin 300) (l : Fin 150) :
    (operatorEven j).pressure m l =
      -((signedSlot 186 (150 * j + l) (opKernel.pr m) : ℝ) / 2 ^ 103) := by
  have h : ((Data.value (Data.InverseEven.field j).p m l : ℚ) : ℝ) =
      (signedSlot 186 (150 * j + l) (opKernel.pr m) : ℝ) / 2 ^ 103 :=
    opPress_value j.isLt m.isLt l.isLt
  rw [← h]
  simp [operatorEven, rawInverseEven, Data.Field.decaying]

/-- The velocity rows of the record are the data of the interaction program of the 18 fields,
and `operatorEven j` has the velocity arrays of the stored field. -/
theorem opKernel_fieldData (j : Fin 18) :
    Interaction.kernel.FieldData (operatorEven j) j 103 :=
  ⟨(Interaction.kernel_fieldData j).rad, (Interaction.kernel_fieldData j).pol,
    (Interaction.kernel_fieldData j).sw⟩

/-- The words of the mesh of the record are sound. -/
theorem opKernel_wordsSound : WordsSound opKernel.N opKernel.lit :=
  Residual.wordsSound_trigTableLiteral1410

/-! ### The checks of the rows -/

/-- **Every row of the mesh `1410` passes the check of the record with its stored value**: the
1411 kernel checks of the family. -/
theorem opKernel_check {a : ℕ} (ha : a ≤ 1410) :
    opKernel.opRowCheck a (opRowStored a) = true :=
  opRow_check ha

/-- **The three forms of every field at every row against the stored integers**: each form of
the program lies in `(2^374 (s - 1), 2^374 s]` for its stored slot `s`. -/
theorem opKernel_stored {a j : ℕ} (ha : a ≤ 1410) (hj : j < 18) :
    ((opKernel.forms a j).1 ≤ 2 ^ 374 * signedSlot 256 (3 * j) (opRowStored a) ∧
        2 ^ 374 * (signedSlot 256 (3 * j) (opRowStored a) - 1) < (opKernel.forms a j).1) ∧
      ((opKernel.forms a j).2.1 ≤ 2 ^ 374 * signedSlot 256 (3 * j + 1) (opRowStored a) ∧
        2 ^ 374 * (signedSlot 256 (3 * j + 1) (opRowStored a) - 1) <
          (opKernel.forms a j).2.1) ∧
      ((opKernel.forms a j).2.2 ≤ 2 ^ 374 * signedSlot 256 (3 * j + 2) (opRowStored a) ∧
        2 ^ 374 * (signedSlot 256 (3 * j + 2) (opRowStored a) - 1) <
          (opKernel.forms a j).2.2) :=
  opKernel.opRowCheck_stored (opKernel_check ha) hj

/-- The caps of the leaves and of the rows of every field at every row: the sums of absolute
values of the 27 leaves, of the three velocity rows and of the two pressure rows. -/
theorem opKernel_sizeGuards {a j : ℕ} (ha : a ≤ 1410) (hj : j < 18) :
    (∀ i < 27, zAbsSum opKernel.W opKernel.nX (opKernel.leaf a j i) ≤ opKernel.cap i) ∧
      (∀ k < 3, zAbsSum opKernel.W opKernel.nX (opKernel.velRow a j k) ≤ opKernel.capX) ∧
      ∀ k < 2, zAbsSum opKernel.W opKernel.nX (opKernel.pressRow a j k) ≤ opKernel.capY :=
  opKernel.sizeGuards_spec (opKernel.opRowCheck_field (opKernel_check ha) hj).1

/-- The guards of the 23 vectors of scalars at every row. -/
theorem opKernel_scalarGuards {a : ℕ} (ha : a ≤ 1410) :
    (∀ i < 17, zGuard (cond (Nat.ble 12 i && Nat.ble i 14) opKernel.wt opKernel.w) opKernel.nF
        (opKernel.gS i) ((opKernel.scalars a).getD i 0) = true) ∧
      ∀ i < 6, zGuard opKernel.v opKernel.K (opKernel.gS (17 + i))
        ((opKernel.scalars a).getD (17 + i) 0) = true :=
  opKernel.scalarGuards_spec (opKernel.opRowCheck_scalarGuards (opKernel_check ha))

end NavierStokes.Nonuniqueness.Exact.November
