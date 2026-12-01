/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.AngularRowSound
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafNear
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularRowsCheck
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AngularSizes
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.Records
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.AngularNear
public import Upstream.SymLean.Numerics.StoredRowEntries
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The stored angular rows of the November records of the odd row program

## Motivation

The leaves of the row program of the residual `L_Ū Φ - λ Φ - ∇p` of a stored odd field of Hou,
Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) combine the first stages with stored
angular rows: 13 families for the fields and 7 for the profile, on the grid `2^-80`. The
soundness chain of the program takes four facts about these rows as hypotheses: the parities of
their nonzero slots, their sizes, the fits of the series, and their distances from the exact
rows. Do the records of the November data have them?

## The idea

Every record of the three families of fields has the same base `residualBase N lit F r`, and
the base reads its rows from two tables, whatever the mesh `N`, the words `lit`, the number
`F` of fields and the shift `r` are.

* The rows of the fields are those of the odd family. The kernel checks show that every stored
  row is the row `oddAngRow 224 κ l` of the program and that its slots are at most `2^99` in
  absolute value. A slot that small was not clamped when the row was packed, so it is the
  integer `oddAngEntry κ l t`. Then the general statements about the entries apply: the parity
  of a nonzero entry and its distance `1 / 2^81` from the exact row of the family.
* The rows of the profile are the rows of the even record `November.opKernel`: the two records
  read the same literals. Its statements about these rows are used as they are.

The entries of the 17 vectors of a field are at most `2^103` and those of the six vectors of
the profile at most `2^95`, by the guard widths `residualScalarGuard` (at most `104` and `96`
bits). With the bound `2^99` of the entries of the stored rows, the sums of products of a
series fit their slots of 224 bits.

## Main results

All for the base `residualBase N lit F r` of the records of the November data (scope: one
example, the November rows; every mesh `N`, literal `lit`, number `F` and shift `r`), the 13
families of the fields with 150 columns and 601 slots, and the 7 families of the profile with
350 columns and 1401 slots.

* `residualBase_lam`, `residualBase_plam`, `residualBase_lam_lt`, `residualBase_plam_lt`: the
  rows that the base reads, and their widths.
* `signedSlot_residualBase_lam`: a slot of a stored row of the fields is `oddAngEntry κ l t`.
* `signedSlot_residualBase_lam_parity`, `signedSlot_residualBase_plam_parity`: a nonzero slot
  `k` has `k % 2 = fieldFamilyParity f`, `k % 2 = profileFamilyParity f`.
* `oddLamScale`, `residualBase_lam_rows`, `residualBase_plam_rows`: the sums of the absolute
  values of a row are at most `oddLamScale κ * 2^80`, `November.opLamPScale f * 2^80`.
* `abs_signedSlot_residualBase_lam_div_sub_le`, `abs_signedSlot_residualBase_plam_div_sub_le`:
  a slot over `2^80` is within `1 / 2^81` of the entry of `familyLaurent 150 κ l`,
  `profileFamilyLaurent 350 f l`.
* `residualScalarGuard_le_of_lt`, `residualScalarGuard_le_of_le`, `residualBase_leafSlots`: the
  record `LeafSlots 103 95 99 99`.

For every record `K : RowKernel` with `K.base = residualBase N lit F r` (the records
`inverseRowKernel`, `eigenRowKernel`, `auxiliaryRowKernel` have it by `rfl`):

* `RowKernel.lam_parity_of_base_eq`, `RowKernel.plam_parity_of_base_eq`: the hypotheses `hlam`,
  `hplam` of `RowKernel.leafRow_parity`.
* `RowKernel.leafSlots_of_base_eq`, `RowKernel.gS_le_of_base_eq`,
  `RowKernel.gS_le_of_base_eq_of_le`: the record `LeafSlots` and the guard widths.
* `RowKernel.angularNear_of_base_eq`: the record
  `K.AngularNear 150 350 80 oddLamScale (fun _ ↦ 1 / 2 ^ 81) opLamPScale (fun _ ↦ 1 / 2 ^ 81)`.

## Relations

`oddLam_row` (`AngularRowsCheck.lean`), `oddLam_size`, `oddLamCapExponent` (`AngularSizes.lean`),
`residualBase`, `residualScalarGuard` (`Records.lean`); `oddAngEntry_parity`,
`abs_oddAngEntry_div_sub_le`, `signedSlot_oddAngRow` (`Exact/OddPrograms/AngularRowSound.lean`);
SymLean's `fitsSlot_of_abs_signedSlot_biasedPack_le`, `slotLookup_lt`
(`Upstream/SymLean/Numerics/StoredRowEntries.lean`). The even record: `November.opKernel`
(`ExactCert/OperatorRows/Instance.lean`), `signedSlot_opKernel_plam_parity`,
`abs_signedSlot_opKernel_plam_div_sub_le`, `opKernel_plam_size`, `opKernel_plam_rows`,
`opLamPScale`, `opBinomProfile_centralBinom` (`ExactCert/OperatorRows/AngularNear.lean`), with
`abs_angEntry_zero_sub_le`, `abs_angEntry_one_sub_le`, `abs_angEntry_thirteen_sub_le`,
`abs_angEntry_fourteen_sub_le`, `angEntry_six_div`, `angEntry_seven_div`, `angEntry_eight_div`
(`Exact/InverseResidual/AngularRowSound.lean`, `AngularRowExact.lean`) and
`le_two_pow_sub_mul_two_pow` (`PowerCaps.lean`). The consumers: `OperatorKernel.LeafSlots`
(`Exact/OddPrograms/LeafRows.lean`), `RowKernel.leafRow_parity` (`RowParity.lean`),
`RowKernel.AngularNear` (`LeafNear.lean`), and through them
`RowKernel.residualRowsNear_of_stages` (`RowsSound.lean`), whose hypotheses `hslots`, `hgS`,
`hgP`, `hlam`, `hplam`, `hN` these statements are. The twins of the even family are in
`ExactCert/OperatorRows/AngularNear.lean` and `LeafFacts.lean`.

## What stays open

Nothing for the stored angular rows. The distance `1 / 2^81` is stated for all families; the
families of sines and cosines are exact, and no statement here says so.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.November (opKernel opLamP opLamPScale opProfileKind
  opBinomProfile opBinomProfile_centralBinom opKernel_plam_size opKernel_plam_rows
  signedSlot_opKernel_plam_parity abs_signedSlot_opKernel_plam_div_sub_le)

/-! ### The rows that the base reads -/

/-- The base reads the angular rows of the fields from the literals `oddLam`, for every mesh,
literal of words, number of fields and shift. -/
theorem residualBase_lam (N lit F r κ l : ℕ) :
    (residualBase N lit F r).lam κ l = slotLookup (224 * 601) 0 8 (oddLam κ) l := rfl

/-- The base reads the angular rows of the profile that the even record `November.opKernel`
reads, for every mesh, literal of words, number of fields and shift. -/
theorem residualBase_plam (N lit F r f l : ℕ) :
    (residualBase N lit F r).plam f l = opKernel.plam f l := rfl

/-- The stored angular rows of the fields are less than `2^(224 · 601)`: no bit past their
slots. -/
theorem residualBase_lam_lt (N lit F r f l : ℕ) :
    (residualBase N lit F r).lam f l <
      2 ^ ((residualBase N lit F r).W₂ * (residualBase N lit F r).nA) := by
  have e : (residualBase N lit F r).W₂ * (residualBase N lit F r).nA = 224 * 601 := rfl
  rw [e]
  exact slotLookup_lt (224 * 601) 0 8 (oddLam f) l

/-- The stored angular rows of the profile are less than `2^(224 · 1401)`: no bit past their
slots. -/
theorem residualBase_plam_lt (N lit F r f l : ℕ) :
    (residualBase N lit F r).plam f l <
      2 ^ ((residualBase N lit F r).W₂ * (residualBase N lit F r).nP) := by
  have e : (residualBase N lit F r).W₂ * (residualBase N lit F r).nP = 224 * 1401 := rfl
  rw [e]
  exact slotLookup_lt (224 * 1401) 0 9 (opLamP f) l

/-! ### The entries of the rows of the fields -/

/-- **The stored angular rows of the fields hold the entries of the program**, for the 13
families, the 150 columns and the 601 slots: a signed slot is `oddAngEntry κ l t`. The stored
row is the row of the program (`oddLam_row`), and its slot is at most `2^99` in absolute value
(`oddLam_size`), so the entry was not clamped when the row was packed. -/
theorem signedSlot_residualBase_lam (N lit F r : ℕ) {κ l t : ℕ} (hκ : κ < 13) (hl : l < 150)
    (ht : t < 601) :
    signedSlot 224 t ((residualBase N lit F r).lam κ l) = oddAngEntry κ l t := by
  have hrow : (residualBase N lit F r).lam κ l = oddAngRow 224 κ l := oddLam_row hκ hl
  have hb : |signedSlot 224 t ((residualBase N lit F r).lam κ l)| ≤ 2 ^ 99 :=
    (oddLam_size hκ hl).1 t ht
  rw [hrow] at hb ⊢
  have hm : (2 : ℤ) ^ 99 + 1 < ((slotBias 224 : ℕ) : ℤ) := by
    rw [show slotBias 224 = 2 ^ 223 from slotBias_succ 223]
    norm_num
  exact signedSlot_oddAngRow ht
    (fitsSlot_of_abs_signedSlot_biasedPack_le (by norm_num) ht hm hb)

/-! ### The parities -/

/-- The family of the even program that the family `f < 7` of the profile reads has the parity
`profileFamilyParity f`. -/
theorem angParity_opProfileKind : ∀ f < 7, angParity (opProfileKind f) = profileFamilyParity f := by
  decide

/-- **The stored angular rows of the fields have the parity of their family**: the hypothesis
`hlam` of `RowKernel.leafRow_parity` for the base. A nonzero slot `k` of the row of the family
`f < 13` and the column `l` has `k % 2 = fieldFamilyParity f`. -/
theorem signedSlot_residualBase_lam_parity (N lit F r : ℕ) :
    ∀ f < 13, ∀ l < (residualBase N lit F r).L, ∀ k < (residualBase N lit F r).nA,
      signedSlot (residualBase N lit F r).W₂ k ((residualBase N lit F r).lam f l) ≠ 0 →
        k % 2 = fieldFamilyParity f := by
  intro f hf l hl k hk h
  have hl' : l < 150 := hl
  have hk' : k < 601 := hk
  have h' : signedSlot 224 k ((residualBase N lit F r).lam f l) ≠ 0 := h
  rw [signedSlot_residualBase_lam N lit F r hf hl' hk'] at h'
  exact oddAngEntry_parity hf l h'

/-- **The stored angular rows of the profile have the parity of their family**: the hypothesis
`hplam` of `RowKernel.leafRow_parity` for the base. A nonzero slot `k` of the row of the family
`f < 7` and the column `l` has `k % 2 = profileFamilyParity f`. The rows are those of the even
record. -/
theorem signedSlot_residualBase_plam_parity (N lit F r : ℕ) :
    ∀ f < 7, ∀ l < (residualBase N lit F r).K, ∀ k < (residualBase N lit F r).nP,
      signedSlot (residualBase N lit F r).W₂ k ((residualBase N lit F r).plam f l) ≠ 0 →
        k % 2 = profileFamilyParity f := by
  intro f hf l hl k hk h
  have hl' : l < 350 := hl
  have hk' : k < 1401 := hk
  have h' : signedSlot 224 k (opKernel.plam f l) ≠ 0 := h
  exact (signedSlot_opKernel_plam_parity hf hl' hk' h').trans (angParity_opProfileKind f hf)

/-! ### The sizes -/

/-- The factor of the sizes of the stored angular rows of the family `κ` of the odd fields over
the grid `2^80`: `2^(e - 80)` for the exponent `e` of the cap `oddLamCap κ`, which is `1` for
the exponents up to `80`. -/
def oddLamScale (κ : ℕ) : ℤ := 2 ^ (oddLamCapExponent κ - 80)

/-- The factors `oddLamScale` are not negative. -/
theorem oddLamScale_nonneg (κ : ℕ) : 0 ≤ oddLamScale κ := by
  unfold oddLamScale
  positivity

/-- **The sizes of the stored angular rows of the fields in the form of the leaves**: the sum
of the absolute values of the 601 slots of a row is at most `oddLamScale κ * 2^80`, for the 13
families and the 150 columns. -/
theorem residualBase_lam_rows (N lit F r : ℕ) {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    ∑ q ∈ range 601, |signedSlot 224 q ((residualBase N lit F r).lam κ l)| ≤
      oddLamScale κ * 2 ^ 80 :=
  le_two_pow_sub_mul_two_pow 80 (oddLam_size hκ hl).2

/-- **The sizes of the stored angular rows of the profile in the form of the leaves**: the sum
of the absolute values of the 1401 slots of a row is at most `opLamPScale f * 2^80`, for the 7
families and the 350 columns. The statement of the even record. -/
theorem residualBase_plam_rows (N lit F r : ℕ) {f l : ℕ} (hf : f < 7) (hl : l < 350) :
    ∑ q ∈ range 1401, |signedSlot 224 q ((residualBase N lit F r).plam f l)| ≤
      opLamPScale f * 2 ^ 80 :=
  opKernel_plam_rows hf hl

/-! ### The distances -/

/-- **A slot of a stored angular row of the fields against the exact row.** For the 13
families, the 150 columns and the 601 slots: the slot over `2^80` is within `1 / 2^81` of the
entry of the exact row `familyLaurent 150 κ l` of the family. -/
theorem abs_signedSlot_residualBase_lam_div_sub_le (N lit F r : ℕ) {κ : ℕ} (hκ : κ < 13)
    (l : Fin 150) {t : ℕ} (ht : t < 601) :
    |(signedSlot 224 t ((residualBase N lit F r).lam κ l) : ℝ) / 2 ^ 80 -
      familyLaurent 150 κ l t| ≤ 1 / 2 ^ 81 := by
  rw [signedSlot_residualBase_lam N lit F r hκ l.isLt ht]
  exact abs_oddAngEntry_div_sub_le hκ l t

/-- **A slot of a stored angular row of the profile against the exact row.** For the 7
families, the 350 columns and the 1401 slots: the slot over `2^80` is within `1 / 2^81` of the
entry of the exact row `profileFamilyLaurent 350 f l` of the family. The rows are those of the
even record, whose statements give half a unit of the grid for the four families of even
Legendre rows and no distance for the three swirl families. -/
theorem abs_signedSlot_residualBase_plam_div_sub_le (N lit F r : ℕ) {f : ℕ} (hf : f < 7)
    (l : Fin 350) {t : ℕ} (ht : t < 1401) :
    |(signedSlot 224 t ((residualBase N lit F r).plam f l) : ℝ) / 2 ^ 80 -
      profileFamilyLaurent 350 f l t| ≤ 1 / 2 ^ 81 := by
  rw [residualBase_plam]
  have hcb := opBinomProfile_centralBinom
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 81 := by positivity
  interval_cases f
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 0) (by norm_num) l ht
      (abs_angEntry_zero_sub_le hcb 80 l t)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 1) (by norm_num) l ht
      (abs_angEntry_one_sub_le hcb 80 l t)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 2) (by norm_num) l ht
      (abs_angEntry_thirteen_sub_le hcb 80 l t)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 3) (by norm_num) l ht
      (abs_angEntry_fourteen_sub_le hcb 80 l t)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 4) (by norm_num) l ht
      (abs_sub_le_of_eq (angEntry_six_div opBinomProfile (q := 80) (by norm_num) l t) h0)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 5) (by norm_num) l ht
      (abs_sub_le_of_eq (angEntry_seven_div opBinomProfile (q := 80) (by norm_num) l t) h0)
  · exact abs_signedSlot_opKernel_plam_div_sub_le (f := 6) (by norm_num) l ht
      (abs_sub_le_of_eq (angEntry_eight_div opBinomProfile 80 l t) h0)

/-! ### The sizes that the leaves ask -/

/-- The guard widths of the 17 vectors of a field are at most `104` bits: their entries are at
most `2^103`. -/
theorem residualScalarGuard_le_of_lt : ∀ v < 17, residualScalarGuard v ≤ 103 + 1 := by decide

/-- The guard widths of the six vectors of the profile are at most `96` bits: their entries are
at most `2^95`. -/
theorem residualScalarGuard_le_of_le :
    ∀ v, 17 ≤ v → v < 23 → residualScalarGuard v ≤ 95 + 1 := by
  intro v h17 hv
  interval_cases v <;> decide

/-- **The sizes that the leaves ask of the base and of its stored angular rows**: the record
`LeafSlots` with the bounds `2^103` of the entries of the vectors of the fields, `2^95` of
those of the profile (the guard widths `104` and `96` of `residualScalarGuard`) and `2^99` of
the entries of the stored rows of the fields and of the profile, for every mesh, literal of
words, number of fields and shift. -/
theorem residualBase_leafSlots (N lit F r : ℕ) :
    (residualBase N lit F r).LeafSlots 103 95 99 99 where
  w_pos := by change 0 < 224; norm_num
  v_pos := by change 0 < 224; norm_num
  round := by change 80 + 1 ≤ 224; norm_num
  wide := by change 224 ≤ 640; norm_num
  spreadA := by change 601 ≤ 2 ^ 11; norm_num
  spreadP := by change 1401 ≤ 2 ^ 11; norm_num
  rows := fun f _ l _ ↦ residualBase_lam_lt N lit F r f l
  prows := fun f _ l _ ↦ residualBase_plam_lt N lit F r f l
  entries := fun _ hf _ hl k hk ↦ (oddLam_size hf hl).1 k hk
  pentries := fun _ hf _ hl k hk ↦ (opKernel_plam_size hf hl).1 k hk
  fit := by change 2 * 150 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num
  pfit := by change 2 * 350 * 2 ^ 95 * 2 ^ 99 < 2 ^ 224; norm_num
  size := by
    change (150 : ℤ) * (2 ^ 103 * 2 ^ 99) + (150 : ℤ) * (2 ^ 103 * 2 ^ 99) + 2 ^ (80 - 1) <
      2 ^ (224 - 1)
    norm_num
  psize := by
    change (350 : ℤ) * (2 ^ 95 * 2 ^ 99) + 2 ^ (80 - 1) < 2 ^ (224 - 1)
    norm_num

/-! ### The records -/

namespace RowKernel

variable {K : RowKernel} {N lit F r : ℕ}

/-- **The hypothesis `hlam` of `RowKernel.leafRow_parity`** for every record whose base is
`residualBase N lit F r`: the stored angular rows of the fields have the parities
`fieldFamilyParity`. -/
theorem lam_parity_of_base_eq (hK : K.base = residualBase N lit F r) :
    ∀ f < 13, ∀ l < K.base.L, ∀ k < K.base.nA,
      signedSlot K.base.W₂ k (K.base.lam f l) ≠ 0 → k % 2 = fieldFamilyParity f := by
  rw [hK]
  exact signedSlot_residualBase_lam_parity N lit F r

/-- **The hypothesis `hplam` of `RowKernel.leafRow_parity`** for every record whose base is
`residualBase N lit F r`: the stored angular rows of the profile have the parities
`profileFamilyParity`. -/
theorem plam_parity_of_base_eq (hK : K.base = residualBase N lit F r) :
    ∀ f < 7, ∀ l < K.base.K, ∀ k < K.base.nP,
      signedSlot K.base.W₂ k (K.base.plam f l) ≠ 0 → k % 2 = profileFamilyParity f := by
  rw [hK]
  exact signedSlot_residualBase_plam_parity N lit F r

/-- **The record `LeafSlots`** of every record whose base is `residualBase N lit F r`, with the
bounds `2^103`, `2^95` of the entries of the vectors and `2^99` of the entries of the stored
rows. -/
theorem leafSlots_of_base_eq (hK : K.base = residualBase N lit F r) :
    K.base.LeafSlots 103 95 99 99 := by
  rw [hK]
  exact residualBase_leafSlots N lit F r

/-- The guard widths of the 17 vectors of a field of a record whose base is
`residualBase N lit F r` are at most `103 + 1`: the hypothesis `hgS` of
`RowKernel.residualRowsNear_of_stages`. -/
theorem gS_le_of_base_eq (hK : K.base = residualBase N lit F r) :
    ∀ v < 17, K.base.gS v ≤ 103 + 1 := by
  rw [hK]
  exact residualScalarGuard_le_of_lt

/-- The guard widths of the six vectors of the profile of a record whose base is
`residualBase N lit F r` are at most `95 + 1`: the hypothesis `hgP` of
`RowKernel.residualRowsNear_of_stages`. -/
theorem gS_le_of_base_eq_of_le (hK : K.base = residualBase N lit F r) :
    ∀ v, 17 ≤ v → v < 23 → K.base.gS v ≤ 95 + 1 := by
  rw [hK]
  exact residualScalarGuard_le_of_le

/-- **The stored angular rows of the November records against the exact rows of the odd
layout**: the record `AngularNear` on the grid `2^-80`, for every record whose base is
`residualBase N lit F r`. The sums of the absolute values of the rows are at most
`oddLamScale κ * 2^80` for the fields and `opLamPScale f * 2^80` for the profile, and every
entry over `2^80` is within `1 / 2^81` of the entry of the exact row `familyLaurent 150 κ l`,
`profileFamilyLaurent 350 f l`. -/
theorem angularNear_of_base_eq (hK : K.base = residualBase N lit F r) :
    K.AngularNear 150 350 80 oddLamScale (fun _ ↦ 1 / 2 ^ 81) opLamPScale
      (fun _ ↦ 1 / 2 ^ 81) := by
  have h0 : (0 : ℝ) ≤ 1 / 2 ^ 81 := by positivity
  have hP : ∀ f, (0 : ℤ) ≤ opLamPScale f := fun f ↦ by
    unfold opLamPScale
    positivity
  refine ⟨fun f hf l ↦ ?_, fun f _ ↦ oddLamScale_nonneg f, fun f hf l k hk ↦ ?_,
    fun _ _ ↦ h0, fun f hf l ↦ ?_, fun f _ ↦ hP f, fun f hf l k hk ↦ ?_, fun _ _ ↦ h0⟩
  · rw [hK]
    exact residualBase_lam_rows N lit F r hf l.isLt
  · rw [hK]
    exact abs_signedSlot_residualBase_lam_div_sub_le N lit F r hf l hk
  · rw [hK]
    exact residualBase_plam_rows N lit F r hf l.isLt
  · rw [hK]
    exact abs_signedSlot_residualBase_plam_div_sub_le N lit F r hf l hk

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
