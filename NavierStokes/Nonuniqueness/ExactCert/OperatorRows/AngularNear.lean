/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.AngularRowParity
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.PowerCaps
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The stored angular rows of the November record of the operator rows

## Motivation

The leaves of the row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43)
combine the first stages with stored angular rows: 13 families for the fields and 7 for the
profile, on the grid `2^-80`. For the record `opKernel` of the November data: which integers do
the slots of these rows hold, how far are they from the exact angular entries, at which slots
can they be different from zero, and how large is a row in the sum of absolute values?

## The idea

The kernel checks of the record show that every stored row is the row `angRow` of the integer
program, and the general lemmas on that program do the rest. A slot of a stored row is the
integer `angEntry` (`signedSlot_opKernel_lam`, `signedSlot_opKernel_plam`), so every statement
about `angEntry` for the two tables of binomial coefficients, which hold `Nat.centralBinom`,
is a statement about the slot: its distance from the exact entry (half a unit of the grid for
the eight Legendre families, none for the seven others), and its parity. The sums of absolute
values are those of the kernel check of the sizes.

## Main results

All for the record `opKernel` (scope: example, the November data), the 13 families of the
fields with 150 columns and 601 slots, and the 7 families of the profile with 350 columns and
1401 slots.

* `opBinomField_centralBinom`, `opBinomProfile_centralBinom`: the hypothesis `hcb` of the
  general lemmas for the two tables of the record.
* `opProfileKind_lt`: the family of the program that a family of the profile reads is one of
  the 15.
* `abs_signedSlot_opKernel_lam_div_sub_le`, `abs_signedSlot_opKernel_plam_div_sub_le`: a slot
  of a stored row over `2^80` is as near to a real number as the entry of the program.
* `signedSlot_opKernel_lam_parity`, `signedSlot_opKernel_plam_parity`: a nonzero slot `i` has
  `i % 2 = angParity κ` for the family `κ` of the program.
* `opKernel_lam_size`, `opKernel_plam_size`: every slot is at most `2^99` in absolute value and
  the sum of the absolute values of a row is at most the cap `opLamFCap κ`, `opLamPCap f`.
* `opLamFScale`, `opLamPScale`, `opKernel_lam_rows`, `opKernel_plam_rows`: the same sums are at
  most `opLamFScale κ * 2^80`, `opLamPScale f * 2^80`, with the factor `2^(e - 80)` of the
  exponent `e` of the cap: the form of the field `rows` of `SeriesNear`.

## The distances, family by family

For a family `κ` of the program, a column `l` and a slot `i`, the hypothesis `h` of
`abs_signedSlot_opKernel_lam_div_sub_le` (table `opBinomField`, `L = 150`) and of
`abs_signedSlot_opKernel_plam_div_sub_le` (table `opBinomProfile`, `L = 350`, the family
`opProfileKind f`, which is `0, 1, 13, 14, 6, 7, 8` for `f = 0, …, 6`) is:

* `κ = 0, 1, 2, 3, 4, 5, 13, 14`: `abs_angEntry_zero_sub_le hcb 80 l i`, …,
  `abs_angEntry_fourteen_sub_le hcb 80 l i` (`AngularRowSound.lean`), with the distance
  `1 / 2 ^ (80 + 1)` from the exact row named there (`profScalarLaurent`,
  `profScalarDerivLaurent`, `μ_l profScalarLaurent`, …) and `hcb` one of the two facts above;
* `κ = 6, …, 12`: the equalities `angEntry_six_div`, …, `angEntry_twelve_div`
  (`AngularRowExact.lean`; `profSwirlLaurent`, `profSwirlDerivLaurent`, `profSwirlQuotLaurent`,
  `evenSwirlLapLaurent`, `pressLaurent`, `sinLaurent (2 L) (2 l) 1`, `pressDerivLaurent`), with
  the distance `0` (the families `6`, `7`, `10`, `11` ask for `0 < 80`).

## Relations

`signedSlot_opKernel_lam`, `signedSlot_opKernel_plam`, `opBinomField_eq`, `opBinomProfile_eq`
(`Instance.lean`); `opLamF_size`, `opLamP_size`, `opLamFCap`, `opLamPCap` (`LamSizes.lean`);
`opProfileKind` (`Exact/InverseResidual/NovemberOperator.lean`); `angEntry`
(`Exact/InverseResidual/AngularRowPrograms.lean`); `angEntry_parity`, `angParity`
(`Exact/InverseResidual/AngularRowParity.lean`); `le_two_pow_sub_mul_two_pow`
(`Exact/InverseResidual/PowerCaps.lean`). The distances and the sizes supply the
fields `near` and `rows` of the records `SeriesNear` of the leaves
(`Exact/InverseResidual/OperatorLeafNear.lean`); the parities are those that the rows of the
program need for the sine rule.

## What stays open

Nothing for the stored angular rows. The distances are not written out for the 20 families in
this module: each is the transfer lemma with one of the fifteen general lemmas of the table
above, applied where a leaf needs it (`LeafRounded.lean`, `LeafMoved.lean`). The records
`SeriesNear` of the series are in `LeafFacts.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The two tables and the families of the profile -/

/-- The table of the fields of the record holds the central binomial coefficients up to
`2 · 150`: the hypothesis `hcb` of the general lemmas on the angular rows. -/
theorem opBinomField_centralBinom : ∀ k ≤ 2 * 150, opBinomField k = Nat.centralBinom k :=
  fun k hk ↦ opBinomField_eq (by omega)

/-- The table of the profile of the record holds the central binomial coefficients up to
`2 · 350`: the hypothesis `hcb` of the general lemmas on the angular rows. -/
theorem opBinomProfile_centralBinom :
    ∀ k ≤ 2 * 350, opBinomProfile k = Nat.centralBinom k :=
  fun k hk ↦ opBinomProfile_eq (by omega)

/-- The family of the program that the family `f < 7` of the profile reads is one of the 15
families. -/
theorem opProfileKind_lt {f : ℕ} (hf : f < 7) : opProfileKind f < 15 := by
  interval_cases f <;> decide

/-! ### The distances -/

/-- **A slot of a stored angular row of the fields against a real number.** For the 13
families, the 150 columns and the 601 slots: the slot over `2^80` is as near to `R` as the
entry `angEntry opBinomField 80 150 κ l i` of the program over `2^80`. -/
theorem abs_signedSlot_opKernel_lam_div_sub_le {κ : ℕ} (hκ : κ < 13) (l : Fin 150) {i : ℕ}
    (hi : i < 601) {R η : ℝ}
    (h : |(angEntry opBinomField 80 150 κ l i : ℝ) / 2 ^ 80 - R| ≤ η) :
    |(signedSlot 224 i (opKernel.lam κ l) : ℝ) / 2 ^ 80 - R| ≤ η := by
  rw [signedSlot_opKernel_lam hκ l.isLt hi]
  exact h

/-- **A slot of a stored angular row of the profile against a real number.** For the 7
families, the 350 columns and the 1401 slots: the slot over `2^80` is as near to `R` as the
entry `angEntry opBinomProfile 80 350 (opProfileKind f) l i` of the program over `2^80`. -/
theorem abs_signedSlot_opKernel_plam_div_sub_le {f : ℕ} (hf : f < 7) (l : Fin 350) {i : ℕ}
    (hi : i < 1401) {R η : ℝ}
    (h : |(angEntry opBinomProfile 80 350 (opProfileKind f) l i : ℝ) / 2 ^ 80 - R| ≤ η) :
    |(signedSlot 224 i (opKernel.plam f l) : ℝ) / 2 ^ 80 - R| ≤ η := by
  rw [signedSlot_opKernel_plam hf l.isLt hi]
  exact h

/-! ### The parities -/

/-- **The stored angular rows of the fields have the parity of their family**: a nonzero slot
`i < 601` of the row of the family `κ < 13` and the column `l < 150` has
`i % 2 = angParity κ`. -/
theorem signedSlot_opKernel_lam_parity {κ l i : ℕ} (hκ : κ < 13) (hl : l < 150)
    (hi : i < 601) : signedSlot 224 i (opKernel.lam κ l) ≠ 0 → i % 2 = angParity κ := by
  rw [signedSlot_opKernel_lam hκ hl hi]
  exact angEntry_parity (by omega)

/-- **The stored angular rows of the profile have the parity of their family**: a nonzero slot
`i < 1401` of the row of the family `f < 7` and the column `l < 350` has
`i % 2 = angParity (opProfileKind f)`. -/
theorem signedSlot_opKernel_plam_parity {f l i : ℕ} (hf : f < 7) (hl : l < 350)
    (hi : i < 1401) :
    signedSlot 224 i (opKernel.plam f l) ≠ 0 → i % 2 = angParity (opProfileKind f) := by
  rw [signedSlot_opKernel_plam hf hl hi]
  exact angEntry_parity (opProfileKind_lt hf)

/-! ### The sizes -/

/-- **The size of a stored angular row of the fields of the record**: every slot is at most
`2^99` in absolute value, and the sum of the absolute values of the 601 slots is at most the
cap of the family. -/
theorem opKernel_lam_size {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    (∀ q < 601, |signedSlot 224 q (opKernel.lam κ l)| ≤ 2 ^ 99) ∧
      ∑ q ∈ range 601, |signedSlot 224 q (opKernel.lam κ l)| ≤ (opLamFCap κ : ℤ) :=
  opLamF_size hκ hl

/-- **The size of a stored angular row of the profile of the record**: every slot is at most
`2^99` in absolute value, and the sum of the absolute values of the 1401 slots is at most the
cap of the family. -/
theorem opKernel_plam_size {f l : ℕ} (hf : f < 7) (hl : l < 350) :
    (∀ q < 1401, |signedSlot 224 q (opKernel.plam f l)| ≤ 2 ^ 99) ∧
      ∑ q ∈ range 1401, |signedSlot 224 q (opKernel.plam f l)| ≤ (opLamPCap f : ℤ) :=
  opLamP_size hf hl

/-! ### The sizes over the grid `2^80` -/

/-- The factor of the sizes of the stored angular rows of the family `κ` of the fields over
the grid `2^80`: `2^(e - 80)` for the exponent `e` of the cap `opLamFCap κ`, which is `1` for
the two exponents below `80`. -/
def opLamFScale (κ : ℕ) : ℤ :=
  2 ^ (List.getD [81, 88, 97, 77, 78, 86, 81, 89, 89, 98, 81, 81, 89] κ 0 - 80)

/-- The factor of the sizes of the stored angular rows of the family `f` of the profile over
the grid `2^80`: `2^(e - 80)` for the exponent `e` of the cap `opLamPCap f`, which is `1` for
the two exponents below `80`. -/
def opLamPScale (f : ℕ) : ℤ := 2 ^ (List.getD [81, 89, 78, 79, 81, 90, 90] f 0 - 80)

/-- **The sizes of the stored angular rows of the fields in the form of the leaves**: the sum
of the absolute values of the 601 slots of a row is at most `opLamFScale κ * 2^80`, the form of
the field `rows` of `SeriesNear`. -/
theorem opKernel_lam_rows {κ l : ℕ} (hκ : κ < 13) (hl : l < 150) :
    ∑ q ∈ range 601, |signedSlot 224 q (opKernel.lam κ l)| ≤ opLamFScale κ * 2 ^ 80 :=
  le_two_pow_sub_mul_two_pow 80 (opKernel_lam_size hκ hl).2

/-- **The sizes of the stored angular rows of the profile in the form of the leaves**: the sum
of the absolute values of the 1401 slots of a row is at most `opLamPScale f * 2^80`, the form
of the field `rows` of `SeriesNear`. -/
theorem opKernel_plam_rows {f l : ℕ} (hf : f < 7) (hl : l < 350) :
    ∑ q ∈ range 1401, |signedSlot 224 q (opKernel.plam f l)| ≤ opLamPScale f * 2 ^ 80 :=
  le_two_pow_sub_mul_two_pow 80 (opKernel_plam_size hf hl).2

end NavierStokes.Nonuniqueness.Exact.November
