/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals
public import CAS.Numerics.ComputedLiteral
public meta import NavierStokes.Nonuniqueness.Exact.OddFields.GradientPrograms

/-!
# The kernel programs of the gradient rows at the sizes of the November data

## Motivation

(4.82) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, with other
numbers, a matrix above the gradient Gram matrix `D i j = ∫ ∑ₖ ⟨∂ₖΦ_i, ∂ₖΦ_j⟩` of the 25 odd
inverse fields. Which programs does the kernel run on the stored radial and swirl rows of
such fields, and in which batches?

## The idea

The general programs of `Exact/OddFields/GradientPrograms.lean` are applied to rows `rad`,
`sw` of the kind of `OddFields.rad`, `OddFields.sw`: exact numerators on the grid `2⁻¹¹¹` in
slots of 186 bits, for any number `n` of fields. The
first stages are rounded by `2⁵⁹` into slots of 127 bits. The rule is the trapezoid rule with
306 intervals in `β`: for 300 radial modes the row form of the gradient pairing is a theorem
from 304 intervals on, and the words of the rule 612 give the nodes of 306 intervals at their
even indices. The 307 rows `0` to `306` are cut into 77 batches of four rows; the last batch
runs one row past the end, where the weight is `0`. A batch is the weighted sum of the
row Gram matrices of its rows, an `n` by `n` integer matrix on the grid `2⁻²⁹⁹`: the sum of triple
`0` plus `2²⁰` times the sum of triple `1`. Its stored value is that matrix divided by
`2¹⁹²` and rounded, computed once by compiled code, and the check of the batch is that
the kernel finds every entry within `2¹⁹²` of `2¹⁹²` times the stored value.

The sums of odd reciprocals in the matrix of the swirl of triple `1` are read from a table of
302 slots of 204 bits. Compiled code computes the table when this module is elaborated, and
the kernel checks its slots one after the other.

Besides that one check this module has definitions only.

## Main results

Definitions only (all families of `n` stored odd fields with 300 radial modes given by rows
`rad`, `sw` of 150 slots of 186 bits; the 25 odd inverse fields of the November data are the
case `n = 25` with the rows `OddFields.rad`, `OddFields.sw`), and one kernel check.

* `gradientRow`: the rounded first-stage row of the triple `t`, field `j` and component `c` at
  the `β` row `a`.
* `oddReciprocalTable`, `oddReciprocalTable_check`: the table of the sums
  `∑ j < k, 2^195 / (2j+1)`, `k < 302`, and its kernel check.
* `gradientPartial`, `gradientCheck`: the partial sum of batch `t` and its check against a
  stored value.
* `gradientSumsOf`: the stored value of batch `t`, for compiled code.

## Relations

`gradientRowStage`, `gradientPartialOf`, `gradientPartialArr`, `oddReciprocalPack`,
`oddReciprocalCheck` are those of `Exact/OddFields/GradientPrograms.lean`; `rowPartialCheckOf`,
`rowPartialSums` those of `Exact/Trial/MassRowPrograms.lean`; `trigTableLiteral612` is the
literal of the words of the rule 612 (`Profile/TrigTableLiterals.lean`). The rows of the 25 odd
inverse fields are `rad`, `sw` of `WideRows.lean`. The twin for the mass form is
`MassPrograms.lean` of this folder, with its batches `MassRows00.lean` to `MassRows75.lean`.

## What stays open

Nothing is proved in this module but the check of the table. What the stored values of a
family bound is stated in `GradientFinal.lean` of `Exact/OddFields/`, and the batches of the 25
odd inverse fields are `GradRows00.lean` to `GradRows76.lean` with `GradSums.lean`
(`Computation/Exact/generate-odd-gradient.py`).
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral612)

/-- The rounded first-stage row of the triple `t`, field `j` and component `c` at the `β` row
`a` of the trapezoid rule with 306 intervals, for stored odd fields with 300 radial modes and
the rows `rad`, `sw`: the first stage in slots of 186 bits, rounded by `2⁵⁹` into slots of 127
bits. For numerators on the grid `2⁻¹¹¹` and the column sums `A`, `C` of the radial and the
swirl array, a slot stands for `2¹⁰⁵ (2A - Div A)`, the same row again and `2¹⁰⁵ (2C - Div C)`
in triple `0`, and for `2¹⁰⁴ A`, `2⁹⁶ d (Div A)` and `2¹⁰⁴ C` in triple `1`. Level 8's second
rounding by `2⁶²` leaves these numbers times `2⁴³`, `2⁴³`, `2⁴²`, `2³⁴`, `2⁴²`. -/
def gradientRow (rad sw : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  gradientRowStage 186 59 306 300 trigTableLiteral612 rad sw

/-- The table of the sums of odd reciprocals for the matrix of the swirl of triple `1`: 302
slots of width `204`, the slot `k` holding `∑ j < k, 2^195 / (2j+1)` with every quotient rounded
down. Computed during elaboration; the kernel tests it in `oddReciprocalTable_check`. -/
def oddReciprocalTable : ℕ :=
  computed_nat% (oddReciprocalPack 195 302)

/-- **The table of the sums of odd reciprocals passes its check**: its slot `0` is `0`, and for
every `k < 301` its slot `k + 1` is its slot `k` plus `2^195 / (2k+1)` rounded down. The kernel
reads the 302 slots. -/
theorem oddReciprocalTable_check : oddReciprocalCheck 195 302 oddReciprocalTable = true := by
  cega

/-- The weighted partial sum of the gradient rows of the fields `i`, `j` over the `β` rows of
batch `t`, `4t ≤ a < 4t + 4`: triple `0` plus `2²⁰` times triple `1`, on the grid `2⁻²⁹⁹` for
numerators on the grid `2⁻¹¹¹`. The rule has the rows `0` to `306`, so the batches are
`t < 77`, and the row `307` of the last batch has the weight `0`. -/
def gradientPartial (rad sw : ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℤ :=
  gradientPartialOf oddReciprocalTable 306 300 trigTableLiteral612 rad sw 186 59 (4 * t) 4

/-- **The check of batch `t` of `n` fields.** The partial sums of the batch are within `2¹⁹²`
of `2¹⁹²` times the signed slots of width `128` of `S`, slot `n i + j` for the fields `i`,
`j`. -/
def gradientCheck (n : ℕ) (rad sw : ℕ → ℕ → ℕ) (t S : ℕ) : Bool :=
  rowPartialCheckOf n 192 (fun m ↦ signedSlot 128 m S) (gradientPartial rad sw t)

/-- The stored value of batch `t` of `n` fields: the partial sums of the batch divided by
`2¹⁹²` and rounded, in `n²` signed slots of width `128`. Compiled code computes it once; it
proves nothing, and the kernel tests it with `gradientCheck`. -/
def gradientSumsOf (n : ℕ) (rad sw : ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  rowPartialSums n 192
    (gradientPartialArr n oddReciprocalTable 306 300 trigTableLiteral612 rad sw 186 59
      (4 * t) 4)

end NavierStokes.Nonuniqueness.Exact.OddFields
