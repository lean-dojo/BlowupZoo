/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals

/-!
# The mass programs of a family of stored odd fields, given by its rounded rows

## Motivation

(4.81), (4.82) and (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) need
mass pairings `∫ ⟨v_i, v_j⟩` of several families of stored odd fields: the 25 odd inverse
fields, the same fields with the eigenfunction, the trial of (4.87) with the eigenfunction.
Which kernel programs do these families share, and how is a family with one more field
written?

## The idea

A family enters the mass programs only through its rounded first-stage rows `X j c a` (field
`j`, component `c`, `β` row `a` of the mass rule, 150 slots of 127 bits on one grid) and its
number `n` of fields. The `β` rows `1` to `303` of the rule are cut into 76 batches of four rows
(the last one has three). A batch is the weighted sum of its row Gram matrices, an `n` by `n`
integer matrix; its stored value is that matrix divided by `2²⁷²` and rounded, computed once by
compiled code, and the check of the batch is that the kernel finds every entry within `2²⁷²` of
`2²⁷²` times the stored value. These three programs are written here once, for all rows.

A family with one more field at the end has the rows `snocRow n X Y`: the row `X j c a` for a
field `j < n`, and the row `Y c a` of the new field for every other index.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (all families of rows, all numbers of fields).

* `snocRow`: the rows of a family with one more field at the end.
* `massPartialOf`, `massCheckOf`: the partial sums of batch `t` and their check against a
  stored value.
* `massSumsFor`: the stored value of batch `t`, for compiled code.

## Relations

`rowPartialOf`, `rowPartialCheckOf`, `rowPartialArr`, `rowPartialSums` are those of
`Exact/Trial/MassRowPrograms.lean`, `massCol` is of `StagePrograms.lean`, `massRangeCount` is
level 8's (`Profile/FiniteRank/MassBound.lean`), and `trigTableLiteral606` is the literal of the
words of the rule 606 (`Profile/TrigTableLiterals.lean`). The programs of the 25 odd inverse
fields, `massPartial`, `massCheck`, `massSumsOf` (`ExactCert/OddFields/MassPrograms.lean`), are
the case `n = 25` of the rows `massRow`, and the rows `crossRow` of the pairings with the
eigenfunction (`ExactCert/OddFields/CrossPrograms.lean`) are `snocRow 25 massRow` of the row of
the eigenfunction; both links are proved in `ExactCert/OddFields/CrossFinal.lean` (an `example`
and `crossRow_eq_snocRow`). The family of the trial with the eigenfunction
(`ExactCert/OddFields/AuxiliaryMassPrograms.lean`) is written with these programs. What a
passing check proves is stated in `Exact/OddFields/MassFamily.lean`
(`abs_rowSumOf_sub_storedGramOf_le`).

## What stays open

Nothing here: a definition proves nothing. The two older families keep their own definitions,
because 152 checked batches are built against them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The rows of a family of `n` fields with one more field at the end: the row `X j c a` of
the field `j < n`, and the row `Y c a` of the new field for every `j ≥ n`. -/
def snocRow (n : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (Y : ℕ → ℕ → ℕ) (j c a : ℕ) : ℕ :=
  cond (Nat.blt j n) (X j c a) (Y c a)

/-- The weighted partial sum of the row Gram matrices of the fields `i`, `j` of a family with
the rows `X` over the `β` rows of batch `t` of the mass rule,
`1 + 4t ≤ a < 1 + 4t + massRangeCount t`. -/
def massPartialOf (X : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ → ℕ → ℤ :=
  rowPartialOf trigTableLiteral606 X massCol (1 + 4 * t) (massRangeCount t)

/-- **The check of batch `t` of a family of `n` fields.** The partial sums of the batch are
within `2²⁷²` of `2²⁷²` times the signed slots of width `128` of `S`, slot `n i + j` for the
fields `i`, `j`. -/
def massCheckOf (n : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (t S : ℕ) : Bool :=
  rowPartialCheckOf n 272 (fun m ↦ signedSlot 128 m S) (massPartialOf X t)

/-- The stored value of batch `t` of a family of `n` fields: the partial sums of the batch
divided by `2²⁷²` and rounded, in `n²` signed slots of width `128`. Compiled code computes it
once; it proves nothing, and the kernel tests it with `massCheckOf`. -/
def massSumsFor (n : ℕ) (X : ℕ → ℕ → ℕ → ℕ) (t : ℕ) : ℕ :=
  rowPartialSums n 272
    (rowPartialArr n trigTableLiteral606 X massCol (1 + 4 * t) (massRangeCount t))

end NavierStokes.Nonuniqueness.Exact.OddFields
