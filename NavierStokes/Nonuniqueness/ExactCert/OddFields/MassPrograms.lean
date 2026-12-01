/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.StagePrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.WideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound
public import NavierStokes.Nonuniqueness.Profile.TrigTableLiterals

/-!
# The kernel programs of the mass rows of the 25 odd inverse fields of the November data

## Motivation

(4.81) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs a matrix above
the mass Gram matrix `H i j = ∫ ⟨Φ_i, Φ_j⟩` of the 25 odd inverse fields. Which programs does the
kernel run on the stored radial and swirl rows of these fields, and in which batches?

## The idea

The general programs of `Exact/OddFields/StagePrograms.lean` are applied to the rows
`OddFields.rad`, `OddFields.sw`: exact numerators on the grid `2⁻¹¹¹` in slots of 186 bits. The
first stage is rounded by `2⁵⁹` into slots of 127 bits. The `β` rows `1` to `303` of the mass
rule are cut into 76 batches of four rows (the last one has three), as for the even fields. A
batch is the weighted sum of its row Gram matrices, a 25 by 25 integer matrix; its stored value
is that matrix divided by `2²⁷²` and rounded, computed once by compiled code, and the check of
the batch is that the kernel finds every entry within `2²⁷²` of `2²⁷²` times the stored value.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (one example, the November data).

* `massRow`: the rounded first-stage row of field `j` and component `c` at the `β` row `a`.
* `massPartial`, `massCheck`: the partial sum of batch `t` and its check against a stored value.
* `massSumsOf`: the stored value of batch `t`, for compiled code.

## Relations

`rowStage` and `massCol` are those of `Exact/OddFields/StagePrograms.lean`; `rowPartialOf`,
`rowPartialCheckOf`, `rowPartialArr`, `rowPartialSums` those of
`Exact/Trial/MassRowPrograms.lean`; `massRangeCount` is level 8's
(`Profile/FiniteRank/MassBound.lean`), and `trigTableLiteral606` is the literal of the words of
the rule 606 (`Profile/TrigTableLiterals.lean`). The rows are `rad`, `sw` of `WideRows.lean`.
The even twin is `Exact/Trial/MassPrograms.lean`. The batches are `MassRows00.lean` to
`MassRows75.lean` of this folder.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The rounded first-stage row of field `j` and component `c` at the `β` row `a` of the mass
rule, for the 25 odd inverse fields of the November data: the first stage in slots of 186 bits,
rounded by `2⁵⁹` into slots of 127 bits. -/
def massRow : ℕ → ℕ → ℕ → ℕ :=
  rowStage 186 59 trigTableLiteral606 rad sw

/-- The weighted partial sum of the row Gram matrices of the fields `i`, `j` over the `β` rows
of batch `t`, `1 + 4t ≤ a < 1 + 4t + massRangeCount t`. -/
def massPartial (t : ℕ) : ℕ → ℕ → ℤ :=
  rowPartialOf trigTableLiteral606 massRow massCol (1 + 4 * t) (massRangeCount t)

/-- **The check of batch `t`.** The partial sums of the batch are within `2²⁷²` of `2²⁷²` times
the signed slots of width `128` of `S`, slot `25 i + j` for the fields `i`, `j`. -/
def massCheck (t S : ℕ) : Bool :=
  rowPartialCheckOf 25 272 (fun m ↦ signedSlot 128 m S) (massPartial t)

/-- The stored value of batch `t`: the partial sums of the batch divided by `2²⁷²` and rounded,
in `625` signed slots of width `128`. Compiled code computes it once; it proves nothing, and the
kernel tests it with `massCheck`. -/
def massSumsOf (t : ℕ) : ℕ :=
  rowPartialSums 25 272
    (rowPartialArr 25 trigTableLiteral606 massRow massCol (1 + 4 * t) (massRangeCount t))

end NavierStokes.Nonuniqueness.Exact.OddFields
