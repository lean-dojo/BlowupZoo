/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.Trial.MassRowPrograms
public import NavierStokes.Nonuniqueness.ExactCert.Interaction.WideRows
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.EvenMass.Columns
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.MassBound

/-!
# The programs of the mass Gram matrix of the even inverse fields of the November data

## Motivation

The bound (4.79) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) needs, through
Remark 8 (p. 33), a matrix above the Gram matrix `∫ ⟨φᵢ, φⱼ⟩` of the 18 even inverse fields over
`ℝ³`. Which program does the kernel run for these fields, and which numbers are stored?

## The idea

The fields are exact binary64 data: their rows are numerators on the grid `2⁻¹⁰³` in slots of 186
bits. The first stage of level 8's mass program is run in slots of 186 bits and rounded by
`2⁵⁹` into slots of 127 bits, and level 8's program for the angular Gram matrices takes over
(`Exact/Trial/MassRowPrograms.lean`). The `β` rows `1 ≤ a ≤ 303` of the mass rule are cut into
76 batches, `1 + 4t ≤ a < 1 + 4t + massRangeCount t`. For a batch the kernel checks that the
weighted partial sums of the row Gram matrices of the 18 fields are within `2²⁷²` of `2²⁷²` times
stored integers (`trialMassCheck`). The stored integers are computed by compiled code when the
module of the batch is elaborated (`trialMassSumsOf`).

This module has definitions only, so that a change in a proof does not make the kernel repeat a
batch.

## Main results

Definitions only (one example, the 18 even inverse fields of the November data).

* `trialMassRow j c a`: the rounded first-stage row of field `j` and component `c` at the `β` row
  `a`.
* `trialMassPartial t i j`: the weighted partial sum of batch `t` for the fields `i`, `j`.
* `trialMassCheck t S`: the check of batch `t` against the `324` signed slots of width `128` of
  `S`.
* `trialMassSumsOf t`: the stored value of batch `t`, for compiled code.

## Relations

The rows are `Exact.Interaction.rad`, `pol`, `sw` (`ExactCert/Interaction/WideRows.lean`), which
`Exact.Interaction.fieldRows` identifies with the fields `November.rawInverseEven`. The words of
the rule 606 and the columns of the angular Gram matrices are level 8's `trigTableLiteral606` and
`EvenMass.massCol`. Level 8's twin for its 19 fields of March is `massPartialCheck` with the
stored `EvenMass.massRowSums`. The modules of the batches are `ExactCert/TrialGram/`; the bound
of the mass that follows from the 76 checks is in `Exact/Trial/MassFinal.lean`.

## What stays open

Nothing here: a definition proves nothing.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.FiniteRank
open NavierStokes.Nonuniqueness.FiniteRank.EvenMass (massCol)
open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The rounded first-stage row of field `j` and component `c` at the `β` row `a` of the mass
rule, for the 18 even inverse fields of the November data: the first stage in slots of 186 bits,
rounded by `2⁵⁹` into slots of 127 bits. -/
def trialMassRow : ℕ → ℕ → ℕ → ℕ :=
  roundedRowStage 186 59 trigTableLiteral606 Interaction.rad Interaction.pol Interaction.sw

/-- The weighted partial sum of the row Gram matrices of the fields `i`, `j` over the `β` rows
of batch `t`, `1 + 4t ≤ a < 1 + 4t + massRangeCount t`. -/
def trialMassPartial (t : ℕ) : ℕ → ℕ → ℤ :=
  rowPartialOf trigTableLiteral606 trialMassRow massCol (1 + 4 * t) (massRangeCount t)

/-- **The check of batch `t`.** The partial sums of the batch are within `2²⁷²` of `2²⁷²` times
the signed slots of width `128` of `S`, slot `18 i + j` for the fields `i`, `j`. -/
def trialMassCheck (t S : ℕ) : Bool :=
  rowPartialCheckOf 18 272 (fun m ↦ signedSlot 128 m S) (trialMassPartial t)

/-- The stored value of batch `t`: the partial sums of the batch divided by `2²⁷²` and rounded,
in `324` signed slots of width `128`. Compiled code computes it once; it proves nothing, and the
kernel tests it with `trialMassCheck`. -/
def trialMassSumsOf (t : ℕ) : ℕ :=
  rowPartialSums 18 272
    (rowPartialArr 18 trigTableLiteral606 trialMassRow massCol (1 + 4 * t) (massRangeCount t))

end NavierStokes.Nonuniqueness.Exact.November
