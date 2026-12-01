/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.MassFamilyPrograms
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.AuxiliaryWideRows
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenWideRows
public import CAS.Numerics.Tactic

/-!
# The kernel programs of the mass pairings of the trial of (4.87) with the eigenfunction

## Motivation

(4.87) of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1, p. 43) projects the trial `w̄`
of the authors' file `up_w.mat` off the eigenfunction: `w⊥ = w̄ - ⟨w̄, v̄⟩ v̄`. The bound of
`‖∇w⊥‖²` needs the pairing `⟨w̄, v̄⟩` to be small. Which programs does the kernel run for the
mass pairing of the trial with the stored eigenfunction, and for the mass of the trial?

## The idea

The trial and the eigenfunction are a family of two fields of the mass programs. The rows of
the trial are exact numerators on the grid `2⁻¹¹¹` in slots of 186 bits, so its first stage is
rounded by `2⁵⁹`, as for the 25 odd inverse fields. The rows of the eigenfunction are on the
grid `2⁻¹²⁷` in slots of 202 bits, so its first stage is rounded by `2⁷⁵`. Both rounded rows are
on the grid `2⁻⁵²`. The general programs of `Exact/OddFields/MassFamilyPrograms.lean` are
applied to these rows with `n = 2`: no new program is written. A batch is a 2 by 2 integer
matrix: the mass of the trial, the pairing in both orders, and the mass of the eigenfunction.

This module has definitions only, so that a change in a proof does not make the kernel repeat a
check.

## Main results

Definitions only (one example, the trial and the eigenfunction of the November data).

* `auxiliaryMassRow`: the rounded first-stage row of the trial (field `0`) and of the
  eigenfunction (every other field) for component `c` at the `β` row `a`.
* `auxiliaryMassCheck`: the check of batch `t` against a stored value, `massCheckOf 2` for
  these rows.
* `auxiliaryMassSumsOf`: the stored value of batch `t`, for compiled code, `massSumsFor 2` for
  these rows.

## Relations

`snocRow`, `massCheckOf`, `massSumsFor` are of `Exact/OddFields/MassFamilyPrograms.lean`, and
`rowStage` is of `Exact/OddFields/StagePrograms.lean`. The rows are `auxiliaryRad`,
`auxiliarySw` (`AuxiliaryWideRows.lean`) and `eigenRad`, `eigenSw` (`EigenWideRows.lean`). The
row of the eigenfunction is the one of `crossRow` (`CrossPrograms.lean`), so its mass is
computed a second time here; `AuxiliaryMassFinal.lean` uses the first computation. The batches
are `AuxiliaryMassRows00.lean` to `AuxiliaryMassRows75.lean` with `AuxiliaryMassSums.lean`
(`Computation/Exact/generate-odd-mass.py`); their checks call `cega`, which this module imports
for them.

## What stays open

Nothing is proved in this module. What the stored values bound is stated in
`AuxiliaryMassFinal.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.OddFields

open NavierStokes.SpectralProfile (trigTableLiteral606)

/-- The rounded first-stage row of the field `j` and component `c` at the `β` row `a` of the
mass rule, for the family of two fields: the trial of (4.87) for `j = 0` (the first stage in
slots of 186 bits, rounded by `2⁵⁹`), and the stored eigenfunction for every other `j` (the
first stage in slots of 202 bits, rounded by `2⁷⁵`). Both rows are on the grid `2⁻⁵²`. -/
def auxiliaryMassRow : ℕ → ℕ → ℕ → ℕ :=
  snocRow 1
    (fun _ ↦ rowStage 186 59 trigTableLiteral606 (fun _ ↦ auxiliaryRad) (fun _ ↦ auxiliarySw) 0)
    (rowStage 202 75 trigTableLiteral606 (fun _ ↦ eigenRad) (fun _ ↦ eigenSw) 0)

/-- **The check of batch `t` of the trial with the eigenfunction.** The four partial sums of the
batch are within `2²⁷²` of `2²⁷²` times the signed slots of width `128` of `S`, slot `2 i + j`
for the fields `i`, `j`: `massCheckOf 2` for the rows `auxiliaryMassRow`. -/
def auxiliaryMassCheck (t S : ℕ) : Bool :=
  massCheckOf 2 auxiliaryMassRow t S

/-- The stored value of batch `t` of the trial with the eigenfunction: the four partial sums of
the batch divided by `2²⁷²` and rounded, in signed slots of width `128`. Compiled code computes
it once; it proves nothing, and the kernel tests it with `auxiliaryMassCheck`. -/
def auxiliaryMassSumsOf (t : ℕ) : ℕ :=
  massSumsFor 2 auxiliaryMassRow t

end NavierStokes.Nonuniqueness.Exact.OddFields
