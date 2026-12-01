/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageChecks

/-!
# The weighted sums of the data rows of the profile of the operator family

## Motivation

The first stages of the profile in the row program of the operator family of (4.77) of
arXiv:2509.25116v3 (p. 43) are sums of the 700 radial and swirl rows of the November profile
against node values of the sine modes, of their derivatives and of the transposed modes. Their
fits, their distances from the exact stages and their sizes are stated with weighted sums of
the absolute values of the data. How large are these sums for the November profile?

## The idea

One kernel check for each array of rows and each weight: `weightedBlockCheck` with one block of
350 slots compares the weighted sum of the absolute values of all slots with a cap. The caps
are natural numbers `c · 2^s` with `c ≤ 64`: the sums of an interpreter run of the same
program, rounded up to six bits. The kernel checks them, so the run is not trusted. A column
sum is at most the sum of the block, and the caps are below the limit of the fits of the first
stages (`opCap_fit_profile`).

## Main results

One example (the November data). All are kernel checks.

* `opStagePrad_one`, `opStagePrad_odd`, `opStagePrad_polar`, `opStagePrad_polarDeriv`: the
  radial rows with the weights `1`, `2m + 1`, `2i + 4` and the weight of the transposed
  derivatives.
* `opStagePsw_one`, `opStagePsw_odd`: the swirl rows with the weights `1` and `2m + 1`.
* `opCap_fit_profile`: the caps are below the limit of the fits,
  `(2^62 + 1) cap + 2^101 < 2^223`.

## Relations

`weightedBlockCheck`, `slotWeightSum_id_le_of_check`, `weighted_col_le_of_check` and the weights
(`Exact/InverseResidual/OperatorStageChecks.lean`); `opKernel` (`Instance.lean`). The sums are
the numbers of `stageSum_fit_of_cap`, `DataNear.sum_abs_pradEntry_sub_le` and the lemmas next
to it (`OperatorStageEntries.lean`) and of `DataNear.abs_pradRow_le` and the lemmas next to it
(`OperatorProfileSizes.lean`). The fields are in `StageSums.lean`.

## What stays open

Nothing for these checks. The first stages of the record of the November data are stated in
`StageNear.lean` for the eight kinds of stages, with the cap of any passed check, and in
`NodeStages.lean` for the 23 entries with the checks and the caps of this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The caps -/

/-- The cap of the radial rows of the profile with the weight `1`. -/
def opCapPradOne : ℕ → ℕ := fun _ ↦ 41 * 2 ^ 122

/-- The cap of the radial rows of the profile with the weight `2m + 1`. -/
def opCapPradOdd : ℕ → ℕ := fun _ ↦ 63 * 2 ^ 125

/-- The cap of the radial rows of the profile with the weight `2i + 4`. -/
def opCapPradPolar : ℕ → ℕ := fun _ ↦ 39 * 2 ^ 126

/-- The cap of the radial rows of the profile with the weight of the transposed derivatives. -/
def opCapPradPolarDeriv : ℕ → ℕ := fun _ ↦ 36 * 2 ^ 131

/-- The cap of the swirl rows of the profile with the weight `1`. -/
def opCapPswOne : ℕ → ℕ := fun _ ↦ 52 * 2 ^ 119

/-- The cap of the swirl rows of the profile with the weight `2m + 1`. -/
def opCapPswOdd : ℕ → ℕ := fun _ ↦ 56 * 2 ^ 121

/-! ### The checks -/

/-- Kernel check: the radial rows of the profile with the weight `1`. -/
theorem opStagePrad_one :
    weightedBlockCheck 224 700 350 1 opKernel.prad stageWOne opCapPradOne = true := by
  cega

/-- Kernel check: the radial rows of the profile with the weight `2m + 1`. -/
theorem opStagePrad_odd :
    weightedBlockCheck 224 700 350 1 opKernel.prad stageWOdd opCapPradOdd = true := by
  cega

/-- Kernel check: the radial rows of the profile with the weight `2i + 4`. -/
theorem opStagePrad_polar :
    weightedBlockCheck 224 700 350 1 opKernel.prad stageWPolar opCapPradPolar = true := by
  cega

/-- Kernel check: the radial rows of the profile with the weight of the transposed
derivatives. -/
theorem opStagePrad_polarDeriv :
    weightedBlockCheck 224 700 350 1 opKernel.prad stageWPolarDeriv opCapPradPolarDeriv =
      true := by
  cega

/-- Kernel check: the swirl rows of the profile with the weight `1`. -/
theorem opStagePsw_one :
    weightedBlockCheck 224 700 350 1 opKernel.psw stageWOne opCapPswOne = true := by
  cega

/-- Kernel check: the swirl rows of the profile with the weight `2m + 1`. -/
theorem opStagePsw_odd :
    weightedBlockCheck 224 700 350 1 opKernel.psw stageWOdd opCapPswOdd = true := by
  cega

/-! ### The caps against the limit of the fits -/

/-- **The caps of the rows of the profile are below the limit of the fits** of their first
stages: `(2^62 + 1) cap + 2^101 < 2^223` for the six caps. A kernel check. -/
theorem opCap_fit_profile :
    ∀ c ∈ [opCapPradOne, opCapPradOdd, opCapPradPolar, opCapPradPolarDeriv, opCapPswOne,
      opCapPswOdd], (2 ^ 62 + 1) * c 0 + 2 ^ 101 < 2 ^ 223 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
