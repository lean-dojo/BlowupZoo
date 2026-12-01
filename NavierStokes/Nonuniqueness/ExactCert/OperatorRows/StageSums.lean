/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.Instance
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageChecks

/-!
# The weighted sums of the data rows of the 18 fields of the operator family

## Motivation

The first stages of the row program of the operator family of (4.77) of arXiv:2509.25116v3
(p. 43) are sums of the data rows of the 18 even inverse fields of the November data against
node values of families of modes. Their fits in the slots, their distances from the exact
stages and their sizes are stated with weighted sums of the absolute values of the data. How
large are these sums for the November rows?

## The idea

One kernel check for each array of rows and each weight of a family of modes that reads it:
`weightedBlockCheck` compares, for each of the 18 fields, the weighted sum of the absolute
values of its block of 150 slots with a cap. The caps are natural numbers `c · 2^s` with
`c ≤ 64`: the sums of an interpreter run of the same program, rounded up to six bits. The
kernel checks them, so the run is not trusted. A column sum is at most the sum of its block,
and the caps are below the limits of the fits of the first stages (`opCap_fit_fields`,
`opCap_fit_tables`).

## Main results

One example (the November data). All are kernel checks.

* `opStageRad_one`, `opStageRad_deriv`, `opStageRad_deriv2`, and the same for `opStagePol` and
  `opStageSw`: the radial, polar and swirl rows with the weights `1`, `2m + 2`, `(2m + 2)²`.
* `opStagePr`: the pressure rows with the weight `2m + 1`.
* `opStageTab0`, `opStageTab1`, `opStageTab2`: the three components of the stored tables with
  the weight `1`.
* `opCap_fit_fields`, `opCap_fit_tables`: the caps are below the limits of the fits,
  `(2^62 + 1) cap + 2^84 < 2^185` for the fields and `484 (2^62 + 1) cap + 2^21 < 2^143` for
  the tables.

## Relations

`weightedBlockCheck`, `slotWeightSum_le_of_check`, `weighted_col_le_of_check` and the weights
(`Exact/InverseResidual/OperatorStageChecks.lean`); `opKernel` (`Instance.lean`). The sums are
the numbers of `stageSum_fit_of_cap`, `DataNear.sum_abs_radEntry_sub_le` and the lemmas next to
it (`OperatorStageEntries.lean`) and of `DataNear.abs_radRow_le` and the lemmas next to it
(`OperatorStageSizes.lean`). The profile is in `StageSumsProfile.lean`.

## What stays open

Nothing for these checks. The first stages of the record of the November data are stated in
`StageNear.lean` for the eight kinds of stages, with the cap of any passed check, and in
`NodeStages.lean` for the 23 entries with the checks and the caps of this module.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.Nonuniqueness.Exact.InverseResidual

/-! ### The caps -/

/-- The caps of the blocks of the radial rows with the weight `1`. -/
def opCapRadOne (j : ℕ) : ℕ :=
  List.getD [36 * 2 ^ 99, 57 * 2 ^ 96, 61 * 2 ^ 95, 39 * 2 ^ 96, 50 * 2 ^ 96, 58 * 2 ^ 95,
    60 * 2 ^ 95, 36 * 2 ^ 96, 37 * 2 ^ 96, 52 * 2 ^ 95, 36 * 2 ^ 95, 38 * 2 ^ 95, 48 * 2 ^ 95,
    51 * 2 ^ 94, 37 * 2 ^ 95, 58 * 2 ^ 94, 50 * 2 ^ 94, 36 * 2 ^ 94] j 0

/-- The caps of the blocks of the radial rows with the weight `2m + 2`. -/
def opCapRadDeriv (j : ℕ) : ℕ :=
  List.getD [36 * 2 ^ 104, 49 * 2 ^ 101, 35 * 2 ^ 100, 61 * 2 ^ 100, 42 * 2 ^ 101, 48 * 2 ^ 100,
    50 * 2 ^ 100, 33 * 2 ^ 101, 36 * 2 ^ 101, 48 * 2 ^ 100, 33 * 2 ^ 100, 39 * 2 ^ 100,
    48 * 2 ^ 100, 44 * 2 ^ 99, 36 * 2 ^ 100, 57 * 2 ^ 99, 57 * 2 ^ 99, 58 * 2 ^ 98] j 0

/-- The caps of the blocks of the radial rows with the weight `(2m + 2)²`. -/
def opCapRadDeriv2 (j : ℕ) : ℕ :=
  List.getD [63 * 2 ^ 109, 39 * 2 ^ 107, 42 * 2 ^ 105, 47 * 2 ^ 106, 33 * 2 ^ 107, 33 * 2 ^ 106,
    35 * 2 ^ 106, 49 * 2 ^ 106, 57 * 2 ^ 106, 38 * 2 ^ 106, 45 * 2 ^ 105, 60 * 2 ^ 105,
    39 * 2 ^ 106, 35 * 2 ^ 105, 54 * 2 ^ 105, 42 * 2 ^ 105, 48 * 2 ^ 105, 45 * 2 ^ 104] j 0

/-- The caps of the blocks of the polar rows with the weight `1`. -/
def opCapPolOne (j : ℕ) : ℕ :=
  List.getD [36 * 2 ^ 105, 49 * 2 ^ 102, 63 * 2 ^ 100, 58 * 2 ^ 101, 40 * 2 ^ 102, 40 * 2 ^ 101,
    40 * 2 ^ 101, 56 * 2 ^ 101, 63 * 2 ^ 101, 39 * 2 ^ 101, 43 * 2 ^ 100, 57 * 2 ^ 100,
    40 * 2 ^ 101, 39 * 2 ^ 100, 52 * 2 ^ 100, 38 * 2 ^ 100, 39 * 2 ^ 100, 46 * 2 ^ 99] j 0

/-- The caps of the blocks of the polar rows with the weight `2m + 2`. -/
def opCapPolDeriv (j : ℕ) : ℕ :=
  List.getD [63 * 2 ^ 110, 39 * 2 ^ 108, 40 * 2 ^ 106, 46 * 2 ^ 107, 64 * 2 ^ 107, 60 * 2 ^ 106,
    63 * 2 ^ 106, 45 * 2 ^ 107, 53 * 2 ^ 107, 33 * 2 ^ 107, 35 * 2 ^ 106, 50 * 2 ^ 106,
    35 * 2 ^ 107, 64 * 2 ^ 105, 44 * 2 ^ 106, 61 * 2 ^ 105, 37 * 2 ^ 106, 40 * 2 ^ 105] j 0

/-- The caps of the blocks of the polar rows with the weight `(2m + 2)²`. -/
def opCapPolDeriv2 (j : ℕ) : ℕ :=
  List.getD [39 * 2 ^ 117, 47 * 2 ^ 114, 42 * 2 ^ 112, 56 * 2 ^ 113, 38 * 2 ^ 114, 34 * 2 ^ 113,
    36 * 2 ^ 113, 53 * 2 ^ 113, 63 * 2 ^ 113, 40 * 2 ^ 113, 39 * 2 ^ 112, 58 * 2 ^ 112,
    42 * 2 ^ 113, 39 * 2 ^ 112, 53 * 2 ^ 112, 33 * 2 ^ 112, 45 * 2 ^ 112, 51 * 2 ^ 111] j 0

/-- The caps of the blocks of the swirl rows with the weight `1`. -/
def opCapSwOne (j : ℕ) : ℕ :=
  List.getD [34 * 2 ^ 93, 51 * 2 ^ 91, 34 * 2 ^ 92, 56 * 2 ^ 91, 58 * 2 ^ 91, 57 * 2 ^ 91,
    54 * 2 ^ 91, 51 * 2 ^ 91, 42 * 2 ^ 91, 40 * 2 ^ 91, 39 * 2 ^ 91, 33 * 2 ^ 91, 56 * 2 ^ 90,
    43 * 2 ^ 90, 56 * 2 ^ 90, 48 * 2 ^ 90, 45 * 2 ^ 90, 37 * 2 ^ 90] j 0

/-- The caps of the blocks of the swirl rows with the weight `2m + 2`. -/
def opCapSwDeriv (j : ℕ) : ℕ :=
  List.getD [33 * 2 ^ 98, 37 * 2 ^ 96, 33 * 2 ^ 96, 61 * 2 ^ 95, 38 * 2 ^ 96, 38 * 2 ^ 96,
    39 * 2 ^ 96, 40 * 2 ^ 96, 35 * 2 ^ 96, 33 * 2 ^ 96, 33 * 2 ^ 96, 61 * 2 ^ 95, 51 * 2 ^ 95,
    51 * 2 ^ 94, 54 * 2 ^ 95, 51 * 2 ^ 95, 49 * 2 ^ 95, 48 * 2 ^ 94] j 0

/-- The caps of the blocks of the swirl rows with the weight `(2m + 2)²`. -/
def opCapSwDeriv2 (j : ℕ) : ℕ :=
  List.getD [36 * 2 ^ 104, 36 * 2 ^ 102, 45 * 2 ^ 101, 42 * 2 ^ 101, 33 * 2 ^ 102, 57 * 2 ^ 101,
    56 * 2 ^ 101, 62 * 2 ^ 101, 59 * 2 ^ 101, 49 * 2 ^ 101, 46 * 2 ^ 101, 47 * 2 ^ 101,
    43 * 2 ^ 101, 64 * 2 ^ 99, 44 * 2 ^ 101, 40 * 2 ^ 101, 42 * 2 ^ 101, 60 * 2 ^ 99] j 0

/-- The caps of the blocks of the pressure rows with the weight `2m + 1`. -/
def opCapPr (j : ℕ) : ℕ :=
  List.getD [59 * 2 ^ 104, 49 * 2 ^ 102, 51 * 2 ^ 101, 62 * 2 ^ 101, 42 * 2 ^ 102, 56 * 2 ^ 101,
    55 * 2 ^ 101, 33 * 2 ^ 102, 33 * 2 ^ 102, 44 * 2 ^ 101, 35 * 2 ^ 101, 39 * 2 ^ 101,
    39 * 2 ^ 101, 47 * 2 ^ 100, 59 * 2 ^ 100, 56 * 2 ^ 100, 62 * 2 ^ 100, 59 * 2 ^ 99] j 0

/-- The caps of the blocks of the first component of the stored tables with the weight `1`. -/
def opCapTab0 (j : ℕ) : ℕ :=
  List.getD [42 * 2 ^ 33, 36 * 2 ^ 32, 46 * 2 ^ 31, 53 * 2 ^ 31, 54 * 2 ^ 31, 50 * 2 ^ 31,
    52 * 2 ^ 31, 55 * 2 ^ 31, 56 * 2 ^ 31, 47 * 2 ^ 31, 43 * 2 ^ 31, 47 * 2 ^ 31, 48 * 2 ^ 31,
    33 * 2 ^ 31, 42 * 2 ^ 31, 39 * 2 ^ 31, 42 * 2 ^ 31, 55 * 2 ^ 30] j 0

/-- The caps of the blocks of the second component of the stored tables with the weight `1`. -/
def opCapTab1 (j : ℕ) : ℕ :=
  List.getD [37 * 2 ^ 32, 53 * 2 ^ 31, 42 * 2 ^ 31, 36 * 2 ^ 31, 38 * 2 ^ 31, 41 * 2 ^ 31,
    40 * 2 ^ 31, 39 * 2 ^ 31, 37 * 2 ^ 31, 40 * 2 ^ 31, 40 * 2 ^ 31, 37 * 2 ^ 31, 35 * 2 ^ 31,
    58 * 2 ^ 30, 37 * 2 ^ 31, 36 * 2 ^ 31, 34 * 2 ^ 31, 49 * 2 ^ 30] j 0

/-- The caps of the blocks of the third component of the stored tables with the weight `1`. -/
def opCapTab2 (j : ℕ) : ℕ :=
  List.getD [52 * 2 ^ 29, 43 * 2 ^ 29, 54 * 2 ^ 28, 54 * 2 ^ 28, 34 * 2 ^ 29, 52 * 2 ^ 28,
    51 * 2 ^ 28, 53 * 2 ^ 28, 51 * 2 ^ 28, 54 * 2 ^ 28, 53 * 2 ^ 28, 51 * 2 ^ 28, 47 * 2 ^ 28,
    48 * 2 ^ 28, 50 * 2 ^ 28, 47 * 2 ^ 28, 46 * 2 ^ 28, 39 * 2 ^ 28] j 0

/-! ### The checks of the blocks -/

/-- Kernel check: the blocks of the radial rows of the 18 fields with the weight `1`. -/
theorem opStageRad_one :
    weightedBlockCheck 186 300 150 18 opKernel.rad stageWOne opCapRadOne = true := by
  cega

/-- Kernel check: the blocks of the radial rows of the 18 fields with the weight `2m + 2`. -/
theorem opStageRad_deriv :
    weightedBlockCheck 186 300 150 18 opKernel.rad stageWDeriv opCapRadDeriv = true := by
  cega

/-- Kernel check: the blocks of the radial rows of the 18 fields with the weight `(2m + 2)²`. -/
theorem opStageRad_deriv2 :
    weightedBlockCheck 186 300 150 18 opKernel.rad stageWDeriv2 opCapRadDeriv2 = true := by
  cega

/-- Kernel check: the blocks of the polar rows of the 18 fields with the weight `1`. -/
theorem opStagePol_one :
    weightedBlockCheck 186 301 150 18 opKernel.pol stageWOne opCapPolOne = true := by
  cega

/-- Kernel check: the blocks of the polar rows of the 18 fields with the weight `2m + 2`. -/
theorem opStagePol_deriv :
    weightedBlockCheck 186 301 150 18 opKernel.pol stageWDeriv opCapPolDeriv = true := by
  cega

/-- Kernel check: the blocks of the polar rows of the 18 fields with the weight `(2m + 2)²`. -/
theorem opStagePol_deriv2 :
    weightedBlockCheck 186 301 150 18 opKernel.pol stageWDeriv2 opCapPolDeriv2 = true := by
  cega

/-- Kernel check: the blocks of the swirl rows of the 18 fields with the weight `1`. -/
theorem opStageSw_one :
    weightedBlockCheck 186 300 150 18 opKernel.sw stageWOne opCapSwOne = true := by
  cega

/-- Kernel check: the blocks of the swirl rows of the 18 fields with the weight `2m + 2`. -/
theorem opStageSw_deriv :
    weightedBlockCheck 186 300 150 18 opKernel.sw stageWDeriv opCapSwDeriv = true := by
  cega

/-- Kernel check: the blocks of the swirl rows of the 18 fields with the weight `(2m + 2)²`. -/
theorem opStageSw_deriv2 :
    weightedBlockCheck 186 300 150 18 opKernel.sw stageWDeriv2 opCapSwDeriv2 = true := by
  cega

/-- Kernel check: the blocks of the pressure rows of the 18 fields with the weight `2m + 1`. -/
theorem opStagePr :
    weightedBlockCheck 186 300 150 18 opKernel.pr stageWOdd opCapPr = true := by
  cega

/-- Kernel check: the blocks of the first component of the stored tables with the weight `1`. -/
theorem opStageTab0 :
    weightedBlockCheck 144 301 150 18 (opKernel.tab 0) stageWOne opCapTab0 = true := by
  cega

/-- Kernel check: the blocks of the second component of the stored tables with the weight
`1`. -/
theorem opStageTab1 :
    weightedBlockCheck 144 301 150 18 (opKernel.tab 1) stageWOne opCapTab1 = true := by
  cega

/-- Kernel check: the blocks of the third component of the stored tables with the weight `1`. -/
theorem opStageTab2 :
    weightedBlockCheck 144 301 150 18 (opKernel.tab 2) stageWOne opCapTab2 = true := by
  cega

/-! ### The caps against the limits of the fits -/

/-- **The caps of the rows of the fields are below the limit of the fits** of their first
stages: `(2^62 + 1) cap + 2^84 < 2^185` for the ten cap functions and every field. A kernel
check. -/
theorem opCap_fit_fields :
    ∀ c ∈ [opCapRadOne, opCapRadDeriv, opCapRadDeriv2, opCapPolOne, opCapPolDeriv,
      opCapPolDeriv2, opCapSwOne, opCapSwDeriv, opCapSwDeriv2, opCapPr],
      ∀ j < 18, (2 ^ 62 + 1) * c j + 2 ^ 84 < 2 ^ 185 := by
  cega

/-- **The caps of the tables are below the limit of the fits** of their first stages:
`484 ((2^62 + 1) cap) + 2^21 < 2^143` for the three cap functions and every field. A kernel
check. -/
theorem opCap_fit_tables :
    ∀ c ∈ [opCapTab0, opCapTab1, opCapTab2],
      ∀ j < 18, 484 * ((2 ^ 62 + 1) * c j) + 2 ^ 21 < 2 ^ 143 := by
  cega

end NavierStokes.Nonuniqueness.Exact.November
