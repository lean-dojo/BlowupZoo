/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.StageSums
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.StageSumsProfile
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.InstanceData
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorProfileSizes
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageCaps
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The first stages of the November record of the operator rows, with the caps of its checks

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms 23 first
stages at each node of the mesh. For the record `opKernel` of the November data the weighted
sums of the data rows are bounded by kernel checks. How far are the stages of this record from
the exact first stages, and how large are the exact stages, as numbers in the caps of the
checks?

## The idea

The lemmas of the stages hold for every record and bound distances and sizes by
`slotWeightSum`, a weighted sum of the absolute values of a block of slots, with real weights.
A passed `weightedBlockCheck` bounds this sum for natural weights by its cap, and the sum grows
with the weights. So each statement here takes a family of modes with real weights below the
natural weights of a passed check of the array that the stage reads, and has the cap of that
check in place of the sum. The numbers of the record (`150` columns of a field, `350` of the
profile, the grids `2^-103`, `2^-40`, `2^-120` of the data and `2^-80` of the stages) are
written out.

## Main results

All for the record `opKernel` (scope: example, the November data), every field `j < 18`, every
family of modes with a bound at `β` and every passed check of the array.

* `cast_opKernel_L`, `cast_opKernel_K`, `cast_opKernel_N₁`: the numbers `150`, `350`, `700` of
  the record as real numbers; `le_cap_of_field_check`, `le_cap_of_profile_check`,
  `le_cap_of_profile_size`: the step from the weighted sum of a block to the cap of a passed
  check inside the bounds of the stages, with these numbers.
* `opKernel_sum_abs_radEntry_sub_le`, `opKernel_sum_abs_polEntry_sub_le`,
  `opKernel_sum_abs_swEntry_sub_le`, `opKernel_sum_abs_prEntry_sub_le`,
  `opKernel_sum_abs_tabEntry_sub_le`, `opKernel_sum_abs_pradEntry_sub_le`,
  `opKernel_sum_abs_ppolEntry_sub_le`, `opKernel_sum_abs_pswEntry_sub_le`: the distances of the
  eight stages summed over the columns, `cap j / 2^165 + 150 / 2^81` for the fields.
* `opKernel_sum_abs_radRow_le`, `opKernel_sum_abs_polRow_le`, `opKernel_sum_abs_swRow_le`,
  `opKernel_sum_abs_prRow_le`, `opKernel_sum_abs_tabRow_le`, `opKernel_sum_abs_pradRow_le`,
  `opKernel_sum_abs_ppolRow_le`, `opKernel_sum_abs_pswRow_le`: the sizes of the eight exact
  stages summed over the columns, `cap j / 2^103` for the fields.
* `opKernel_fit_fields`, `opKernel_fit_profile`, `opKernel_fit_tables`: the fits of the stages
  (the hypotheses `hfit`, `hfits` of the eight statements `OperatorKernel.…_eq_zPack`) from a
  passed check, the weighted size of the coefficient function and the limit of the caps;
  `opKernel_fieldStage_zero_eq_zPack`, `opKernel_fieldStage_one_eq_zPack`,
  `opKernel_fieldStage_two_eq_zPack`, `opKernel_pressStage_eq_zPack`,
  `opKernel_tableStage_eq_zPack`, `opKernel_opStage_prad_eq_zPack`,
  `opKernel_opStage_psw_eq_zPack`: the stages of the record as packed rows.

## Relations

The checks and the caps: `opStageRad_one` to `opStageTab2` (`StageSums.lean`),
`opStagePrad_one` to `opStagePsw_odd` (`StageSumsProfile.lean`); `weightedBlockCheck`,
`slotWeightSum_le_of_check`, `slotWeightSum_id_le_of_check` and the weights
(`Exact/InverseResidual/OperatorStageChecks.lean`); the casts of the weights,
`slotWeightSum_le_cap`, `slotWeightSum_id_le_cap`, `le_div_of_mul_add_lt`, `mul_div_add_lt`
(`OperatorStageCaps.lean`); `opKernel_dataNear` (`InstanceData.lean`);
the eight lemmas `OperatorKernel.DataNear.sum_abs_…Entry_sub_le` and `slotWeightSum_le_of_le`
(`Exact/InverseResidual/OperatorStageEntries.lean`); `DataNear.abs_…Row_le`,
`sum_abs_le_of_weighted`, `sum_abs_le_of_weighted_add`
(`Exact/InverseResidual/OperatorStageSizes.lean`, `OperatorProfileSizes.lean`);
`stageSum_fit_of_cap`, `stageSum_lt_of_cap`, `stageSum_mul_fit_of_cap`,
`abs_coef_sub_le_of_abs_le` (`OperatorStageEntries.lean`); `weighted_col_le_of_nat`,
`weighted_col_le_of_check` (`OperatorStageChecks.lean`); `opKernel_fieldRows_lt`,
`opKernel_tab_lt`, `opKernel_profileRows_lt` (`InstanceData.lean`), `opKernel_wordsSound`
(`Instance.lean`), `abs_cos_two_mul_node_sub_le` (`Exact/InverseResidual/NodeModes.lean`);
`opStage_eq_zPack` (`StageSound.lean`), the eight statements `OperatorKernel.…_eq_zPack` and
`profStage_zero`, `_one`, `_two` (`OperatorStageSound.lean`); `opCap_fit_fields`,
`opCap_fit_tables`, `opCap_fit_profile` (the limits of the caps). The families of modes at a
node, their weights and their node lemmas are the table of the module docstring of
`OperatorStageEntries.lean`. `OpRowsNear`
(`RowBound.lean`) is the distance of the five rows of the program from the exact rows, in the
sum of absolute values; the stages here are its first step, and the steps between (scalar
vectors, leaves, rows) are not in this module.

## What stays open

Nothing for the eight kinds of stages. The packed rows of the profile are stated for
`opStage` with any coefficient function; the stages `profStage a src κ` are these by
`OperatorKernel.profStage_zero`, `profStage_one`, `profStage_two`. The statements are not
specialised to the 23 entries in this module: `NodeStages.lean` does it, each entry with a node
lemma, a cast of a weight and a check.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.SpectralProfile (evenAngularEigenvalue)
open NavierStokes.Nonuniqueness.Determinant (profRow)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)

/-! ### The numbers of the record, and the cap of a check -/

/-- The number of columns of a field of the record, as a real number. -/
theorem cast_opKernel_L : ((opKernel.L : ℕ) : ℝ) = 150 := by
  norm_num [show opKernel.L = 150 from rfl]

/-- The number of columns of the profile of the record, as a real number. -/
theorem cast_opKernel_K : ((opKernel.K : ℕ) : ℝ) = 350 := by
  norm_num [show opKernel.K = 350 from rfl]

/-- The number of radial modes of the profile of the record, as a real number. -/
theorem cast_opKernel_N₁ : ((opKernel.N₁ : ℕ) : ℝ) = 700 := by
  norm_num [show opKernel.N₁ = 700 from rfl]

/-- **A bound of a field stage with the cap of a passed check.** If `x` is at most the weighted
sum of the block `j` of 150 slots over `D`, plus the number of columns of the record over `E`,
then `x ≤ cap j / D + 150 / E`, for real weights below the natural weights of the check. -/
theorem le_cap_of_field_check {w rows : ℕ} {data W cap : ℕ → ℕ} {ω : ℕ → ℝ} {j : ℕ}
    {x D E : ℝ} (hD : 0 ≤ D) (hcheck : weightedBlockCheck w rows 150 18 data W cap = true)
    (hj : j < 18) (hω : ∀ m < rows, ω m ≤ W m)
    (h : x ≤ slotWeightSum w rows 150 (fun l ↦ 150 * j + l) data ω / D +
      ((opKernel.L : ℕ) : ℝ) / E) :
    x ≤ (cap j : ℝ) / D + 150 / E := by
  rw [cast_opKernel_L] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_right
    (slotWeightSum_le_cap hcheck hj hω) hD) le_rfl)

/-- **A bound of a profile stage with the cap of a passed check.** If `x` is at most the
weighted sum of the 350 slots over `D`, plus the number `K` of columns of the profile over `E`,
plus `K N₁ c`, then `x ≤ cap 0 / D + 350 / E + 350 · 700 · c`. -/
theorem le_cap_of_profile_check {data W cap : ℕ → ℕ} {ω : ℕ → ℝ} {x D E c : ℝ} (hD : 0 ≤ D)
    (hcheck : weightedBlockCheck 224 700 350 1 data W cap = true) (hω : ∀ m < 700, ω m ≤ W m)
    (h : x ≤ slotWeightSum 224 700 350 (fun l ↦ l) data ω / D + ((opKernel.K : ℕ) : ℝ) / E +
      ((opKernel.K : ℕ) : ℝ) * (((opKernel.N₁ : ℕ) : ℝ) * c)) :
    x ≤ (cap 0 : ℝ) / D + 350 / E + 350 * (700 * c) := by
  rw [cast_opKernel_K, cast_opKernel_N₁] at h
  exact h.trans (add_le_add (add_le_add (div_le_div_of_nonneg_right
    (slotWeightSum_id_le_cap hcheck hω) hD) le_rfl) le_rfl)

/-- **A size of a profile stage with the cap of a passed check.** If `x` is at most the
weighted sum of the 350 slots over `D`, plus `K c` for the number `K` of columns of the
profile, then `x ≤ cap 0 / D + 350 c`. -/
theorem le_cap_of_profile_size {data W cap : ℕ → ℕ} {ω : ℕ → ℝ} {x D c : ℝ} (hD : 0 ≤ D)
    (hcheck : weightedBlockCheck 224 700 350 1 data W cap = true) (hω : ∀ m < 700, ω m ≤ W m)
    (h : x ≤ slotWeightSum 224 700 350 (fun l ↦ l) data ω / D + ((opKernel.K : ℕ) : ℝ) * c) :
    x ≤ (cap 0 : ℝ) / D + 350 * c := by
  rw [cast_opKernel_K] at h
  exact h.trans (add_le_add (div_le_div_of_nonneg_right
    (slotWeightSum_id_le_cap hcheck hω) hD) le_rfl)

/-! ### The distances of the eight stages, summed over the columns -/

/-- **The radial first stage of the field `j` of the record**: its distance from the exact
stage, summed over the columns, with the cap of a passed check of the radial rows. -/
theorem opKernel_sum_abs_radEntry_sub_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.rad W cap = true)
    (hκ : ∀ m < opKernel.M,
      |κ m β - ((coef m : ℝ) - betaBiasE opKernel.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin opKernel.L, |(stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
        coef opKernel.rad (opKernel.L * j + l) : ℝ) / 2 ^ 80 - fieldRow (opField j) 0 κ l β| ≤
      (cap j : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81 :=
  le_cap_of_field_check (by positivity) hcheck hj hω
    (opKernel_dataNear.sum_abs_radEntry_sub_le hj (e := 80) (by norm_num : (1 : ℕ) ≤ 85)
      (by norm_num : (85 : ℕ) + 80 = 103 + 62) κ β hκ)

/-- **The polar first stage of the field `j` of the record**, against `4 μ_l` times the exact
stage, with the cap of a passed check of the rows of the polar numerators. -/
theorem opKernel_sum_abs_polEntry_sub_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 301, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 301 150 18 opKernel.pol W cap = true)
    (hκ : ∀ m < opKernel.M + 1,
      |κ m β - ((coef m : ℝ) - betaBiasE opKernel.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin opKernel.L, |(stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M)
        opKernel.r coef opKernel.pol (opKernel.L * j + l) : ℝ) / 2 ^ 80 -
          4 * evenAngularEigenvalue l * fieldRow (opField j) 1 κ l β| ≤
      (cap j : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81 :=
  le_cap_of_field_check (by positivity) hcheck hj hω
    (opKernel_dataNear.sum_abs_polEntry_sub_le hj (e := 80) (by norm_num : (1 : ℕ) ≤ 85)
      (by norm_num : (85 : ℕ) + 80 = 103 + 62) κ β hκ)

/-- **The swirl first stage of the field `j` of the record**, with the cap of a passed check
of the swirl rows. -/
theorem opKernel_sum_abs_swEntry_sub_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.sw W cap = true)
    (hκ : ∀ m < opKernel.M,
      |κ m β - ((coef m : ℝ) - betaBiasE opKernel.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin opKernel.L, |(stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
        coef opKernel.sw (opKernel.L * j + l) : ℝ) / 2 ^ 80 - fieldRow (opField j) 2 κ l β| ≤
      (cap j : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81 :=
  le_cap_of_field_check (by positivity) hcheck hj hω
    (opKernel_dataNear.sum_abs_swEntry_sub_le hj (e := 80) (by norm_num : (1 : ℕ) ≤ 85)
      (by norm_num : (85 : ℕ) + 80 = 103 + 62) κ β hκ)

/-- **The first stage of the stored pressure of the field `j` of the record**, with the cap of
a passed check of the pressure rows; the stage of the program is minus the entries. -/
theorem opKernel_sum_abs_prEntry_sub_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {coef W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.pr W cap = true)
    (hκ : ∀ m < opKernel.M,
      |κ m β - ((coef m : ℝ) - betaBiasE opKernel.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin opKernel.L, |(stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.rp
        coef opKernel.pr (opKernel.L * j + l) : ℝ) / 2 ^ 80 -
          ∑ m : Fin opKernel.M, opStoredPressure j m l * κ m β| ≤
      (cap j : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81 :=
  le_cap_of_field_check (by positivity) hcheck hj hω
    (opKernel_dataNear.sum_abs_prEntry_sub_le hj (e := 80) (by norm_num : (1 : ℕ) ≤ 85)
      (by norm_num : (85 : ℕ) + 80 = 103 + 62) κ β hκ)

/-- **The first stage of the component `k` of the table of the field `j` of the record**,
against `S = 484` times the sums of the table, with the cap of a passed check of its rows. -/
theorem opKernel_sum_abs_tabEntry_sub_le {j : ℕ} (hj : j < 18) (k : Fin 3) (β : ℝ)
    {coef W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 301, ω m ≤ W m)
    (hcheck : weightedBlockCheck 144 301 150 18 (opKernel.tab k) W cap = true)
    (hκ : ∀ m < opKernel.M + 1, |Real.cos (2 * (m : ℝ) * β) -
      ((coef m : ℝ) - betaBiasE opKernel.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) {S : ℝ} (hS : S = 484) :
    ∑ l : Fin opKernel.L, |(stageEntry 484 opKernel.wt (opKernel.M + 1) (betaBiasE opKernel.M)
        opKernel.rt coef (opKernel.tab k) (opKernel.L * j + l) : ℝ) / 2 ^ 80 -
          S * ∑ m : Fin (opKernel.M + 1), opTableCoeffs j k m l * Real.cos (2 * m * β)| ≤
      484 * ((cap j : ℝ) / 2 ^ (40 + 62)) + 150 / 2 ^ 81 := by
  have h := opKernel_dataNear.sum_abs_tabEntry_sub_le hj k (e := 80) (by norm_num : (1 : ℕ) ≤ 22)
    (by norm_num : (22 : ℕ) + 80 = 40 + 62) β hκ hS
  rw [cast_opKernel_L] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (slotWeightSum_le_cap hcheck hj hω) (by positivity)) (by norm_num)) le_rfl)

/-- **The radial first stage of the profile of the record**, with the cap of a passed check of
its radial rows and the term of the distance `2^-120` of the rows from the profile. -/
theorem opKernel_sum_abs_pradEntry_sub_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef W cap : ℕ → ℕ}
    {α : ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 700, ω m ≤ W m)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hκ : ∀ m < opKernel.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) {Bκ : ℝ}
    (hB : ∀ m < opKernel.N₁, |κ m β| ≤ Bκ) :
    ∑ l : Fin opKernel.K, |(stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rq coef
        opKernel.prad l : ℝ) / 2 ^ 80 - profRow profile 0 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ (120 + 62) + 350 / 2 ^ 81 + 350 * (700 * (1 / 2 ^ 120 * Bκ)) :=
  le_cap_of_profile_check (by positivity) hcheck hω
    (opKernel_dataNear.sum_abs_pradEntry_sub_le (e := 80) (by norm_num : (1 : ℕ) ≤ 102)
      (by norm_num : (102 : ℕ) + 80 = 120 + 62) κ β hκ hB)

/-- **The polar first stage of the profile of the record**, against `-2 μ_l` times the exact
stage, for coefficients of the transposed modes, with the cap of a check of the radial rows. -/
theorem opKernel_sum_abs_ppolEntry_sub_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef W cap : ℕ → ℕ}
    {α : ℕ} {ω : ℕ → ℝ} (hω : ∀ i < 700, ω i ≤ W i)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hφ : ∀ i < opKernel.N₁,
      |profTransposed κ i β - ((coef i : ℝ) - α) / 2 ^ 62| ≤ ω i / 2 ^ 62) {Bκ : ℝ}
    (hB : ∀ i < opKernel.N₁, |profTransposed κ i β| ≤ Bκ) :
    ∑ l : Fin opKernel.K, |(stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rq coef
        opKernel.prad l : ℝ) / 2 ^ 80 - -(2 * evenAngularEigenvalue l) * profRow profile 1 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ (120 + 62) + 350 / 2 ^ 81 + 350 * (700 * (1 / 2 ^ 120 * Bκ)) :=
  le_cap_of_profile_check (by positivity) hcheck hω
    (opKernel_dataNear.sum_abs_ppolEntry_sub_le (e := 80) (by norm_num : (1 : ℕ) ≤ 102)
      (by norm_num : (102 : ℕ) + 80 = 120 + 62) κ β hφ hB)

/-- **The swirl first stage of the profile of the record**, with the cap of a passed check of
its swirl rows and the term of the distance `2^-120` of the rows from the profile. -/
theorem opKernel_sum_abs_pswEntry_sub_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef W cap : ℕ → ℕ}
    {α : ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 700, ω m ≤ W m)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.psw W cap = true)
    (hκ : ∀ m < opKernel.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) {Bκ : ℝ}
    (hB : ∀ m < opKernel.N₁, |κ m β| ≤ Bκ) :
    ∑ l : Fin opKernel.K, |(stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rs coef
        opKernel.psw l : ℝ) / 2 ^ 80 - profRow profile 2 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ (120 + 62) + 350 / 2 ^ 81 + 350 * (700 * (1 / 2 ^ 120 * Bκ)) :=
  le_cap_of_profile_check (by positivity) hcheck hω
    (opKernel_dataNear.sum_abs_pswEntry_sub_le (e := 80) (by norm_num : (1 : ℕ) ≤ 102)
      (by norm_num : (102 : ℕ) + 80 = 120 + 62) κ β hκ hB)

/-! ### The sizes of the eight exact stages, summed over the columns -/

/-- **The size of the radial exact stage of the field `j`**, summed over the columns, with the
cap of a passed check of the radial rows, for a family with `|κ_m(β)| ≤ ω_m`. -/
theorem opKernel_sum_abs_radRow_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.rad W cap = true)
    (hb : ∀ m < opKernel.M, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.L, |fieldRow (opField j) 0 κ l β| ≤ (cap j : ℝ) / 2 ^ 103 :=
  (sum_abs_le_of_weighted (idx := fun l ↦ opKernel.L * j + l)
    fun l ↦ opKernel_dataNear.abs_radRow_le hj l κ β hb).trans
    (div_le_div_of_nonneg_right (slotWeightSum_le_cap hcheck hj hω) (by positivity))

/-- **The size of `4 μ_l` times the polar exact stage of the field `j`**, summed over the
columns, with the cap of a passed check of the rows of the polar numerators. -/
theorem opKernel_sum_abs_polRow_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 301, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 301 150 18 opKernel.pol W cap = true)
    (hb : ∀ m < opKernel.M + 1, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.L, |4 * evenAngularEigenvalue l * fieldRow (opField j) 1 κ l β| ≤
      (cap j : ℝ) / 2 ^ 103 :=
  (sum_abs_le_of_weighted (idx := fun l ↦ opKernel.L * j + l)
    fun l ↦ opKernel_dataNear.abs_polRow_le hj l κ β hb).trans
    (div_le_div_of_nonneg_right (slotWeightSum_le_cap hcheck hj hω) (by positivity))

/-- **The size of the swirl exact stage of the field `j`**, summed over the columns, with the
cap of a passed check of the swirl rows. -/
theorem opKernel_sum_abs_swRow_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.sw W cap = true)
    (hb : ∀ m < opKernel.M, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.L, |fieldRow (opField j) 2 κ l β| ≤ (cap j : ℝ) / 2 ^ 103 :=
  (sum_abs_le_of_weighted (idx := fun l ↦ opKernel.L * j + l)
    fun l ↦ opKernel_dataNear.abs_swRow_le hj l κ β hb).trans
    (div_le_div_of_nonneg_right (slotWeightSum_le_cap hcheck hj hω) (by positivity))

/-- **The size of the exact stage of the stored pressure of the field `j`**, summed over the
columns, with the cap of a passed check of the pressure rows. -/
theorem opKernel_sum_abs_prRow_le {j : ℕ} (hj : j < 18) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 300, ω m ≤ W m)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.pr W cap = true)
    (hb : ∀ m < opKernel.M, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.L, |∑ m : Fin opKernel.M, opStoredPressure j m l * κ m β| ≤
      (cap j : ℝ) / 2 ^ 103 :=
  (sum_abs_le_of_weighted (idx := fun l ↦ opKernel.L * j + l)
    fun l ↦ opKernel_dataNear.abs_prRow_le hj l κ β hb).trans
    (div_le_div_of_nonneg_right (slotWeightSum_le_cap hcheck hj hω) (by positivity))

/-- **The size of the sum of the component `k` of the table of the field `j`**, summed over
the columns, with the cap of a passed check of its rows, for weights that bound `cos (2mβ)`. -/
theorem opKernel_sum_abs_tabRow_le {j : ℕ} (hj : j < 18) (k : Fin 3) (β : ℝ)
    {W cap : ℕ → ℕ} {ω : ℕ → ℝ} (hω : ∀ m < 301, ω m ≤ W m)
    (hcheck : weightedBlockCheck 144 301 150 18 (opKernel.tab k) W cap = true)
    (hb : ∀ m < opKernel.M + 1, |Real.cos (2 * (m : ℝ) * β)| ≤ ω m) :
    ∑ l : Fin opKernel.L,
        |∑ m : Fin (opKernel.M + 1), opTableCoeffs j k m l * Real.cos (2 * m * β)| ≤
      (cap j : ℝ) / 2 ^ 40 :=
  (sum_abs_le_of_weighted (idx := fun l ↦ opKernel.L * j + l)
    fun l ↦ opKernel_dataNear.abs_tabRow_le hj k l β hb).trans
    (div_le_div_of_nonneg_right (slotWeightSum_le_cap hcheck hj hω) (by positivity))

/-- **The size of the radial exact stage of the profile**, summed over the columns, with the
cap of a passed check of its radial rows and the term of the distance `2^-120`. -/
theorem opKernel_sum_abs_pradRow_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {W cap : ℕ → ℕ} {ω : ℕ → ℝ}
    (hω : ∀ m < 700, ω m ≤ W m)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hb : ∀ m < opKernel.N₁, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.K, |profRow profile 0 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ 120 + 350 * (1 / 2 ^ 120 * ∑ m ∈ range opKernel.N₁, ω m) :=
  le_cap_of_profile_size (by positivity) hcheck hω (sum_abs_le_of_weighted_add
    (idx := fun l ↦ l) fun l ↦ opKernel_dataNear.abs_pradRow_le l κ β hb)

/-- **The size of `-2 μ_l` times the polar exact stage of the profile**, summed over the
columns, for weights that bound the transposed modes, with the cap of a check of the radial
rows. -/
theorem opKernel_sum_abs_ppolRow_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {W cap : ℕ → ℕ} {ω : ℕ → ℝ}
    (hω : ∀ i < 700, ω i ≤ W i)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hb : ∀ i < opKernel.N₁, |profTransposed κ i β| ≤ ω i) :
    ∑ l : Fin opKernel.K, |-(2 * evenAngularEigenvalue l) * profRow profile 1 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ 120 + 350 * (1 / 2 ^ 120 * ∑ i ∈ range opKernel.N₁, ω i) :=
  le_cap_of_profile_size (by positivity) hcheck hω (sum_abs_le_of_weighted_add
    (idx := fun l ↦ l) fun l ↦ opKernel_dataNear.abs_ppolRow_le l κ β hb)

/-- **The size of the swirl exact stage of the profile**, summed over the columns, with the
cap of a passed check of its swirl rows and the term of the distance `2^-120`. -/
theorem opKernel_sum_abs_pswRow_le (κ : ℕ → ℝ → ℝ) (β : ℝ) {W cap : ℕ → ℕ} {ω : ℕ → ℝ}
    (hω : ∀ m < 700, ω m ≤ W m)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.psw W cap = true)
    (hb : ∀ m < opKernel.N₁, |κ m β| ≤ ω m) :
    ∑ l : Fin opKernel.K, |profRow profile 2 κ l β| ≤
      (cap 0 : ℝ) / 2 ^ 120 + 350 * (1 / 2 ^ 120 * ∑ m ∈ range opKernel.N₁, ω m) :=
  le_cap_of_profile_size (by positivity) hcheck hω (sum_abs_le_of_weighted_add
    (idx := fun l ↦ l) fun l ↦ opKernel_dataNear.abs_pswRow_le l κ β hb)

/-! ### The fits of the first stages -/

/-- **The fits of the first stages of the fields and of the pressure of the record.** For a
coefficient function within `W_m (2^62 + 1)` of its bias, a passed check of the array with the
weights `W` and caps below the limit `(2^62 + 1) cap + 2^84 < 2^185`: every sum of the stage
fits its slot with the rounding offset, the hypothesis `hfit` of the four statements
`OperatorKernel.fieldStage_…_eq_zPack`, `pressStage_eq_zPack` at the record. -/
theorem opKernel_fit_fields {rows : ℕ} {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 rows 150 18 data W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    ∀ k < 150 * 18, |stageSum 186 rows α coef data k| + 2 ^ (85 - 1) < 2 ^ (186 - 1) := by
  have hX : 0 < 2 ^ 62 + 1 := by norm_num
  have hC : ∀ j < 18, cap j ≤ (2 ^ 185 - 2 ^ 84 - 1) / (2 ^ 62 + 1) := fun j hj ↦
    le_div_of_mul_add_lt hX (hcap j hj)
  have hZ : ((2 ^ 62 + 1 : ℕ) : ℤ) * (((2 ^ 185 - 2 ^ 84 - 1) / (2 ^ 62 + 1) : ℕ) : ℤ) +
      2 ^ (85 - 1) < 2 ^ (186 - 1) := by
    rw [show (85 : ℕ) - 1 = 84 from rfl, show (186 : ℕ) - 1 = 185 from rfl]
    exact_mod_cast mul_div_add_lt (2 ^ 62 + 1) (by norm_num : (2 : ℕ) ^ 84 < 2 ^ 185)
  exact stageSum_fit_of_cap hcoef
    (weighted_col_le_of_nat (weighted_col_le_of_check hcheck (by norm_num) hC)) hZ

/-- **The fits of the first stages of the profile of the record.** For a coefficient function
within `W_m (2^62 + 1)` of its bias, a passed check of the array with the weights `W` and a
cap below the limit `(2^62 + 1) cap + 2^101 < 2^223`: the hypothesis `hfit` of the three
statements `OperatorKernel.profStage_…_eq_zPack` at the record. -/
theorem opKernel_fit_profile {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 700, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 224 700 350 1 data W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) :
    ∀ k < 350 * 1, |stageSum 224 700 α coef data k| + 2 ^ (102 - 1) < 2 ^ (224 - 1) := by
  have hC : ∀ j < 1, cap j ≤ cap 0 := fun j hj ↦
    le_of_eq (congrArg cap (Nat.lt_one_iff.mp hj))
  have hZ : ((2 ^ 62 + 1 : ℕ) : ℤ) * ((cap 0 : ℕ) : ℤ) + 2 ^ (102 - 1) < 2 ^ (224 - 1) := by
    rw [show (102 : ℕ) - 1 = 101 from rfl, show (224 : ℕ) - 1 = 223 from rfl]
    exact_mod_cast hcap
  exact stageSum_fit_of_cap hcoef
    (weighted_col_le_of_nat (weighted_col_le_of_check hcheck (by norm_num) hC)) hZ

/-- **The fits of the first stages of the tables of the record.** For a coefficient function
within `W_m (2^62 + 1)` of its bias, a passed check of the rows of a component with the
weights `W` and caps below the limit `484 (2^62 + 1) cap + 2^21 < 2^143`: the hypotheses `hfit`
and `hfits` of `OperatorKernel.tableStage_eq_zPack` at the record. -/
theorem opKernel_fit_tables {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 301, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 144 301 150 18 data W cap = true)
    (hcap : ∀ j < 18, 484 * ((2 ^ 62 + 1) * cap j) + 2 ^ 21 < 2 ^ 143) :
    (∀ k < 150 * 18, |stageSum 144 301 α coef data k| < 2 ^ (144 - 1)) ∧
      ∀ k < 150 * 18, |484 * stageSum 144 301 α coef data k| + 2 ^ (22 - 1) < 2 ^ (144 - 1) := by
  have hX : 0 < 484 * (2 ^ 62 + 1) := by norm_num
  have hC : ∀ j < 18, cap j ≤ (2 ^ 143 - 2 ^ 21 - 1) / (484 * (2 ^ 62 + 1)) := fun j hj ↦
    le_div_of_mul_add_lt hX (by rw [Nat.mul_assoc]; exact hcap j hj)
  have hn := mul_div_add_lt (484 * (2 ^ 62 + 1)) (by norm_num : (2 : ℕ) ^ 21 < 2 ^ 143)
  rw [Nat.mul_assoc] at hn
  have hn1 : (2 ^ 62 + 1) * ((2 ^ 143 - 2 ^ 21 - 1) / (484 * (2 ^ 62 + 1))) < 2 ^ 143 := by
    omega
  have hcol := weighted_col_le_of_nat (weighted_col_le_of_check hcheck (by norm_num) hC)
  have hZ1 : ((2 ^ 62 + 1 : ℕ) : ℤ) *
      (((2 ^ 143 - 2 ^ 21 - 1) / (484 * (2 ^ 62 + 1)) : ℕ) : ℤ) < 2 ^ (144 - 1) := by
    rw [show (144 : ℕ) - 1 = 143 from rfl]
    exact_mod_cast hn1
  have hZ2 : |(484 : ℤ)| * (((2 ^ 62 + 1 : ℕ) : ℤ) *
      (((2 ^ 143 - 2 ^ 21 - 1) / (484 * (2 ^ 62 + 1)) : ℕ) : ℤ)) + 2 ^ (22 - 1) <
        2 ^ (144 - 1) := by
    rw [show (144 : ℕ) - 1 = 143 from rfl, show (22 : ℕ) - 1 = 21 from rfl,
      abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 484)]
    exact_mod_cast hn
  exact ⟨stageSum_lt_of_cap hcoef hcol hZ1, stageSum_mul_fit_of_cap 484 hcoef hcol hZ2⟩

/-- **The radial first stage of the fields of the record is the packed row of its entries**,
for a coefficient function with the weights of a passed check whose caps fit. -/
theorem opKernel_fieldStage_zero_eq_zPack {coef W cap : ℕ → ℕ}
    (hcoef : ∀ m < 300, |(coef m : ℤ) - betaBiasE opKernel.M| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.rad W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 0 coef = zPack opKernel.w opKernel.nF
      (stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r coef opKernel.rad) :=
  opKernel.fieldStage_zero_eq_zPack (by norm_num : (85 : ℕ) + 1 ≤ 186)
    (fun m _ ↦ (opKernel_fieldRows_lt m).1) (opKernel_fit_fields hcoef hcheck hcap)

/-- **The polar first stage of the fields of the record is the packed row of its entries**,
for a coefficient function with the weights of a passed check whose caps fit. -/
theorem opKernel_fieldStage_one_eq_zPack {coef W cap : ℕ → ℕ}
    (hcoef : ∀ m < 301, |(coef m : ℤ) - betaBiasE opKernel.M| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 301 150 18 opKernel.pol W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 1 coef = zPack opKernel.w opKernel.nF (stageEntry 1 opKernel.w
      (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r coef opKernel.pol) :=
  opKernel.fieldStage_one_eq_zPack (by norm_num : (85 : ℕ) + 1 ≤ 186)
    (fun m _ ↦ (opKernel_fieldRows_lt m).2.1) (opKernel_fit_fields hcoef hcheck hcap)

/-- **The swirl first stage of the fields of the record is the packed row of its entries**,
for a coefficient function with the weights of a passed check whose caps fit. -/
theorem opKernel_fieldStage_two_eq_zPack {coef W cap : ℕ → ℕ}
    (hcoef : ∀ m < 300, |(coef m : ℤ) - betaBiasE opKernel.M| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.sw W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 2 coef = zPack opKernel.w opKernel.nF
      (stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r coef opKernel.sw) :=
  opKernel.fieldStage_two_eq_zPack (by norm_num : (85 : ℕ) + 1 ≤ 186)
    (fun m _ ↦ (opKernel_fieldRows_lt m).2.2.1) (opKernel_fit_fields hcoef hcheck hcap)

/-- **The first stage of the pressure of the record is the packed row of minus the entries of
the stored pressure**, for a coefficient function with the weights of a passed check whose caps
fit. -/
theorem opKernel_pressStage_eq_zPack {coef W cap : ℕ → ℕ}
    (hcoef : ∀ m < 300, |(coef m : ℤ) - betaBiasE opKernel.M| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.pr W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.pressStage coef = zPack opKernel.w opKernel.nF fun k ↦
      -stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.rp coef opKernel.pr k :=
  opKernel.pressStage_eq_zPack (by norm_num : (85 : ℕ) + 1 ≤ 186)
    (fun m _ ↦ (opKernel_fieldRows_lt m).2.2.2) (opKernel_fit_fields hcoef hcheck hcap)

/-- **The first stage of the component `k` of the tables of the record is the packed row of its
entries**, at every node `a`, for a passed check of its rows with the weight `1` whose caps
fit. The size of the coefficients comes from the sound words of the mesh. -/
theorem opKernel_tableStage_eq_zPack (a : ℕ) {k : ℕ} (hk : k < 3) {cap : ℕ → ℕ}
    (hcheck : weightedBlockCheck 144 301 150 18 (opKernel.tab k) stageWOne cap = true)
    (hcap : ∀ j < 18, 484 * ((2 ^ 62 + 1) * cap j) + 2 ^ 21 < 2 ^ 143) :
    opKernel.tableStage a k = zPack opKernel.wt opKernel.nF (stageEntry 484 opKernel.wt
      (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.rt
      (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab k)) := by
  have hf := opKernel_fit_tables (α := betaBiasE opKernel.M)
    (coef := betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (fun m _ ↦
      abs_coef_sub_le_of_abs_le (cast_stageWOne m).symm (abs_cos_two_mul_node_sub_le
        (N := opKernel.N) (by norm_num : (0 : ℕ) < 1410) opKernel_wordsSound a opKernel.M m)
        (Real.abs_cos_le_one _)) hcheck hcap
  exact opKernel.tableStage_eq_zPack a k (by norm_num : (22 : ℕ) + 1 ≤ 144)
    (fun m hm ↦ opKernel_tab_lt hk hm) hf.1 hf.2

/-- **The rounded combination of the radial rows of the profile of the record with a
coefficient function is the packed row of its entries**: the stages `profStage a 0 κ` and
`profStage a 1 κ`, by `OperatorKernel.profStage_zero` and `profStage_one`, for a passed check
of the radial rows whose cap fits. -/
theorem opKernel_opStage_prad_eq_zPack {coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 700, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) :
    opStage opKernel.v opKernel.K opKernel.N₁ α opKernel.rq coef opKernel.prad =
      zPack opKernel.v opKernel.K
        (stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rq coef opKernel.prad) :=
  opStage_eq_zPack (by norm_num : (102 : ℕ) + 1 ≤ 224)
    (fun m _ ↦ (opKernel_profileRows_lt m).1) (opKernel_fit_profile hcoef hcheck hcap)

/-- **The rounded combination of the swirl rows of the profile of the record with a coefficient
function is the packed row of its entries**: the stage `profStage a 2 κ`, by
`OperatorKernel.profStage_two`, for a passed check of the swirl rows whose cap fits. -/
theorem opKernel_opStage_psw_eq_zPack {coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 700, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.psw W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) :
    opStage opKernel.v opKernel.K opKernel.N₁ α opKernel.rs coef opKernel.psw =
      zPack opKernel.v opKernel.K
        (stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rs coef opKernel.psw) :=
  opStage_eq_zPack (by norm_num : (102 : ℕ) + 1 ≤ 224)
    (fun m _ ↦ (opKernel_profileRows_lt m).2) (opKernel_fit_profile hcoef hcheck hcap)

end NavierStokes.Nonuniqueness.Exact.November
