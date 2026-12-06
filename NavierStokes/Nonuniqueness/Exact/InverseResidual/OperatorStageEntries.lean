/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorDataNear
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The 23 first stages of a program record: fits from caps, distances summed over the columns

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms at a mesh
node 23 rounded first stages. The leaves of the program are bounded in the sum of the absolute
values over the columns. Which checks of the data rows make every stage a packed row, and how
far are its slots from the exact first stage, summed over the columns of a field or of the
profile?

## The idea

A first stage at the slot `k` is the rounded sum `∑_m (coef_m - bias) D_{m k}` of the data rows.
If `|coef_m - bias| ≤ ω_m X` for every row, with natural weights `ω_m`, and the weighted column
sum `∑_m ω_m |D_{m k}|` is at most `C`, the sum is at most `X C` in absolute value, so one
inequality `X C + 2^(r-1) < 2^(w-1)` between natural numbers gives the fit of every slot. A
mode `κ_m` of size at most `ω_m` whose word is within `ω_m 2⁻⁶²` of it has
`|coef_m - bias| ≤ ω_m (2^62 + 1)`; so the weights are those of the node lemmas, `X` is
`2^62 + 1`, and the weighted sums follow the decay of the data. The uniform bounds
`(2M+3)² 2^63` of the coefficient functions are the case `ω = 1`.

The distance of the slot of the column `l` to the exact stage is a weighted sum
`∑_m |D_{m l}| ω_m` of the row entries over `2^(g+62)`, plus half a unit of the grid, with the
same weights. Summed over the columns this is one number `slotWeightSum`, a weighted sum of the
absolute values of a block of slots, which does not depend on the node.

## Main results

* `stageSum_fit_of_cap`, `stageSum_lt_of_cap`, `stageSum_mul_fit_of_cap` (all widths, all data
  rows, all coefficient functions, all natural weights): the fits that the eight statements
  `OperatorKernel.…_eq_zPack` ask for, from `|coef_m - bias| ≤ ω_m X`, the weighted column sums
  `∑_m ω_m |D_{m k}| ≤ C` and `X C + 2^(r-1) < 2^(w-1)` (with a factor `|s|` for the tables).
* `abs_coef_sub_le_of_abs_le` (all real numbers and natural numbers): a mode of size at most
  `W` within `W 2⁻⁶²` of its word has `|c - b| ≤ W (2^62 + 1)`; `abs_le_one_mul_of_natAbs_le`:
  a bound of `natAbs` as a bound with the weight `1`.
* `abs_evenMode_le`, `abs_evenModeDeriv_le`, `abs_evenModeDeriv2_le`, `abs_evenModeQuot_le`,
  `abs_pressModeDeriv_le`, `abs_cosQuotMode_le`, `abs_sinMode_le`, `abs_sinModeDeriv_le`,
  `abs_profTransposed_sinMode_le`, `abs_profTransposed_sinModeDeriv_le` (all `m`, `i`, `β`):
  each mode is at most its weight in absolute value;
  `abs_profTransposed_sinModeDeriv_le_of_lt` (all `i < N₁`): the uniform bound
  `(2 N₁ + 3) (2 N₁ + 1)`.
* `natAbs_polTransposed_sub_le` (all coefficient functions with `c (i-1) ≤ 2b`, all `i ≤ N₁`):
  the transposed coefficient less its bias is at most `(2 N₁ + 4) X`, for a uniform bound `X`
  of the family.
* `slotWeightSum`, `slotWeightSum_le_of_le`, `sum_fin_weighted_div_eq`,
  `sum_abs_sub_le_of_weighted`, `sum_abs_sub_le_of_stage`, `sum_abs_sub_le_of_stage_add` (all
  data rows, all slot maps, all weights): the weighted sum of a block grows with the weights,
  and entry bounds with the weighted sum of a column add up to the weighted sum of the block
  over `2^(g+62)`.
* `OperatorKernel.DataNear.sum_abs_radEntry_sub_le`, `sum_abs_polEntry_sub_le`,
  `sum_abs_swEntry_sub_le`, `sum_abs_prEntry_sub_le`, `sum_abs_tabEntry_sub_le`,
  `sum_abs_pradEntry_sub_le`, `sum_abs_ppolEntry_sub_le`, `sum_abs_pswEntry_sub_le` (scope: all
  records with their data, all fields `j < K.F`, all families of modes with a bound at `β`):
  the eight stages summed over the columns, in the form `∑ l, |s l / 2 ^ a - H l| ≤ E` of the
  leaf lemmas.
* `OperatorKernel.stageList_eq` (all records, all nodes): the 23 entries of the list of first
  stages, written out with their coefficient functions.

## The 23 entries at a node

With `β = betaNode K.N a`, `hN : 0 < K.N` and `hlit : WordsSound K.N K.lit`, the entry `i` of
`K.stageList a` is the stage of the source below with the family `(κ, coef, ω)`. The
hypothesis `hκ` of the distance is the node lemma; `hcoef` of the fit is
`abs_coef_sub_le_of_abs_le` of the node lemma and of the size of the mode (weights `ω`,
`X = 2^62 + 1`), or `abs_le_one_mul_of_natAbs_le` of the uniform bound (`ω = 1`,
`X = (2M+3)² 2^63`, for the profile `(2N₁+1)² 2^63`).

* `0, 1, 2` (`sum_abs_radEntry_sub_le`, `…polEntry…`, `…swEntry…`): `evenMode`,
  `betaCoefSinE`, `ω = 1`; `abs_evenMode_node_sub_le`, `abs_evenMode_le`; uniform
  `natAbs_betaCoefSinE_sub_le`.
* `3, 4, 5`: `evenModeDeriv`, `betaCoefDCosE`, `ω_m = 2m + 2`; `abs_evenModeDeriv_node_sub_le`,
  `abs_evenModeDeriv_le`; uniform `natAbs_betaCoefDCosE_sub_le`.
* `6, 7, 8`: `evenModeDeriv2`, `betaCoefDDSinE`, `ω_m = (2m + 2)²`;
  `abs_evenModeDeriv2_node_sub_le`, `abs_evenModeDeriv2_le`; uniform
  `natAbs_betaCoefDDSinE_sub_le`.
* `9, 10, 11`: `evenModeQuot`, `betaCoefQE`, `ω_m = 2m + 2`, for `K.M < 2^14`;
  `abs_evenModeQuot_node_sub_le`, `abs_evenModeQuot_le`; uniform `natAbs_betaCoefQE_sub_le`.
* `12` (`sum_abs_prEntry_sub_le`; the stage of the program is minus the entry):
  `pressModeDeriv`, `betaCoefDSinNegO`, `ω_m = 2m + 1`; `abs_pressModeDeriv_node_sub_le`,
  `abs_pressModeDeriv_le`; uniform `natAbs_betaCoefDSinNegO_sub_le`.
* `13` (the same): `cosQuotMode`, `betaCoefDCO`, `ω_m = 2m + 1`, for `K.M < 2^14`;
  `abs_cosQuotMode_node_sub_le`, `abs_cosQuotMode_le`; uniform `natAbs_betaCoefDCO_sub_le`.
* `14, 15, 16` (`sum_abs_tabEntry_sub_le` for `k = 0, 1, 2`): `cos (2mβ)`, `betaCoefCosT`,
  `ω = 1`; `abs_cos_two_mul_node_sub_le`, `Real.abs_cos_le_one`; uniform
  `natAbs_betaCoefCosT_sub_le`.
* `17, 19` (`sum_abs_pradEntry_sub_le`, `…pswEntry…`): `sinMode`, `betaCoefSin`, `ω = 1`,
  `Bκ = 1`; `abs_sinMode_node_sub_le`, `abs_sinMode_le`; uniform `natAbs_betaCoefSin_sub_le`.
* `20, 22`: `sinModeDeriv`, `betaCoefDCos`, `ω_m = 2m + 1`, `Bκ = 2 N₁ + 1`;
  `abs_sinModeDeriv_node_sub_le`, `abs_sinModeDeriv_le`; uniform `natAbs_betaCoefDCos_sub_le`.
* `18` (`sum_abs_ppolEntry_sub_le`): the transposed mode of `sinMode`,
  `polTransposed (betaCoefSin …)`, `ω_i = 2i + 4`, `Bκ = 2 N₁ + 4`;
  `abs_profTransposed_sinMode_node_sub_le`, `abs_profTransposed_sinMode_le`; uniform
  `natAbs_polTransposed_sub_le` with `betaCoefSin_le`.
* `21`: the transposed mode of `sinModeDeriv`, `polTransposed (betaCoefDCos …)`,
  `ω_i = 3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)`, `Bκ = (2 N₁ + 3) (2 N₁ + 1)`;
  `abs_profTransposed_sinModeDeriv_node_sub_le`, `abs_profTransposed_sinModeDeriv_le`,
  `abs_profTransposed_sinModeDeriv_le_of_lt`; uniform `natAbs_polTransposed_sub_le` with
  `betaCoefDCos_le`.

## Relations

`stageSum`, `stageEntry`, `abs_stageSum_le`, `opStage_eq_zPack`,
`zRound_mul_zOfBiased_eq_zPack` (`Exact/InverseResidual/StageSound.lean`); the eight
`OperatorKernel.…_eq_zPack` (`Exact/InverseResidual/OperatorStageSound.lean`);
`OperatorKernel.DataNear` and its eight entry lemmas, `abs_profTransposed_le`
(`Exact/InverseResidual/OperatorDataNear.lean`); `betaCoefSin_le`, `betaCoefDCos_le`, the two
transposed node lemmas (`Exact/InverseResidual/OperatorStageNodes.lean`);
`cast_transposed_coef_sub` (`Exact/InverseResidual/PolarTransposed.lean`); the node lemmas of
the modes (`Exact/InverseResidual/NodeModes.lean`); the sizes of the coefficient functions
(`ExactCert/EigenResidual/BetaBounds.lean`, `Profile/ResidualFactorBounds.lean`). The summed
distances are the hypotheses `hE` of `sum_abs_round_div_sub_le_of_stored` and of the leaf
lemmas (`Exact/InverseResidual/OperatorLeafNear.lean`, `OperatorLeafSums.lean`). SymLean's
`weightedAbsSum` (`CAS/Numerics/WeightedAbsSums.lean`) is `slotWeightSum` for the slot map
`l ↦ l`, natural weights of the rows and the weight `1` of the columns.

## What stays open

The weighted column sums and the weighted sums of the blocks of the November data are not
checked here: they are kernel checks of the eight data arrays. The sizes of the exact stages,
which the leaf lemmas ask for as well, are not stated: the same weighted sums bound them,
since every mode is at most its weight. The sizes of the modes belong next to their definitions
(`EvenResidual/FieldRows.lean`, `EvenResidual/PressureLaurent.lean`,
`Determinant/ProfileLaurent.lean`), modules of level 8 that are kept as published; level 8 has
the sizes of its own transforms in `Determinant.abs_resTransform_le`
(`Determinant/ResidualStageBounds.lean`).
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue betaBias
  betaCoefSin betaCoefDCos natAbs_le_of_abs_le)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients WordsSound cosQuotientCoeff)
open NavierStokes.Nonuniqueness.Determinant (betaNode sinMode sinModeDeriv profRow)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot pressModeDeriv cosQuotMode)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDSinNegO betaCoefDCO)

/-! ### The fits of a first stage from weighted sums of the columns of its data -/

/-- **The fit of a first stage from weighted column sums.** If `|coef m - α| ≤ ω_m X` for the
rows, every weighted column sum `∑_m ω_m |D_{m k}|`, `k < n`, is at most `C` and
`X C + 2^(r-1) < 2^(w-1)`, then every sum of the stage fits a slot of width `w` with the
rounding offset: the hypothesis `hfit` of `opStage_eq_zPack` and of the seven statements
`OperatorKernel.…_eq_zPack` without a factor. -/
theorem stageSum_fit_of_cap {w n rows α r : ℕ} {coef data : ℕ → ℕ} {ω : ℕ → ℕ} {X C : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (ω m : ℤ) * X)
    (hcol : ∀ k < n, ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| ≤ C)
    (hcap : (X : ℤ) * C + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    ∀ k < n, |stageSum w rows α coef data k| + 2 ^ (r - 1) < 2 ^ (w - 1) := fun k hk ↦ by
  have h := abs_stageSum_le hcoef (hcol k hk)
  linarith

/-- The sums of a first stage are below `2^(w-1)` if `X C < 2^(w-1)`, for the weighted column
sums of `stageSum_fit_of_cap`: the hypothesis `hfit` of `OperatorKernel.tableStage_eq_zPack`. -/
theorem stageSum_lt_of_cap {w n rows α : ℕ} {coef data : ℕ → ℕ} {ω : ℕ → ℕ} {X C : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (ω m : ℤ) * X)
    (hcol : ∀ k < n, ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| ≤ C)
    (hcap : (X : ℤ) * C < 2 ^ (w - 1)) :
    ∀ k < n, |stageSum w rows α coef data k| < 2 ^ (w - 1) := fun k hk ↦
  (abs_stageSum_le hcoef (hcol k hk)).trans_lt hcap

/-- **The fit of a multiple of a first stage from weighted column sums.** For an integer factor
`s`: if `|s| X C + 2^(r-1) < 2^(w-1)`, then `s` times every sum of the stage fits a slot of
width `w` with the rounding offset: the hypothesis `hfits` of
`OperatorKernel.tableStage_eq_zPack`, where `s = 484`. -/
theorem stageSum_mul_fit_of_cap {w n rows α r : ℕ} {coef data : ℕ → ℕ} {ω : ℕ → ℕ} {X C : ℕ}
    (s : ℤ) (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (ω m : ℤ) * X)
    (hcol : ∀ k < n, ∑ m ∈ range rows, (ω m : ℤ) * |signedSlot w k (data m)| ≤ C)
    (hcap : |s| * ((X : ℤ) * C) + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    ∀ k < n, |s * stageSum w rows α coef data k| + 2 ^ (r - 1) < 2 ^ (w - 1) := fun k hk ↦ by
  have h := mul_le_mul_of_nonneg_left (abs_stageSum_le hcoef (hcol k hk)) (abs_nonneg s)
  rw [abs_mul]
  linarith

/-! ### The sizes of the coefficient functions, with the weights of their modes -/

/-- **The size of a coefficient from the size of its mode.** If a real number `v` is within
`ω 2⁻⁶²` of `(c - b) / 2^62` and `|v| ≤ ω`, where `ω` is the natural number `W`, then
`|c - b| ≤ W (2^62 + 1)`: the hypothesis `hcoef` of the fits, from a node lemma of a mode and
the size of the mode. -/
theorem abs_coef_sub_le_of_abs_le {v ω : ℝ} {c b W : ℕ} (hω : ω = W)
    (h : |v - ((c : ℝ) - b) / 2 ^ 62| ≤ ω / 2 ^ 62) (hv : |v| ≤ ω) :
    |(c : ℤ) - b| ≤ (W : ℤ) * (2 ^ 62 + 1 : ℕ) := by
  subst hω
  have hp : (0 : ℝ) ≤ 2 ^ 62 := by positivity
  have h1 := abs_le.mp h
  have h2 := abs_le.mp hv
  have e1 : ((c : ℝ) - b) / 2 ^ 62 * 2 ^ 62 = (c : ℝ) - b := by field_simp
  have e2 : (W : ℝ) / 2 ^ 62 * 2 ^ 62 = W := by field_simp
  have m1 := mul_le_mul_of_nonneg_right h1.1 hp
  have m2 := mul_le_mul_of_nonneg_right h1.2 hp
  have m3 := mul_le_mul_of_nonneg_right h2.1 hp
  have m4 := mul_le_mul_of_nonneg_right h2.2 hp
  have hr : |(((c : ℤ) - b : ℤ) : ℝ)| ≤ ((W * (2 ^ 62 + 1) : ℕ) : ℝ) := by
    push_cast
    rw [abs_le]
    constructor <;> nlinarith [m1, m2, m3, m4, e1, e2]
  exact_mod_cast hr

/-- A bound of the natural absolute value of an integer is a bound of its absolute value with
the weight `1`: the form of `hcoef` for the uniform bounds of the coefficient functions. -/
theorem abs_le_one_mul_of_natAbs_le {x : ℤ} {X : ℕ} (h : x.natAbs ≤ X) :
    |x| ≤ ((1 : ℕ) : ℤ) * X := by
  rw [Nat.cast_one, one_mul, Int.abs_eq_natAbs]
  exact_mod_cast h

/-- `|sin ((2m+2)β)| ≤ 1`, for every `m` and `β`. -/
theorem abs_evenMode_le (m : ℕ) (β : ℝ) : |evenMode m β| ≤ 1 := by
  unfold evenMode
  exact Real.abs_sin_le_one _

/-- `|(2m+2) cos ((2m+2)β)| ≤ 2m + 2`, for every `m` and `β`. -/
theorem abs_evenModeDeriv_le (m : ℕ) (β : ℝ) : |evenModeDeriv m β| ≤ 2 * (m : ℝ) + 2 := by
  unfold evenModeDeriv
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- `|(2m+2)² sin ((2m+2)β)| ≤ (2m + 2)²`, for every `m` and `β`. -/
theorem abs_evenModeDeriv2_le (m : ℕ) (β : ℝ) :
    |evenModeDeriv2 m β| ≤ (2 * (m : ℝ) + 2) ^ 2 := by
  unfold evenModeDeriv2
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 * (m : ℝ) + 2) ^ 2)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- The quotient `sin ((2m+2)β) / sin β`, a sum of `m + 1` cosines with the factor `2`, is at
most `2m + 2` in absolute value, for every `m` and `β`. -/
theorem abs_evenModeQuot_le (m : ℕ) (β : ℝ) : |evenModeQuot m β| ≤ 2 * (m : ℝ) + 2 := by
  have h : ∀ i ∈ range (m + 1), |2 * Real.cos ((2 * (i : ℝ) + 1) * β)| ≤ 2 := fun i _ ↦ by
    rw [abs_mul, abs_two]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  unfold evenModeQuot
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (le_of_eq ?_))
  rw [sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

/-- `|(2m+1) sin ((2m+1)β)| ≤ 2m + 1`, for every `m` and `β`. -/
theorem abs_pressModeDeriv_le (m : ℕ) (β : ℝ) : |pressModeDeriv m β| ≤ 2 * (m : ℝ) + 1 := by
  unfold pressModeDeriv
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- The quotient `cos ((2m+1)β) / cos β`, a cosine sum with one coefficient `±1` and `m`
coefficients `±2`, is at most `2m + 1` in absolute value, for every `m` and `β`. -/
theorem abs_cosQuotMode_le (m : ℕ) (β : ℝ) : |cosQuotMode m β| ≤ 2 * (m : ℝ) + 1 := by
  have h0 : |(cosQuotientCoeff m 0 : ℝ) * Real.cos (2 * ((0 : ℕ) : ℝ) * β)| ≤ 1 := by
    rw [cosQuotientCoeff_zero, abs_mul]
    push_cast
    rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact Real.abs_cos_le_one _
  have hs : ∀ s ∈ range m,
      |(cosQuotientCoeff m (s + 1) : ℝ) * Real.cos (2 * ((s + 1 : ℕ) : ℝ) * β)| ≤ 2 :=
    fun s hs ↦ by
      rw [cosQuotientCoeff_succ_of_lt (mem_range.mp hs), abs_mul]
      push_cast
      rw [abs_mul, abs_two, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  have h1 : |∑ s ∈ range m, (cosQuotientCoeff m (s + 1) : ℝ) *
      Real.cos (2 * ((s + 1 : ℕ) : ℝ) * β)| ≤ ∑ _s ∈ range m, (2 : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum hs)
  rw [sum_const, card_range, nsmul_eq_mul] at h1
  unfold cosQuotMode
  rw [sum_range_succ']
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `|sin ((2m+1)β)| ≤ 1`, for every `m` and `β`. -/
theorem abs_sinMode_le (m : ℕ) (β : ℝ) : |sinMode m β| ≤ 1 := by
  unfold sinMode
  exact Real.abs_sin_le_one _

/-- `|(2m+1) cos ((2m+1)β)| ≤ 2m + 1`, for every `m` and `β`. -/
theorem abs_sinModeDeriv_le (m : ℕ) (β : ℝ) : |sinModeDeriv m β| ≤ 2 * (m : ℝ) + 1 := by
  unfold sinModeDeriv
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

/-- The transposed mode of `sin ((2m+1)β)` at the index `i` is at most `2i + 4` in absolute
value, for every `β`: its weight. -/
theorem abs_profTransposed_sinMode_le (i : ℕ) (β : ℝ) :
    |profTransposed sinMode i β| ≤ 2 * (i : ℝ) + 4 := by
  have h : |profTransposed sinMode i β| ≤ 3 * (1 : ℝ) + ((i : ℝ) + 1) * 1 + (i : ℝ) * 1 :=
    abs_profTransposed_le (κ := sinMode) (β := β) (b := fun _ ↦ 1) (abs_sinMode_le i β)
      (abs_sinMode_le (i + 1) β) (abs_sinMode_le (i - 1) β)
  linarith

/-- The transposed mode of `(2m+1) cos ((2m+1)β)` at the index `i` is at most its weight
`3 (2i+1) + (i+1) (2(i+1)+1) + i (2(i-1)+1)` in absolute value, for every `β`. -/
theorem abs_profTransposed_sinModeDeriv_le (i : ℕ) (β : ℝ) :
    |profTransposed sinModeDeriv i β| ≤ 3 * (2 * (i : ℝ) + 1) +
      ((i : ℝ) + 1) * (2 * ((i + 1 : ℕ) : ℝ) + 1) + (i : ℝ) * (2 * ((i - 1 : ℕ) : ℝ) + 1) :=
  abs_profTransposed_le (κ := sinModeDeriv) (β := β) (b := fun m ↦ 2 * (m : ℝ) + 1)
    (abs_sinModeDeriv_le i β) (abs_sinModeDeriv_le (i + 1) β) (abs_sinModeDeriv_le (i - 1) β)

/-- The transposed mode of `(2m+1) cos ((2m+1)β)` at an index `i < N₁` is at most
`(2 N₁ + 3) (2 N₁ + 1)` in absolute value, for every `β`. -/
theorem abs_profTransposed_sinModeDeriv_le_of_lt {N₁ i : ℕ} (hi : i < N₁) (β : ℝ) :
    |profTransposed sinModeDeriv i β| ≤ (2 * (N₁ : ℝ) + 3) * (2 * N₁ + 1) := by
  have h := abs_profTransposed_sinModeDeriv_le i β
  have h0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h3 : (i : ℝ) + 1 ≤ N₁ := by exact_mod_cast (show i + 1 ≤ N₁ by omega)
  have c1 : ((i + 1 : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast (show i + 1 ≤ N₁ by omega)
  have c2 : ((i - 1 : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast (show i - 1 ≤ N₁ by omega)
  have p1 : ((i : ℝ) + 1) * (2 * ((i + 1 : ℕ) : ℝ) + 1) ≤ (N₁ : ℝ) * (2 * N₁ + 1) :=
    mul_le_mul h3 (by linarith) (by positivity) (Nat.cast_nonneg N₁)
  have p2 : (i : ℝ) * (2 * ((i - 1 : ℕ) : ℝ) + 1) ≤ (N₁ : ℝ) * (2 * N₁ + 1) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (Nat.cast_nonneg N₁)
  nlinarith [h, p1, p2, h3, h0]

/-- The coefficient of `(2m+2) cos ((2m+2)β)` at a mesh node is within `(2m+2) (2^62 + 1)` of
its bias, for `m ≤ M`: how `abs_coef_sub_le_of_abs_le` joins a node lemma and the size of its
mode; the other families are the same line. -/
example {N lit : ℕ} (hN : 0 < N) (hlit : WordsSound N lit) (a : ℕ) {M m : ℕ} (hm : m ≤ M) :
    |(betaCoefDCosE N M lit a m : ℤ) - betaBiasE M| ≤
      ((2 * m + 2 : ℕ) : ℤ) * (2 ^ 62 + 1 : ℕ) :=
  abs_coef_sub_le_of_abs_le (by norm_num) (abs_evenModeDeriv_node_sub_le hN hlit a hm)
    (abs_evenModeDeriv_le m _)

/-- **The size of a transposed coefficient.** If the coefficients `c` of a family at the three
indices `i`, `i + 1`, `i - 1` are within `X` of their bias `b`, with `c (i-1) ≤ 2b` and
`i ≤ N₁`, then the transposed coefficient `polTransposed c b N₁ i` is within `(2 N₁ + 4) X` of
its bias `(2 N₁ + 4) b`. -/
theorem natAbs_polTransposed_sub_le {c : ℕ → ℕ} {b N₁ i X : ℕ}
    (h0 : ((c i : ℤ) - b).natAbs ≤ X) (h1 : ((c (i + 1) : ℤ) - b).natAbs ≤ X)
    (h2 : ((c (i - 1) : ℤ) - b).natAbs ≤ X) (hc : c (i - 1) ≤ 2 * b) (hi : i ≤ N₁) :
    ((polTransposed c b N₁ i : ℤ) - ((2 * N₁ + 4) * b : ℕ)).natAbs ≤ (2 * N₁ + 4) * X := by
  have r : ∀ m : ℕ, ((c m : ℤ) - b).natAbs ≤ X → |(c m : ℝ) - b| ≤ X := fun m hm ↦ by
    have hz : |(c m : ℤ) - b| ≤ (X : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hm
    have hr : |(((c m : ℤ) - b : ℤ) : ℝ)| ≤ X := by exact_mod_cast hz
    push_cast at hr
    exact hr
  have a0 := abs_le.mp (r i h0)
  have a1 := abs_le.mp (r (i + 1) h1)
  have a2 := abs_le.mp (r (i - 1) h2)
  have e : ((polTransposed c b N₁ i : ℝ) - ((2 * N₁ + 4) * b : ℕ)) =
      3 * ((c i : ℝ) - b) + ((i : ℝ) + 1) * ((c (i + 1) : ℝ) - b) -
        (i : ℝ) * ((c (i - 1) : ℝ) - b) := cast_transposed_coef_sub hc hi
  have e' : (((polTransposed c b N₁ i : ℤ) - ((2 * N₁ + 4) * b : ℕ) : ℤ) : ℝ) =
      (polTransposed c b N₁ i : ℝ) - ((2 * N₁ + 4) * b : ℕ) := by
    push_cast
    ring
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hi1 : (0 : ℝ) ≤ (i : ℝ) + 1 := by linarith
  have hiN : (i : ℝ) ≤ N₁ := by exact_mod_cast hi
  have p1u := mul_le_mul_of_nonneg_left a1.2 hi1
  have p1l := mul_le_mul_of_nonneg_left a1.1 hi1
  have p2u := mul_le_mul_of_nonneg_left a2.2 hi0
  have p2l := mul_le_mul_of_nonneg_left a2.1 hi0
  have pN := mul_le_mul_of_nonneg_right hiN (Nat.cast_nonneg X)
  apply natAbs_le_of_abs_le
  rw [e', e, abs_le]
  push_cast
  constructor <;> nlinarith [a0.1, a0.2, p1u, p1l, p2u, p2l, pN]

/-! ### Weighted sums of the slots of a block, and the sum of the entry bounds -/

/-- The weighted sum of the absolute values of the slots `idx l`, `l < L`, of the `rows` data
rows of width `w`, with the weight `ω m` of the row `m`. -/
noncomputable def slotWeightSum (w rows L : ℕ) (idx : ℕ → ℕ) (data : ℕ → ℕ) (ω : ℕ → ℝ) : ℝ :=
  ∑ m ∈ range rows, ∑ l ∈ range L, |(signedSlot w (idx l) (data m) : ℝ)| * ω m

/-- The weighted sum of a block grows with the weights of its rows: one check with the largest
weights of an array bounds the sums of the smaller weights. -/
theorem slotWeightSum_le_of_le {w rows L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ} {ω ω' : ℕ → ℝ}
    (h : ∀ m < rows, ω m ≤ ω' m) :
    slotWeightSum w rows L idx data ω ≤ slotWeightSum w rows L idx data ω' := by
  unfold slotWeightSum
  exact sum_le_sum fun m hm ↦ sum_le_sum fun l _ ↦
    mul_le_mul_of_nonneg_left (h m (mem_range.mp hm)) (abs_nonneg _)

/-- **The weighted sums of the columns add up to the weighted sum of the block.** For data on
the grid `2^-g`: the sum over `l < L` of `(∑_m |D_{m, idx l} / 2^g| ω_m) 2⁻⁶²` is
`slotWeightSum` over `2^(g+62)`, for all data rows, every slot map and all weights. -/
theorem sum_fin_weighted_div_eq (w rows g L : ℕ) (idx : ℕ → ℕ) (data : ℕ → ℕ) (ω : ℕ → ℝ) :
    ∑ l : Fin L,
        (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 =
      slotWeightSum w rows L idx data ω / 2 ^ (g + 62) := by
  have hg : (0 : ℝ) < 2 ^ g := by positivity
  have e1 : ∀ l : ℕ,
      (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 =
        (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ)| * ω m) / 2 ^ (g + 62) :=
    fun l ↦ by
      rw [pow_add (2 : ℝ) g 62, ← div_div,
        sum_div (range rows) (fun m ↦ |(signedSlot w (idx l) (data m) : ℝ)| * ω m) (2 ^ g)]
      congr 1
      exact sum_congr rfl fun m _ ↦ by rw [abs_div, abs_of_pos hg, div_mul_eq_mul_div]
  unfold slotWeightSum
  rw [sum_comm, sum_div, ← Fin.sum_univ_eq_sum_range (fun l ↦
    (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ)| * ω m) / 2 ^ (g + 62)) L]
  exact sum_congr rfl fun l _ ↦ e1 l

/-- **Entry bounds with the weighted sum of a column, summed over the columns.** If the entry
`l` of `x` is within `t (∑_m |D_{m, idx l} / 2^g| ω_m) 2⁻⁶² + d` of `H l` for every `l < L`,
then the sum of the distances is at most `t` times `slotWeightSum` over `2^(g+62)`, plus
`L d`. -/
theorem sum_abs_sub_le_of_weighted {w rows g L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ} {ω : ℕ → ℝ}
    {x H : Fin L → ℝ} {t d : ℝ}
    (h : ∀ l : Fin L, |x l - H l| ≤
      t * ((∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        d) :
    ∑ l : Fin L, |x l - H l| ≤
      t * (slotWeightSum w rows L idx data ω / 2 ^ (g + 62)) + L * d := by
  have e : ∑ l : Fin L,
      (t * ((∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62) +
        d) = t * (slotWeightSum w rows L idx data ω / 2 ^ (g + 62)) + L * d := by
    rw [sum_add_distrib, ← mul_sum, sum_fin_weighted_div_eq w rows g L idx data ω, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← e]
  exact sum_le_sum fun l _ ↦ h l

/-- The statement of `sum_abs_sub_le_of_weighted` for the entry bounds of a first stage without
a factor: `(∑_m |D_{m, idx l} / 2^g| ω_m) 2⁻⁶² + 2^-(e+1)`. -/
theorem sum_abs_sub_le_of_stage {w rows g e L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ} {ω : ℕ → ℝ}
    {x H : Fin L → ℝ}
    (h : ∀ l : Fin L, |x l - H l| ≤
      (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1)) :
    ∑ l : Fin L, |x l - H l| ≤
      slotWeightSum w rows L idx data ω / 2 ^ (g + 62) + L / 2 ^ (e + 1) := by
  have h1 := sum_abs_sub_le_of_weighted (w := w) (rows := rows) (g := g) (idx := idx)
    (data := data) (ω := ω) (x := x) (H := H) (t := 1) (d := 1 / 2 ^ (e + 1))
    fun l ↦ by rw [one_mul]; exact h l
  rw [one_mul, mul_one_div] at h1
  exact h1

/-- The statement of `sum_abs_sub_le_of_weighted` for the entry bounds of a first stage of data
near their grid, which have one more term `b`. -/
theorem sum_abs_sub_le_of_stage_add {w rows g e L : ℕ} {idx : ℕ → ℕ} {data : ℕ → ℕ}
    {ω : ℕ → ℝ} {x H : Fin L → ℝ} {b : ℝ}
    (h : ∀ l : Fin L, |x l - H l| ≤
      (∑ m ∈ range rows, |(signedSlot w (idx l) (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) + b) :
    ∑ l : Fin L, |x l - H l| ≤
      slotWeightSum w rows L idx data ω / 2 ^ (g + 62) + L / 2 ^ (e + 1) + L * b := by
  have h1 := sum_abs_sub_le_of_weighted (w := w) (rows := rows) (g := g) (idx := idx)
    (data := data) (ω := ω) (x := x) (H := H) (t := 1) (d := 1 / 2 ^ (e + 1) + b)
    fun l ↦ by rw [one_mul, ← add_assoc]; exact h l
  rw [one_mul, mul_add, mul_one_div, ← add_assoc] at h1
  exact h1

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### The list of the first stages, written out -/

/-- **The 23 first stages at the node `a`**, with their coefficient functions: the sources of
the fields with `sin ((2m+2)β)`, its derivative, its second derivative and its quotient by
`sin β`; minus the stored pressure with `-(2m+1) sin ((2m+1)β)` and with the quotient
`cos ((2m+1)β) / cos β`; `22²` times the three components of the tables; the sources of the
profile with `sin ((2m+1)β)` (`κ = 0`) and with its derivative (`κ = 1`). -/
theorem stageList_eq (a : ℕ) :
    K.stageList a =
      [K.fieldStage 0 (betaCoefSinE K.N K.M K.lit a), K.fieldStage 1 (betaCoefSinE K.N K.M K.lit a),
        K.fieldStage 2 (betaCoefSinE K.N K.M K.lit a),
        K.fieldStage 0 (betaCoefDCosE K.N K.M K.lit a),
        K.fieldStage 1 (betaCoefDCosE K.N K.M K.lit a),
        K.fieldStage 2 (betaCoefDCosE K.N K.M K.lit a),
        K.fieldStage 0 (betaCoefDDSinE K.N K.M K.lit a),
        K.fieldStage 1 (betaCoefDDSinE K.N K.M K.lit a),
        K.fieldStage 2 (betaCoefDDSinE K.N K.M K.lit a),
        K.fieldStage 0 (betaCoefQE K.N K.M K.lit a), K.fieldStage 1 (betaCoefQE K.N K.M K.lit a),
        K.fieldStage 2 (betaCoefQE K.N K.M K.lit a),
        K.pressStage (betaCoefDSinNegO K.N K.M K.lit a),
        K.pressStage (betaCoefDCO K.N K.M K.lit a),
        K.tableStage a 0, K.tableStage a 1, K.tableStage a 2,
        K.profStage a 0 0, K.profStage a 1 0, K.profStage a 2 0,
        K.profStage a 0 1, K.profStage a 1 1, K.profStage a 2 1] := rfl

namespace DataNear

variable {K} {D Dt G : ℕ} {δ : ℝ} {B : ℕ → DecayingCoefficients K.M K.L} {p : ℕ → ℕ → ℕ → ℝ}
  {c : ℕ → Fin 3 → Fin (K.M + 1) → Fin K.L → ℝ} {A : CandidateCoefficients K.N₁ K.K}

/-! ### The eight stages, summed over the columns -/

/-- **The radial first stage of a field, summed over the columns**: the distances of
`abs_radEntry_sub_le` add up to the weighted sum of the radial slots of the field `j`. -/
theorem sum_abs_radEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin K.L,
        |(stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.rad (K.L * j + l) : ℝ) / 2 ^ e -
          fieldRow (B j) 0 κ l β| ≤
      slotWeightSum K.w K.M K.L (fun l ↦ K.L * j + l) K.rad ω / 2 ^ (D + 62) +
        K.L / 2 ^ (e + 1) :=
  sum_abs_sub_le_of_stage (idx := fun l ↦ K.L * j + l)
    fun l ↦ h.abs_radEntry_sub_le hj l hr he κ β hκ

/-- **The polar first stage of a field, summed over the columns**, for the `M + 1` rows of the
polar numerators and `4 μ_l fieldRow (B j) 1 κ l β`. -/
theorem sum_abs_polEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M + 1, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin K.L,
        |(stageEntry 1 K.w (K.M + 1) (betaBiasE K.M) K.r coef K.pol (K.L * j + l) : ℝ) / 2 ^ e -
          4 * evenAngularEigenvalue l * fieldRow (B j) 1 κ l β| ≤
      slotWeightSum K.w (K.M + 1) K.L (fun l ↦ K.L * j + l) K.pol ω / 2 ^ (D + 62) +
        K.L / 2 ^ (e + 1) :=
  sum_abs_sub_le_of_stage (idx := fun l ↦ K.L * j + l)
    fun l ↦ h.abs_polEntry_sub_le hj l hr he κ β hκ

/-- **The swirl first stage of a field, summed over the columns**, for the swirl rows and
`fieldRow (B j) 2 κ l β`. -/
theorem sum_abs_swEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    {e : ℕ} (hr : 1 ≤ K.r) (he : K.r + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin K.L,
        |(stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.sw (K.L * j + l) : ℝ) / 2 ^ e -
          fieldRow (B j) 2 κ l β| ≤
      slotWeightSum K.w K.M K.L (fun l ↦ K.L * j + l) K.sw ω / 2 ^ (D + 62) +
        K.L / 2 ^ (e + 1) :=
  sum_abs_sub_le_of_stage (idx := fun l ↦ K.L * j + l)
    fun l ↦ h.abs_swEntry_sub_le hj l hr he κ β hκ

/-- **The first stage of the stored pressure of a field, summed over the columns**, against
the sums `∑_m p j m l κ_m(β)`; the stage of the program is minus the entries. -/
theorem sum_abs_prEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    {e : ℕ} (hr : 1 ≤ K.rp) (he : K.rp + e = D + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ}
    {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M, |κ m β - ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    ∑ l : Fin K.L,
        |(stageEntry 1 K.w K.M (betaBiasE K.M) K.rp coef K.pr (K.L * j + l) : ℝ) / 2 ^ e -
          ∑ m : Fin K.M, p j m l * κ m β| ≤
      slotWeightSum K.w K.M K.L (fun l ↦ K.L * j + l) K.pr ω / 2 ^ (D + 62) +
        K.L / 2 ^ (e + 1) :=
  sum_abs_sub_le_of_stage (idx := fun l ↦ K.L * j + l)
    fun l ↦ h.abs_prEntry_sub_le hj l hr he κ β hκ

/-- **The first stage of a component of the table of a field, summed over the columns.** For a
real number `S = 484`, the square of the scale `22` of the fields: the distances of
`abs_tabEntry_sub_le` add up to `484` times the weighted sum of the slots of the table of the
field `j`, against `S` times the sums of the table. -/
theorem sum_abs_tabEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {j : ℕ} (hj : j < K.F)
    (k : Fin 3) {e : ℕ} (hr : 1 ≤ K.rt) (he : K.rt + e = Dt + 62) (β : ℝ) {coef : ℕ → ℕ}
    {ω : ℕ → ℝ}
    (hκ : ∀ m < K.M + 1, |Real.cos (2 * (m : ℝ) * β) -
      ((coef m : ℝ) - betaBiasE K.M) / 2 ^ 62| ≤ ω m / 2 ^ 62) {S : ℝ} (hS : S = 484) :
    ∑ l : Fin K.L,
        |(stageEntry 484 K.wt (K.M + 1) (betaBiasE K.M) K.rt coef (K.tab k) (K.L * j + l) : ℝ) /
            2 ^ e - S * ∑ m : Fin (K.M + 1), c j k m l * Real.cos (2 * m * β)| ≤
      484 * (slotWeightSum K.wt (K.M + 1) K.L (fun l ↦ K.L * j + l) (K.tab k) ω /
          2 ^ (Dt + 62)) + K.L / 2 ^ (e + 1) := by
  have e484 : ((484 : ℤ) : ℝ) = 484 := by norm_num
  have h1 := sum_abs_sub_le_of_weighted (idx := fun l ↦ K.L * j + l)
    fun l ↦ h.abs_tabEntry_sub_le hj k l hr he β hκ
  rw [e484, abs_of_pos (by norm_num : (0 : ℝ) < 484), mul_one_div] at h1
  rw [hS]
  exact h1

/-- **The radial first stage of the profile, summed over the columns**: the distances of
`abs_pradEntry_sub_le` add up, with the term `K N₁ δ Bκ` of the profile near its grid. -/
theorem sum_abs_pradEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {e : ℕ} (hr : 1 ≤ K.rq)
    (he : K.rq + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) {Bκ : ℝ}
    (hB : ∀ m < K.N₁, |κ m β| ≤ Bκ) :
    ∑ l : Fin K.K, |(stageEntry 1 K.v K.N₁ α K.rq coef K.prad l : ℝ) / 2 ^ e -
        profRow A 0 κ l β| ≤
      slotWeightSum K.v K.N₁ K.K (fun l ↦ l) K.prad ω / 2 ^ (G + 62) + K.K / 2 ^ (e + 1) +
        K.K * (K.N₁ * (δ * Bκ)) :=
  sum_abs_sub_le_of_stage_add (idx := fun l ↦ l)
    fun l ↦ h.abs_pradEntry_sub_le l hr he κ β hκ hB

/-- **The polar first stage of the profile, summed over the columns**, for coefficients of the
transposed modes and `-2 μ_l profRow A 1 κ l β`. -/
theorem sum_abs_ppolEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {e : ℕ} (hr : 1 ≤ K.rq)
    (he : K.rq + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ} {ω : ℕ → ℝ}
    (hφ : ∀ i < K.N₁, |profTransposed κ i β - ((coef i : ℝ) - α) / 2 ^ 62| ≤ ω i / 2 ^ 62)
    {Bκ : ℝ} (hB : ∀ i < K.N₁, |profTransposed κ i β| ≤ Bκ) :
    ∑ l : Fin K.K, |(stageEntry 1 K.v K.N₁ α K.rq coef K.prad l : ℝ) / 2 ^ e -
        -(2 * evenAngularEigenvalue l) * profRow A 1 κ l β| ≤
      slotWeightSum K.v K.N₁ K.K (fun l ↦ l) K.prad ω / 2 ^ (G + 62) + K.K / 2 ^ (e + 1) +
        K.K * (K.N₁ * (δ * Bκ)) :=
  sum_abs_sub_le_of_stage_add (idx := fun l ↦ l)
    fun l ↦ h.abs_ppolEntry_sub_le l hr he κ β hφ hB

/-- **The swirl first stage of the profile, summed over the columns**, for the swirl rows, the
shift `K.rs` and `profRow A 2 κ l β`. -/
theorem sum_abs_pswEntry_sub_le (h : K.DataNear D Dt G δ B p c A) {e : ℕ} (hr : 1 ≤ K.rs)
    (he : K.rs + e = G + 62) (κ : ℕ → ℝ → ℝ) (β : ℝ) {coef : ℕ → ℕ} {α : ℕ} {ω : ℕ → ℝ}
    (hκ : ∀ m < K.N₁, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) {Bκ : ℝ}
    (hB : ∀ m < K.N₁, |κ m β| ≤ Bκ) :
    ∑ l : Fin K.K, |(stageEntry 1 K.v K.N₁ α K.rs coef K.psw l : ℝ) / 2 ^ e -
        profRow A 2 κ l β| ≤
      slotWeightSum K.v K.N₁ K.K (fun l ↦ l) K.psw ω / 2 ^ (G + 62) + K.K / 2 ^ (e + 1) +
        K.K * (K.N₁ * (δ * Bκ)) :=
  sum_abs_sub_le_of_stage_add (idx := fun l ↦ l)
    fun l ↦ h.abs_pswEntry_sub_le l hr he κ β hκ hB

end DataNear

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
