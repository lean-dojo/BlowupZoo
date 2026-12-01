/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.StageSound
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.PolarTransposed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The first stages of a program record as packed rows of rounded sums

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms at a node
23 rounded first stages from eight data arrays: the radial, polar and swirl rows of the fields,
the rows of their stored pressure, the rows of their tables, and the radial and swirl rows of
the profile (its polar stage comes from the radial rows by the transposed stencil). Which
packed rows are these stages?

## The idea

Each stage is one `opStage`, a rounded multiple of one (the table, with the factor `22²`), or
minus one (the pressure). So `StageSound.lean` gives its slots as the integers `stageEntry`,
under the fits of the sums of the data against the coefficients. The distance of a slot to the
exact first stage is that of `StageSound.lean` for a factor `s`; here it is stated without a
factor, for exact data and for data within `δ` of their grid.

## Main results

All for every program record `K` (scope: all records, all coefficient functions).

* `abs_stageEntry_one_div_sub_sum_fin_le`, `abs_stageEntry_one_div_sub_sum_fin_le_of_near`
  (all widths, all data, all families with a bound of their modes at `β`): the distance of an
  entry without a factor to a sum over `Fin rows`, for exact data and for data near the grid.
* `OperatorKernel.fieldStage_zero`, `fieldStage_one`, `fieldStage_two`, `pressStage_eq`,
  `tableStage_eq`, `profStage_zero`, `profStage_one`, `profStage_two`: the first stages as
  `opStage` or `zRound` of a multiple.
* `OperatorKernel.fieldStage_zero_eq_zPack`, `fieldStage_one_eq_zPack`,
  `fieldStage_two_eq_zPack`, `pressStage_eq_zPack`, `tableStage_eq_zPack`,
  `profStage_zero_eq_zPack`, `profStage_one_eq_zPack`, `profStage_two_eq_zPack`: the first
  stages as packed rows of `stageEntry`, under the fits of `opStage_eq_zPack`.

## Relations

`opStage_eq_zPack`, `zRound_mul_zOfBiased_eq_zPack`, `stageEntry`,
`abs_stageEntry_div_sub_sum_fin_le`, `abs_stageEntry_div_sub_sum_fin_le_of_near`
(`Exact/InverseResidual/StageSound.lean`); `OperatorKernel` and its stages, `polTransposed`
(`Exact/InverseResidual/OperatorRowPrograms.lean`). What the data rows hold, and the distance
of the slots of the eight stages to level 8's `fieldRow`, `profRow` and the sums of the tables,
is `OperatorKernel.DataNear` with its lemmas (`Exact/InverseResidual/OperatorDataNear.lean`).

## What stays open

The fits are hypotheses here: they come from kernel checks of sums of the data rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients evenAngularEigenvalue betaBias
  betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased)
open NavierStokes.Nonuniqueness.Determinant (profRow)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)

/-- **An entry of a first stage without a factor against a sum over `Fin rows`**: the statement
of `abs_stageEntry_div_sub_sum_fin_le` for `s = 1`. -/
theorem abs_stageEntry_one_div_sub_sum_fin_le {w rows α r g e : ℕ} {coef data : ℕ → ℕ} (k : ℕ)
    (hr : 1 ≤ r) (he : r + e = g + 62) (c : Fin rows → ℝ)
    (hc : ∀ m : Fin rows, c m = (signedSlot w k (data m) : ℝ) / 2 ^ g) (κ : ℕ → ℝ → ℝ) (β : ℝ)
    {ω : ℕ → ℝ} (hκ : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62) :
    |(stageEntry 1 w rows α r coef data k : ℝ) / 2 ^ e - ∑ m : Fin rows, c m * κ m β| ≤
      (∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) := by
  have h := abs_stageEntry_div_sub_sum_fin_le (α := α) (coef := coef) 1 k hr he c hc κ β hκ
  rw [Int.cast_one, one_mul, abs_one, one_mul] at h
  exact h

/-- **An entry of a first stage without a factor, for data near the grid**: the statement of
`abs_stageEntry_div_sub_sum_fin_le_of_near` for `s = 1`. -/
theorem abs_stageEntry_one_div_sub_sum_fin_le_of_near {w rows α r g e : ℕ} {coef data : ℕ → ℕ}
    (k : ℕ) (hr : 1 ≤ r) (he : r + e = g + 62) (c : Fin rows → ℝ) {δ : ℝ}
    (hc : ∀ m : Fin rows, |c m - (signedSlot w k (data m) : ℝ) / 2 ^ g| ≤ δ) (κ : ℕ → ℝ → ℝ)
    (β : ℝ) {ω : ℕ → ℝ} (hκ : ∀ m < rows, |κ m β - ((coef m : ℝ) - α) / 2 ^ 62| ≤ ω m / 2 ^ 62)
    {B : ℝ} (hB : ∀ m < rows, |κ m β| ≤ B) :
    |(stageEntry 1 w rows α r coef data k : ℝ) / 2 ^ e - ∑ m : Fin rows, c m * κ m β| ≤
      (∑ m ∈ range rows, |(signedSlot w k (data m) : ℝ) / 2 ^ g| * ω m) / 2 ^ 62 +
        1 / 2 ^ (e + 1) + rows * (δ * B) := by
  have h := abs_stageEntry_div_sub_sum_fin_le_of_near (α := α) (coef := coef) 1 k hr he c hc κ β
    hκ hB
  rw [Int.cast_one, one_mul, abs_one, one_mul, one_mul] at h
  exact h

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### The first stages as rounded combinations -/

/-- The radial first stage of the fields is the rounded combination of the radial rows. -/
theorem fieldStage_zero (coef : ℕ → ℕ) :
    K.fieldStage 0 coef = opStage K.w K.nF K.M (betaBiasE K.M) K.r coef K.rad := rfl

/-- The polar first stage of the fields is the rounded combination of the `M + 1` rows of the
polar numerators. -/
theorem fieldStage_one (coef : ℕ → ℕ) :
    K.fieldStage 1 coef = opStage K.w K.nF (K.M + 1) (betaBiasE K.M) K.r coef K.pol := rfl

/-- The swirl first stage of the fields is the rounded combination of the swirl rows. -/
theorem fieldStage_two (coef : ℕ → ℕ) :
    K.fieldStage 2 coef = opStage K.w K.nF K.M (betaBiasE K.M) K.r coef K.sw := rfl

/-- The first stage of the pressure is minus the rounded combination of the rows of the stored
pressure. -/
theorem pressStage_eq (coef : ℕ → ℕ) :
    K.pressStage coef = -opStage K.w K.nF K.M (betaBiasE K.M) K.rp coef K.pr := rfl

/-- The first stage of the component `k` of the tables is the rounded multiple by `22² = 484`
of the combination of its `M + 1` rows with the cosines of even frequencies. -/
theorem tableStage_eq (a k : ℕ) :
    K.tableStage a k = zRound K.wt K.nF K.rt (484 * zOfBiased K.wt K.nF
      (packedRowCombination K.wt K.nF (K.M + 1) (betaBiasE K.M)
        (betaCoefCosT K.N K.M K.lit a) (K.tab k))) := rfl

/-- The radial first stage of the profile is the rounded combination of its radial rows. -/
theorem profStage_zero (a κ : ℕ) :
    K.profStage a 0 κ = opStage K.v K.K K.N₁ (betaBias K.N₁) K.rq
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.prad := by
  simp [profStage]

/-- The polar first stage of the profile is the rounded combination of its radial rows with the
transposed coefficients, at the bias `(2 N₁ + 4)` times the bias of the modes. -/
theorem profStage_one (a κ : ℕ) :
    K.profStage a 1 κ = opStage K.v K.K K.N₁ ((2 * K.N₁ + 4) * betaBias K.N₁) K.rq
      (polTransposed (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a)
        (betaCoefDCos K.N K.N₁ K.lit a)) (betaBias K.N₁) K.N₁) K.prad := by
  simp [profStage]

/-- The swirl first stage of the profile is the rounded combination of its swirl rows. -/
theorem profStage_two (a κ : ℕ) :
    K.profStage a 2 κ = opStage K.v K.K K.N₁ (betaBias K.N₁) K.rs
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.psw := by
  simp [profStage]

/-! ### The first stages as packed rows -/

/-- The radial first stage of the fields is the packed row of its entries, under the fits. -/
theorem fieldStage_zero_eq_zPack {coef : ℕ → ℕ} (hr : K.r + 1 ≤ K.w)
    (hdata : ∀ m < K.M, K.rad m < 2 ^ (K.w * K.nF))
    (hfit : ∀ k < K.nF,
      |stageSum K.w K.M (betaBiasE K.M) coef K.rad k| + 2 ^ (K.r - 1) < 2 ^ (K.w - 1)) :
    K.fieldStage 0 coef = zPack K.w K.nF (stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.rad) := by
  rw [fieldStage_zero]
  exact opStage_eq_zPack hr hdata hfit

/-- The polar first stage of the fields is the packed row of its entries, under the fits. -/
theorem fieldStage_one_eq_zPack {coef : ℕ → ℕ} (hr : K.r + 1 ≤ K.w)
    (hdata : ∀ m < K.M + 1, K.pol m < 2 ^ (K.w * K.nF))
    (hfit : ∀ k < K.nF,
      |stageSum K.w (K.M + 1) (betaBiasE K.M) coef K.pol k| + 2 ^ (K.r - 1) < 2 ^ (K.w - 1)) :
    K.fieldStage 1 coef =
      zPack K.w K.nF (stageEntry 1 K.w (K.M + 1) (betaBiasE K.M) K.r coef K.pol) := by
  rw [fieldStage_one]
  exact opStage_eq_zPack hr hdata hfit

/-- The swirl first stage of the fields is the packed row of its entries, under the fits. -/
theorem fieldStage_two_eq_zPack {coef : ℕ → ℕ} (hr : K.r + 1 ≤ K.w)
    (hdata : ∀ m < K.M, K.sw m < 2 ^ (K.w * K.nF))
    (hfit : ∀ k < K.nF,
      |stageSum K.w K.M (betaBiasE K.M) coef K.sw k| + 2 ^ (K.r - 1) < 2 ^ (K.w - 1)) :
    K.fieldStage 2 coef = zPack K.w K.nF (stageEntry 1 K.w K.M (betaBiasE K.M) K.r coef K.sw) := by
  rw [fieldStage_two]
  exact opStage_eq_zPack hr hdata hfit

/-- The first stage of the pressure is the packed row of minus the entries of the rows of the
stored pressure, under the fits. -/
theorem pressStage_eq_zPack {coef : ℕ → ℕ} (hr : K.rp + 1 ≤ K.w)
    (hdata : ∀ m < K.M, K.pr m < 2 ^ (K.w * K.nF))
    (hfit : ∀ k < K.nF,
      |stageSum K.w K.M (betaBiasE K.M) coef K.pr k| + 2 ^ (K.rp - 1) < 2 ^ (K.w - 1)) :
    K.pressStage coef =
      zPack K.w K.nF fun k ↦ -stageEntry 1 K.w K.M (betaBiasE K.M) K.rp coef K.pr k := by
  rw [pressStage_eq, opStage_eq_zPack hr hdata hfit, zPack_neg]

/-- The first stage of the component `k` of the tables is the packed row of its entries with
the factor `484`, under the fits. -/
theorem tableStage_eq_zPack (a k : ℕ) (hr : K.rt + 1 ≤ K.wt)
    (hdata : ∀ m < K.M + 1, K.tab k m < 2 ^ (K.wt * K.nF))
    (hfit : ∀ i < K.nF, |stageSum K.wt (K.M + 1) (betaBiasE K.M) (betaCoefCosT K.N K.M K.lit a)
      (K.tab k) i| < 2 ^ (K.wt - 1))
    (hfits : ∀ i < K.nF, |484 * stageSum K.wt (K.M + 1) (betaBiasE K.M)
      (betaCoefCosT K.N K.M K.lit a) (K.tab k) i| + 2 ^ (K.rt - 1) < 2 ^ (K.wt - 1)) :
    K.tableStage a k = zPack K.wt K.nF (stageEntry 484 K.wt (K.M + 1) (betaBiasE K.M) K.rt
      (betaCoefCosT K.N K.M K.lit a) (K.tab k)) := by
  rw [tableStage_eq]
  exact zRound_mul_zOfBiased_eq_zPack 484 hr hdata hfit hfits

/-- The radial first stage of the profile is the packed row of its entries, under the fits. -/
theorem profStage_zero_eq_zPack (a κ : ℕ) (hr : K.rq + 1 ≤ K.v)
    (hdata : ∀ m < K.N₁, K.prad m < 2 ^ (K.v * K.K))
    (hfit : ∀ k < K.K, |stageSum K.v K.N₁ (betaBias K.N₁)
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.prad k| + 2 ^ (K.rq - 1) < 2 ^ (K.v - 1)) :
    K.profStage a 0 κ = zPack K.v K.K (stageEntry 1 K.v K.N₁ (betaBias K.N₁) K.rq
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.prad) := by
  rw [profStage_zero]
  exact opStage_eq_zPack hr hdata hfit

/-- The polar first stage of the profile is the packed row of its entries with the transposed
coefficients, under the fits. -/
theorem profStage_one_eq_zPack (a κ : ℕ) (hr : K.rq + 1 ≤ K.v)
    (hdata : ∀ m < K.N₁, K.prad m < 2 ^ (K.v * K.K))
    (hfit : ∀ k < K.K, |stageSum K.v K.N₁ ((2 * K.N₁ + 4) * betaBias K.N₁)
      (polTransposed (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a)
        (betaCoefDCos K.N K.N₁ K.lit a)) (betaBias K.N₁) K.N₁) K.prad k| +
      2 ^ (K.rq - 1) < 2 ^ (K.v - 1)) :
    K.profStage a 1 κ = zPack K.v K.K (stageEntry 1 K.v K.N₁ ((2 * K.N₁ + 4) * betaBias K.N₁)
      K.rq (polTransposed (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a)
        (betaCoefDCos K.N K.N₁ K.lit a)) (betaBias K.N₁) K.N₁) K.prad) := by
  rw [profStage_one]
  exact opStage_eq_zPack hr hdata hfit

/-- The swirl first stage of the profile is the packed row of its entries, under the fits. -/
theorem profStage_two_eq_zPack (a κ : ℕ) (hr : K.rs + 1 ≤ K.v)
    (hdata : ∀ m < K.N₁, K.psw m < 2 ^ (K.v * K.K))
    (hfit : ∀ k < K.K, |stageSum K.v K.N₁ (betaBias K.N₁)
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.psw k| + 2 ^ (K.rs - 1) < 2 ^ (K.v - 1)) :
    K.profStage a 2 κ = zPack K.v K.K (stageEntry 1 K.v K.N₁ (betaBias K.N₁) K.rs
      (cond (Nat.beq κ 0) (betaCoefSin K.N K.N₁ K.lit a) (betaCoefDCos K.N K.N₁ K.lit a))
      K.psw) := by
  rw [profStage_two]
  exact opStage_eq_zPack hr hdata hfit

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
