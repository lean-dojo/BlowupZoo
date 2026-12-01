/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BudgetPrograms
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.ModeBudgets
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VectorNear
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageExact
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The frequency budget of a series of a stored odd field, from its data rows

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs, for every row in `θ` of the residual table of a stored odd field, a bound by frequency
of its entries as functions of `β` (`HasRowBudget`). A row is made of series: sums over the
angular columns `l` of a vector of scalars, a function of `β`, times a fixed row in `θ`. Which
budget does such a series have, in bands of the frequency, in terms of sums of absolute values
of the stored data rows?

## The idea

Every exact vector of scalars of a field is a sum of terms. A term is a coefficient function
of `β` of small degree (`coefFun`) times the value of a source under a transform
(`sourceValue`). There are four sources: the radial, the polar and the swirl first stage and
the stored pressure. The value of a source is, up to a sign, the sum over its data rows `k` of
the entry of the row on its grid times a mode of `β` (`sourceMode`), and each mode is a
trigonometric sum of a known degree whose coefficients add up to at most a natural weight.

So the series of one term on rows `R l` in `θ` puts, for every data row `k`, the mass
`norm · weight k · ∑_l |entry k l| ρ l` at the exponent `degree k + degree of the coefficient`,
where `norm` bounds the coefficient sum of the coefficient function and `ρ l` the sum of the
absolute values of the row `R l`. Natural numbers `mass c f k` over `2^g` bound the sums over
the columns (`RowMasses`). In bands of width `Δ` the masses of one term are the band list
`termBands`, and a list of terms has the sum of the band lists of its terms (`termListBands`).

## Main results

* `sourceValue`, `sourceMode` (definitions; scope: all stored odd fields, all sources and
  transforms): the value of a source and the family of modes of its data rows.
* `isTrigSumLE_sourceMode` (all `M`, all sources `c < 4`, all transforms, all data rows): the
  mode of a data row is a trigonometric sum of the degree `sourceDegree` with the bound
  `sourceWeight`.
* `sourceValue_eq_sum` (all stored odd fields with 150 columns with `FieldRows` and
  `PressureRows` on one grid, all sources `c < 4`, transforms, columns and `β`): the value of a
  source is plus or minus the sum of its data rows against its modes.
* `vecExact_eq_sum_vecTerms` (all stored odd fields, all `lam`, `β`, vectors and columns): an
  exact vector at the scale `22` is the sum of its terms `vecTerms`, for a field of any scale.
* `RowMasses`, `RowMasses.sum_abs_div_mul_le`, `termListBands` (all rows, all column norms,
  all properties of the pairs of a source and a family): the masses of the data rows and the
  band list of a list of terms.
* `hasRowBudget_bandPoly_termSeries` (all such fields, all lists of terms whose pairs have
  masses, all rows `R` with the column norms of the family, all `|lam| ≤ Λ`, all band widths
  `Δ > 0`): the series of a list of terms has the budget `bandPoly Δ` of `termListBands`.
* `sourceDegree_le` (all `M`, sources `c < 4`, transforms, data rows): the degree of a mode is
  at most `2M + 2`.

## Relations

`sourceCount`, `sourceData`, `sourceWeight`, `sourceDegree`, `vecTerms`, `laterDegree`,
`firstDegree`, `stencilDegree`, `polarDegree`, `coefDegree` (`BudgetPrograms.lean`);
`isTrigSumLE_laterMode`, `isTrigSumLE_firstMode`, `isTrigSumLE_mergedMode`,
`isTrigSumLE_polarMode`, `coefFun`, `coefNorm`, `isTrigSumLE_coefFun` (`ModeBudgets.lean`);
`sum_stageData_zero_eq_stageValue`, `sum_stageData_one_eq_neg_stageValue`,
`sum_stageData_two_eq_stageValue`, `sum_pressureRows_div_mul`, `PressureRows`, `polarMode`
(`StageExact.lean`); `OddFields.FieldRows` (`Exact/OddFields/StageValues.lean`); `sourceStage`,
`stageReals`, `stageRealsOf`, `stageKind` (`StageNear.lean`); `vecExact`
(`Exact/InverseResidual/OperatorVecDefs.lean`); `mergedCoef_of_lt`, `mergedCoef_of_le`
(`StageModes.lean`). The budgets are `PDE.Analysis.HasRowBudget`, `bandPoly`, `bandAdd`
(staged, `Upstream/PDEAtlas/Analysis/SpecialFunctions/Trigonometric/FrequencyBudget.lean`,
`RowExprBudget.lean`), and the general statement about a list of terms is
`hasRowBudget_bandPoly_list_termBands` with `termBands` (staged, `FrequencyBudgetBands.lean`):
`hasRowBudget_bandPoly_termSeries` is its case for the terms of a stored odd field, with
`sourceValue_eq_sum`. `RowKernel.sourceWeight c WE WO` (`StageNear.lean`)
makes the same choice by the source for the weights `WE`, `WO` of a record, and the size chain
of `StageNear.lean` bounds the same sums at one `β`; no statement links the two here.
`LeafBudgets.lean` applies the series to the vectors, the leaves and the row functions of a
field.

## What stays open

That natural numbers `mass c f k` bound the sums over the columns of the data rows
(`RowMasses`) is a hypothesis here: it is a kernel check of the stored rows of a field. The
bounds use absolute values of the stored coefficients, so they do not see cancellation between
data rows or between terms.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients angularEigenvalue)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (vecExact)

/-! ### The sources: values and modes -/

/-- The value at `β` of the source `c` of a stored odd field under the transform `t`, at the
column `l`: the first stage `sourceStage B c (stageKind t) β l` for the three sources of the
velocity (`0` radial, `1` polar, `2` swirl), the column sum of the stored pressure against the
modes of the later columns for `c ≥ 3`. -/
def sourceValue {M L : ℕ} (B : CandidateCoefficients M L) (c t : ℕ) (β : ℝ) (l : Fin L) : ℝ :=
  match c with
  | 0 => sourceStage B 0 (stageKind t) β l
  | 1 => sourceStage B 1 (stageKind t) β l
  | 2 => sourceStage B 2 (stageKind t) β l
  | _ => columnSum B.pressure (laterMode (stageKind t)) l β

/-- The family of modes of the data rows of the source `c` of a field with `M` radial modes
under the transform `t`: the merged family of the two mode families for the radial source,
the family of the polar stage for the polar source, the family of the later columns for the
swirl and the pressure. -/
def sourceMode (M c t : ℕ) : ℕ → ℝ → ℝ :=
  match c with
  | 0 => mergedMode M (laterMode (stageKind t)) (firstMode M (stageKind t))
  | 1 => polarMode M (laterMode (stageKind t)) (firstMode M (stageKind t))
  | _ => laterMode (stageKind t)

/-! ### The four sources, case by case -/

/-- The value of the radial source is the radial first stage. For all fields. -/
theorem sourceValue_zero {M L : ℕ} (B : CandidateCoefficients M L) (t : ℕ) (β : ℝ)
    (l : Fin L) : sourceValue B 0 t β l = sourceStage B 0 (stageKind t) β l := rfl

/-- The value of the polar source is the polar first stage. For all fields. -/
theorem sourceValue_one {M L : ℕ} (B : CandidateCoefficients M L) (t : ℕ) (β : ℝ)
    (l : Fin L) : sourceValue B 1 t β l = sourceStage B 1 (stageKind t) β l := rfl

/-- The value of the swirl source is the swirl first stage. For all fields. -/
theorem sourceValue_two {M L : ℕ} (B : CandidateCoefficients M L) (t : ℕ) (β : ℝ)
    (l : Fin L) : sourceValue B 2 t β l = sourceStage B 2 (stageKind t) β l := rfl

/-- The value of the source `3` is the column sum of the stored pressure. For all fields. -/
theorem sourceValue_three {M L : ℕ} (B : CandidateCoefficients M L) (t : ℕ) (β : ℝ)
    (l : Fin L) :
    sourceValue B 3 t β l = columnSum B.pressure (laterMode (stageKind t)) l β := rfl

/-- The radial source has `2M` data rows. -/
theorem sourceCount_zero (M : ℕ) : sourceCount M 0 = 2 * M := rfl

/-- The polar source has `2M` data rows. -/
theorem sourceCount_one (M : ℕ) : sourceCount M 1 = 2 * M := rfl

/-- The swirl source has `M` data rows. -/
theorem sourceCount_two (M : ℕ) : sourceCount M 2 = M := rfl

/-- The pressure has `M` data rows. -/
theorem sourceCount_three (M : ℕ) : sourceCount M 3 = M := rfl

/-- The data rows of the radial source are those of the radial first stage. -/
theorem sourceData_zero (w M : ℕ) (rad sw pr : ℕ → ℕ) (k : ℕ) :
    sourceData w M rad sw pr 0 k = stageData w M rad sw 0 k := rfl

/-- The data rows of the polar source are those of the polar first stage. -/
theorem sourceData_one (w M : ℕ) (rad sw pr : ℕ → ℕ) (k : ℕ) :
    sourceData w M rad sw pr 1 k = stageData w M rad sw 1 k := rfl

/-- The data rows of the swirl source are those of the swirl first stage. -/
theorem sourceData_two (w M : ℕ) (rad sw pr : ℕ → ℕ) (k : ℕ) :
    sourceData w M rad sw pr 2 k = stageData w M rad sw 2 k := rfl

/-- The data rows of the source `3` are the pressure rows. -/
theorem sourceData_three (w M : ℕ) (rad sw pr : ℕ → ℕ) (k : ℕ) :
    sourceData w M rad sw pr 3 k = pr k := rfl

/-- The modes of the radial source are the merged family of the two mode families. -/
theorem sourceMode_zero (M t : ℕ) :
    sourceMode M 0 t = mergedMode M (laterMode (stageKind t)) (firstMode M (stageKind t)) :=
  rfl

/-- The modes of the polar source are the family of the polar stage. -/
theorem sourceMode_one (M t : ℕ) :
    sourceMode M 1 t = polarMode M (laterMode (stageKind t)) (firstMode M (stageKind t)) :=
  rfl

/-- The modes of the swirl source are the family of the later columns. -/
theorem sourceMode_two (M t : ℕ) : sourceMode M 2 t = laterMode (stageKind t) := rfl

/-- The modes of the pressure are the family of the later columns. -/
theorem sourceMode_three (M t : ℕ) : sourceMode M 3 t = laterMode (stageKind t) := rfl

/-- The weights of the radial source are the merged weights of the two mode families. -/
theorem sourceWeight_zero (M t : ℕ) :
    sourceWeight M 0 t = mergedCoef M (laterWeight 1 t) (firstWeight M 1 t) := rfl

/-- The weights of the polar source are the weights of the polar stage. -/
theorem sourceWeight_one (M t : ℕ) :
    sourceWeight M 1 t = polarStageWeight M (laterWeight 1 t) (firstWeight M 1 t) := rfl

/-- The weights of the swirl source are the weights of the later columns. -/
theorem sourceWeight_two (M t : ℕ) : sourceWeight M 2 t = laterWeight 1 t := rfl

/-- The weights of the pressure are the weights of the later columns. -/
theorem sourceWeight_three (M t : ℕ) : sourceWeight M 3 t = laterWeight 1 t := rfl

/-- The degrees of the radial source are the merged degrees of the two mode families. -/
theorem sourceDegree_zero (M t : ℕ) :
    sourceDegree M 0 t = mergedCoef M (laterDegree t) (firstDegree M t) := rfl

/-- The degrees of the polar source are the degrees of the polar stage. -/
theorem sourceDegree_one (M t : ℕ) :
    sourceDegree M 1 t = polarDegree M (laterDegree t) (firstDegree M t) := rfl

/-- The degrees of the swirl source are the degrees of the later columns. -/
theorem sourceDegree_two (M t : ℕ) : sourceDegree M 2 t = laterDegree t := rfl

/-- The degrees of the pressure are the degrees of the later columns. -/
theorem sourceDegree_three (M t : ℕ) : sourceDegree M 3 t = laterDegree t := rfl

variable {M : ℕ} {B : CandidateCoefficients M 150} {D w d dp : ℕ} {rad sw pr : ℕ → ℕ}

/-! ### The modes are trigonometric sums, and the value of a source is its data sum -/

/-- **The mode of a data row of a source is a trigonometric sum.** For every source `c < 4`
of a field with `M` radial modes, every transform `t` and every data row
`k < sourceCount M c`: the mode `sourceMode M c t k` is a trigonometric sum of degree at most
`sourceDegree M c t k` whose coefficients add up to at most `sourceWeight M c t k`. -/
theorem isTrigSumLE_sourceMode {c t k : ℕ} (hc : c < 4) (hk : k < sourceCount M c) :
    IsTrigSumLE (sourceMode M c t k) (sourceDegree M c t k) (sourceWeight M c t k) := by
  interval_cases c
  · rw [sourceCount_zero] at hk
    rw [sourceMode_zero, sourceDegree_zero, sourceWeight_zero]
    exact isTrigSumLE_mergedMode (fun m _ ↦ isTrigSumLE_laterMode t m)
      (fun m hm ↦ isTrigSumLE_firstMode hm.le t) hk
  · rw [sourceCount_one] at hk
    rw [sourceMode_one, sourceDegree_one, sourceWeight_one]
    exact isTrigSumLE_polarMode (fun m _ ↦ isTrigSumLE_laterMode t m)
      (fun m hm ↦ isTrigSumLE_firstMode hm t) hk
  · rw [sourceMode_two, sourceDegree_two, sourceWeight_two]
    exact isTrigSumLE_laterMode t k
  · rw [sourceMode_three, sourceDegree_three, sourceWeight_three]
    exact isTrigSumLE_laterMode t k

/-- **The value of a source is plus or minus its data sum.** For a stored odd field with 150
columns whose radial and swirl rows (`FieldRows`) and pressure rows (`PressureRows`) are on one
grid `2^-D`, every source `c < 4`, every transform `t`, every `β` and every column `l`: the
value of the source is the sum over its data rows `k` of the slot `l` of the row over `2^D`
times the mode `sourceMode M c t k` at `β`, with the sign `-` for the polar source, whose stage
is minus the sum of the radial data against the family of the polar stage. -/
theorem sourceValue_eq_sum (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    {c : ℕ} (hc : c < 4) (t : ℕ) (β : ℝ) (l : Fin 150) :
    sourceValue B c t β l = ∑ k ∈ Finset.range (sourceCount M c),
      ((if c = 1 then (-1 : ℝ) else 1) *
        (signedSlot w l (sourceData w M rad sw pr c k) : ℝ) / 2 ^ D) *
          sourceMode M c t k β := by
  interval_cases c
  · -- the radial source
    have h := sum_stageData_zero_eq_stageValue hB (stageKind t) l β
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw 0 k) : ℝ) /
      2 ^ D * mergedMode M (laterMode (stageKind t)) (firstMode M (stageKind t)) k β)
      (stageCount M 0), show stageCount M 0 = 2 * M from rfl] at h
    rw [sourceValue_zero,
      show sourceStage B 0 (stageKind t) β l = stageValue B 0 (stageKind t) l β from rfl,
      sourceCount_zero, ← h]
    exact sum_congr rfl fun k _ ↦ by
      rw [sourceData_zero, sourceMode_zero, ite_eq_right (by decide : ¬(0 : ℕ) = 1), one_mul]
  · -- the polar source: its stage is minus the data sum
    have h := sum_stageData_one_eq_neg_stageValue hB (stageKind t) l β
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw 1 k) : ℝ) /
      2 ^ D * polarMode M (laterMode (stageKind t)) (firstMode M (stageKind t)) k β)
      (stageCount M 1), show stageCount M 1 = 2 * M from rfl] at h
    rw [sourceValue_one,
      show sourceStage B 1 (stageKind t) β l =
        4 * angularEigenvalue l * stageValue B 1 (stageKind t) l β from rfl,
      sourceCount_one, ← neg_eq_iff_eq_neg.mpr h, ← sum_neg_distrib]
    exact sum_congr rfl fun k _ ↦ by
      rw [sourceData_one, sourceMode_one, ite_eq_left rfl]
      ring
  · -- the swirl source
    have h := sum_stageData_two_eq_stageValue hB (stageKind t) l β
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (stageData w M rad sw 2 k) : ℝ) /
      2 ^ D * laterMode (stageKind t) k β) (stageCount M 2),
      show stageCount M 2 = M from rfl] at h
    rw [sourceValue_two,
      show sourceStage B 2 (stageKind t) β l = stageValue B 2 (stageKind t) l β from rfl,
      sourceCount_two, ← h]
    exact sum_congr rfl fun k _ ↦ by
      rw [sourceData_two, sourceMode_two, ite_eq_right (by decide : ¬(2 : ℕ) = 1), one_mul]
  · -- the stored pressure
    have h := sum_pressureRows_div_mul hP (laterMode (stageKind t)) l β
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (signedSlot w l (pr k) : ℝ) / 2 ^ D *
      laterMode (stageKind t) k β) M] at h
    rw [sourceValue_three, sourceCount_three, ← h]
    exact sum_congr rfl fun k _ ↦ by
      rw [sourceData_three, sourceMode_three, ite_eq_right (by decide : ¬(3 : ℕ) = 1),
        one_mul]

/-! ### The exact vectors as sums of terms -/

/-- **An exact vector is the sum of its terms.** For every stored odd field, all `lam`, `β`,
every index `v` and every column `l`: the entry `l` of the exact vector `v` of scalars at the
scale `22` (`vecExact` at the exact first stages `stageReals B lam β`) is the sum over the
terms `(a, c, t)` of `vecTerms v` of the coefficient function `coefFun 22 lam a` at `β` times
the value of the source `c` under the transform `t`. For `17 ≤ v` both sides are zero. -/
theorem vecExact_eq_sum_vecTerms {L : ℕ} (B : CandidateCoefficients M L) (lam β : ℝ) (v : ℕ)
    (l : Fin L) :
    vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) v l =
      ((vecTerms v).map fun τ ↦ coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum := by
  rcases Nat.lt_or_ge v 17 with hv | hv
  · interval_cases v <;>
      simp only [vecExact, vecTerms, stageReals, stageRealsOf, sourceValue_zero,
        sourceValue_one, sourceValue_two, sourceValue_three, coefFun, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil] <;> ring
  · have h1 : vecExact 22 (Real.sin β) (Real.cos β) (stageReals B lam β) (v - 17 + 17) l = 0 :=
      rfl
    have h2 : vecTerms (v - 17 + 17) = [] := rfl
    rw [← Nat.sub_add_cancel hv, h1, h2, List.map_nil, List.sum_nil]

/-! ### The masses of the data rows and the band lists -/

/-- **The column-weighted masses of the data rows of a stored odd field.** For every pair of
a source `c` and a family `f` of angular rows with the property `P c f`, and every data row
`k` of the source: `mass c f k / 2^g` bounds the sum over the 150 columns `l` of the absolute
value of the slot `l` of the data row times the column norm `ρ f l` of the family. -/
structure RowMasses (w M : ℕ) (rad sw pr : ℕ → ℕ) (ρ : ℕ → Fin 150 → ℝ) (g : ℕ)
    (P : ℕ → ℕ → Prop) (mass : ℕ → ℕ → ℕ → ℕ) : Prop where
  /-- The mass of a data row of a pair with the property bounds its column-weighted sum. -/
  le : ∀ c f, P c f → ∀ k < sourceCount M c,
    ∑ l : Fin 150, |(signedSlot w l (sourceData w M rad sw pr c k) : ℝ)| * ρ f l ≤
      (mass c f k : ℝ) / 2 ^ g

/-- **The masses on the grid of the data.** For masses `RowMasses` on the grid `2^-g`, a pair
of a source `c` and a family `f` with the property, a data row `k` of the source and every
`D`: the sum over the columns of the absolute value of the signed entry of the row over `2^D`
times the column norm is at most `mass c f k / 2^(D + g)`. -/
theorem RowMasses.sum_abs_div_mul_le {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass) {c f : ℕ} (hcf : P c f)
    {k : ℕ} (hk : k < sourceCount M c) (D : ℕ) :
    ∑ l : Fin 150, |(if c = 1 then (-1 : ℝ) else 1) *
        (signedSlot w l (sourceData w M rad sw pr c k) : ℝ) / 2 ^ D| * ρ f l ≤
      (mass c f k : ℝ) / 2 ^ (D + g) := by
  have h2 : (0 : ℝ) < 2 ^ D := by positivity
  have hσ : |(if c = 1 then (-1 : ℝ) else 1)| = 1 := by
    by_cases h : c = 1
    · rw [ite_eq_left h, abs_neg, abs_one]
    · rw [ite_eq_right h, abs_one]
  calc ∑ l : Fin 150, |(if c = 1 then (-1 : ℝ) else 1) *
        (signedSlot w l (sourceData w M rad sw pr c k) : ℝ) / 2 ^ D| * ρ f l
      = (∑ l : Fin 150, |(signedSlot w l (sourceData w M rad sw pr c k) : ℝ)| * ρ f l) /
          2 ^ D := by
        rw [sum_div]
        exact sum_congr rfl fun l _ ↦ by
          rw [abs_div, abs_mul, hσ, one_mul, abs_of_pos h2, div_mul_eq_mul_div]
    _ ≤ (mass c f k : ℝ) / 2 ^ g / 2 ^ D :=
        div_le_div_of_nonneg_right (hm.le c f hcf k hk) h2.le
    _ = (mass c f k : ℝ) / 2 ^ (D + g) := by rw [div_div, ← pow_add, add_comm g D]

/-- The band list of a list `T` of terms on the family `f` of angular rows, for the band width
`Δ`, `nb` bands, the grid `2^-D` of the data, the grid `2^-g` of the masses and `|lam| ≤ Λ`:
the sum over the terms `(a, c, t)` of the band lists `termBands` of the term, with the norm
and the degree of the coefficient function `a`, the degrees and the weights of the modes of
the source `c` under the transform `t`, and the masses of the pair `(c, f)`. -/
def termListBands (Δ nb M D g : ℕ) (Λ : ℚ) (mass : ℕ → ℕ → ℕ → ℕ) (T : List (ℕ × ℕ × ℕ))
    (f : ℕ) : List ℚ :=
  (T.map fun τ ↦ termBands Δ nb (sourceCount M τ.2.1) (coefNorm Λ τ.1) (coefDegree τ.1)
    (sourceDegree M τ.2.1 τ.2.2) (sourceWeight M τ.2.1 τ.2.2) (mass τ.2.1 f)
    (D + g)).foldr bandAdd []

/-- **The series of a list of terms on a family of angular rows, in bands.** Let a stored odd
field with 150 columns have its radial, swirl and pressure rows on one grid `2^-D`
(`FieldRows`, `PressureRows`) and masses `RowMasses` on the grid `2^-g` for the pairs with the
property `P`. Let `R l`, `l < 150`, be rows of `n` slots whose absolute values add up to at
most the column norms `ρ f l` of a family `f`, let `|lam| ≤ Λ`, `Δ > 0`, and let `T` be a list
of terms `(a, c, t)` with `c < 4` and `P c f` whose exponents are in the bands below `nb`.
Then the row of the series over the columns `l` of the vector
`∑_{(a, c, t) ∈ T} coefFun 22 lam a β · sourceValue B c t β l` on the rows `R l`, as functions
of `β`, has the budget `bandPoly Δ (termListBands Δ nb M D g Λ mass T f)`. -/
theorem hasRowBudget_bandPoly_termSeries (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop}
    {mass : ℕ → ℕ → ℕ → ℕ} (hm : RowMasses w M rad sw pr ρ g P mass) {f n : ℕ}
    {R : Fin 150 → ℕ → ℝ} (hR : ∀ l, ∑ q ∈ Finset.range n, |R l q| ≤ ρ f l) {lam : ℝ}
    {Λ : ℚ} (hΛ : |lam| ≤ Λ) {Δ nb : ℕ} (hΔ : 0 < Δ) (T : List (ℕ × ℕ × ℕ))
    (hT : ∀ τ ∈ T, τ.2.1 < 4 ∧ P τ.2.1 f)
    (hnb : ∀ τ ∈ T, ∀ k < sourceCount M τ.2.1,
      bandIndex Δ (sourceDegree M τ.2.1 τ.2.2 k + coefDegree τ.1) < nb) :
    HasRowBudget n
      (fun β q ↦ ∑ l, (T.map fun τ ↦
        coefFun 22 lam τ.1 β * sourceValue B τ.2.1 τ.2.2 β l).sum * R l q)
      (bandPoly Δ (termListBands Δ nb M D g Λ mass T f)) := by
  unfold termListBands
  exact (hasRowBudget_bandPoly_list_termBands T (rows := fun τ ↦ sourceCount M τ.2.1)
    (a := fun τ k (l : Fin 150) ↦ (if τ.2.1 = 1 then (-1 : ℝ) else 1) *
      (signedSlot w l (sourceData w M rad sw pr τ.2.1 k) : ℝ) / 2 ^ D)
    (κ := fun τ ↦ sourceMode M τ.2.1 τ.2.2) (dg := fun τ ↦ sourceDegree M τ.2.1 τ.2.2)
    (W := fun τ ↦ sourceWeight M τ.2.1 τ.2.2) (mass := fun τ ↦ mass τ.2.1 f)
    (z := fun τ ↦ coefFun 22 lam τ.1) (e := fun τ ↦ coefDegree τ.1)
    (c := fun τ ↦ coefNorm Λ τ.1)
    (fun τ hτ k hk ↦ isTrigSumLE_sourceMode (M := M) (t := τ.2.2) (hT τ hτ).1 hk) hR
    (fun τ hτ k hk ↦ hm.sum_abs_div_mul_le (hT τ hτ).2 hk D)
    (fun τ _ ↦ isTrigSumLE_coefFun hΛ τ.1) hΔ hnb).congr fun q _ β ↦
      sum_congr rfl fun l _ ↦ congrArg (fun S : List ℝ ↦ S.sum * R l q)
        (List.map_congr_left fun τ hτ ↦ congrArg (fun x : ℝ ↦ coefFun 22 lam τ.1 β * x)
          (sourceValue_eq_sum hB hP (hT τ hτ).1 τ.2.2 β l))

/-! ### The degrees of the modes -/

/-- **The degree of a mode of a source is at most `2M + 2`.** For every source `c < 4` of a
field with `M` radial modes, every transform `t` and every data row `k < sourceCount M c`. The
largest degrees are those of the quotient by `sin β` of column `0` and of the polar stage. -/
theorem sourceDegree_le {c t k : ℕ} (hc : c < 4) (hk : k < sourceCount M c) :
    sourceDegree M c t k ≤ 2 * M + 2 := by
  -- the family of the later columns
  have hE : ∀ m, laterDegree t m ≤ 2 * m + 2 := fun m ↦ by
    rw [laterDegree]
    cases Nat.blt t 3 <;>
      simp only [Bool.cond_true, Bool.cond_false, Nat.add_eq, Nat.mul_eq] <;> omega
  -- the family of column `0`
  have hO : ∀ m ≤ M, firstDegree M t m ≤ 2 * M + 2 := fun m hm ↦ by
    rw [firstDegree]
    cases Nat.blt t 3 <;> cases Nat.beq t 3 <;>
      simp only [Bool.cond_true, Bool.cond_false, Nat.add_eq, Nat.mul_eq] <;> omega
  interval_cases c
  · rw [sourceCount_zero] at hk
    rw [sourceDegree_zero]
    rcases Nat.lt_or_ge k M with h | h
    · rw [mergedCoef_of_lt h]
      exact (hE k).trans (by omega)
    · rw [mergedCoef_of_le h]
      exact hO (k - M) (by omega)
  · rw [sourceCount_one] at hk
    rw [sourceDegree_one, polarDegree]
    rcases Nat.lt_or_ge k M with h | h
    · rw [mergedCoef_of_lt h, stencilDegree, Nat.add_eq, Nat.sub_eq]
      exact Nat.max_le.mpr ⟨(hE (k + 1)).trans (by omega),
        Nat.max_le.mpr ⟨(hE k).trans (by omega), (hE (k - 1)).trans (by omega)⟩⟩
    · rw [mergedCoef_of_le h, stencilDegree, Nat.add_eq, Nat.sub_eq]
      exact Nat.max_le.mpr ⟨hO (k - M + 1) (by omega),
        Nat.max_le.mpr ⟨hO (k - M) (by omega), hO (k - M - 1) (by omega)⟩⟩
  · rw [sourceCount_two] at hk
    rw [sourceDegree_two]
    exact (hE k).trans (by omega)
  · rw [sourceCount_three] at hk
    rw [sourceDegree_three]
    exact (hE k).trans (by omega)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
