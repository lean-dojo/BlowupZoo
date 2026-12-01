/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.NodeDefs
public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.RowNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageModes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The 23 first stages of the November record at a mesh node

## Motivation

The row program of the operator family of (4.77) of arXiv:2509.25116v3 (p. 43) forms 23 first
stages at each node of the mesh. For the record of the November data: is each stage the packed
row of the integers `opStageRow`, how large are these integers, and how far are they from the
exact stages `opStageExact` and `opProfExact`, summed over the columns?

## The idea

A first stage is a rounded sum of data rows against the words of a family of modes at the node.
Two facts about the family give everything (the record `ModesNear` of
`Exact/InverseResidual/OperatorStageModes.lean`): the mode `κ_m(β)` lies within `W_m 2⁻⁶²` of
its word, and it is at most `W_m` in absolute value, for natural weights `W_m`. A kernel check
bounds the sum of the absolute values of the data rows of each field, with the weights `W_m`,
by a cap.

* The word less its bias is at most `W_m (2^62 + 1)`, and the caps are below the limit of the
  slots. Hence every sum of the stage fits its slot with the rounding offset: the stage is the
  packed row of its entries, and an entry, a quotient by `2^r` of a number of absolute value
  less than `2^(w-1)`, is at most `2^(w-1-r)`. This is `2^100` for the fields and the pressure
  and `2^121` for the tables and the profile.
* The distance of the entries from the exact stage, summed over the columns, is the cap over a
  power of two plus the rounding of the columns, and the size of the exact stage is the cap
  over a power of two; `StageNear.lean` has these two sums for each source of data. The cap of
  a field is at most the cap of the first field, so the two numbers do not depend on the
  field. For the profile the stored rows are within `2^-120` of the profile; with weights at
  most `2^21` this term and the rounding `350 / 2^81` of the columns are at most `2^-72`
  together, and the size grows by at most `1`.

The step from the two sums of a stage to its record is proved once for the fields
(`opField_colsNear`) and once for the profile (`opProfile_colsNear`). Each of the 23 stages is
then one application, with the two sums of its source, its family of modes and its kernel
check. The definitions `opStageRow`, `opStageExact`, `opProfExact`, `opStageErr`, `opStageSize`
are unfolded by their equations (`simp only`) before a statement in explicit form is applied,
so that the kernel never has to unfold them against a program on the stored data.

## Main results

One example (the November data), every node `a`.

* `opKernel_abs_fieldEntry_le`, `opKernel_abs_tableEntry_le`, `opKernel_abs_profileEntry_le`
  (every coefficient function with the weights of a passed check whose caps fit): an entry of
  a first stage is at most `2^100` (fields, pressure) or `2^121` (tables, profile).
* `opKernel_radStage_fits`, `opKernel_polStage_fits`, `opKernel_swStage_fits`,
  `opKernel_pressStage_fits`, `opKernel_tableStage_fits`, `opKernel_pradStage_fits`,
  `opKernel_pswStage_fits` (every family with the weights of a passed check whose caps fit):
  the stage is a packed row of entries of bounded size.
* `opStageRow_spec` (every stage `s < 23`), with its two parts `opKernel_stageList_eq_zPack`
  and `abs_opStageRow_le`: the stage `s` of the record is the packed row of `opStageRow a s`,
  and the entries are at most `2^100` for `s < 14` and at most `2^121` for `14 ≤ s < 23`.
* `opCap_le_first`, `stageW_le_of_lt` (kernel checks): the caps of the 18 fields are largest
  at the first field; the weights of the profile are at most `2^21`.
* `opField_colsNear`, `opProfile_colsNear` (every pair of sums of the stated form): the record
  `ColsNear` of a stage of a field with a common cap of the 18 fields, and of a stage of the
  profile with weights at most `2^21`, from its two sums.
* `opKernel_pressCols`, `opKernel_tableCols` (every family with the weights of a passed
  check): the records of the stage of the pressure, with its sign, and of a stage of the
  tables, with the factor `22²`.
* `opStage_colsNear` (every field `j`, every stage `s < 17`) and `opProfStage_colsNear` (every
  stage `17 ≤ s < 23`): the entries over `2^80` are within `opStageErr s` of the exact stage
  and the exact stage is at most `opStageSize s`, in the sum of absolute values over the
  columns.

## Relations

`ModesNear`, `ModesNear.mono`, `ModesNear.coef_le`, `ModesNear.abs_le_two_pow`, the eleven
families `modesNear_evenMode` to `modesNear_profTransposed_sinModeDeriv` and
`abs_stageEntry_le_of_fit` (`Exact/InverseResidual/OperatorStageModes.lean`);
`OperatorKernel.stageList_eq` (`OperatorStageEntries.lean`); `stageEntry` (`StageSound.lean`),
`OperatorKernel.profStage_zero`, `profStage_one`, `profStage_two` (`OperatorStageSound.lean`);
the checks and the limits of the caps (`StageSums.lean`, `StageSumsProfile.lean`); the fits,
the packed forms, the summed distances `opKernel_sum_abs_radEntry_sub_le` to
`opKernel_sum_abs_pswEntry_sub_le` and the summed sizes `opKernel_sum_abs_radRow_le` to
`opKernel_sum_abs_pswRow_le` (`StageNear.lean`); `pressRow_operatorEven`, `opTableCoeffs`
(`InstanceData.lean`), `opField_fin` (`RowNear.lean`), `operatorEven_scale`
(`Exact/Candidates/ResidualSplit.lean`), `opKernel_wordsSound` (`Instance.lean`); `ColsNear`,
`ColsNear.mono`, `ColsNear.neg`, `sum_abs_const_mul_le` (`OperatorVecSums.lean`); the
definitions `opStageRow`, `opStageExact`, `opProfExact`, `opStageErr`, `opStageSize`
(`NodeDefs.lean`). The four statements about the record are the hypotheses of
`OperatorKernel.scalars_getD_eq_zPack`, `vecRow_colsNear` and `vecRow_profColsNear`
(`OperatorVecSpec.lean`), which `NodeVectors.lean` applies.

## What stays open

Nothing about the first stages. The vectors of scalars, the leaves and the rows are in the
modules that use these statements; (4.77) is `November.even_residual_le` (`EvenResidualBound.lean`).
The statements of `StageNear.lean` are written once for each source of data (radial, polar, swirl,
pressure, tables, and the three of the profile), and so are the seven statements `_fits` here; one
statement for a source with its decoding would replace them.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.SpectralProfile (evenAngularEigenvalue betaBias betaCoefSin betaCoefDCos)
open NavierStokes.Nonuniqueness.Determinant (betaNode profRow sinMode sinModeDeriv)
open NavierStokes.Nonuniqueness.EvenResidual (fieldRow evenMode evenModeDeriv evenModeDeriv2
  evenModeQuot pressModeDeriv cosQuotMode)
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE betaCoefSinE betaCoefDCosE
  betaCoefDDSinE betaCoefQE betaCoefDSinNegO betaCoefDCO)

/-! ### The sizes of the entries, from the fits of the record -/

/-- **The entries of a first stage of the fields or of the pressure are at most `2^100`**, for
a coefficient function with the weights of a passed check whose caps fit: the sum fits a slot
of `186` bits with the offset of the shift `85`. -/
theorem opKernel_abs_fieldEntry_le {rows : ℕ} {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 186 rows 150 18 data W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) {k : ℕ} (hk : k < 150 * 18) :
    |stageEntry 1 186 rows α 85 coef data k| ≤ 2 ^ 100 :=
  abs_stageEntry_le_of_fit (by norm_num) (by norm_num)
    (by rw [one_mul]; exact opKernel_fit_fields hcoef hcheck hcap k hk)

/-- **The entries of a first stage of the tables are at most `2^121`**, for a coefficient
function with the weights of a passed check whose caps fit: `484` times the sum fits a slot of
`144` bits with the offset of the shift `22`. -/
theorem opKernel_abs_tableEntry_le {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 301, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 144 301 150 18 data W cap = true)
    (hcap : ∀ j < 18, 484 * ((2 ^ 62 + 1) * cap j) + 2 ^ 21 < 2 ^ 143) {k : ℕ}
    (hk : k < 150 * 18) :
    |stageEntry 484 144 301 α 22 coef data k| ≤ 2 ^ 121 :=
  abs_stageEntry_le_of_fit (by norm_num) (by norm_num)
    ((opKernel_fit_tables hcoef hcheck hcap).2 k hk)

/-- **The entries of a first stage of the profile are at most `2^121`**, for a coefficient
function with the weights of a passed check whose cap fits: the sum fits a slot of `224` bits
with the offset of the shift `102`. -/
theorem opKernel_abs_profileEntry_le {data coef W cap : ℕ → ℕ} {α : ℕ}
    (hcoef : ∀ m < 700, |(coef m : ℤ) - α| ≤ (W m : ℤ) * (2 ^ 62 + 1 : ℕ))
    (hcheck : weightedBlockCheck 224 700 350 1 data W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) {k : ℕ} (hk : k < 350 * 1) :
    |stageEntry 1 224 700 α 102 coef data k| ≤ 2 ^ 121 :=
  abs_stageEntry_le_of_fit (by norm_num) (by norm_num)
    (by rw [one_mul]; exact opKernel_fit_profile hcoef hcheck hcap k hk)

/-! ### The seven kinds of stages: packed rows of bounded entries -/

/-- **The radial first stage of the fields with a family of modes**: for a family on the rows
`m ≤ 300` with the weights of a passed check of the radial rows whose caps fit, the stage is
the packed row of its entries, and every entry is at most `2^100` in absolute value. -/
theorem opKernel_radStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ}
    (h : ModesNear (opKernel.M + 1) κ β coef (betaBiasE opKernel.M) W)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.rad W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 0 coef = zPack opKernel.w opKernel.nF (stageEntry 1 opKernel.w
        opKernel.M (betaBiasE opKernel.M) opKernel.r coef opKernel.rad) ∧
      ∀ k < opKernel.nF, |stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
        coef opKernel.rad k| ≤ 2 ^ 100 := by
  have hc := (h.mono (Nat.le_add_right opKernel.M 1)).coef_le
  exact ⟨opKernel_fieldStage_zero_eq_zPack hc hcheck hcap,
    fun _ hk ↦ opKernel_abs_fieldEntry_le (rows := 300) hc hcheck hcap hk⟩

/-- **The polar first stage of the fields with a family of modes**: for a family on the rows
`m ≤ 300` with the weights of a passed check of the rows of the polar numerators whose caps
fit, the stage is the packed row of its entries, and every entry is at most `2^100`. -/
theorem opKernel_polStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ}
    (h : ModesNear (opKernel.M + 1) κ β coef (betaBiasE opKernel.M) W)
    (hcheck : weightedBlockCheck 186 301 150 18 opKernel.pol W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 1 coef = zPack opKernel.w opKernel.nF (stageEntry 1 opKernel.w
        (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.r coef opKernel.pol) ∧
      ∀ k < opKernel.nF, |stageEntry 1 opKernel.w (opKernel.M + 1) (betaBiasE opKernel.M)
        opKernel.r coef opKernel.pol k| ≤ 2 ^ 100 := by
  have hc := h.coef_le
  exact ⟨opKernel_fieldStage_one_eq_zPack hc hcheck hcap,
    fun _ hk ↦ opKernel_abs_fieldEntry_le (rows := 301) hc hcheck hcap hk⟩

/-- **The swirl first stage of the fields with a family of modes**: for a family on the rows
`m ≤ 300` with the weights of a passed check of the swirl rows whose caps fit, the stage is the
packed row of its entries, and every entry is at most `2^100`. -/
theorem opKernel_swStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ}
    (h : ModesNear (opKernel.M + 1) κ β coef (betaBiasE opKernel.M) W)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.sw W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.fieldStage 2 coef = zPack opKernel.w opKernel.nF (stageEntry 1 opKernel.w
        opKernel.M (betaBiasE opKernel.M) opKernel.r coef opKernel.sw) ∧
      ∀ k < opKernel.nF, |stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M) opKernel.r
        coef opKernel.sw k| ≤ 2 ^ 100 := by
  have hc := (h.mono (Nat.le_add_right opKernel.M 1)).coef_le
  exact ⟨opKernel_fieldStage_two_eq_zPack hc hcheck hcap,
    fun _ hk ↦ opKernel_abs_fieldEntry_le (rows := 300) hc hcheck hcap hk⟩

/-- **The first stage of the pressure with a family of modes**: for a family on the rows
`m ≤ 300` with the weights of a passed check of the pressure rows whose caps fit, the stage is
the packed row of minus the entries of the stored pressure, and every entry is at most `2^100`
in absolute value. -/
theorem opKernel_pressStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ}
    (h : ModesNear (opKernel.M + 1) κ β coef (betaBiasE opKernel.M) W)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.pr W cap = true)
    (hcap : ∀ j < 18, (2 ^ 62 + 1) * cap j + 2 ^ 84 < 2 ^ 185) :
    opKernel.pressStage coef = zPack opKernel.w opKernel.nF (fun k ↦ -stageEntry 1 opKernel.w
        opKernel.M (betaBiasE opKernel.M) opKernel.rp coef opKernel.pr k) ∧
      ∀ k < opKernel.nF, |-stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M)
        opKernel.rp coef opKernel.pr k| ≤ 2 ^ 100 := by
  have hc := (h.mono (Nat.le_add_right opKernel.M 1)).coef_le
  refine ⟨opKernel_pressStage_eq_zPack hc hcheck hcap, fun _ hk ↦ ?_⟩
  rw [abs_neg]
  exact opKernel_abs_fieldEntry_le (rows := 300) hc hcheck hcap hk

/-- **The first stage of the component `k` of the tables at the node `a`**: for a passed check
of its rows with the weight `1` whose caps fit, the stage is the packed row of its entries,
and every entry is at most `2^121` in absolute value. -/
theorem opKernel_tableStage_fits (a : ℕ) {k : ℕ} (hk : k < 3) {cap : ℕ → ℕ}
    (hcheck : weightedBlockCheck 144 301 150 18 (opKernel.tab k) stageWOne cap = true)
    (hcap : ∀ j < 18, 484 * ((2 ^ 62 + 1) * cap j) + 2 ^ 21 < 2 ^ 143) :
    opKernel.tableStage a k = zPack opKernel.wt opKernel.nF (stageEntry 484 opKernel.wt
        (opKernel.M + 1) (betaBiasE opKernel.M) opKernel.rt
        (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab k)) ∧
      ∀ i < opKernel.nF, |stageEntry 484 opKernel.wt (opKernel.M + 1) (betaBiasE opKernel.M)
        opKernel.rt (betaCoefCosT opKernel.N opKernel.M opKernel.lit a) (opKernel.tab k) i| ≤
          2 ^ 121 := by
  have hc := (modesNear_cos_two_mul (by decide) opKernel_wordsSound a opKernel.M).coef_le
  exact ⟨opKernel_tableStage_eq_zPack a hk hcheck hcap,
    fun _ hi ↦ opKernel_abs_tableEntry_le hc hcheck hcap hi⟩

/-- **A first stage of the radial rows of the profile with a family of modes** (the radial
and the polar stages): for a family on the `700` rows with the weights of a passed check of
the radial rows whose cap fits, the rounded combination is the packed row of its entries, and
every entry is at most `2^121` in absolute value. -/
theorem opKernel_pradStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ} {α : ℕ}
    (h : ModesNear opKernel.N₁ κ β coef α W)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.prad W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) :
    opStage opKernel.v opKernel.K opKernel.N₁ α opKernel.rq coef opKernel.prad =
        zPack opKernel.v opKernel.K
          (stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rq coef opKernel.prad) ∧
      ∀ k < opKernel.K,
        |stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rq coef opKernel.prad k| ≤ 2 ^ 121 := by
  have hc := h.coef_le
  exact ⟨opKernel_opStage_prad_eq_zPack hc hcheck hcap,
    fun _ hk ↦ opKernel_abs_profileEntry_le hc hcheck hcap hk⟩

/-- **A first stage of the swirl rows of the profile with a family of modes**: for a family on
the `700` rows with the weights of a passed check of the swirl rows whose cap fits, the
rounded combination is the packed row of its entries, and every entry is at most `2^121` in
absolute value. -/
theorem opKernel_pswStage_fits {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ} {α : ℕ}
    (h : ModesNear opKernel.N₁ κ β coef α W)
    (hcheck : weightedBlockCheck 224 700 350 1 opKernel.psw W cap = true)
    (hcap : (2 ^ 62 + 1) * cap 0 + 2 ^ 101 < 2 ^ 223) :
    opStage opKernel.v opKernel.K opKernel.N₁ α opKernel.rs coef opKernel.psw =
        zPack opKernel.v opKernel.K
          (stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rs coef opKernel.psw) ∧
      ∀ k < opKernel.K,
        |stageEntry 1 opKernel.v opKernel.N₁ α opKernel.rs coef opKernel.psw k| ≤ 2 ^ 121 := by
  have hc := h.coef_le
  exact ⟨opKernel_opStage_psw_eq_zPack hc hcheck hcap,
    fun _ hk ↦ opKernel_abs_profileEntry_le hc hcheck hcap hk⟩

/-! ### The 23 stages of the record -/

/-- **Every first stage of the November record is the packed row of its entries, and the
entries are bounded.** At every node `a` and for every stage `s < 23`, the entry `s` of the
list of first stages of the program is the packed row of the integers `opStageRow a s`, on the
slots of the stage (`186` bits and `2700` slots for the fields and the pressure, `144` bits for
the tables, `224` bits and `350` slots for the profile), and these integers are at most `2^100`
in absolute value for the fields and the pressure (`s < 14`) and at most `2^121` for the tables
and the profile. The first part lets every later statement speak about integers and not about
packed rows. With the widths of the slots the second leaves the room that the rounded
combinations of the vectors of scalars need; it is the fit of the stage, a quotient by `2^r`
of a number of absolute value less than `2^(w-1)`. Each case is the statement of its kind with
the family of modes of the stage, the kernel check of its rows and the limit of the caps. -/
theorem opStageRow_spec (a : ℕ) {s : ℕ} (hs : s < 23) :
    (opKernel.stageList a).getD s 0 =
        zPack (opKernel.stageWidth s) (opKernel.vecLen s) (opStageRow a s) ∧
      ∀ k < opKernel.vecLen s, |opStageRow a s k| ≤ 2 ^ (if s < 14 then 100 else 121) := by
  have hN : 0 < opKernel.N := by decide
  have hw := opKernel_wordsSound
  have hM : opKernel.M < 2 ^ 14 := by decide
  have fE := modesNear_evenMode hN hw a opKernel.M
  have fD := modesNear_evenModeDeriv hN hw a opKernel.M
  have fDD := modesNear_evenModeDeriv2 hN hw a opKernel.M
  have fQ := modesNear_evenModeQuot hN hw a hM
  have fP := modesNear_pressModeDeriv hN hw a opKernel.M
  have fPQ := modesNear_cosQuotMode hN hw a hM
  have gS := modesNear_sinMode hN hw a opKernel.N₁
  have gD := modesNear_sinModeDeriv hN hw a opKernel.N₁
  have gT := modesNear_profTransposed_sinMode hN hw a opKernel.N₁
  have gTD := modesNear_profTransposed_sinModeDeriv hN hw a opKernel.N₁
  rw [opKernel.stageList_eq a]
  interval_cases s
  · simp only [List.getD_cons_zero, opStageRow]
    exact opKernel_radStage_fits fE opStageRad_one (opCap_fit_fields opCapRadOne (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_polStage_fits fE opStagePol_one (opCap_fit_fields opCapPolOne (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_swStage_fits fE opStageSw_one (opCap_fit_fields opCapSwOne (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_radStage_fits fD opStageRad_deriv
      (opCap_fit_fields opCapRadDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_polStage_fits fD opStagePol_deriv
      (opCap_fit_fields opCapPolDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_swStage_fits fD opStageSw_deriv (opCap_fit_fields opCapSwDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_radStage_fits fDD opStageRad_deriv2
      (opCap_fit_fields opCapRadDeriv2 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_polStage_fits fDD opStagePol_deriv2
      (opCap_fit_fields opCapPolDeriv2 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_swStage_fits fDD opStageSw_deriv2
      (opCap_fit_fields opCapSwDeriv2 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_radStage_fits fQ opStageRad_deriv
      (opCap_fit_fields opCapRadDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_polStage_fits fQ opStagePol_deriv
      (opCap_fit_fields opCapPolDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_swStage_fits fQ opStageSw_deriv (opCap_fit_fields opCapSwDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_pressStage_fits fP opStagePr (opCap_fit_fields opCapPr (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_pressStage_fits fPQ opStagePr (opCap_fit_fields opCapPr (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_tableStage_fits a (k := 0) (by norm_num) opStageTab0
      (opCap_fit_tables opCapTab0 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_tableStage_fits a (k := 1) (by norm_num) opStageTab1
      (opCap_fit_tables opCapTab1 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    exact opKernel_tableStage_fits a (k := 2) (by norm_num) opStageTab2
      (opCap_fit_tables opCapTab2 (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_zero a 0, Nat.beq_refl, Bool.cond_true]
    exact opKernel_pradStage_fits gS opStagePrad_one
      (opCap_fit_profile opCapPradOne (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_one a 0, Nat.beq_refl, Bool.cond_true]
    exact opKernel_pradStage_fits gT opStagePrad_polar
      (opCap_fit_profile opCapPradPolar (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_two a 0, Nat.beq_refl, Bool.cond_true]
    exact opKernel_pswStage_fits gS opStagePsw_one (opCap_fit_profile opCapPswOne (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_zero a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    exact opKernel_pradStage_fits gD opStagePrad_odd
      (opCap_fit_profile opCapPradOdd (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_one a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    exact opKernel_pradStage_fits gTD opStagePrad_polarDeriv
      (opCap_fit_profile opCapPradPolarDeriv (by simp))
  · simp only [List.getD_cons_succ, List.getD_cons_zero, opStageRow]
    rw [opKernel.profStage_two a 1, show Nat.beq 1 0 = false from rfl, Bool.cond_false]
    exact opKernel_pswStage_fits gD opStagePsw_odd (opCap_fit_profile opCapPswOdd (by simp))

/-- **Every first stage of the November record is the packed row of its entries**: the first
part of `opStageRow_spec`. -/
theorem opKernel_stageList_eq_zPack (a : ℕ) {s : ℕ} (hs : s < 23) :
    (opKernel.stageList a).getD s 0 =
      zPack (opKernel.stageWidth s) (opKernel.vecLen s) (opStageRow a s) :=
  (opStageRow_spec a hs).1

/-- **The entries of the first stages of the November record are bounded**: the second part of
`opStageRow_spec`, in the three ranges of `OperatorKernel.scalars_getD_eq_zPack`. At every node
`a` the entries of the stages of the fields and of the pressure (`s < 14`) are at most `2^100`
in absolute value, those of the tables (`14 ≤ s < 17`) and of the profile (`17 ≤ s < 23`) at
most `2^121`. -/
theorem abs_opStageRow_le (a : ℕ) :
    (∀ s < 14, ∀ k < opKernel.nF, |opStageRow a s k| ≤ 2 ^ 100) ∧
      (∀ s, 14 ≤ s → s < 17 → ∀ k < opKernel.nF, |opStageRow a s k| ≤ 2 ^ 121) ∧
      ∀ s, 17 ≤ s → s < 23 → ∀ k < opKernel.K, |opStageRow a s k| ≤ 2 ^ 121 := by
  refine ⟨fun s hs k hk ↦ ?_, fun s h14 hs k hk ↦ ?_, fun s h17 hs k hk ↦ ?_⟩
  · have h := (opStageRow_spec a (s := s) (by omega)).2 k
    rw [ite_eq_left hs] at h
    exact h (by interval_cases s <;> exact hk)
  · have h := (opStageRow_spec a (s := s) (by omega)).2 k
    rw [ite_eq_right (by omega : ¬s < 14)] at h
    exact h (by interval_cases s <;> exact hk)
  · have h := (opStageRow_spec a hs).2 k
    rw [ite_eq_right (by omega : ¬s < 14)] at h
    exact h (by interval_cases s <;> exact hk)

/-! ### The record of a stage of a field from its two sums -/

/-- **The caps of the fields are largest at the first field**, for the thirteen cap functions
of the rows of the fields, of the pressure and of the tables. So the numbers of a stage at the
first field hold at every field. A kernel check. -/
theorem opCap_le_first :
    ∀ c ∈ [opCapRadOne, opCapRadDeriv, opCapRadDeriv2, opCapPolOne, opCapPolDeriv,
      opCapPolDeriv2, opCapSwOne, opCapSwDeriv, opCapSwDeriv2, opCapPr, opCapTab0, opCapTab1,
      opCapTab2], ∀ j < 18, c j ≤ c 0 := by
  cega

/-- **The record of a stage of a field from its two sums, with a common cap.** Let the
integers `x` over `2^80` lie within `cap j / 2^165 + 150 / 2^81` of the exact stage `X` of the
field `j`, in the sum over the 150 columns, and let `X` be at most `cap j / 2^103` in that sum
(the two statements of `StageNear.lean` for a source of the fields and a passed check with the
caps `cap`). If every cap is at most `C`, the record `ColsNear` holds with the two numbers of
`C`, which do not depend on the field. -/
theorem opField_colsNear {j : ℕ} (hj : j < 18) {cap : ℕ → ℕ} {C : ℕ} (hC : ∀ i < 18, cap i ≤ C)
    {x : Fin 150 → ℤ} {X : Fin 150 → ℝ}
    (hnear : ∑ l, |(x l : ℝ) / 2 ^ 80 - X l| ≤ (cap j : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81)
    (hsize : ∑ l, |X l| ≤ (cap j : ℝ) / 2 ^ 103) :
    ColsNear 80 x X ((C : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81) ((C : ℝ) / 2 ^ 103) := by
  have hc : ((cap j : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC j hj
  exact ⟨hnear.trans (add_le_add (div_le_div_of_nonneg_right hc (by positivity)) le_rfl),
    hsize.trans (div_le_div_of_nonneg_right hc (by positivity))⟩

/-- **The stage of the pressure of the field `j` with a family of modes, over the 150
columns.** The entries of the program are minus the entries of the stored pressure, and the
pressure rows of the operator field are minus the rows of the stored pressure
(`pressRow_operatorEven`), so the two signs cancel. For a family on the rows `m ≤ 300` with the
weights of a passed check of the pressure rows whose caps are at most `C`: the entries over
`2^80` lie within `C / 2^165 + 150 / 2^81` of the exact stage in the sum of absolute values,
and the exact stage is at most `C / 2^103` in that sum. -/
theorem opKernel_pressCols (j : Fin 18) {κ : ℕ → ℝ → ℝ} {β : ℝ} {coef W cap : ℕ → ℕ} {C : ℕ}
    (h : ModesNear (opKernel.M + 1) κ β coef (betaBiasE opKernel.M) W)
    (hcheck : weightedBlockCheck 186 300 150 18 opKernel.pr W cap = true)
    (hC : ∀ i < 18, cap i ≤ C) :
    ColsNear 80 (fun l : Fin 150 ↦ -stageEntry 1 opKernel.w opKernel.M (betaBiasE opKernel.M)
        opKernel.rp coef opKernel.pr (150 * j + l))
      (fun l ↦ EvenResidual.pressRow (operatorEven j) κ l β)
      ((C : ℝ) / 2 ^ (103 + 62) + 150 / 2 ^ 81) ((C : ℝ) / 2 ^ 103) := by
  have h' := h.mono (Nat.le_add_right opKernel.M 1)
  exact (opField_colsNear j.isLt hC
    (opKernel_sum_abs_prEntry_sub_le j.isLt κ β (fun _ _ ↦ le_rfl) hcheck h'.near)
    (opKernel_sum_abs_prRow_le j.isLt κ β (fun _ _ ↦ le_rfl) hcheck h'.size)).neg
    fun l ↦ pressRow_operatorEven j κ l β

/-- **The stage of the component `k` of the table of the field `j` at the node `a`, over the
150 columns**, against `22²` times the sums of the table. For a passed check of its rows with
the weight `1` whose caps are at most `C`: the entries over `2^80` lie within
`484 C / 2^102 + 150 / 2^81` of the exact stage in the sum of absolute values, and the exact
stage is at most `484 C / 2^40` in that sum. The index `k'` of the rows is the natural number
of the component `k`. -/
theorem opKernel_tableCols (a : ℕ) (j : Fin 18) {k : Fin 3} {k' : ℕ} (hk : (k : ℕ) = k')
    {cap : ℕ → ℕ} {C : ℕ}
    (hcheck : weightedBlockCheck 144 301 150 18 (opKernel.tab k') stageWOne cap = true)
    (hC : ∀ i < 18, cap i ≤ C) :
    ColsNear 80 (fun l : Fin 150 ↦ stageEntry 484 opKernel.wt (opKernel.M + 1)
        (betaBiasE opKernel.M) opKernel.rt (betaCoefCosT opKernel.N opKernel.M opKernel.lit a)
        (opKernel.tab k') (150 * j + l))
      (fun l ↦ (operatorEven j).scale ^ 2 * ∑ m : Fin (300 + 1),
        tableCoeffs inverseTableLayout inverseTableRow j k m l *
          Real.cos (2 * m * betaNode 1410 a))
      (484 * ((C : ℝ) / 2 ^ (40 + 62)) + 150 / 2 ^ 81) (484 * ((C : ℝ) / 2 ^ 40)) := by
  subst hk
  have hS : (operatorEven j).scale ^ 2 = 484 := by
    rw [operatorEven_scale]
    norm_num
  have e484 : |(operatorEven j).scale ^ 2| = 484 := by
    rw [hS]
    exact abs_of_pos (by norm_num)
  have hβ : betaNode opKernel.N a = betaNode 1410 a := rfl
  have f := modesNear_cos_two_mul (by decide) opKernel_wordsSound a opKernel.M
  rw [hβ] at f
  have hc : ((cap j : ℕ) : ℝ) ≤ (C : ℝ) := by exact_mod_cast hC j j.isLt
  have hnear := opKernel_sum_abs_tabEntry_sub_le j.isLt k (betaNode 1410 a)
    (ω := fun m ↦ ((stageWOne m : ℕ) : ℝ)) (fun m _ ↦ le_rfl) hcheck f.near hS
  have hsize := opKernel_sum_abs_tabRow_le j.isLt k (betaNode 1410 a)
    (ω := fun m ↦ ((stageWOne m : ℕ) : ℝ)) (fun m _ ↦ le_rfl) hcheck f.size
  simp only [opTableCoeffs] at hnear hsize
  have hT := hsize.trans (div_le_div_of_nonneg_right hc (by positivity))
  exact ⟨hnear.trans (add_le_add (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hc (by positivity)) (by norm_num)) le_rfl),
    (sum_abs_const_mul_le (c := (operatorEven j).scale ^ 2) hT).trans
      (le_of_eq (by rw [e484]))⟩

/-! ### The 17 stages of a field -/

/-- **The first stages of a field of the November record against the exact stages.** At every
node `a`, for every field `j` and every stage `s < 17`: over the 150 columns of the field, the
entries `opStageRow a s` over `2^80` lie within `opStageErr s` of the exact stage
`opStageExact j β_a s` in the sum of absolute values, and the exact stage is at most
`opStageSize s` in that sum. The two numbers do not depend on the field or on the node. They
are the first link of the chain from the stored data to the rows of (4.77): the vectors of
scalars, the leaves and the rows are bounded from them. Each case takes the two sums of the
source of the stage with its family of modes and the kernel check of its rows, the cap of the
first field and the fact that the caps are largest there (`opCap_le_first`). -/
theorem opStage_colsNear (a : ℕ) (j : Fin 18) {s : ℕ} (hs : s < 17) :
    ColsNear 80 (fun l : Fin 150 ↦ opStageRow a s (150 * j + l))
      (opStageExact j (betaNode 1410 a) s) (opStageErr s) (opStageSize s) := by
  have hN : 0 < opKernel.N := by decide
  have hw := opKernel_wordsSound
  have hM : opKernel.M < 2 ^ 14 := by decide
  have hβ : betaNode opKernel.N a = betaNode 1410 a := rfl
  have hj := j.isLt
  have fE := modesNear_evenMode hN hw a opKernel.M
  have fD := modesNear_evenModeDeriv hN hw a opKernel.M
  have fDD := modesNear_evenModeDeriv2 hN hw a opKernel.M
  have fQ := modesNear_evenModeQuot hN hw a hM
  have fP := modesNear_pressModeDeriv hN hw a opKernel.M
  have fPQ := modesNear_cosQuotMode hN hw a hM
  rw [hβ] at fE fD fDD fQ fP fPQ
  -- the same families on the `300` rows of the radial and the swirl sources
  have gE := fE.mono (Nat.le_add_right opKernel.M 1)
  have gD := fD.mono (Nat.le_add_right opKernel.M 1)
  have gDD := fDD.mono (Nat.le_add_right opKernel.M 1)
  have gQ := fQ.mono (Nat.le_add_right opKernel.M 1)
  rcases Nat.lt_or_ge s 12 with h12 | h12
  · -- the twelve stages of the velocity: four families on the three sources
    interval_cases s <;>
      simp only [opStageRow, opStageExact, opStageErr, opStageSize, ← opField_fin]
    · exact (opField_colsNear hj (opCap_le_first opCapRadOne (by simp))
        (opKernel_sum_abs_radEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_one gE.near)
        (opKernel_sum_abs_radRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_one gE.size)).mono
        (by norm_num [opCapRadOne]) (by norm_num [opCapRadOne])
    · exact (opField_colsNear hj (opCap_le_first opCapPolOne (by simp))
        (opKernel_sum_abs_polEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_one fE.near)
        (opKernel_sum_abs_polRow_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_one fE.size)).mono
        (by norm_num [opCapPolOne]) (by norm_num [opCapPolOne])
    · exact (opField_colsNear hj (opCap_le_first opCapSwOne (by simp))
        (opKernel_sum_abs_swEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_one gE.near)
        (opKernel_sum_abs_swRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_one gE.size)).mono
        (by norm_num [opCapSwOne]) (by norm_num [opCapSwOne])
    · exact (opField_colsNear hj (opCap_le_first opCapRadDeriv (by simp))
        (opKernel_sum_abs_radEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv gD.near)
        (opKernel_sum_abs_radRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv gD.size)).mono
        (by norm_num [opCapRadDeriv]) (by norm_num [opCapRadDeriv])
    · exact (opField_colsNear hj (opCap_le_first opCapPolDeriv (by simp))
        (opKernel_sum_abs_polEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv fD.near)
        (opKernel_sum_abs_polRow_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv fD.size)).mono
        (by norm_num [opCapPolDeriv]) (by norm_num [opCapPolDeriv])
    · exact (opField_colsNear hj (opCap_le_first opCapSwDeriv (by simp))
        (opKernel_sum_abs_swEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv gD.near)
        (opKernel_sum_abs_swRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv gD.size)).mono
        (by norm_num [opCapSwDeriv]) (by norm_num [opCapSwDeriv])
    · exact (opField_colsNear hj (opCap_le_first opCapRadDeriv2 (by simp))
        (opKernel_sum_abs_radEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv2
          gDD.near)
        (opKernel_sum_abs_radRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv2
          gDD.size)).mono
        (by norm_num [opCapRadDeriv2]) (by norm_num [opCapRadDeriv2])
    · exact (opField_colsNear hj (opCap_le_first opCapPolDeriv2 (by simp))
        (opKernel_sum_abs_polEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv2
          fDD.near)
        (opKernel_sum_abs_polRow_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv2
          fDD.size)).mono
        (by norm_num [opCapPolDeriv2]) (by norm_num [opCapPolDeriv2])
    · exact (opField_colsNear hj (opCap_le_first opCapSwDeriv2 (by simp))
        (opKernel_sum_abs_swEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv2 gDD.near)
        (opKernel_sum_abs_swRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv2 gDD.size)).mono
        (by norm_num [opCapSwDeriv2]) (by norm_num [opCapSwDeriv2])
    · exact (opField_colsNear hj (opCap_le_first opCapRadDeriv (by simp))
        (opKernel_sum_abs_radEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv gQ.near)
        (opKernel_sum_abs_radRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageRad_deriv gQ.size)).mono
        (by norm_num [opCapRadDeriv]) (by norm_num [opCapRadDeriv])
    · exact (opField_colsNear hj (opCap_le_first opCapPolDeriv (by simp))
        (opKernel_sum_abs_polEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv fQ.near)
        (opKernel_sum_abs_polRow_le hj _ _ (fun _ _ ↦ le_rfl) opStagePol_deriv fQ.size)).mono
        (by norm_num [opCapPolDeriv]) (by norm_num [opCapPolDeriv])
    · exact (opField_colsNear hj (opCap_le_first opCapSwDeriv (by simp))
        (opKernel_sum_abs_swEntry_sub_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv gQ.near)
        (opKernel_sum_abs_swRow_le hj _ _ (fun _ _ ↦ le_rfl) opStageSw_deriv gQ.size)).mono
        (by norm_num [opCapSwDeriv]) (by norm_num [opCapSwDeriv])
  · -- the two stages of the pressure and the three stages of the tables
    interval_cases s <;> simp only [opStageRow, opStageExact, opStageErr, opStageSize]
    · exact (opKernel_pressCols j fP opStagePr (opCap_le_first opCapPr (by simp))).mono
        (by norm_num [opCapPr]) (by norm_num [opCapPr])
    · exact (opKernel_pressCols j fPQ opStagePr (opCap_le_first opCapPr (by simp))).mono
        (by norm_num [opCapPr]) (by norm_num [opCapPr])
    · exact (opKernel_tableCols a j (k := 0) (k' := 0) rfl opStageTab0
        (opCap_le_first opCapTab0 (by simp))).mono
        (by norm_num [opCapTab0]) (by norm_num [opCapTab0])
    · exact (opKernel_tableCols a j (k := 1) (k' := 1) rfl opStageTab1
        (opCap_le_first opCapTab1 (by simp))).mono
        (by norm_num [opCapTab1]) (by norm_num [opCapTab1])
    · exact (opKernel_tableCols a j (k := 2) (k' := 2) rfl opStageTab2
        (opCap_le_first opCapTab2 (by simp))).mono
        (by norm_num [opCapTab2]) (by norm_num [opCapTab2])

/-! ### The record of a stage of the profile from its two sums -/

/-- **The weights of the four families of the profile are at most `2^21`** on its `700` rows:
the weights `1`, `2m + 1`, `2i + 4` and the weight of the transposed derivatives. A kernel
check. -/
theorem stageW_le_of_lt :
    ∀ W ∈ [stageWOne, stageWOdd, stageWPolar, stageWPolarDeriv], ∀ m < 700, W m ≤ 2 ^ 21 := by
  cega

/-- **The record of a stage of the profile from its two sums, for weights at most `2^21`.**
Let the integers `x` over `2^80` lie within
`c / 2^182 + 350 / 2^81 + 350 · 700 · 2^-120 · 2^21` of the exact stage `X`, in the sum over
the 350 columns, and let `X` be at most `c / 2^120 + 350 · 2^-120 · ∑ W_m` in that sum (the two
statements of `StageNear.lean` for a source of the profile, with the bound `2^21` of the
modes). Then the record `ColsNear` holds with the numbers `c / 2^182 + 2^-72` and
`c / 2^120 + 1`: the rounding and the term of the stored rows are at most `2^-72` together in
the distance, and the term of the stored rows is at most `1` in the size. -/
theorem opProfile_colsNear {W : ℕ → ℕ} (hW : ∀ m < 700, W m ≤ 2 ^ 21) {c : ℝ}
    {x : Fin 350 → ℤ} {X : Fin 350 → ℝ}
    (hnear : ∑ l, |(x l : ℝ) / 2 ^ 80 - X l| ≤
      c / 2 ^ (120 + 62) + 350 / 2 ^ 81 + 350 * (700 * (1 / 2 ^ 120 * 2 ^ 21)))
    (hsize : ∑ l, |X l| ≤
      c / 2 ^ 120 + 350 * (1 / 2 ^ 120 * ∑ m ∈ range opKernel.N₁, ((W m : ℕ) : ℝ))) :
    ColsNear 80 x X (c / 2 ^ (120 + 62) + 1 / 2 ^ 72) (c / 2 ^ 120 + 1) := by
  have n1 : (350 : ℝ) / 2 ^ 81 + 350 * (700 * (1 / 2 ^ 120 * 2 ^ 21)) ≤ 1 / 2 ^ 72 := by
    norm_num
  have n2 : (350 : ℝ) * (1 / 2 ^ 120 * (700 * 2 ^ 21)) ≤ 1 := by norm_num
  have hsum : ∑ m ∈ range opKernel.N₁, ((W m : ℕ) : ℝ) ≤ 700 * 2 ^ 21 := by
    have h := sum_le_card_nsmul (range opKernel.N₁) (fun m ↦ ((W m : ℕ) : ℝ)) (2 ^ 21)
      fun m hm ↦ by exact_mod_cast hW m (mem_range.mp hm)
    rw [card_range, nsmul_eq_mul, cast_opKernel_N₁] at h
    exact h
  have h3 : (1 : ℝ) / 2 ^ 120 * ∑ m ∈ range opKernel.N₁, ((W m : ℕ) : ℝ) ≤
      1 / 2 ^ 120 * (700 * 2 ^ 21) := mul_le_mul_of_nonneg_left hsum (by positivity)
  have h4 : (350 : ℝ) * (1 / 2 ^ 120 * ∑ m ∈ range opKernel.N₁, ((W m : ℕ) : ℝ)) ≤
      350 * (1 / 2 ^ 120 * (700 * 2 ^ 21)) := mul_le_mul_of_nonneg_left h3 (by norm_num)
  refine ⟨hnear.trans ?_, hsize.trans (add_le_add le_rfl (h4.trans n2))⟩
  rw [add_assoc]
  exact add_le_add le_rfl n1

/-! ### The six stages of the profile -/

/-- **The first stages of the profile of the November record against the exact stages.** At
every node `a` and for every stage `17 ≤ s < 23`: over the 350 columns of the profile, the
entries `opStageRow a s` over `2^80` lie within `opStageErr s` of the exact stage
`opProfExact β_a s` in the sum of absolute values, and the exact stage is at most
`opStageSize s` in that sum. The term `2^-72` of the distance covers the rounding of the 350
columns and the distance `2^-120` of the stored rows from the profile; the `1` of the size
covers that distance. Each case takes the two sums of the source of the stage with its family
of modes, the kernel check of its rows and the bound `2^21` of the weights. -/
theorem opProfStage_colsNear (a : ℕ) {s : ℕ} (h17 : 17 ≤ s) (hs : s < 23) :
    ColsNear 80 (fun l : Fin 350 ↦ opStageRow a s l) (opProfExact (betaNode 1410 a) s)
      (opStageErr s) (opStageSize s) := by
  have hN : 0 < opKernel.N := by decide
  have hw := opKernel_wordsSound
  have hβ : betaNode opKernel.N a = betaNode 1410 a := rfl
  have gS := modesNear_sinMode hN hw a opKernel.N₁
  have gD := modesNear_sinModeDeriv hN hw a opKernel.N₁
  have gT := modesNear_profTransposed_sinMode hN hw a opKernel.N₁
  have gTD := modesNear_profTransposed_sinModeDeriv hN hw a opKernel.N₁
  rw [hβ] at gS gD gT gTD
  have wS := stageW_le_of_lt stageWOne (by simp)
  have wD := stageW_le_of_lt stageWOdd (by simp)
  have wT := stageW_le_of_lt stageWPolar (by simp)
  have wTD := stageW_le_of_lt stageWPolarDeriv (by simp)
  interval_cases s <;> simp only [opStageRow, opProfExact, opStageErr, opStageSize]
  · exact (opProfile_colsNear wS
      (opKernel_sum_abs_pradEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_one gS.near
        (gS.abs_le_two_pow wS))
      (opKernel_sum_abs_pradRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_one gS.size)).mono
      (by norm_num [opCapPradOne]) (by norm_num [opCapPradOne])
  · exact (opProfile_colsNear wT
      (opKernel_sum_abs_ppolEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polar gT.near
        (gT.abs_le_two_pow wT))
      (opKernel_sum_abs_ppolRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polar gT.size)).mono
      (by norm_num [opCapPradPolar]) (by norm_num [opCapPradPolar])
  · exact (opProfile_colsNear wS
      (opKernel_sum_abs_pswEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_one gS.near
        (gS.abs_le_two_pow wS))
      (opKernel_sum_abs_pswRow_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_one gS.size)).mono
      (by norm_num [opCapPswOne]) (by norm_num [opCapPswOne])
  · exact (opProfile_colsNear wD
      (opKernel_sum_abs_pradEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_odd gD.near
        (gD.abs_le_two_pow wD))
      (opKernel_sum_abs_pradRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_odd gD.size)).mono
      (by norm_num [opCapPradOdd]) (by norm_num [opCapPradOdd])
  · exact (opProfile_colsNear wTD
      (opKernel_sum_abs_ppolEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polarDeriv
        gTD.near (gTD.abs_le_two_pow wTD))
      (opKernel_sum_abs_ppolRow_le _ _ (fun _ _ ↦ le_rfl) opStagePrad_polarDeriv
        gTD.size)).mono
      (by norm_num [opCapPradPolarDeriv]) (by norm_num [opCapPradPolarDeriv])
  · exact (opProfile_colsNear wD
      (opKernel_sum_abs_pswEntry_sub_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_odd gD.near
        (gD.abs_le_two_pow wD))
      (opKernel_sum_abs_pswRow_le _ _ (fun _ _ ↦ le_rfl) opStagePsw_odd gD.size)).mono
      (by norm_num [opCapPswOdd]) (by norm_num [opCapPswOdd])

end NavierStokes.Nonuniqueness.Exact.November
