/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.RowsNearAdd
public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveRowsSound
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.AuxiliaryRows
public import NavierStokes.Nonuniqueness.ExactCert.OddPrograms.EigenRows
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The adjoint, Stokes and Laplacian rows of the November data at a node with sound words

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) is bounded through rows in `θ` of three tables at the nodes of a mesh: the adjoint
residual `L_Ū^* v̄ - (λ_w + 1/2) v̄` and the Laplacian of the stored eigenfunction, and the
Stokes residual `Δw̄ - ∇p̄ - η w̄` of the stored trial, with `λ_w` the multiplier of the trial
and `η = 23187/100000`. How far are the integers that the row programs of
`Exact/AuxSolve/SolvePrograms.lean` compute at a node from the rows of these tables, when
nothing is assumed but the words of the node and its kernel checks?

## The idea

One example: the two records of the November data, at every node with sound words.

The record of the eigenfunction runs at the integer `-1419878944274035` on the grid `2^-49`,
which is the multiplier `λ_w` exactly (`auxiliaryMultiplier_eq`: the kernel reads the stored
word), and the record of the trial at `1069311637092758433` on the grid `2^-62`, within
`2^-62` of `η`. Both numbers are at most `3` in absolute value, so one evaluation of the
numbers serves both records: the distance `2^-62` and the bound `3` of the number.

The evaluation follows `ExactCert/OddPrograms/RowNumbers.lean` and uses its numbers where the
number `λ` does not enter. The stages `14, 15, 16` of the eigenvalue term have new numerals
(`solveStageErr`, `solveStageSize`: the bound `3` in the place of `1/8`). The distances of the
32 leaves at these stage numbers are below the numerals `solveCommonLeafErr`: for the leaves
`0` to `23` these are the numerals `commonLeafErr` of the residual program, and each
inequality is checked on rational numbers. The sizes of the leaves are the caps of the check
over their grids, with `2^12` for a derivative leaf (cap `2^92`) and `2^18` for a mass leaf
(cap `2^240`). With these numbers `RowExpr.err1` of the adjoint expressions is at most
`484 · 11 · 10⁻¹³` and of the Stokes expressions at most `484 · 4 · 10⁻¹³`, and an entry of a
row is at most `2^249`. The numbers of the Laplacian are at most those of the Stokes residual,
whose expressions have one more term.

The rows are stated once, for a record `meshKernel` and every family of three expressions
that computes `22²` times three tables of the field (`RowKernel.rowsNear_of_wordsSoundAt`):
the three rows of the family at a node are within `ε` of the Laurent rows of its tables, in
the sum of absolute values, for every `ε` with `RowExpr.err1 ≤ 484 ε` and every cap that the
kernel check of the rows passes. So the adjoint rows are within `11 · 10⁻¹³` and the Stokes
and the Laplacian rows within `4 · 10⁻¹³`. The sums of the adjoint rows of the eigenfunction
and of the Stokes rows of the trial are within `11 · 10⁻¹³ + 4 · 10⁻¹³` of the rows of the sum
of the two tables, the tables of the part `T⁰` of the residual of the solve.

## Main results

One example (the November data; every node with sound words, since no node enters the
numbers).

* `auxiliaryMultiplier_eq`: `λ_w = -1419878944274035 / 2^49`. `lamNear_auxiliaryMultiplier`,
  `lamNear_massWeight`: the records `LamNear` of the two numbers with the distance `2^-62`,
  the bound `3` and `g = 73`.
* `solveStageErr`, `solveStageSize`, `stageErr_le_solveStageErr`,
  `stageSize_le_solveStageSize`, `stageErr_le_and_stageSize_le_of_caps`: the numbers of the
  seventeen stages of a field for a number `λ` with `|λ| ≤ 3` within `2^-62` of the integer of
  the record, at the common caps and at all caps below them.
* `solveCommonLeafErr`, `solveLeafErr_le_solveCommonLeafErr`: the distances of the 32 leaves.
* `solveLeafSize`, `solveLeafSize_nonneg`, `RowKernel.solveLeafCap_div_le_of_base_eq`: the
  sizes of the 32 leaves, for caps `capD ≤ 2^92`, `capM ≤ 2^240`.
* `err1_adjointExprOf_le`, `err1_stokesExprOf_le`, `err1_laplaceExprOf_le`,
  `size_adjointExprOf_le`, `size_stokesExprOf_le`, `size_laplaceExprOf_le`: the errors of the
  rows and the bound `2^249` of their entries. The numbers of the Laplacian follow from those
  of the Stokes residual.
* `RowKernel.solveInputsNear_of_wordsSoundAt` (scope: every record
  `meshKernel N lit F r rad sw pr lam gl` with `CappedRows`, every node index and angle with
  `WordsSoundAt` and `ProfileModesAt`, every field with its data facts on a grid `2^-D`,
  `D ≤ 127`, whose caps are at most the common caps, every `lam`, `gl` with
  `LamNear lam gl λ (1/2^62) 3 g`, `g + 2 ≤ r`, and passed checks `solveLeafCheck capD capM`,
  `derivGuards gD` with `gD ≤ 104`, `capD ≤ 2^92`, `capM ≤ 2^240`): `SolveInputsNear` with
  the distances `solveCommonLeafErr` and the sizes `solveLeafSize`.
* `RowKernel.rowsNear_of_wordsSoundAt` (the scope of `solveInputsNear_of_wordsSoundAt`; every
  family of three expressions with the records `SolveRowExprs 150 350` and `SolveRowTables`
  for tables `p` of the field; every `ε` with `RowExpr.err1 ≤ 484 ε` and sizes with
  `2^222 · RowExpr.size ≤ 2^249`; every cap that the three packed values pass):
  `VelocityRowsNear` with the slot width `640`, the window `1001`, the scale `22² · 2^222`,
  the parities `residualSlotParity`, the checked cap and the distance `ε` from the rows of
  `p`.
* `eigenRowKernel_rowsNear_of_wordsSoundAt` (the record of the eigenfunction of the November
  data at any node with sound words, every such family): the same conclusion for the
  eigenfunction at `λ_w`. The rows of `T⁰`, of `A⁰` and of `Δv` use it; the trial at `η` has
  one user and is the general statement at its data inside that proof.
* `auxiliaryTablePartRowsNear_of_wordsSoundAt` (the two records at any node with sound words,
  all degrees `Nβ ≥ 2007`, `Nθ ≥ 1001`): the sums of the adjoint rows of the eigenfunction
  and of the Stokes rows of the trial are within `11 / 10^13 + 4 / 10^13` of the rows of the
  sum of the two tables, with the sum of the two checked caps.

## Relations

`RowKernel.solveInputsNear_of_stages`, `RowKernel.solveRowsNear`, `SolveRowExprs`,
`solveRowExprs_adjointExprOf`,
`solveRowExprs_stokesExprOf`, `err1_laplaceExprOf_le_err1_stokesExprOf`,
`size_laplaceExprOf_le_size_stokesExprOf`, `SolveInputsNear`, `solveLeafErr`, `solveLeafCap`,
`solveLeaf_cases`, `solveScalarErr`, `solveScalarSize` (`Exact/AuxSolve/SolveRowsSound.lean`);
`SolveRowTables`, `solveRowTables_adjointExprOf`, `solveRowTables_stokesExprOf`
(`Exact/AuxSolve/SolveExactRows.lean`); `VelocityRowsNear.add`
(`Exact/AuxSolve/RowsNearAdd.lean`); the instance layer of the residual program: `meshKernel`
(`ExactCert/OddPrograms/Records.lean`), `CappedRows`, `LamNear`, `base_eq_of_eq_meshKernel`,
`modesNear_of_wordsSoundAt`, `wordsSoundAt_base_of_eq_meshKernel`,
`velocityCap_check_of_eq_meshKernel`, `pressureCap_check_of_eq_meshKernel`,
`rows_lt_of_eq_meshKernel`, `nX_mul_lt_of_eq_meshKernel`,
`RowKernel.residualRowsNear_of_numbers_of_wordsSoundAt`, whose proof this module follows
(`ExactCert/OddPrograms/MeshRows.lean`); `RowKernel.profileStages_of_modesNear`
(`ProfileStages.lean`); `leafSlots_of_base_eq`, `gS_le_of_base_eq`, `gS_le_of_base_eq_of_le`,
`lam_parity_of_base_eq`, `plam_parity_of_base_eq`, `angularNear_of_base_eq`, `oddLamScale`
(`AngularNear.lean`); `commonVelocityCap`, `commonPressureCap`, `commonStageErr`,
`commonStageSize`, `commonLeafErr`, `residualLeafSize`, `eigenCap_le_common`,
`auxiliaryCap_le_common`, `RowKernel.cap_div_le_of_base_eq`, `entry_bits_lt_of_base_eq`,
`nX_mul_two_pow_lt_of_base_eq` (`RowNumbers.lean`); `eigenCappedRows` (`EigenRows.lean`),
`auxiliaryCappedRows` (`AuxiliaryRows.lean`), `eigenFieldRows`, `eigenPressureRows`,
`auxiliaryFieldRows`, `auxiliaryPressureRows` (`DataSound.lean`); `stageErr_le_stageErr`,
`stageSize_le_stageSize`, `natCast_div_two_pow_le` (`Exact/OddPrograms/NumberMonotone.lean`);
`November.auxiliaryMultiplier`, `rawAuxiliary` (`Exact/Candidates/AuxiliaryBound.lean`). The
statements about the rows are used at the nodes of the mesh 2008 by
`AuxSolve.tablePartRowsNear_of_checks`, `adjointRowsNear_of_checks` and
`laplaceRowsNear_of_checks`, in the proof of `AuxSolve.integral_norm_sq_le_of_periodNodeOk`
(`ExactCert/AuxSolve/PeriodNodeBound.lean`), and at the nodes of the ball by
`AuxSolve.packedRowNear_solveTableRow` (`ExactCert/AuxSolve/BallBlock.lean`). At the mesh 2008
the checks that they ask are conjuncts of the test `AuxSolve.periodNodeCheck` of a node
(`Exact/AuxSolve/PeriodNodeCheck.lean`), with the guard width `96` and the caps `2^92`,
`2^240` of `AuxSolve.periodNodeOk` (`PeriodCheck.lean`).

## What stays open

The statements are conditional on the kernel checks of the node: no node is checked here. The
sound words and the four records of the profile at the node are hypotheses (the nodes of a
mesh with sound words have them: `wordsSoundAt_betaNode`, `profileModesAt_betaNode`), also
for the Laplacian and the Stokes rows, whose expressions read no leaf of the profile: the
inputs of a node are stated for all 32 leaves, as the check tests them. The
numbers are upper bounds and are not sharp: both records use the bound `3` of
the number `λ`, the leaves `0` to `23` the numerals of the residual program, and the sizes of
the leaves are the caps of the check. The three values `velocityFamily_zero`,
`velocityFamily_one`, `velocityFamily_two` are facts about the row programs of the weighted
velocity and belong in `Exact/OddPrograms/VelocityRowPrograms.lean`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)

/-! ### The numbers `λ` of the two records -/

/-- The multiplier of the trial is exactly `-1419878944274035 / 2⁴⁹ = -2.52221167…`: the
kernel reads the stored word. -/
theorem auxiliaryMultiplier_eq : November.auxiliaryMultiplier = -1419878944274035 / 2 ^ 49 := by
  have h : binary64DyadicValue Data.Auxiliary.multiplier = -1419878944274035 / 2 ^ 49 := by
    cega
  rw [November.auxiliaryMultiplier, h]
  norm_num

/-- **The integer `-1419878944274035` on the grid `2^-49` is the multiplier of the trial**:
the record `LamNear` with the distance `2^-62` (the distance is `0`) and the bound `3`, for
which the node constant of the eigenvalue term is at most `2^73`. -/
theorem lamNear_auxiliaryMultiplier :
    LamNear (-1419878944274035) 49 November.auxiliaryMultiplier (1 / 2 ^ 62) 3 73 where
  one_le_gl := by norm_num
  near := by
    have e : ((-1419878944274035 : ℤ) : ℝ) / 2 ^ 49 = November.auxiliaryMultiplier := by
      rw [auxiliaryMultiplier_eq]
      push_cast
      rfl
    rw [e, sub_self, abs_zero]
    positivity
  abs_le := by
    rw [auxiliaryMultiplier_eq, abs_le]
    constructor <;> norm_num
  const_le := by norm_num
  le_g := by norm_num

/-- **The integer `1069311637092758433` on the grid `2^-62` is the mass weight `23187/100000`
of the trial rounded down**: the record `LamNear` with the distance `2^-62` and the bound `3`,
for which the node constant of the eigenvalue term is at most `2^73`. -/
theorem lamNear_massWeight :
    LamNear 1069311637092758433 62 (23187 / 100000) (1 / 2 ^ 62) 3 73 where
  one_le_gl := by norm_num
  near := by
    rw [abs_le]
    constructor <;> norm_num
  abs_le := by
    rw [abs_le]
    constructor <;> norm_num
  const_le := by norm_num
  le_g := by norm_num

/-! ### The numbers of the stages -/

/-- **The summed distance of the stage `s` at the common caps**, for a number `λ` with
`|λ| ≤ 3` within `2^-62` of the integer of the record, on the grid `2^-80`: the numeral
`commonStageErr s` of the residual program for `s < 14`, where the number does not enter; a
multiple of `2^-62` above the number of the rule for the three stages `14, 15, 16` of the
eigenvalue term; the numeral `November.opStageErr s` of the even family for the stages of the
profile. -/
def solveStageErr (s : ℕ) : ℝ :=
  if s < 14 then commonStageErr s
  else if s = 14 then 1057213 / 2 ^ 62
  else if s = 15 then 90215425 / 2 ^ 62
  else if s = 16 then 59300 / 2 ^ 62
  else November.opStageErr s

/-- **The summed size of the exact stage `s` at the common caps**, for a number `λ` with
`|λ| ≤ 3`: the numeral `commonStageSize s` for `s < 14`; `1452 = 484 · 3` times the size of
the stage of the quotient by `cos β` for the stages `14, 15, 16`; the numeral
`November.opStageSize s` for the stages of the profile. -/
def solveStageSize (s : ℕ) : ℝ :=
  if s < 14 then commonStageSize s
  else if s = 14 then 1452 * (39 * 2 ^ 3)
  else if s = 15 then 1452 * (52 * 2 ^ 9)
  else if s = 16 then 1452 * (35 / 2 ^ 1)
  else November.opStageSize s

/-- From the 17th stage on the distances are those of the even family. -/
theorem solveStageErr_of_le {s : ℕ} (h : 17 ≤ s) : solveStageErr s = November.opStageErr s := by
  unfold solveStageErr
  rw [ite_eq_right (show ¬s < 14 by omega), ite_eq_right (show ¬s = 14 by omega),
    ite_eq_right (show ¬s = 15 by omega), ite_eq_right (show ¬s = 16 by omega)]

/-- From the 17th stage on the sizes are those of the even family. -/
theorem solveStageSize_of_le {s : ℕ} (h : 17 ≤ s) :
    solveStageSize s = November.opStageSize s := by
  unfold solveStageSize
  rw [ite_eq_right (show ¬s < 14 by omega), ite_eq_right (show ¬s = 14 by omega),
    ite_eq_right (show ¬s = 15 by omega), ite_eq_right (show ¬s = 16 by omega)]

/-- **The summed distances of the stages at the common caps are at most their numerals**, for
the distance `2^-62` and the bound `3` of the number `λ`: `stageErr … s ≤ solveStageErr s` for
every stage `s < 17`. Each case is an inequality between explicit rational numbers. -/
theorem stageErr_le_solveStageErr {s : ℕ} (hs : s < 17) :
    stageErr 80 150 (484 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 62) + 3 / 2 ^ 62) + 1 / 2 ^ 63)
        (484 * 3)
        (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1))
        (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ 127)
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1))
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ 127) s ≤ solveStageErr s := by
  interval_cases s <;> simp only [stageErr] <;>
    norm_num [commonVelocityCap, commonPressureCap, solveStageErr, commonStageErr]

/-- **The summed sizes of the exact stages at the common caps are at most their numerals**,
for the bound `3` of the number `λ`: `stageSize … s ≤ solveStageSize s` for every stage
`s < 17`. -/
theorem stageSize_le_solveStageSize {s : ℕ} (hs : s < 17) :
    stageSize (484 * 3) (fun c t ↦ (commonVelocityCap c t : ℝ) / 2 ^ 127)
        (fun t ↦ (commonPressureCap t : ℝ) / 2 ^ 127) s ≤ solveStageSize s := by
  interval_cases s <;> simp only [stageSize] <;>
    norm_num [commonVelocityCap, commonPressureCap, solveStageSize, commonStageSize]

/-- **The numbers of the stages of a field of the three records.** For data on a grid
`2^-D`, `D ≤ 127`, with caps `capV c t`, `capP t` of the weighted sums that, moved to the grid
`2^-127`, are at most the common caps (`hV`, `hP`), and a number `λ` with `|λ| ≤ 3` within
`2^-62` of the integer of the record: the numbers `stageErr`, `stageSize` of the caps are at
most `solveStageErr s`, `solveStageSize s`, for every stage `s < 17`. The formulas are
monotone in the caps. -/
theorem stageErr_le_and_stageSize_le_of_caps {D : ℕ} (hD : D ≤ 127) {capV : ℕ → ℕ → ℕ}
    {capP : ℕ → ℕ}
    (hV : ∀ c < 3, ∀ t < 5, capV c t * 2 ^ (127 - D) ≤ commonVelocityCap c t)
    (hP : ∀ t < 2, capP t * 2 ^ (127 - D) ≤ commonPressureCap t) {s : ℕ} (hs : s < 17) :
    stageErr 80 150 (484 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 62) + 3 / 2 ^ 62) + 1 / 2 ^ 63)
          (484 * 3)
          (fun c t ↦ (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
          (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
          (fun t ↦ (capP t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1))
          (fun t ↦ (capP t : ℝ) / 2 ^ D) s ≤ solveStageErr s ∧
      stageSize (484 * 3) (fun c t ↦ (capV c t : ℝ) / 2 ^ D)
          (fun t ↦ (capP t : ℝ) / 2 ^ D) s ≤ solveStageSize s := by
  have hEF : ∀ c < 3, ∀ t < 5,
      (capV c t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1) ≤
        (commonVelocityCap c t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1) :=
    fun c hc t ht ↦ add_le_add (natCast_div_two_pow_le hD (hV c hc t ht) 62) le_rfl
  have hΞF : ∀ c < 3, ∀ t < 5,
      (capV c t : ℝ) / 2 ^ D ≤ (commonVelocityCap c t : ℝ) / 2 ^ 127 :=
    fun c hc t ht ↦ natCast_div_two_pow_le hD (hV c hc t ht) 0
  have hEP : ∀ t < 2,
      (capP t : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (80 + 1) ≤
        (commonPressureCap t : ℝ) / 2 ^ (127 + 62) + (150 : ℕ) / 2 ^ (80 + 1) :=
    fun t ht ↦ add_le_add (natCast_div_two_pow_le hD (hP t ht) 62) le_rfl
  have hΞP : ∀ t < 2, (capP t : ℝ) / 2 ^ D ≤ (commonPressureCap t : ℝ) / 2 ^ 127 :=
    fun t ht ↦ natCast_div_two_pow_le hD (hP t ht) 0
  have hδ : (0 : ℝ) ≤ 484 * (1 / 2 ^ 62 * (1 + 1 / 2 ^ 62) + 3 / 2 ^ 62) + 1 / 2 ^ 63 := by
    norm_num
  have hγ : (0 : ℝ) ≤ 484 * 3 := by norm_num
  exact ⟨(stageErr_le_stageErr hδ hγ hEF hΞF hEP hΞP s).trans (stageErr_le_solveStageErr hs),
    (stageSize_le_stageSize hγ hΞF hΞP s).trans (stageSize_le_solveStageSize hs)⟩

/-! ### The distances of the 32 leaves -/

/-- **The distance of the leaf `i` of the 32 leaves** from the exact leaf over its grid, in
the sum of absolute values, for every node and a number `λ` with `|λ| ≤ 3` within `2^-62` of
the integer of the record: the numeral `commonLeafErr i` of the residual program for the
leaves `0` to `23`, where the number does not enter, and numerals with a mantissa of six bits
above the bounds for the leaves `24, 25, 26` of the eigenvalue term and the pressure, the
derivative leaves `27, 28, 29` and the mass leaves `30, 31`. Zero from the 32nd index on. -/
def solveCommonLeafErr (i : ℕ) : ℝ :=
  match i with
  | 24 => 33 / 2 ^ 46
  | 25 => 44 / 2 ^ 41
  | 26 => 58 / 2 ^ 52
  | 27 => 40 / 2 ^ 58
  | 28 => 53 / 2 ^ 53
  | 29 => 36 / 2 ^ 63
  | 30 => 33 / 2 ^ 46
  | 31 => 44 / 2 ^ 41
  | i => commonLeafErr i

/-- The distance of a leaf index from `32` on is `0`. -/
theorem solveCommonLeafErr_of_ge {i : ℕ} (h : 32 ≤ i) : solveCommonLeafErr i = 0 := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- The family of the radial component is `0`. -/
theorem velocityFamily_zero : velocityFamily 0 = 0 := rfl

/-- The family of the polar component is `3`. -/
theorem velocityFamily_one : velocityFamily 1 = 3 := rfl

/-- The family of the azimuthal component is `6`. -/
theorem velocityFamily_two : velocityFamily 2 = 6 := rfl

/-- **The distances of the 32 leaves at the numbers of the stages.** With the stage numbers
`solveStageErr`, `solveStageSize`, on the grid `2^-80`, with 150 columns of the field and 350
of the profile, the sizes `oddLamScale` and `November.opLamPScale` of the stored angular rows
and the distance `2^-81` of their entries: `solveLeafErr … i ≤ solveCommonLeafErr i` for every
index `i`. Each leaf is an inequality between explicit rational numbers, evaluated from the
numbers of the stages that the leaf reads. This is the hypothesis `hε` of
`RowKernel.solveInputsNear_of_stages` with `ε₁ = solveCommonLeafErr`. No node enters. -/
theorem solveLeafErr_le_solveCommonLeafErr (i : ℕ) :
    solveLeafErr 80 150 350 solveStageErr solveStageSize oddLamScale (fun _ ↦ 1 / 2 ^ 81)
        November.opLamPScale (fun _ ↦ 1 / 2 ^ 81) i ≤ solveCommonLeafErr i := by
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · rw [solveLeafErr_of_le h26]
    by_cases h2 : i ≤ 2
    · -- two series of the field: the field-only leaves
      rw [leafErr_of_moved_two (Or.inl h2)]
      interval_cases i <;>
        norm_num [seriesBound, leafVec, leafFam, leafVec₂, leafFam₂, vecErr, vecSize,
          solveStageErr, solveStageSize, commonStageErr, commonStageSize, oddLamScale,
          oddLamCapExponent, solveCommonLeafErr, commonLeafErr]
    by_cases h12 : i ≤ 12
    · -- one series of the field, rounded
      have h3 : 3 ≤ i := by omega
      rw [leafErr_of_rounded_field h3 h12]
      interval_cases i <;>
        norm_num [seriesBound, leafVec, leafFam, vecErr, vecSize, solveStageErr,
          solveStageSize, commonStageErr, commonStageSize, oddLamScale, oddLamCapExponent,
          solveCommonLeafErr, commonLeafErr]
    by_cases h22 : i ≤ 22
    · -- one series of the profile, rounded
      have h13 : 13 ≤ i := by omega
      rw [leafErr_of_rounded_profile h13 h22]
      interval_cases i <;>
        norm_num [seriesBound, leafVec, leafFam, vecErr, vecSize, solveStageErr,
          solveStageSize, November.opStageErr, November.opStageSize, November.opLamPScale,
          solveCommonLeafErr, commonLeafErr]
    by_cases h23 : i = 23
    · -- the row of `2 cos θ`
      subst h23
      rw [leafErr_twentyThree]
      norm_num [solveCommonLeafErr, commonLeafErr]
    by_cases h25 : i ≤ 25
    · -- two series of the field: the eigenvalue term and the pressure
      have h24 : 24 ≤ i := by omega
      rw [leafErr_of_moved_two (show i ≤ 2 ∨ i = 24 ∨ i = 25 by omega)]
      interval_cases i <;>
        norm_num [seriesBound, leafVec, leafFam, leafVec₂, leafFam₂, vecErr, vecSize,
          solveStageErr, solveStageSize, commonStageErr, commonStageSize, oddLamScale,
          oddLamCapExponent, solveCommonLeafErr]
    · -- one series of the field, moved up
      obtain rfl : i = 26 := by omega
      rw [leafErr_twentySix]
      norm_num [seriesBound, vecErr, vecSize, solveStageErr, solveStageSize, oddLamScale,
        oddLamCapExponent, solveCommonLeafErr]
  · -- a derivative leaf
    rw [solveLeafErr_deriv hc]
    interval_cases c <;>
      norm_num [seriesBound, velocityFamily_zero, velocityFamily_one, velocityFamily_two,
        solveStageErr, solveStageSize, commonStageErr, commonStageSize, oddLamScale,
        oddLamCapExponent, solveCommonLeafErr]
  · -- a mass leaf
    rw [solveLeafErr_mass hc]
    interval_cases c <;>
      norm_num [seriesBound, velocityFamily_zero, velocityFamily_one, solveStageErr,
        solveStageSize, oddLamScale, oddLamCapExponent, solveCommonLeafErr]
  · exact (le_of_eq (solveLeafErr_of_ge h32)).trans
      (le_of_eq (solveCommonLeafErr_of_ge h32).symm)

/-! ### The sizes of the 32 leaves -/

/-- **The sizes of the 32 leaves of the records of the November data**, in the sum of absolute
values over the grid of the leaf: `residualLeafSize i` for the 27 leaves of the residual
program, `2^12` for a derivative leaf (the cap `2^92` over `2^80`) and `2^18` for a mass leaf
(the cap `2^240` over `2^222`), and for every index after them. -/
def solveLeafSize (i : ℕ) : ℝ :=
  if i ≤ 26 then residualLeafSize i else if i ≤ 29 then 2 ^ 12 else 2 ^ 18

/-- The sizes `solveLeafSize` of the leaves are not negative, at every index: each is a power
of two. -/
theorem solveLeafSize_nonneg (i : ℕ) : 0 ≤ solveLeafSize i := by
  unfold solveLeafSize residualLeafSize
  positivity

/-! ### The numbers of the rows -/

/-- `solve_row_numbers` closes a bound of `RowExpr.err1`, or of `2 ^ 222` times
`RowExpr.size`, of one row expression of the adjoint residual or of the Stokes residual with
its component written as a numeral, at the numbers of this module: it unfolds the expression
(for the adjoint residual first the choice of the component) into the numbers of its leaves
and of its scalars and compares rational numbers. -/
local macro "solve_row_numbers" : tactic =>
  `(tactic| (
    simp only [adjointExprOf, Nat.beq, cond, adjointExpr0, adjointExpr1, adjointExpr2,
      stokesExprOf, prodE, prodCosE, widenE, RowExpr.err1, RowExpr.size, Nat.add_eq,
      Nat.reduceAdd]
    norm_num [solveCommonLeafErr, commonLeafErr, solveLeafSize, residualLeafSize,
      solveScalarErr, solveScalarSize, opScalarErr, opScalarSize]))

/-- **The error of the three rows of the adjoint residual**: `RowExpr.err1` of each of the
three expressions at the distances `solveCommonLeafErr` and the sizes `solveLeafSize` of the
leaves and the distances and sizes of the nine scalars is at most `484 · 11 · 10⁻¹³`. The
three values are about `4.85 · 10⁻¹⁰`, `4.68 · 10⁻¹⁰` and `1.04 · 10⁻¹⁰`. An inequality between
rational numbers; no node enters. -/
theorem err1_adjointExprOf_le (k : Fin 3) :
    RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr solveScalarSize
        (adjointExprOf 350 k) ≤ 484 * (11 / 10 ^ 13) := by
  have h : ∀ n < 3, RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr
      solveScalarSize (adjointExprOf 350 n) ≤ 484 * (11 / 10 ^ 13) := by
    intro n hn
    interval_cases n <;> solve_row_numbers
  exact h k k.isLt

/-- **The error of the three rows of the Stokes residual**: `RowExpr.err1` of each of the
three expressions at the distances `solveCommonLeafErr` and the sizes `solveLeafSize` is at
most `484 · 4 · 10⁻¹³`. The three values are about `1.50 · 10⁻¹⁰`, `3.8 · 10⁻¹¹` and
`4.7 · 10⁻¹²`. An inequality between rational numbers; no node enters. -/
theorem err1_stokesExprOf_le (k : Fin 3) :
    RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr solveScalarSize
        (stokesExprOf 350 k) ≤ 484 * (4 / 10 ^ 13) := by
  have h : ∀ n < 3, RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr
      solveScalarSize (stokesExprOf 350 n) ≤ 484 * (4 / 10 ^ 13) := by
    intro n hn
    interval_cases n <;> solve_row_numbers
  exact h k k.isLt

/-- **The error of the three rows of the Laplacian**: `RowExpr.err1` of each of the three
expressions at the distances `solveCommonLeafErr` and the sizes `solveLeafSize` is at most
`484 · 4 · 10⁻¹³`. The three values are about `1.50 · 10⁻¹⁰`, `1.8 · 10⁻¹¹` and
`4.6 · 10⁻¹²`. It follows from `err1_stokesExprOf_le`: an expression of the Laplacian is the
expression of the Stokes residual without one term, whose bound is not negative
(`err1_laplaceExprOf_le_err1_stokesExprOf`). -/
theorem err1_laplaceExprOf_le (k : Fin 3) :
    RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr solveScalarSize
        (laplaceExprOf 350 k) ≤ 484 * (4 / 10 ^ 13) := by
  have hε : ∀ n < 3, 0 ≤ solveCommonLeafErr (24 + n) := by
    intro n hn
    interval_cases n <;> norm_num [solveCommonLeafErr]
  exact (err1_laplaceExprOf_le_err1_stokesExprOf (ε₁ := solveCommonLeafErr)
    (S := solveLeafSize) (δ := solveScalarErr) (Z := solveScalarSize) 350 k (hε k k.isLt)
    (solveLeafSize_nonneg _) (by norm_num [solveScalarErr, opScalarErr])
    (by norm_num [solveScalarSize, opScalarSize])).trans (err1_stokesExprOf_le k)

/-- **The crude bound of the entries of the rows of the adjoint residual**: `2^222` times
`RowExpr.size` of each of the three expressions at the sizes `solveLeafSize` is at most
`2^249` (the largest is the polar one, about `2^248.2`). -/
theorem size_adjointExprOf_le (k : Fin 3) :
    2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (adjointExprOf 350 k) ≤
      (2 : ℝ) ^ 249 := by
  have h : ∀ n < 3, 2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize
      (adjointExprOf 350 n) ≤ (2 : ℝ) ^ 249 := by
    intro n hn
    interval_cases n <;> solve_row_numbers
  exact h k k.isLt

/-- **The crude bound of the entries of the rows of the Stokes residual**: `2^222` times
`RowExpr.size` of each of the three expressions at the sizes `solveLeafSize` is at most
`2^249` (the largest is about `2^243.2`). -/
theorem size_stokesExprOf_le (k : Fin 3) :
    2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (stokesExprOf 350 k) ≤
      (2 : ℝ) ^ 249 := by
  have h : ∀ n < 3, 2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (stokesExprOf 350 n) ≤
      (2 : ℝ) ^ 249 := by
    intro n hn
    interval_cases n <;> solve_row_numbers
  exact h k k.isLt

/-- **The crude bound of the entries of the rows of the Laplacian**: `2^222` times
`RowExpr.size` of each of the three expressions at the sizes `solveLeafSize` is at most
`2^249` (the largest is about `2^243`). It follows from `size_stokesExprOf_le` by
`size_laplaceExprOf_le_size_stokesExprOf`. -/
theorem size_laplaceExprOf_le (k : Fin 3) :
    2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (laplaceExprOf 350 k) ≤
      (2 : ℝ) ^ 249 := by
  have h : RowExpr.size solveLeafSize solveScalarSize (laplaceExprOf 350 k) ≤
      RowExpr.size solveLeafSize solveScalarSize (stokesExprOf 350 k) :=
    size_laplaceExprOf_le_size_stokesExprOf 350 k (solveLeafSize_nonneg _)
      (by norm_num [solveScalarSize, opScalarSize])
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans (size_stokesExprOf_le k)

namespace RowKernel

variable {K : RowKernel} {N lit F r : ℕ} {rad sw pr : ℕ → ℕ → ℕ} {lam : ℤ} {gl : ℕ}
  {capV : ℕ → ℕ → ℕ} {capP : ℕ → ℕ} {C Cp : ℕ}

/-- **The caps of the 32 leaves of a record over their grids are at most the sizes**
`solveLeafSize`, for every record whose base is `residualBase N lit F r` and caps
`capD ≤ 2^92`, `capM ≤ 2^240` of the derivative and of the mass leaves: the hypothesis `hSle`
of `RowKernel.solveInputsNear_of_stages`. -/
theorem solveLeafCap_div_le_of_base_eq (hK : K.base = residualBase N lit F r) {capD capM : ℕ}
    (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240) (i : ℕ) :
    (K.solveLeafCap capD capM i : ℝ) / 2 ^ solveLeafScale i ≤ solveLeafSize i := by
  unfold solveLeafSize
  obtain h26 | ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩ | h32 := solveLeaf_cases i
  · rw [K.solveLeafCap_of_le capD capM h26, solveLeafScale_of_lt (show i < 27 by omega),
      ite_eq_left h26]
    exact cap_div_le_of_base_eq hK i
  · have h92 : (capD : ℝ) ≤ 2 ^ 92 := by exact_mod_cast hcapD
    rw [K.solveLeafCap_deriv capD capM hc, solveLeafScale_deriv hc,
      ite_eq_right (show ¬27 + c ≤ 26 by omega), ite_eq_left (show 27 + c ≤ 29 by omega),
      div_le_iff₀ (by positivity)]
    calc (capD : ℝ) ≤ 2 ^ 92 := h92
      _ = 2 ^ 12 * 2 ^ 80 := by norm_num
  · have h240 : (capM : ℝ) ≤ 2 ^ 240 := by exact_mod_cast hcapM
    rw [K.solveLeafCap_mass capD capM hc, solveLeafScale_mass hc,
      ite_eq_right (show ¬30 + c ≤ 26 by omega), ite_eq_right (show ¬30 + c ≤ 29 by omega),
      div_le_iff₀ (by positivity)]
    calc (capM : ℝ) ≤ 2 ^ 240 := h240
      _ = 2 ^ 18 * 2 ^ 222 := by norm_num
  · have e : K.solveLeafCap capD capM i = 0 := by
      unfold solveLeafCap
      rw [ite_eq_right (show ¬i ≤ 26 by omega), ite_eq_right (show ¬i ≤ 29 by omega),
        ite_eq_right (show ¬i ≤ 31 by omega)]
    rw [e, Nat.cast_zero, zero_div]
    exact solveLeafSize_nonneg i

/-- **The inputs of the rows of a field of a record `meshKernel` at a node with sound words
whose checks pass.** For a node index `a` and an angle `β`, which need not be a node of a
mesh, such that the words of the node are sound at `β` on the frequencies up to `2 · 300 + 3`
(`WordsSoundAt`) and the four families of the profile are near their words at the node
(`ProfileModesAt` with the `700` rows of the profile); data rows with `CappedRows`; a stored
odd field `B` of the scale `22` whose coefficients the rows of the field `j < F` hold on the
grid `2^-D`, `D ≤ 127`, `r + 80 = D + 62`; caps `capV c t`, `capP t` that, moved to the grid
`2^-127`, are at most the common caps of the three records; an integer `lam` on the grid
`2^-gl` within `2^-62` of a number `lamR` with `|lamR| ≤ 3` (`LamNear`), `g + 2 ≤ r`; and
passed kernel checks `K.solveLeafCheck capD capM a`, `K.derivGuards gD a` with `gD ≤ 104`,
`capD ≤ 2^92`, `capM ≤ 2^240`: the 32 leaves and the nine scalars of the field at the node have
`SolveInputsNear` with the number `lamR`, the distances `solveCommonLeafErr` and the sizes
`solveLeafSize`. The numbers are the same at every node. The stages of the field come from
`RowKernel.exists_stagesNear_of_wordsSoundAt` (`ExactCert/OddPrograms/MeshRows.lean`), which
the rows of the residual use too, at the stage numbers of this module. -/
theorem solveInputsNear_of_wordsSoundAt
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} (hB : B.scale = 22) {j : ℕ} (hj : j < F)
    {D d dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B D 224 dp (pr j)) (he : r + 80 = D + 62) (hD127 : D ≤ 127)
    (hV : ∀ c < 3, ∀ t < 5, capV c t * 2 ^ (127 - D) ≤ commonVelocityCap c t)
    (hP : ∀ t < 2, capP t * 2 ^ (127 - D) ≤ commonPressureCap t) {lamR : ℝ} {g : ℕ}
    (hnum : LamNear lam gl lamR (1 / 2 ^ 62) 3 g) (hgr : g + 2 ≤ r) {gD capD capM : ℕ}
    (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hcheck : K.solveLeafCheck capD capM a = true) (hderiv : K.derivGuards gD a = true) :
    K.SolveInputsNear B November.profile lamR β a j solveCommonLeafErr solveLeafSize := by
  have hKb := base_eq_of_eq_meshKernel hK
  obtain ⟨hstP, hbP, hwP, hcP, -⟩ := K.profileStages_of_modesNear hKb hm hnode
  obtain ⟨st, hst⟩ := exists_stagesNear_of_wordsSoundAt hK hnode hD hj hrows hprows he he hnum hgr
    (fun s hs ↦ (stageErr_le_and_stageSize_le_of_caps hD127 hV hP hs).1)
    (fun s hs ↦ (stageErr_le_and_stageSize_le_of_caps hD127 hV hP hs).2) hstP hbP
    (fun s h17 hs ↦ (hcP s h17 hs).mono (le_of_eq (solveStageErr_of_le h17).symm)
      (le_of_eq (solveStageSize_of_le h17).symm))
  have hw := K.nodeWords_of_wordsSoundAt (wordsSoundAt_base_of_eq_meshKernel hK hnode)
  have hX := nX_mul_lt_of_eq_meshKernel hK
  have hslots := leafSlots_of_base_eq hKb
  have hgS := gS_le_of_base_eq hKb
  have hgP := gS_le_of_base_eq_of_le hKb
  have hlamF := lam_parity_of_base_eq hKb
  have hplam := plam_parity_of_base_eq hKb
  have hN := angularNear_of_base_eq hKb
  have hSle := solveLeafCap_div_le_of_base_eq hKb hcapD hcapM
  have h84 := hD.le_shift
  have h223 := hD.shift_le
  have h61 := hnum.le_g
  subst hK
  exact (meshKernel N lit F r rad sw pr lam gl).solveInputsNear_of_stages (hL := rfl) (hK := rfl)
    (hwt := rfl) (hr₂ := rfl) B November.profile hB hj hw hst (by omega : 228 - r + 80 ≤ 224)
    (by omega : 223 - r + g + 2 ≤ 224) hwP (b := 80) rfl hslots hgS hgP hlamF hplam hN
    (by norm_num : 224 + 62 < 640) hX (by omega : gD ≤ 103 + 1) hderiv hcheck
    solveLeafErr_le_solveCommonLeafErr hSle

/-- **The three rows of a family of expressions of a field of a record `meshKernel` at a node
with sound words whose checks pass.** Under the hypotheses of
`RowKernel.solveInputsNear_of_wordsSoundAt` (a node index `a` and an angle `β`, which need not
be a node of a mesh, with sound words and with the four families of the profile near their
words; data rows with `CappedRows`; a stored odd field `B` of the scale `22` whose coefficients
the rows of the field `j < F` hold on the grid `2^-D`, `D ≤ 127`, with caps at most the common
caps; an integer `lam` on the grid `2^-gl` within `2^-62` of a number `lamR` with `|lamR| ≤ 3`;
passed kernel checks of the leaves at caps `capD ≤ 2^92`, `capM ≤ 2^240` and of the guards of
the derivative stages at a width `gD ≤ 104`), let

* `e` be a family of three expressions with the record `SolveRowExprs 150 350` (`hx`) that
  computes `22²` times the tables `p` of `B` at the November profile and the number `lamR`
  (`ht`, the record `SolveRowTables`);
* `RowExpr.err1` of the three expressions at the distances `solveCommonLeafErr` and the sizes
  `solveLeafSize` be at most `484 ε` (`hE`), and `2^222` times `RowExpr.size` at most `2^249`
  (`hS`);
* the three packed values pass the kernel check of their sums of absolute values at the cap
  `capR` (`hcap`).

Then the three integers `RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k)`, over
the scale `22² · 2^222`, are within `ε` of the Laurent rows on the window `1001` of the tables
`p` at `β`, in the sum of absolute values over the slots, with nonzero entries on the slots of
the parities `residualSlotParity`, in slots of `640` bits and with sums of absolute values at
most `capR`: the proposition `VelocityRowsNear`. The numbers are the same at every node. It is
`RowKernel.solveRowsNear` at the inputs of `solveInputsNear_of_wordsSoundAt`. -/
theorem rowsNear_of_wordsSoundAt
    (hK : K = meshKernel N lit F r rad sw pr lam gl) {a : ℕ} {β : ℝ}
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β)
    (hD : CappedRows F r rad sw pr capV capP C Cp)
    {B : Eigenpair.CandidateCoefficients 300 150} (hB : B.scale = 22) {j : ℕ} (hj : j < F)
    {D d dp : ℕ} (hrows : FieldRows B D 224 d (rad j) (sw j))
    (hprows : PressureRows B D 224 dp (pr j)) (he : r + 80 = D + 62) (hD127 : D ≤ 127)
    (hV : ∀ c < 3, ∀ t < 5, capV c t * 2 ^ (127 - D) ≤ commonVelocityCap c t)
    (hP : ∀ t < 2, capP t * 2 ^ (127 - D) ≤ commonPressureCap t) {lamR : ℝ} {g : ℕ}
    (hnum : LamNear lam gl lamR (1 / 2 ^ 62) 3 g) (hgr : g + 2 ≤ r) {gD capD capM : ℕ}
    (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hcheck : K.solveLeafCheck capD capM a = true) (hderiv : K.derivGuards gD a = true)
    {e : ℕ → RowExpr ℕ ℕ} (hx : SolveRowExprs 150 350 e) {Nβ Nθ : ℕ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ} (ht : SolveRowTables B November.profile lamR e p) {ε : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr
      solveScalarSize (e k) ≤ 484 * ε)
    (hS : ∀ k : Fin 3,
      2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (e k) ≤ (2 : ℝ) ^ 249)
    {capR : ℕ}
    (hcap : natAll 3 (fun k ↦ Nat.ble (zAbsSum K.base.W K.base.nX
      (RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k))) capR) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity capR
      (fun k ↦ RowExpr.pack K.base.W (K.solveLeaf a j) (K.solveScal a) (e k)) p β ε := by
  have hKb := base_eq_of_eq_meshKernel hK
  have hε : (484 * ε / 22 ^ 2 : ℝ) = ε := by
    rw [show (22 : ℝ) ^ 2 = 484 by norm_num]
    exact mul_div_cancel_left₀ ε (by norm_num)
  have h := K.solveRowsNear (L := 150) (Kp := 350) (congrArg OperatorKernel.L hKb)
    (congrArg OperatorKernel.K hKb) B November.profile hB
    (solveInputsNear_of_wordsSoundAt hK hnode hm hD hB hj hrows hprows he hD127 hV hP hnum hgr
      hgD hcapD hcapM hcheck hderiv)
    hx ht hE (entry_bits_lt_of_base_eq hKb) (nX_mul_two_pow_lt_of_base_eq hKb) hS hcap
  rw [hε] at h
  subst hK
  exact h

end RowKernel

/-! ### The eigenfunction at the multiplier of the trial -/

/-- **The three rows of a family of expressions of the eigenfunction at a node with sound
words whose checks pass.** For a record `K` that is
`eigenRowKernel N lit (-1419878944274035) 49`, whose integer is the multiplier `λ_w` of the
trial, a node index `a` and an angle `β` with sound words and with the four families of the
profile near their words, and passed kernel checks of the leaves at caps `capD ≤ 2^92`,
`capM ≤ 2^240` and of the guards of the derivative stages at a width `gD ≤ 104`: for every
family `e` with the record `SolveRowExprs 150 350` that computes `22²` times the tables `p` of
the stored eigenfunction at the November profile and at `λ_w` (`SolveRowTables`), with the
numbers `hE`, `hS` and the cap `hcap` of `RowKernel.rowsNear_of_wordsSoundAt`, the three packed
values of the field `0` at the node have `VelocityRowsNear` with the slot width `640`, the
window `1001`, the scale `22² · 2^222`, the parities `residualSlotParity`, the cap `capR` and
the distance `ε` from the Laurent rows of the tables `p` at `β`. The data facts of the record
enter here and nowhere else. -/
theorem eigenRowKernel_rowsNear_of_wordsSoundAt {K : RowKernel} {N lit a : ℕ} {β : ℝ}
    (hK : K = eigenRowKernel N lit (-1419878944274035) 49)
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) {gD capD capM : ℕ} (hgD : gD ≤ 104)
    (hcapD : capD ≤ 2 ^ 92) (hcapM : capM ≤ 2 ^ 240)
    (hcheck : K.solveLeafCheck capD capM a = true) (hderiv : K.derivGuards gD a = true)
    {e : ℕ → RowExpr ℕ ℕ} (hx : SolveRowExprs 150 350 e) {Nβ Nθ : ℕ}
    {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (ht : SolveRowTables November.rawEigenfunction November.profile
      November.auxiliaryMultiplier e p) {ε : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 solveCommonLeafErr solveLeafSize solveScalarErr
      solveScalarSize (e k) ≤ 484 * ε)
    (hS : ∀ k : Fin 3,
      2 ^ 222 * RowExpr.size solveLeafSize solveScalarSize (e k) ≤ (2 : ℝ) ^ 249)
    {capR : ℕ}
    (hcap : natAll 3 (fun k ↦ Nat.ble (zAbsSum K.base.W K.base.nX
      (RowExpr.pack K.base.W (K.solveLeaf a 0) (K.solveScal a) (e k))) capR) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity capR
      (fun k ↦ RowExpr.pack K.base.W (K.solveLeaf a 0) (K.solveScal a) (e k)) p β ε :=
  RowKernel.rowsNear_of_wordsSoundAt hK hnode hm eigenCappedRows
    November.rawEigenfunction_scale (j := 0) (by norm_num) eigenFieldRows eigenPressureRows rfl
    le_rfl eigenCap_le_common.1 eigenCap_le_common.2 lamNear_auxiliaryMultiplier (by norm_num)
    hgD hcapD hcapM hcheck hderiv hx ht hE hS hcap

/-! ### The rows of the table part -/

/-- **The rows of the table part of the residual of the solve at a node with sound words whose
checks pass.** Let `KE` be the record `eigenRowKernel N lit (-1419878944274035) 49` of the
eigenfunction at the multiplier `λ_w` of the trial and `KW` the record
`auxiliaryRowKernel N lit 1069311637092758433 62` of the trial at its mass weight
`η = 23187/100000`, `a` a node index and `β` an angle, which need not be a node of a mesh, with
sound words and with the four families of the profile near their words. If both records pass
the check of their leaves at caps `capD ≤ 2^92`, `capM ≤ 2^240` and the guards of the
derivative stages at a width `gD ≤ 104`, the adjoint rows of `KE` pass the cap `capA` and the
Stokes rows of `KW` the cap `capB`, then the three integers
`KE.adjointRow a 0 k + KW.stokesRow a 0 k`, over the scale `22² · 2^222`, are within
`11 / 10^13 + 4 / 10^13` of the Laurent rows on the window `1001` of the sum of the tables
`rawEigenfunction.adjointResidualTrig profile (λ_w + 1/2)` and
`rawAuxiliary.stokesResidualTrig profile η` at `β`: the proposition `VelocityRowsNear` with
the slot width `640`, the parities `residualSlotParity` and the cap `capA + capB`, for all
degrees `Nβ ≥ 2007`, `Nθ ≥ 1001`. At the degrees `(2007, 1001)` the sum of the tables is
`November.auxiliaryTablePartTrig η`, the tables of `T⁰`, by definition, and the integers are
`AuxSolve.sumRow KE KW a k`. It is `VelocityRowsNear.add` at the adjoint family of the
eigenfunction and the Stokes family of the trial. -/
theorem auxiliaryTablePartRowsNear_of_wordsSoundAt {KE KW : RowKernel} {N lit a : ℕ} {β : ℝ}
    (hKE : KE = eigenRowKernel N lit (-1419878944274035) 49)
    (hKW : KW = auxiliaryRowKernel N lit 1069311637092758433 62)
    (hnode : WordsSoundAt N lit a β (2 * 300 + 3) 1)
    (hm : ProfileModesAt November.opKernel.N₁ N lit a β) {Nβ Nθ : ℕ} (h₁ : 2007 ≤ Nβ)
    (h₂ : 1001 ≤ Nθ) {gD capD capM capA capB : ℕ} (hgD : gD ≤ 104) (hcapD : capD ≤ 2 ^ 92)
    (hcapM : capM ≤ 2 ^ 240)
    (hE : KE.solveLeafCheck capD capM a = true) (hEd : KE.derivGuards gD a = true)
    (hW : KW.solveLeafCheck capD capM a = true) (hWd : KW.derivGuards gD a = true)
    (hA : natAll 3 (fun k ↦
      Nat.ble (zAbsSum KE.base.W KE.base.nX (KE.adjointRow a 0 k)) capA) = true)
    (hB : natAll 3 (fun k ↦
      Nat.ble (zAbsSum KW.base.W KW.base.nX (KW.stokesRow a 0 k)) capB) = true) :
    VelocityRowsNear 640 1001 (22 ^ 2 * 2 ^ 222) residualSlotParity (capA + capB)
      (fun k ↦ KE.adjointRow a 0 k + KW.stokesRow a 0 k)
      ((fun k ↦ (November.rawEigenfunction.adjointResidualTrig November.profile
          (November.auxiliaryMultiplier + 1 / 2) k : TrigPoly2 Nβ Nθ ℝ)) +
        fun k ↦ (November.rawAuxiliary.stokesResidualTrig November.profile (23187 / 100000) k :
          TrigPoly2 Nβ Nθ ℝ)) β (11 / 10 ^ 13 + 4 / 10 ^ 13) := by
  subst hKE hKW
  exact
    (eigenRowKernel_rowsNear_of_wordsSoundAt rfl hnode hm hgD hcapD hcapM hE hEd
      (solveRowExprs_adjointExprOf 150 350)
      (solveRowTables_adjointExprOf November.rawEigenfunction November.profile
        November.auxiliaryMultiplier h₁ h₂) err1_adjointExprOf_le size_adjointExprOf_le hA).add
      (RowKernel.rowsNear_of_wordsSoundAt
        (K := auxiliaryRowKernel N lit 1069311637092758433 62) rfl hnode hm auxiliaryCappedRows
        November.rawAuxiliary_scale (j := 0) (by norm_num) auxiliaryFieldRows
        auxiliaryPressureRows rfl (by norm_num) auxiliaryCap_le_common.1
        auxiliaryCap_le_common.2 lamNear_massWeight (by norm_num) hgD hcapD hcapM hW hWd
        (solveRowExprs_stokesExprOf 150 350)
        (solveRowTables_stokesExprOf November.rawAuxiliary November.profile (23187 / 100000) h₁
          h₂) err1_stokesExprOf_le size_stokesExprOf_le hB)

end NavierStokes.Nonuniqueness.Exact.OddPrograms
