/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.AuxSolve.SolveExactRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.TableBudget
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The frequency budgets of the tables of the adjoint and of the Stokes residual

## Motivation

The residual of the solve of the trial of (4.87) of Hou, Wang and Yang (arXiv:2509.25116v3,
p. 43) is paired with mode fields over a ball, and the radial rule of that pairing needs a
bound of a derivative of high order in `r` of `22 cos β · T_k (β, θ)`, `β = arctan (r / 22)`,
for the tables `T_k` of the adjoint residual `L_A^* v - (λ + 1/2) v` of one stored odd field
plus the Stokes residual `Δw - ∇q - μ w` of another. The bound is taken by frequency in `β`.
Which band list is a frequency budget of these tables at every angle `θ`, in terms of band
lists of the leaves of the two fields?

## The idea

The series in `θ` of the entries of the row expressions `adjointExprOf K k` and
`stokesExprOf K k` at the 32 exact leaves `solveLeaves B A lam β` and the nine scalars
`solveScalars 22 β` are `22²` times the values of the two tables: the two families have the
record `SolveRowTables` (`SolveExactRows.lean`). The statement about the tables is made once,
for every family with this record. The budget of a row goes through the operations of a row
expression (`RowExpr.hasRowBudget_coeff`), for band lists as a recursion on lists
(`RowExpr.bandBudget`). So three things are left.

* The four new scalars `484 sin β cos β`, `484 sin² β` and their halves are trigonometric
  sums of degree `2`: each has one mass in the band of the exponent `2`.
* The five new leaves are rows of the field alone. The leaves `27, 28, 29` are the rows of
  the derivative in `β` of the three sources. The leaves `30, 31` are `22² λ` times the rows
  of the weighted velocity of the radial and of the polar source, so their band list is that
  of the weighted velocity with every entry times `484 Λ`, for `|λ| ≤ Λ`. The other 27 leaves
  are those of the residual. The band lists of these three kinds of rows are parameters of
  the general statement. For a stored odd field whose masses pass their checks they are read
  from its stored row of the masses of 24 series: the rows of the derivative are the series
  `18, 19, 20` and the rows of the weighted velocity the series `21, 22, 23`.
* A series in `θ` of a row has the budget of the row, and the budget of a sum of two tables is
  the sum of the budgets.

## Main results

* `HasRowBudget.const_smul_bandPoly` (scope: all rows with the budget of a band list, all real
  constants with a rational bound): the band list of a constant multiple of a row.
* `solveScalarBands`, `hasFrequencyBudget_solveScalars` (all band widths `Δ > 0`, the nine
  scalars at the scale `22`, zero past the ninth).
* `hasRowBudget_bandPoly_sq_smul_smul_massRow` (all stored odd fields of the scale `22`, all
  sources, all `|lam| ≤ Λ`, all band lists of the row of the weighted velocity): the row
  `B.scale ^ 2 • (lam • massRow B c β)` has that band list times `484 Λ`.
* `solveLeafBands`, `hasRowBudget_bandPoly_solveLeaves` (all stored odd fields of the scale
  `22` with 150 columns, all profiles, all `|lam| ≤ Λ`, all band lists that are budgets of the
  27 leaves of the residual, of the three rows of the derivative in `β` and of the two rows of
  the weighted velocity; all 32 leaves and every index after them): the budgets of the exact
  leaves, in the form that `RowExpr.hasRowBudget_coeff` takes.
* `solveLeafMassCaps`, `hasRowBudget_bandPoly_solveLeaves_of_check` (all stored odd fields of
  the scale `22` with 150 columns whose rows are on one grid and whose row masses and stored
  row of series masses pass their checks, all `|lam| ≤ Λ`, all profiles with band lists of
  their ten leaves): the band lists of the 32 leaves from the stored row of masses.
* `hasRowBudget_bandPoly_coeff_solveLeaves`,
  `hasFrequencyBudget_bandPoly_of_laurentEval_coeff_solveLeaves` (all stored odd fields,
  profiles, `lam`, `Δ > 0`, band lists `LS i` of the 32 leaves, all row expressions): the
  entries of an expression at the exact leaves, and a function that is `1/484` of their series
  in `θ`.
* `SolveRowTables.hasFrequencyBudget_eval` (all stored odd fields of the scale `22` with 150
  columns, all profiles, all `lam`, all `Δ > 0`, all band lists `LS i` that are budgets of the
  32 exact leaves, every family of expressions that computes `22²` times tables `p` of any
  degrees, the record `SolveRowTables`; all components, every `θ`): the function
  `β ↦ (p k).eval β θ` has the budget of the band list of the expression `e k` over `484`. The
  adjoint residual at `lam + 1/2`, the Stokes residual and the Laplacian are three such
  families.
* `hasFrequencyBudget_eval_add` (all families of tables with budgets at every angle), and
  `tablePartBands`, `hasFrequencyBudget_eval_adjointResidualTrig_add_stokesResidualTrig` (two
  stored odd fields of the scale `22`, one profile): the sum of the adjoint residual table of
  one field and the Stokes residual table of the other at every `θ`. This is the hypothesis
  on the tables of `OddBall.abs_iteratedDeriv_tableModeRadialFun_le`.

## Relations

`solveLeaves`, `solveScalars`, `fieldDerivRow`, `solveLeaves_of_lt`, `solveLeaves_of_le`,
`solveLeafShapes_solveLeaves`, `SolveRowTables`, `solveRowTables_adjointExprOf`,
`solveRowTables_stokesExprOf` (`SolveExactRows.lean`); `adjointExprOf`, `stokesExprOf`
(`SolvePrograms.lean`); `adjointResidualTrig`, `stokesResidualTrig` (`SolveTables.lean`);
`residualLeaves`, `massRow` (`Exact/OddPrograms/ExactLeaves.lean`), `residualLeaves_of_le`
(`VectorNear.lean`). The model of the statement about the tables is
`hasFrequencyBudget_eval_rawResidualTrig`, and `scalarBands`, `hasFrequencyBudget_opScalars`,
`cast_inv_scale_sq`, `hasFrequencyBudget_laurentEval`, `tableLeafBands`,
`hasRowBudget_bandPoly_residualLeaves_tableLeafBands` are used as they are
(`Exact/OddPrograms/TableBudget.lean`). The stored row of masses enters through `leafCaps`,
`seriesCaps`, `hasRowBudget_bandPoly_residualLeaves_of_check`,
`hasRowBudget_bandPoly_fieldDerivRow_of_check`, `hasRowBudget_bandPoly_massRow_of_check`
(`BandMass.lean`), with `RowMasses` (`StageBudgets.lean`), `massPairs`, `seriesMassCheck`
(`BudgetPrograms.lean`), `FieldRows` (`Exact/OddFields/StageValues.lean`), `PressureRows`
(`StageExact.lean`). `isTrigSumLE_sin_mul_cos`, `isTrigSumLE_sin_sq`,
`IsTrigSumLE.hasFrequencyBudget_bandPoly` (`FrequencyBudgetBands.lean`), `bandIndex`
(`BandIndex.lean`); `HasRowBudget.mono`, `congr`, `mul_left`, `of_le`,
`HasFrequencyBudget.add`, `const_mul`, `congr`, `hasFrequencyBudget_const`
(`FrequencyBudget.lean`); `RowExpr.hasRowBudget_coeff`, `RowExpr.bandBudget`,
`RowExpr.bandPoly_bandBudget`, `bandPoly_map_mul`, `bandPoly_bandAdd` (`RowExprBudget.lean`).
`November.auxiliaryTablePartTrig` (`Reduction.lean`) is a sum of the form of the last
statement.

## What stays open

No number is evaluated: the band lists are programs on a stored row of masses, and the band
lists of the ten leaves of the profile are a hypothesis. The Laurent rows of the tables on a
window are given no budget here: the statements are about the tables at every `θ`.
`HasRowBudget.const_smul_bandPoly` is about budgets only and belongs in
`FrequencyBudgetRows.lean`; `hasFrequencyBudget_eval_add` is about tables only and belongs
next to `OddBall.hasFrequencyBudget_eval_zero` (`Exact/OddBall/RadialBound.lean`).
-/

@[expose] public noncomputable section

namespace PDE.Analysis

/-- **A constant multiple of a row with a band list.** If the row `φ` of `n` functions has the
budget of the band list `L` for the band width `Δ`, and the real number `c` is at most the
rational number `a` in absolute value, then the row `c • φ β` has the budget of the band list
`L` with every entry times `a`. For all rows, band lists and constants. -/
theorem HasRowBudget.const_smul_bandPoly {n Δ : ℕ} {φ : ℝ → ℕ → ℝ} {L : List ℚ}
    (h : HasRowBudget n φ (bandPoly Δ L)) {c : ℝ} {a : ℚ} (hc : |c| ≤ a) :
    HasRowBudget n (fun β ↦ c • φ β) (bandPoly Δ (L.map fun x ↦ a * x)) := by
  rw [bandPoly_map_mul]
  refine ((h.mul_left (hasFrequencyBudget_const c)).mono fun k ↦ ?_).congr fun _ _ _ ↦ rfl
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
  exact mul_le_mul_of_nonneg_right hc (h.coeff_nonneg k)

end PDE.Analysis

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen)

variable {M N K Nβ Nθ : ℕ} {B : Eigenpair.CandidateCoefficients M 150}

/-! ### The nine scalars -/

/-- The band lists of the nine scalars of the row expressions of the adjoint residual, of the
Stokes residual and of the Laplacian at the scale `22`, for the band width `Δ`: those of the
five scalars of the residual (`scalarBands`), then the mass `242` in the band of the degree
`2` for `484 sin β cos β`, `484` for `484 sin² β`, `121` for `242 sin β cos β`, `242` for
`242 sin² β`. Empty past the ninth scalar. -/
def solveScalarBands (Δ : ℕ) : ℕ → List ℚ
  | 5 => bandSingle (bandIndex Δ 2) 242
  | 6 => bandSingle (bandIndex Δ 2) 484
  | 7 => bandSingle (bandIndex Δ 2) 121
  | 8 => bandSingle (bandIndex Δ 2) 242
  | k => scalarBands Δ k

/-- **The nine scalars, in bands.** For every band width `Δ > 0` and every index `j`: the
scalar `solveScalars 22 β j`, as a function of `β`, has the budget
`bandPoly Δ (solveScalarBands Δ j)`. The first five are the scalars of the residual; the
scalars from the tenth on are zero. -/
theorem hasFrequencyBudget_solveScalars {Δ : ℕ} (hΔ : 0 < Δ) (j : ℕ) :
    HasFrequencyBudget (fun β ↦ solveScalars 22 β j) (bandPoly Δ (solveScalarBands Δ j)) := by
  have h484 : |(22 : ℝ) ^ 2| = 484 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 22 ^ 2)]
    norm_num
  have h242 : |(22 : ℝ) ^ 2 / 2| = 242 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 22 ^ 2 / 2)]
    norm_num
  rcases Nat.lt_or_ge j 5 with hj | hj
  · -- the five scalars of the residual
    interval_cases j
    · exact hasFrequencyBudget_opScalars hΔ 0
    · exact hasFrequencyBudget_opScalars hΔ 1
    · exact hasFrequencyBudget_opScalars hΔ 2
    · exact hasFrequencyBudget_opScalars hΔ 3
    · exact hasFrequencyBudget_opScalars hΔ 4
  rcases Nat.lt_or_ge j 9 with hj9 | hj9
  · interval_cases j
    · -- `22² sin β cos β`
      exact ((isTrigSumLE_sin_mul_cos.const_mul (22 ^ 2)).hasFrequencyBudget_bandPoly hΔ
        (a := 242) (by rw [h484]; norm_num)).congr fun β ↦
          (show solveScalars 22 β 5 = 22 ^ 2 * Real.sin β * Real.cos β from rfl).trans
            (mul_assoc _ _ _)
    · -- `22² sin² β`
      exact ((isTrigSumLE_sin_sq.const_mul (22 ^ 2)).hasFrequencyBudget_bandPoly hΔ
        (a := 484) (by rw [h484]; norm_num)).congr fun _ ↦ rfl
    · -- `(22² / 2) sin β cos β`
      exact ((isTrigSumLE_sin_mul_cos.const_mul (22 ^ 2 / 2)).hasFrequencyBudget_bandPoly hΔ
        (a := 121) (by rw [h242]; norm_num)).congr fun β ↦
          (show solveScalars 22 β 7 = 22 ^ 2 / 2 * Real.sin β * Real.cos β from rfl).trans
            (mul_assoc _ _ _)
    · -- `(22² / 2) sin² β`
      exact ((isTrigSumLE_sin_sq.const_mul (22 ^ 2 / 2)).hasFrequencyBudget_bandPoly hΔ
        (a := 242) (by rw [h242]; norm_num)).congr fun _ ↦ rfl
  · -- no scalar from the tenth on
    have h0 : ∀ β : ℝ, solveScalars 22 β (j - 9 + 9) = 0 := fun _ ↦ rfl
    have hb : solveScalarBands Δ (j - 9 + 9) = [] := rfl
    rw [← Nat.sub_add_cancel hj9, hb, show bandPoly Δ [] = 0 from rfl]
    exact hasFrequencyBudget_zero.congr h0

/-! ### The 32 leaves -/

/-- **The mass leaves, in bands.** For a stored odd field of the scale `22`, a source `c`, a
number `lam` with `|lam| ≤ Λ` and a band list `L` that is a budget of the row `massRow B c β`
of the weighted velocity of the source on `n` slots: the row
`B.scale ^ 2 • (lam • massRow B c β)` of the eigenvalue term without the pressure gradient has
the budget of `L` with every entry times `484 Λ`. -/
theorem hasRowBudget_bandPoly_sq_smul_smul_massRow (hscale : B.scale = 22) {lam : ℝ} {Λ : ℚ}
    (hΛ : |lam| ≤ Λ) {n Δ c : ℕ} {L : List ℚ}
    (h : HasRowBudget n (fun β ↦ massRow B c β) (bandPoly Δ L)) :
    HasRowBudget n (fun β ↦ B.scale ^ 2 • (lam • massRow B c β))
      (bandPoly Δ (L.map fun x ↦ 484 * Λ * x)) := by
  have e : (22 : ℝ) ^ 2 = 484 := by norm_num
  have hc : |B.scale ^ 2 * lam| ≤ ((484 * Λ : ℚ) : ℝ) := by
    rw [hscale, e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 484)]
    push_cast
    linarith
  exact (h.const_smul_bandPoly hc).congr fun q _ β ↦
    congrFun (smul_smul (B.scale ^ 2) lam (massRow B c β)) q

/-- The band lists of the 32 leaves of the row expressions of the adjoint residual, of the
Stokes residual and of the Laplacian of a stored odd field, for `|lam| ≤ Λ`, from band lists
`LB i` of the 27 leaves of the residual, `LD c` of the rows of the derivative in `β` of the
three sources and `LW c` of the rows of the weighted velocity of the radial and of the polar
source: `LD 0`, `LD 1`, `LD 2` for the derivative leaves `27, 28, 29`; `LW 0`, `LW 1` with
every entry times `484 Λ` for the mass leaves `30, 31`; `LB i` for every other index. -/
def solveLeafBands (Λ : ℚ) (LB LD LW : ℕ → List ℚ) : ℕ → List ℚ
  | 27 => LD 0
  | 28 => LD 1
  | 29 => LD 2
  | 30 => (LW 0).map fun x ↦ 484 * Λ * x
  | 31 => (LW 1).map fun x ↦ 484 * Λ * x
  | i => LB i

/-- Below the leaf `27` the band lists are those of the leaves of the residual. -/
theorem solveLeafBands_of_lt (Λ : ℚ) (LB LD LW : ℕ → List ℚ) {i : ℕ} (hi : i < 27) :
    solveLeafBands Λ LB LD LW i = LB i := by
  interval_cases i <;> rfl

/-- From the index `32` on the band lists are those given for the residual. -/
theorem solveLeafBands_of_le (Λ : ℚ) (LB LD LW : ℕ → List ℚ) {i : ℕ} (h : 32 ≤ i) :
    solveLeafBands Λ LB LD LW i = LB i := by
  rw [← Nat.sub_add_cancel h]
  rfl

/-- **The 32 exact leaves, in bands.** For a stored odd field `B` of the scale `22` with 150
columns, a profile `A`, a number `lam` with `|lam| ≤ Λ` and a band width `Δ`: if every leaf
`i` of the residual has the budget `bandPoly Δ (LB i)` on its `opLeafLen 150 K i` slots, the
row of the derivative in `β` of the source `c < 3` the budget `bandPoly Δ (LD c)` and the row
of the weighted velocity of the source `c < 2` the budget `bandPoly Δ (LW c)`, on 601 slots,
then every leaf `i` of `solveLeaves B A lam β`, as functions of `β`, has the budget
`bandPoly Δ (solveLeafBands Λ LB LD LW i)` on its `opLeafLen 150 K i` slots. This is the
hypothesis on the leaves of `RowExpr.hasRowBudget_coeff` for the expressions of the adjoint
residual, of the Stokes residual and of the Laplacian. -/
theorem hasRowBudget_bandPoly_solveLeaves (hscale : B.scale = 22)
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ) {Δ : ℕ}
    {LB LD LW : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (LB i)))
    (hD : ∀ c < 3, HasRowBudget 601 (fun β ↦ fieldDerivRow B c β) (bandPoly Δ (LD c)))
    (hW : ∀ c < 2, HasRowBudget 601 (fun β ↦ massRow B c β) (bandPoly Δ (LW c))) (i : ℕ) :
    HasRowBudget (opLeafLen 150 K i) (fun β ↦ solveLeaves B A lam β i)
      (bandPoly Δ (solveLeafBands Λ LB LD LW i)) := by
  rcases Nat.lt_or_ge i 27 with h27 | h27
  · -- a leaf of the residual
    rw [solveLeafBands_of_lt Λ LB LD LW h27]
    exact (hleaf i).congr fun q _ β ↦ congrFun (solveLeaves_of_lt B A lam β h27) q
  rcases Nat.lt_or_ge i 32 with h32 | h32
  · interval_cases i
    · -- the derivative in `β` of the radial source
      exact hD 0 (by norm_num)
    · -- the derivative in `β` of the polar source
      exact hD 1 (by norm_num)
    · -- the derivative in `β` of the swirl
      exact hD 2 (by norm_num)
    · -- the radial mass leaf
      exact hasRowBudget_bandPoly_sq_smul_smul_massRow hscale hΛ (hW 0 (by norm_num))
    · -- the polar mass leaf
      exact hasRowBudget_bandPoly_sq_smul_smul_massRow hscale hΛ (hW 1 (by norm_num))
  · -- past the 32nd leaf: the zero row
    rw [solveLeafBands_of_le Λ LB LD LW h32]
    exact (hleaf i).congr fun q _ β ↦
      (congrFun (solveLeaves_of_le B A lam β h32) q).trans
        (congrFun (residualLeaves_of_le B A lam β h27) q).symm

/-- The band lists of the 32 exact leaves of a stored odd field from a stored row `lit` of the
masses of its 24 series in `nb` bands on the grid `8 · 2^p`, for `|lam| ≤ Λ`, and from band
lists `LP i` of the ten leaves of the profile: `solveLeafBands` at the lists of the 27 leaves
of the residual (`tableLeafBands` of `leafCaps` and `LP`), at the lists of the series `18 + c`
of the derivative in `β` of the source `c` and at the lists of the series `21 + c` of its
weighted velocity. -/
def solveLeafMassCaps (nb p : ℕ) (Λ : ℚ) (lit : ℕ) (LP : ℕ → List ℚ) : ℕ → List ℚ :=
  solveLeafBands Λ (tableLeafBands (leafCaps nb p Λ lit) LP)
    (fun c ↦ seriesCaps nb p lit (18 + c)) fun c ↦ seriesCaps nb p lit (21 + c)

/-- **The 32 exact leaves of a field with row masses whose series pass their check, in
bands.** Let a stored odd field of the scale `22` with 150 columns have its radial, swirl and
pressure rows on one grid `2^-D` (`FieldRows`, `PressureRows`) and masses `RowMasses` on the
grid `2^-g` for a property `P` that holds on the stored pairs `massPairs`. Let `ρ f l` bound
the sum of the absolute values of the exact row `familyLaurent 150 f l` on its 601 slots, for
the 13 families, let the stored row `lit` pass `seriesMassCheck` for the band width `Δ > 0` and
`nb` bands, with the band of the exponent `2M + 6` below `nb`, and let `|lam| ≤ Λ`. Let `A` be
a profile whose leaves `13 ≤ i ≤ 22` have the budgets `bandPoly Δ (LP i)` on their `4K + 1`
slots. Then every leaf `i` of `solveLeaves B A lam β`, as functions of `β`, has the budget
`bandPoly Δ (solveLeafMassCaps nb (D + g) Λ lit LP i)` on its `opLeafLen 150 K i` slots. The
rows of the derivative in `β` and of the weighted velocity are the one-term series `18 + c`
and `21 + c` of `budgetSeries`. -/
theorem hasRowBudget_bandPoly_solveLeaves_of_check (hscale : B.scale = 22) {D w d dp : ℕ}
    {rad sw pr : ℕ → ℕ} (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    {ρ : ℕ → Fin 150 → ℝ} {g : ℕ} {P : ℕ → ℕ → Prop} {mass : ℕ → ℕ → ℕ → ℕ}
    (hm : RowMasses w M rad sw pr ρ g P mass) (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit Δ nb : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true)
    (A : SpectralProfile.CandidateCoefficients N K) {lam : ℝ} {Λ : ℚ} (hΛ : |lam| ≤ Λ)
    {LP : ℕ → List ℚ}
    (hprofile : ∀ i, 13 ≤ i → i ≤ 22 →
      HasRowBudget (4 * K + 1) (fun β ↦ residualLeaves B A lam β i) (bandPoly Δ (LP i)))
    (i : ℕ) :
    HasRowBudget (opLeafLen 150 K i) (fun β ↦ solveLeaves B A lam β i)
      (bandPoly Δ (solveLeafMassCaps nb (D + g) Λ lit LP i)) :=
  hasRowBudget_bandPoly_solveLeaves hscale A hΛ
    (hasRowBudget_bandPoly_residualLeaves_tableLeafBands A lam Δ
      (fun _ hi ↦ hasRowBudget_bandPoly_residualLeaves_of_check hscale hB hP hm hpairs hρ hΔ hnb
        hcheck A hΛ hi) hprofile)
    (fun _ hc ↦ hasRowBudget_bandPoly_fieldDerivRow_of_check hB hP hm hpairs hρ hΔ hnb hcheck hc)
    (fun _ hc ↦ hasRowBudget_bandPoly_massRow_of_check hB hP hm hpairs hρ hΔ hnb hcheck
      (Nat.lt_succ_of_lt hc)) i

/-! ### The entries of a row expression at the exact leaves -/

/-- **The entries of a row expression at the 32 exact leaves, in bands.** For every stored odd
field `B`, profile `A`, number `lam`, band width `Δ > 0` and row expression `e`: if every
exact leaf `i` has the budget `bandPoly Δ (LS i)` on its `opLeafLen L K i` slots, then the row
of the entries of `e` at the leaves `solveLeaves B A lam β` and at the scalars
`solveScalars 22 β`, as functions of `β`, has the budget
`bandPoly Δ (RowExpr.bandBudget LS (solveScalarBands Δ) e)` on every number `n` of slots that
is at least the length of the expression. The entries past the length are zero. -/
theorem hasRowBudget_bandPoly_coeff_solveLeaves {L : ℕ}
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    (lam : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LS : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen L K i) (fun β ↦ solveLeaves B A lam β i)
      (bandPoly Δ (LS i))) (e : RowExpr ℕ ℕ) {n : ℕ}
    (hn : RowExpr.len (opLeafLen L K) e ≤ n) :
    HasRowBudget n
      (fun β ↦ RowExpr.coeff (opLeafLen L K) (solveLeaves B A lam β) (solveScalars 22 β) e)
      (bandPoly Δ (RowExpr.bandBudget LS (solveScalarBands Δ) e)) := by
  have hrow := RowExpr.hasRowBudget_coeff (c := fun i β ↦ solveLeaves B A lam β i)
    (z := fun j β ↦ solveScalars 22 β j) hleaf (fun j ↦ hasFrequencyBudget_solveScalars hΔ j) e
  rw [← RowExpr.bandPoly_bandBudget Δ LS (solveScalarBands Δ) e] at hrow
  exact hrow.of_le hn fun q hq _ β ↦ RowExpr.coeff_eq_zero _ _ _ _ hq

/-- **A function that is `1/484` of the series in `θ` of the entries of a row expression, in
bands.** Under the hypotheses of `hasRowBudget_bandPoly_coeff_solveLeaves`, for an expression
`e` with at most `2T + 1` slots, a kind `b` of series and an angle `θ`: a function `f` of `β`
that is `1/484` times the cosine series (`b = true`) or the sine series (`b = false`) on the
window `T` of the entries of `e` at the exact leaves has the budget of the band list
`RowExpr.bandBudget LS (solveScalarBands Δ) e` with every entry divided by `484`. The weights
of the series are at most `1`. -/
theorem hasFrequencyBudget_bandPoly_of_laurentEval_coeff_solveLeaves {L : ℕ}
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    (lam : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LS : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen L K i) (fun β ↦ solveLeaves B A lam β i)
      (bandPoly Δ (LS i))) (e : RowExpr ℕ ℕ) {T : ℕ}
    (hT : RowExpr.len (opLeafLen L K) e ≤ 2 * T + 1) (b : Bool) (θ : ℝ) {f : ℝ → ℝ}
    (hf : ∀ β, f β = 1 / 484 * laurentEval b T (RowExpr.coeff (opLeafLen L K)
      (solveLeaves B A lam β) (solveScalars 22 β) e) θ) :
    HasFrequencyBudget f
      (bandPoly Δ ((RowExpr.bandBudget LS (solveScalarBands Δ) e).map fun x ↦ 1 / 484 * x)) := by
  rw [bandPoly_map_mul, cast_inv_scale_sq]
  exact ((hasFrequencyBudget_laurentEval
    (hasRowBudget_bandPoly_coeff_solveLeaves B A lam hΔ hleaf e hT) b θ).const_mul
      (1 / 484)).congr hf

/-! ### The tables of a family of expressions at every angle `θ` -/

/-- **The tables of a family of expressions of a stored odd field at every `θ`, in bands.**
For a stored odd field `B` of the scale `22` with 150 columns, a profile `A`, a number `lam`,
a family `e` that computes the tables `p` (`SolveRowTables`) and a band width `Δ > 0`: if
every exact leaf `i` of `solveLeaves B A lam β` has the budget `bandPoly Δ (LS i)` on its
`opLeafLen 150 K i` slots, then for every component `k` and every `θ` the function
`β ↦ (p k).eval β θ` has the budget of the band list
`RowExpr.bandBudget LS (solveScalarBands Δ) (e k)` with every entry divided by `484`. The
value of the table is `1 / 22²` times the series in `θ` of the entries of the expression, by
the record. The tables of the adjoint residual, of the Stokes residual and of the Laplacian
are the three cases `solveRowTables_adjointExprOf`, `solveRowTables_stokesExprOf`,
`solveRowTables_laplaceExprOf`. -/
theorem SolveRowTables.hasFrequencyBudget_eval {A : SpectralProfile.CandidateCoefficients N K}
    {lam : ℝ} {e : ℕ → RowExpr ℕ ℕ} {p : Fin 3 → TrigPoly2 Nβ Nθ ℝ}
    (h : SolveRowTables B A lam e p) (hscale : B.scale = 22) {Δ : ℕ} (hΔ : 0 < Δ)
    {LS : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ solveLeaves B A lam β i)
      (bandPoly Δ (LS i))) (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (p k).eval β θ)
      (bandPoly Δ
        ((RowExpr.bandBudget LS (solveScalarBands Δ) (e k)).map fun x ↦ 1 / 484 * x)) :=
  hasFrequencyBudget_bandPoly_of_laurentEval_coeff_solveLeaves B A lam hΔ hleaf (e k)
    (h.isSeries (solveLeafShapes_solveLeaves B A lam 0) k).len_le (decide (k = 0)) θ
    fun β ↦ by
      have hv := h.eval k β θ
      rw [hscale] at hv
      rw [hv]
      ring

/-! ### The sum of two tables -/

/-- **The sum of two families of tables with budgets at every angle.** If the tables `pa i`
and `pb i` have the budgets of the band lists `La i` and `Lb i` at every `θ`, then the table
`(pa + pb) i` has the budget of the entrywise sum `bandAdd (La i) (Lb i)` at every `θ`. For
all families of tables of one pair of degrees, all band widths and all band lists. -/
theorem hasFrequencyBudget_eval_add {ι : Type*} {pa pb : ι → TrigPoly2 Nβ Nθ ℝ} {Δ : ℕ}
    {La Lb : ι → List ℚ}
    (ha : ∀ i θ, HasFrequencyBudget (fun β ↦ (pa i).eval β θ) (bandPoly Δ (La i)))
    (hb : ∀ i θ, HasFrequencyBudget (fun β ↦ (pb i).eval β θ) (bandPoly Δ (Lb i))) (i : ι)
    (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ ((pa + pb) i).eval β θ)
      (bandPoly Δ (bandAdd (La i) (Lb i))) := by
  rw [bandPoly_bandAdd]
  exact ((ha i θ).add (hb i θ)).congr fun β ↦ by rw [Pi.add_apply, TrigPoly2.eval_add]

/-- The band list of the component `k` of the sum of the adjoint residual table of one stored
odd field and the Stokes residual table of another, for the band width `Δ`, the profile size
`K` and band lists `LSa i`, `LSb i` of the 32 leaves of the two fields: the entrywise sum of
the band lists of the two expressions, every entry over `484`. -/
def tablePartBands (Δ K : ℕ) (LSa LSb : ℕ → List ℚ) (k : ℕ) : List ℚ :=
  bandAdd ((RowExpr.bandBudget LSa (solveScalarBands Δ) (adjointExprOf K k)).map fun x ↦
      1 / 484 * x)
    ((RowExpr.bandBudget LSb (solveScalarBands Δ) (stokesExprOf K k)).map fun x ↦ 1 / 484 * x)

/-- **The adjoint residual table of one stored odd field plus the Stokes residual table of
another, at every `θ`, in bands.** Let `Ba` and `Bb` be stored odd fields of the scale `22`
with 150 columns, `A` a profile, `lam` and `mu` numbers, `Nβ`, `Nθ` degrees that hold both
tables and `Δ > 0`. If the 32 exact leaves of `Ba` at `lam` have the budgets
`bandPoly Δ (LSa i)` and those of `Bb` at `mu` the budgets `bandPoly Δ (LSb i)`, then for every
component `k` and every `θ` the function of `β` that is the value at `(β, θ)` of the table
`Ba.adjointResidualTrig A (lam + 1 / 2) k + Bb.stokesResidualTrig A mu k` has the budget
`bandPoly Δ (tablePartBands Δ K LSa LSb k)`. With the stored eigenfunction at the multiplier of
the trial and the stored trial at its mass weight this is the table of the part of the
residual of the solve that is known through tables. -/
theorem hasFrequencyBudget_eval_adjointResidualTrig_add_stokesResidualTrig {Ma Mb : ℕ}
    {Ba : Eigenpair.CandidateCoefficients Ma 150} {Bb : Eigenpair.CandidateCoefficients Mb 150}
    (ha : Ba.scale = 22) (hb : Bb.scale = 22) (A : SpectralProfile.CandidateCoefficients N K)
    (h₁a : 2 * N + 1 + (2 * Ma + 3) + 3 ≤ Nβ) (h₁b : 2 * N + 1 + (2 * Mb + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * 150 + 1 ≤ Nθ) (lam mu : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LSa LSb : ℕ → List ℚ}
    (hleafa : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ solveLeaves Ba A lam β i)
      (bandPoly Δ (LSa i)))
    (hleafb : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ solveLeaves Bb A mu β i)
      (bandPoly Δ (LSb i))) (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ (((fun k ↦ (Ba.adjointResidualTrig A (lam + 1 / 2) k : TrigPoly2 Nβ Nθ ℝ)) +
        fun k ↦ (Bb.stokesResidualTrig A mu k : TrigPoly2 Nβ Nθ ℝ)) k).eval β θ)
      (bandPoly Δ (tablePartBands Δ K LSa LSb k)) :=
  hasFrequencyBudget_eval_add
    (La := fun k : Fin 3 ↦ (RowExpr.bandBudget LSa (solveScalarBands Δ)
      (adjointExprOf K k)).map fun x ↦ 1 / 484 * x)
    (Lb := fun k : Fin 3 ↦ (RowExpr.bandBudget LSb (solveScalarBands Δ)
      (stokesExprOf K k)).map fun x ↦ 1 / 484 * x)
    (fun k θ ↦ (solveRowTables_adjointExprOf Ba A lam h₁a h₂).hasFrequencyBudget_eval ha hΔ
      hleafa k θ)
    (fun k θ ↦ (solveRowTables_stokesExprOf Bb A mu h₁b h₂).hasFrequencyBudget_eval hb hΔ
      hleafb k θ) k θ

end NavierStokes.Nonuniqueness.Exact.OddPrograms
