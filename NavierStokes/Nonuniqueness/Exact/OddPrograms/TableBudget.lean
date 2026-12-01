/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.BandMass
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.VelocityRowExact
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The frequency budget of the rows of the residual table of a stored odd field

## Motivation

The radial rule of the ball family of (4.78) of Hou, Wang and Yang (arXiv:2509.25116v3, p. 43)
needs a bound of a derivative of high order in `r` of `22 cos β · T_k (β, θ)`,
`β = arctan (r / 22)`, where `T_k` is the table of the component `k` of the residual
`L_Ū Φ - λ Φ - ∇p` of a stored odd field. The bound is taken by frequency in `β`. Which band
list is a budget of the rows in `θ` of the table, in terms of band lists of the 27 exact leaves
of its row expression?

## The idea

The entries of the row expression `velExprOf K k` at the exact leaves and at the five scalars
`22 sin β cos β`, `22 cos β`, `-1`, `2`, `11 cos β` are `22²` times the Laurent row of the
table at `β`, slot by slot (`coeff_velExprOf_residualLeaves`). The budget of a row goes
through the operations of a row expression: budgets add under sums and multiply under
multiples and convolutions (`RowExpr.hasRowBudget_coeff`), and for band lists this is a
recursion on lists (`RowExpr.bandBudget`). The scalars are trigonometric sums of degree at
most `2`, so each has the band list with one mass in the band of its degree. Dividing by
`22² = 484` multiplies every entry of the band list by `1/484`.

The rows of the weighted velocity table are the rows `massRow B k β`
(`massRow_eq_velocityLaurentRow`), whose budget is in `LeafBudgets.lean`.

## Main results

* `scalarBands`, `hasFrequencyBudget_opScalars` (scope: all band widths `Δ > 0`, the five
  scalars at the scale `22`, zero past the fifth).
* `hasRowBudget_bandPoly_twoCosRow`, `hasRowBudget_bandPoly_residualLeaves_of_le` (all band
  widths; all fields, profiles, `lam` and all leaves from the 27th on): the row of `2 cos θ`
  has the band list `[2]`, and a leaf from the 27th on the empty one.
* `tableLeafBands`, `hasRowBudget_bandPoly_residualLeaves_tableLeafBands` (all stored odd
  fields with 150 columns, profiles, `lam`, band widths, band lists of the 13 + 3 leaves of
  the field and of the ten leaves of the profile): the band lists of all 27 leaves.
* `hasRowBudget_bandPoly_velocityLaurentRow_rawResidualTrig` (all stored odd fields of the
  scale `22` with 150 columns, all profiles, all `lam`, all degrees `Nβ ≥ 2N + 2M + 7`,
  `Nθ ≥ 2K + 301` of the table, all band widths `Δ > 0`, all band lists `LB i` that are
  budgets of the 27 leaves, all components): the row at `β` of the Laurent rows of the table
  `B.rawResidualTrig A lam k` on the window `2K + 301` has the band list of
  `RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k)`, every entry over `484`.
* `hasRowBudget_bandPoly_velocityLaurentRow_weightedVelocityTrig` (all stored odd fields with
  150 columns with row masses, all components): the rows of the weighted velocity table have
  the band list of the term `(14, k, 4)`.
* `hasRowBudget_bandPoly_coeff_velExprOf_residualLeaves` (all stored odd fields, profiles,
  `lam`, `Δ > 0`, band lists of the leaves, expressions `velExprOf K k`): the budget of the
  entries of the row expression at the exact leaves; `cast_inv_scale_sq` (one number).
* `hasFrequencyBudget_laurentEval` (all rows with a budget on `2T + 1` slots, all `θ`): the
  cosine or the sine series in `θ` of the row has the budget of the row.
* `hasFrequencyBudget_eval_rawResidualTrig`, `hasFrequencyBudget_eval_weightedVelocityTrig`
  (the scope of the two statements about the rows, every `θ`): the functions
  `β ↦ (B.rawResidualTrig A lam k).eval β θ` and `β ↦ (B.weightedVelocityTrig k).eval β θ`
  have the band lists of the rows. This is the form that the radial rule calls.
* `hasFrequencyBudget_eval_weightedVelocityTrig_of_check` (all such fields whose stored row of
  the masses of the series passed its check, all components, every `θ`): the weighted
  velocity table has the band list `seriesCaps nb (D + g) lit (21 + k)` of the stored row.

## Relations

`coeff_velExprOf_residualLeaves` (`ExactRows.lean`); `massRow_eq_velocityLaurentRow`,
`laurentEval_massRow` (`VelocityRowExact.lean`); `laurentEval_coeff_velExprOf_residualLeaves`
(`ExactValues.lean`); `laurentEval` (`Profile/FiniteRank/Odd/RowForms.lean`);
`HasRowBudget.hasFrequencyBudget_laurentCos`, `HasRowBudget.hasFrequencyBudget_laurentSin`
(`FrequencyBudgetBands.lean`); `velocityLaurentRow` (`RowsNear.lean`); `opScalars`, `opScalars_zero`
to `opScalars_four`, `twoCosRow` (`Exact/InverseResidual/OperatorRowsNear.lean`); `velExprOf`,
`len_velExprOf_le` (`Exact/InverseResidual/OperatorVelFamily.lean`); `opLeafLen`
(`OperatorExprs.lean`); `residualLeaves_of_le` (`VectorNear.lean`);
`hasRowBudget_bandPoly_massRow`, `hasRowBudget_bandPoly_residualLeaves` (`LeafBudgets.lean`);
`seriesCaps`, `hasRowBudget_bandPoly_massRow_of_check` (`BandMass.lean`);
`RowExpr.hasRowBudget_coeff`, `RowExpr.bandBudget`, `RowExpr.bandPoly_bandBudget`,
`bandPoly_map_mul`, `bandSingle` (staged, `RowExprBudget.lean`); `HasRowBudget.of_le`,
`HasRowBudget.mul_left`, `hasFrequencyBudget_const`, `isTrigSumLE_const`
(`FrequencyBudget.lean`); `HasFrequencyBudget.hasRowBudget_mul_const`, `hasRowBudget_zero`
(`FrequencyBudgetRows.lean`); `IsTrigSumLE.hasFrequencyBudget_bandPoly`,
`isTrigSumLE_real_cos`, `isTrigSumLE_sin_mul_cos` (`FrequencyBudgetBands.lean`); `bandIndex_mul`
(`BandIndex.lean`). The size chain of `RowsSound.lean` bounds the same entries at one `β` with
`RowExpr.size` in the place of the budget. The moment of a band list, which bounds the
derivatives along `β = arctan (r / 22)`, is `bandMoment` (`RowExprBudget.lean`).

## What stays open

The band lists of the leaves are a hypothesis of the statements about the residual table:
those of the leaves of the field are `leafBands` (`LeafBudgets.lean`) or, from a stored row of
masses, `leafCaps` (`BandMass.lean`); those of the leaves `13` to `22` of the profile are in
`ProfileBudgets.lean` (`profileLeafCaps` from a stored row); `tableLeafBands` puts them
together. The instances for the November data are in
`ExactCert/OddPrograms/TableBudgetRows.lean`. The slots of the Laurent row past
`2 (2K + 301) + 1` are not covered by the statement about the rows; the statements at every
`θ` have no such restriction. The instances call `hasFrequencyBudget_eval_rawResidualTrig`
and `hasFrequencyBudget_eval_weightedVelocityTrig_of_check`; no module uses the two
statements about the rows or the statement about the weighted velocity table in terms of the
masses (`hasFrequencyBudget_eval_weightedVelocityTrig`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows)
open NavierStokes.Nonuniqueness.FiniteRank.OddCoefficients (laurentEval)
open NavierStokes.Nonuniqueness.Exact.InverseResidual (opLeafLen opScalars velExprOf twoCosRow
  len_velExprOf_le opScalars_zero opScalars_one opScalars_two opScalars_three opScalars_four)

variable {M N K Nβ Nθ : ℕ} {B : Eigenpair.CandidateCoefficients M 150}

/-! ### The scalars of the row expressions -/

/-- The band lists of the five scalars of the row expressions at the scale `22`, for the band
width `Δ`: the mass `11` in the band of the degree `2` for `22 sin β cos β`, `22` in the band
of the degree `1` for `22 cos β`, `[1]` for `-1`, `[2]` for `2`, `11` in the band of the
degree `1` for `11 cos β`. Empty past the fifth scalar. -/
def scalarBands (Δ : ℕ) : ℕ → List ℚ
  | 0 => bandSingle (bandIndex Δ 2) 11
  | 1 => bandSingle (bandIndex Δ 1) 22
  | 2 => [1]
  | 3 => [2]
  | 4 => bandSingle (bandIndex Δ 1) 11
  | _ => []

/-- **The scalars of the row expressions, in bands.** For every band width `Δ > 0` and every
index `j`: the scalar `opScalars 22 β j`, as a function of `β`, has the budget
`bandPoly Δ (scalarBands Δ j)`. The scalars from the sixth on are zero. -/
theorem hasFrequencyBudget_opScalars {Δ : ℕ} (hΔ : 0 < Δ) (j : ℕ) :
    HasFrequencyBudget (fun β ↦ opScalars 22 β j) (bandPoly Δ (scalarBands Δ j)) := by
  have hzero : bandIndex Δ 0 = 0 := by
    have h := bandIndex_mul hΔ 0
    rwa [Nat.zero_mul] at h
  have h22 : |(22 : ℝ)| = 22 := abs_of_pos (by norm_num)
  have h11 : |(11 : ℝ)| = 11 := abs_of_pos (by norm_num)
  have h2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
  rcases Nat.lt_or_ge j 5 with hj | hj
  · interval_cases j
    · -- `22 sin β cos β`
      exact ((isTrigSumLE_sin_mul_cos.const_mul 22).hasFrequencyBudget_bandPoly hΔ (a := 11)
        (by rw [h22]; norm_num)).congr fun β ↦ (opScalars_zero 22 β).trans (mul_assoc _ _ _)
    · -- `22 cos β`
      exact ((isTrigSumLE_real_cos.const_mul 22).hasFrequencyBudget_bandPoly hΔ (a := 22)
        (by rw [h22]; norm_num)).congr fun β ↦ opScalars_one 22 β
    · -- the constant `-1`
      have h := (isTrigSumLE_const (-1) 0).hasFrequencyBudget_bandPoly hΔ (a := 1)
        (by rw [abs_neg, abs_one]; norm_num)
      rw [hzero] at h
      exact h.congr fun β ↦ opScalars_two 22 β
    · -- the constant `2`
      have h := (isTrigSumLE_const 2 0).hasFrequencyBudget_bandPoly hΔ (a := 2)
        (by rw [h2]; norm_num)
      rw [hzero] at h
      exact h.congr fun β ↦ opScalars_three 22 β
    · -- `22 cos β / 2`
      exact ((isTrigSumLE_real_cos.const_mul 11).hasFrequencyBudget_bandPoly hΔ (a := 11)
        (by rw [h11]; norm_num)).congr fun β ↦ (opScalars_four 22 β).trans (by ring)
  · -- no scalar from the sixth on
    have h0 : ∀ β : ℝ, opScalars 22 β (j - 5 + 5) = 0 := fun _ ↦ rfl
    have hb : scalarBands Δ (j - 5 + 5) = [] := rfl
    rw [← Nat.sub_add_cancel hj, hb, show bandPoly Δ [] = 0 from rfl]
    exact hasFrequencyBudget_zero.congr h0

/-! ### The leaves that are not series of a field or of the profile -/

/-- **The row of `2 cos θ`, in bands**: the constant row `twoCosRow` on its three slots has
the budget `bandPoly Δ [2]`, for every band width. It is the leaf `23` of the row
expressions. -/
theorem hasRowBudget_bandPoly_twoCosRow (Δ : ℕ) :
    HasRowBudget 3 (fun _ ↦ twoCosRow) (bandPoly Δ [2]) := by
  have hsum : ∑ q ∈ range 3, |twoCosRow q| = 2 := by
    norm_num [sum_range_succ, twoCosRow]
  have hb : bandPoly Δ [(2 : ℚ)] = Polynomial.C (2 : ℝ) := by
    norm_num [bandPoly]
  have h := (hasFrequencyBudget_const (1 : ℝ)).hasRowBudget_mul_const 3 twoCosRow
  rw [hsum, abs_one, ← Polynomial.C_mul, mul_one] at h
  rw [hb]
  exact h.congr fun q _ _ ↦ (one_mul (twoCosRow q)).symm

/-- **The leaves from the 27th on, in bands**: for every stored odd field, every profile,
every `lam`, every number of slots and every band width, a leaf `i ≥ 27` is the zero row and
has the budget of the empty band list. -/
theorem hasRowBudget_bandPoly_residualLeaves_of_le {L : ℕ}
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    (lam : ℝ) (n Δ : ℕ) {i : ℕ} (hi : 27 ≤ i) :
    HasRowBudget n (fun β ↦ residualLeaves B A lam β i) (bandPoly Δ []) := by
  rw [show bandPoly Δ [] = 0 from rfl]
  exact (hasRowBudget_zero n).congr fun q _ β ↦
    congrFun (residualLeaves_of_le B A lam β hi) q

/-- The band lists of the 27 leaves of the residual table from band lists `F` of the leaves of
the field (`i ≤ 12` and `24 ≤ i ≤ 26`) and `P` of the leaves of the profile (`13 ≤ i ≤ 22`):
`F i`, `P i`, the list `[2]` of the row of `2 cos θ` for `i = 23`, and the empty list from the
27th leaf on. -/
def tableLeafBands (F P : ℕ → List ℚ) (i : ℕ) : List ℚ :=
  cond (Nat.ble i 12) (F i)
    (cond (Nat.ble i 22) (P i) (cond (Nat.beq i 23) [2] (cond (Nat.ble i 26) (F i) [])))

/-- **The 27 leaves of the residual table, in bands, from the leaves of the field and of the
profile.** For a stored odd field `B` with 150 columns, a profile `A`, a number `lam` and a
band width `Δ`: if every leaf `i ≤ 12` or `24 ≤ i ≤ 26` of the field has the budget
`bandPoly Δ (F i)` on its 601 slots and every leaf `13 ≤ i ≤ 22` of the profile the budget
`bandPoly Δ (P i)` on its `4K + 1` slots, then every exact leaf `i` has the budget
`bandPoly Δ (tableLeafBands F P i)` on its `opLeafLen 150 K i` slots. This is the hypothesis
on the leaves of the statements about the table. -/
theorem hasRowBudget_bandPoly_residualLeaves_tableLeafBands
    (A : SpectralProfile.CandidateCoefficients N K) (lam : ℝ) (Δ : ℕ) {F P : ℕ → List ℚ}
    (hF : ∀ i, i ≤ 12 ∨ 24 ≤ i ∧ i ≤ 26 →
      HasRowBudget 601 (fun β ↦ residualLeaves B A lam β i) (bandPoly Δ (F i)))
    (hP : ∀ i, 13 ≤ i → i ≤ 22 →
      HasRowBudget (4 * K + 1) (fun β ↦ residualLeaves B A lam β i) (bandPoly Δ (P i)))
    (i : ℕ) :
    HasRowBudget (opLeafLen 150 K i) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (tableLeafBands F P i)) := by
  rcases Nat.lt_or_ge i 27 with hi | hi
  · interval_cases i
    all_goals first
      | exact hF _ (by omega)
      | exact hP _ (by omega) (by omega)
      | exact hasRowBudget_bandPoly_twoCosRow Δ
  · -- no leaf from the 27th on
    have hble : ∀ n, n < i → Nat.ble i n = false := fun n hn ↦
      Bool.eq_false_iff.mpr fun h ↦ absurd (Nat.le_of_ble_eq_true h) (Nat.not_le_of_lt hn)
    have hbeq : Nat.beq i 23 = false :=
      Bool.eq_false_iff.mpr fun h ↦ absurd (Nat.eq_of_beq_eq_true h) (by omega)
    have e : tableLeafBands F P i = [] := by
      rw [tableLeafBands, hble 12 (by omega), hble 22 (by omega), hbeq, hble 26 (by omega)]
      rfl
    rw [e]
    exact hasRowBudget_bandPoly_residualLeaves_of_le B A lam _ Δ hi

/-! ### The rows of the residual table -/

/-- **The entries of the row expression at the exact leaves, in bands.** For every stored odd
field `B`, profile `A`, number `lam`, band width `Δ > 0` and index `k`: if every exact leaf
`i` has the budget `bandPoly Δ (LB i)` on its `opLeafLen L K i` slots, then the row of the
entries of `velExprOf K k` at the exact leaves and at the scalars `opScalars 22 β`, as
functions of `β`, has the budget
`bandPoly Δ (RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k))` on `2 (2L + 2K + 1) + 1`
slots. The entries past the length of the expression are zero. -/
theorem hasRowBudget_bandPoly_coeff_velExprOf_residualLeaves {L : ℕ}
    (B : Eigenpair.CandidateCoefficients M L) (A : SpectralProfile.CandidateCoefficients N K)
    (lam : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LB : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen L K i) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (LB i))) (k : ℕ) :
    HasRowBudget (2 * (2 * L + 2 * K + 1) + 1)
      (fun β ↦ RowExpr.coeff (opLeafLen L K) (residualLeaves B A lam β) (opScalars 22 β)
        (velExprOf K k))
      (bandPoly Δ (RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k))) := by
  have hrow := RowExpr.hasRowBudget_coeff (c := fun i β ↦ residualLeaves B A lam β i)
    (z := fun j β ↦ opScalars 22 β j) hleaf (fun j ↦ hasFrequencyBudget_opScalars hΔ j)
    (velExprOf K k)
  rw [← RowExpr.bandPoly_bandBudget Δ LB (scalarBands Δ) (velExprOf K k)] at hrow
  exact hrow.of_le (len_velExprOf_le L K k) fun q hq _ β ↦ RowExpr.coeff_eq_zero _ _ _ _ hq

/-- The rational number `1 / 484`, as a real number, is the absolute value of the real number
`1 / 484 = 1 / 22²`, the factor between the entries of a row expression and the table. -/
theorem cast_inv_scale_sq : ((1 / 484 : ℚ) : ℝ) = |(1 / 484 : ℝ)| := by
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 484)]
  norm_num

/-- **The rows of the residual table of a stored odd field, in bands.** For a stored odd field
`B` of the scale `22` with 150 columns, a profile `A`, a number `lam`, degrees
`Nβ ≥ 2N + 2M + 7` and `Nθ ≥ 2K + 301` of the table and a band width `Δ > 0`: if every exact
leaf `i` has the budget `bandPoly Δ (LB i)` on its `opLeafLen 150 K i` slots, then for every
component `k` the row at `β` of the Laurent rows on the window `2K + 301` of the table
`B.rawResidualTrig A lam k`, as functions of `β`, has the budget of the band list
`RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k)` with every entry divided by `484`, on
its `2 (2K + 301) + 1` slots. The entries of the row expression at the exact leaves are `22²`
times the Laurent row. -/
theorem hasRowBudget_bandPoly_velocityLaurentRow_rawResidualTrig (hscale : B.scale = 22)
    (A : SpectralProfile.CandidateCoefficients N K) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * 150 + 1 ≤ Nθ) (lam : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LB : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (LB i))) (k : Fin 3) :
    HasRowBudget (2 * (2 * 150 + 2 * K + 1) + 1)
      (fun β ↦ velocityLaurentRow
        (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) β (2 * 150 + 2 * K + 1) k)
      (bandPoly Δ
        ((RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k)).map fun x ↦
          1 / 484 * x)) := by
  -- the Laurent row is the row of the entries of the expression over `484`
  have hval : ∀ q < 2 * (2 * 150 + 2 * K + 1) + 1, ∀ β : ℝ,
      velocityLaurentRow (fun k ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ)) β
          (2 * 150 + 2 * K + 1) k q =
        1 / 484 * RowExpr.coeff (opLeafLen 150 K) (residualLeaves B A lam β)
          (opScalars 22 β) (velExprOf K k) q := fun q hq β ↦ by
    have h := coeff_velExprOf_residualLeaves B A h₁ h₂ lam β k hq
    rw [hscale] at h
    rw [h]
    ring
  rw [bandPoly_map_mul, cast_inv_scale_sq]
  exact ((hasRowBudget_bandPoly_coeff_velExprOf_residualLeaves B A lam hΔ hleaf k).mul_left
    (hasFrequencyBudget_const (1 / 484))).congr fun q hq β ↦ hval q hq β

/-! ### The rows of the weighted velocity table -/

variable {D w d dp : ℕ} {rad sw pr : ℕ → ℕ} {ρ : ℕ → Fin 150 → ℝ} {g : ℕ}
  {P : ℕ → ℕ → Prop} {mass : ℕ → ℕ → ℕ → ℕ} {lam : ℝ} {Λ : ℚ} {Δ nb : ℕ}

/-- **The rows of the weighted velocity table of a stored odd field, in bands.** Under the
hypotheses of `hasRowBudget_bandPoly_massRow` on the field, the masses, the column norms and
the bands: for every component `k`, the row at `β` of the Laurent rows on the window `300` of
the table `B.weightedVelocityTrig k`, as functions of `β`, has the budget of the band list of
the term `(14, k, 4)` on the family `0`, `3` or `6`, on its 601 slots. The rows are the rows
`massRow B k β`. -/
theorem hasRowBudget_bandPoly_velocityLaurentRow_weightedVelocityTrig
    (hB : FieldRows B D w d rad sw) (hP : PressureRows B D w dp pr)
    (hm : RowMasses w M rad sw pr ρ g P mass) (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) (k : Fin 3) :
    HasRowBudget 601
      (fun β ↦ velocityLaurentRow (fun k ↦ B.weightedVelocityTrig k) β (2 * 150) k)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(14, (k : ℕ), 4)] (List.getD [0, 3, 6] k 0))) :=
  (hasRowBudget_bandPoly_massRow hB hP hm hpairs hρ hΛ hΔ hnb k.isLt).congr fun _ hq β ↦
    (massRow_eq_velocityLaurentRow B β k hq).symm

/-! ### The tables at every angle `θ` -/

/-- **The series in `θ` of a row with a budget.** If the row `φ` of `2T + 1` functions of `β`
has the budget `S`, then for every `θ` its cosine series (`b = true`) or its sine series
(`b = false`) on the window `T`, the function `β ↦ laurentEval b T (φ β) θ`, has the budget
`S`. For all rows, windows, budgets and angles. -/
theorem hasFrequencyBudget_laurentEval {φ : ℝ → ℕ → ℝ} {S : Polynomial ℝ} {T : ℕ}
    (h : HasRowBudget (2 * T + 1) φ S) (b : Bool) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ laurentEval b T (φ β) θ) S := by
  cases b
  · exact h.hasFrequencyBudget_laurentSin θ
  · exact h.hasFrequencyBudget_laurentCos θ

/-- **The residual table of a stored odd field at every `θ`, in bands.** Under the hypotheses
of `hasRowBudget_bandPoly_velocityLaurentRow_rawResidualTrig` (a field of the scale `22` with
150 columns, a profile, `lam`, the degrees of the table, `Δ > 0`, band lists `LB i` of the 27
exact leaves): for every component `k` and every `θ`, the function
`β ↦ (B.rawResidualTrig A lam k).eval β θ` has the budget of the band list
`RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k)` with every entry divided by `484`. The
value of the table is `1 / 22²` times the series in `θ` of the entries of the row expression
(`laurentEval_coeff_velExprOf_residualLeaves`), whose weights are at most `1`. -/
theorem hasFrequencyBudget_eval_rawResidualTrig (hscale : B.scale = 22)
    (A : SpectralProfile.CandidateCoefficients N K) (h₁ : 2 * N + 1 + (2 * M + 3) + 3 ≤ Nβ)
    (h₂ : 2 * K + 2 * 150 + 1 ≤ Nθ) (lam : ℝ) {Δ : ℕ} (hΔ : 0 < Δ) {LB : ℕ → List ℚ}
    (hleaf : ∀ i, HasRowBudget (opLeafLen 150 K i) (fun β ↦ residualLeaves B A lam β i)
      (bandPoly Δ (LB i))) (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget
      (fun β ↦ (B.rawResidualTrig A lam k : TrigPoly2 Nβ Nθ ℝ).eval β θ)
      (bandPoly Δ
        ((RowExpr.bandBudget LB (scalarBands Δ) (velExprOf K k)).map fun x ↦
          1 / 484 * x)) := by
  have hser := hasFrequencyBudget_laurentEval
    (hasRowBudget_bandPoly_coeff_velExprOf_residualLeaves B A lam hΔ hleaf k)
    (decide (k = 0)) θ
  rw [bandPoly_map_mul, cast_inv_scale_sq]
  refine (hser.const_mul (1 / 484)).congr fun β ↦ ?_
  have h := laurentEval_coeff_velExprOf_residualLeaves B A lam h₁ h₂ k β θ
  rw [hscale] at h
  rw [h]
  ring

/-- **The weighted velocity table of a stored odd field at every `θ`, in bands.** Under the
hypotheses of `hasRowBudget_bandPoly_massRow` on the field, the masses, the column norms and
the bands: for every component `k` and every `θ`, the function
`β ↦ (B.weightedVelocityTrig k).eval β θ` has the budget of the band list of the term
`(14, k, 4)` on the family `0`, `3` or `6`. The value of the table is the series in `θ` of the
row `massRow B k β` (`laurentEval_massRow`), whose weights are at most `1`. -/
theorem hasFrequencyBudget_eval_weightedVelocityTrig (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    (hΛ : |lam| ≤ Λ) (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb) (k : Fin 3)
    (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (B.weightedVelocityTrig k).eval β θ)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(14, (k : ℕ), 4)] (List.getD [0, 3, 6] k 0))) := by
  have hrow : HasRowBudget (2 * (2 * 150) + 1) (fun β ↦ massRow B k β)
      (bandPoly Δ
        (termListBands Δ nb M D g Λ mass [(14, (k : ℕ), 4)] (List.getD [0, 3, 6] k 0))) :=
    hasRowBudget_bandPoly_massRow hB hP hm hpairs hρ hΛ hΔ hnb k.isLt
  exact (hasFrequencyBudget_laurentEval hrow (decide (k = 0)) θ).congr fun β ↦
    (laurentEval_massRow B k β θ).symm

/-- **The weighted velocity table of a stored odd field at every `θ`, from the stored row of
masses.** Under the hypotheses of `hasRowBudget_bandPoly_massRow_of_check` on the field, the
masses, the column norms and the stored row `lit` of the masses of the series: for every
component `k` and every `θ`, the function `β ↦ (B.weightedVelocityTrig k).eval β θ` has the
budget `bandPoly Δ (seriesCaps nb (D + g) lit (21 + k))`, the band list of the series `21 + k`
of the stored row. No number `λ` enters. -/
theorem hasFrequencyBudget_eval_weightedVelocityTrig_of_check (hB : FieldRows B D w d rad sw)
    (hP : PressureRows B D w dp pr) (hm : RowMasses w M rad sw pr ρ g P mass)
    (hpairs : ∀ c f, (c, f) ∈ massPairs → P c f)
    (hρ : ∀ f < 13, ∀ l, ∑ q ∈ Finset.range 601, |familyLaurent 150 f l q| ≤ ρ f l)
    {lit : ℕ} (hΔ : 0 < Δ) (hnb : bandIndex Δ (2 * M + 6) < nb)
    (hcheck : seriesMassCheck Δ nb M mass lit = true) (k : Fin 3) (θ : ℝ) :
    HasFrequencyBudget (fun β ↦ (B.weightedVelocityTrig k).eval β θ)
      (bandPoly Δ (seriesCaps nb (D + g) lit (21 + (k : ℕ)))) := by
  have hrow : HasRowBudget (2 * (2 * 150) + 1) (fun β ↦ massRow B k β)
      (bandPoly Δ (seriesCaps nb (D + g) lit (21 + (k : ℕ)))) :=
    hasRowBudget_bandPoly_massRow_of_check hB hP hm hpairs hρ hΔ hnb hcheck k.isLt
  exact (hasFrequencyBudget_laurentEval hrow (decide (k = 0)) θ).congr fun β ↦
    (laurentEval_massRow B k β θ).symm

end NavierStokes.Nonuniqueness.Exact.OddPrograms
