/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageRows
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageExact
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageSizes
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSums
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first stages of the row program of a stored odd field against the exact stages

## Motivation

The row program of the residual `L_Ū Φ - λ Φ - ∇p` of the stored odd fields of Hou, Wang and
Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) forms at a node seventeen first stages of the
fields. The vectors of scalars and the leaves ask two numbers of each stage and field: the sum
over the 150 columns of the distances of its entries, on their grid, from the exact stage, and
the sum of the sizes of the exact stage. What are the exact stages, and what are the two
numbers, in terms of weighted sums of the data rows?

## The idea

A first stage of exact data against numbers that stand for a family of modes (`ModesNear`) is,
entry by entry, within the weighted sum of the column times `2⁻⁶²`, plus half a unit of its
grid, of the exact sum of the data against the family; the exact sum is at most the weighted
sum of the column. Summed over the columns this is one record `ColsNear`
(`colsNear_stageEntry`), for all data rows and all families.

For a stored odd field the exact sums are known (`StageExact.lean`): the radial rows against
the merged family give the radial first-stage value, against the family `polarMode` of the
polar stage `-4 μ_l` times the polar one, the swirl and the pressure rows their column sums.
The merged family and the stencils of two families with words and weights have words and
weights again, so the three sources and the pressure have their records from the records of
the two mode families of a transform.

The stage `13` is `22` times a stage of the pressure (`ColsNear.constMul`). The stage `12` and
the three stages of the eigenvalue term are a stage times an integer constant on the grid
`2⁻⁶²`, rounded by `62` bits (`ColsNear.roundMul`): the constant is `22 cos β` from the word of
the cosine, or `22² λ sin β` from the number `λ` on its grid and the word of the sine
(`RowKernel.abs_eigenConst_sub_le`).

## Main results

* `InverseResidual.ColsNear.congr`, `constMul`, `roundMul` (scope: all vectors, all grids): the
  record of equal vectors, of an integer multiple, and of a rounded multiple by a constant on
  the grid `2⁻⁶²`.
* `InverseResidual.colsNear_stageEntry` (all widths, all data rows, all families with words and
  weights): the record of a first stage of exact data.
* `stageKind`, `sourceStage`, `stageRealsOf`, `stageReals`, `stageErr`, `stageSize`
  (definitions, all stored odd fields, all `λ`, all `β`): the exact seventeen stages and their
  two numbers.
* `modesNear_polarMode` (all `M`, all pairs of families with words and weights on `M + 1`
  rows whose numbers are at most twice the bias): the family of the polar stage with the
  numbers `polarCoef` at the bias `polarBias` and the weights `polarStageWeight`
  (`StageWeights.lean`).
* `RowKernel.colsNear_stageFromEntry_zero`, `_one`, `_two`, `colsNear_pressFromEntry` (all
  records with 150 columns, all fields with `FieldRows`, `PressureRows`, all families with
  words and weights): the records of the stages of the three sources and of the pressure;
  `RowKernel.colsNear_sourceStage`: the three sources at the mode families of a transform,
  against `sourceStage`.
* `RowKernel.abs_eigenConst_sub_le` (all records with `1 ≤ gl`, all node words): the node
  constant of the eigenvalue term near `22² λ sin β`.
* `RowKernel.stageRowFrom_colsNear` (all records, all columns `idx`, all records of the
  sources and of the pressure): the seventeen records from those of the sources.

## Relations

`ColsNear`, `ColsNear.neg`, `ColsNear.mono`, `sum_fin_le_of_le_add`, `sum_abs_const_mul_le`
(`Exact/InverseResidual/OperatorVecSums.lean`); `abs_round_mul_sub_le`, `abs_word_div_sub_le`,
`abs_mul_cosWord_sub_le`, `abs_zShift_div_sub_le_of_abs_sub_le`
(`Exact/InverseResidual/OperatorLeafNear.lean`); `abs_stageEntry_one_div_sub_sum_fin_le`
(`OperatorStageSound.lean`); `slotWeightSum`, `sum_abs_sub_le_of_stage`
(`OperatorStageEntries.lean`); `abs_sum_fin_mul_le_of_slots`, `sum_abs_le_of_weighted`
(`OperatorStageSizes.lean`); `ModesNear` (`OperatorStageModes.lean`); `modesNear_mergedMode`,
`modesNear_stencilMode`, `mul_lower_le_add_pad` (`StageModes.lean`); the exact sums of
`StageExact.lean`; the entries of `StageRows.lean`. `ColsNear.cosMul` is the case of
`ColsNear.roundMul` for the word of `cos β` (an `example` derives it). The records
`OperatorKernel.DataNear.sum_abs_radEntry_sub_le` and `abs_radRow_le` of the even program are
`colsNear_stageEntry` for its rows, stated as two inequalities. The records are the hypothesis
`h` of `OperatorKernel.vecRow_colsNear` (`OperatorVecSpec.lean`) with `st = stageRowFrom`.
`StageFits.lean` puts the caps of checks in the place of the weighted sums and has the seventeen
records of a field against `stageReals` (`RowKernel.stageRowFrom_colsNear_of_checks`).

## What stays open

The words and weights of the ten mode families at a node (`ModesNear`) are hypotheses here:
their distances are `abs_evenMode_sub_betaCoefSinE_le` and its nine companions
(`StageModes.lean`), and the records are `modesNear_betaCoefSinE` to `modesNear_betaCoefDCO`
(`NodeRecords.lean`). The stages `17` to `22` of the profile are those of the even program.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Determinant (NodeWords)

namespace ColsNear

variable {L m : ℕ}

/-- **Equal vectors have the same record.** If `y l = x l` and `Y l = X l` at every column,
the record of `x` against `X` is a record of `y` against `Y`. -/
theorem congr {x y : Fin L → ℤ} {X Y : Fin L → ℝ} {E Ξ : ℝ} (h : ColsNear m x X E Ξ)
    (hx : ∀ l, y l = x l) (hY : ∀ l, Y l = X l) : ColsNear m y Y E Ξ := by
  rw [funext hx, funext hY]
  exact h

/-- **An integer multiple of a vector.** For an integer `k` of real value `w ≥ 0`: the
integers `k x_l` against `w X_l` have the numbers `w E` and `w Ξ`. -/
theorem constMul {x : Fin L → ℤ} {X : Fin L → ℝ} {E Ξ : ℝ} (h : ColsNear m x X E Ξ) {k : ℤ}
    {w : ℝ} (hk : (k : ℝ) = w) (hw : 0 ≤ w) :
    ColsNear m (fun l ↦ k * x l) (fun l ↦ w * X l) (w * E) (w * Ξ) where
  near := by
    have e : ∀ l, |((k * x l : ℤ) : ℝ) / 2 ^ m - w * X l| =
        w * |(x l : ℝ) / 2 ^ m - X l| := fun l ↦ by
      rw [Int.cast_mul, hk, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg hw]
    rw [sum_congr rfl fun l _ ↦ e l, ← mul_sum]
    exact mul_le_mul_of_nonneg_left h.near hw
  size := by
    have h1 := sum_abs_const_mul_le (c := w) h.size
    rw [abs_of_nonneg hw] at h1
    exact h1

/-- **A vector times a constant, rounded by `62` bits.** For an integer `C` over `2^62` within
`δ` of a constant `c` of size at most `γ`: the integers `C x_l`, rounded from `2^62` to `1`,
against `c X_l` have the numbers `δ (Ξ + E) + γ E + L 2^-(m+1)` and `γ Ξ`. The distance is the
sum over the columns of the bound of one entry (`abs_round_mul_sub_le`). -/
theorem roundMul {x : Fin L → ℤ} {X : Fin L → ℝ} {E Ξ : ℝ} (h : ColsNear m x X E Ξ) {C : ℤ}
    {c δ γ : ℝ} (hC : |(C : ℝ) / 2 ^ 62 - c| ≤ δ) (hγ : |c| ≤ γ) :
    ColsNear m (fun l ↦ (C * x l + 2 ^ (62 - 1)) / 2 ^ 62) (fun l ↦ c * X l)
      (δ * (Ξ + E) + γ * E + L * (1 / 2 ^ (m + 1))) (γ * Ξ) where
  near := by
    have hδ : 0 ≤ δ := (abs_nonneg _).trans hC
    have hγ0 : 0 ≤ γ := (abs_nonneg _).trans hγ
    refine sum_fin_le_of_le_add (fun l ↦ abs_round_mul_sub_le (u := 62) (m := m) (r := 62)
      (p := m) (by norm_num) rfl hC hγ le_rfl le_rfl) ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib]
    exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add h.size h.near) hδ)
      (mul_le_mul_of_nonneg_left h.near hγ0)
  size := by
    have hΞ : 0 ≤ Ξ := (sum_nonneg fun l _ ↦ abs_nonneg (X l)).trans h.size
    exact (sum_abs_const_mul_le (c := c) h.size).trans (mul_le_mul_of_nonneg_right hγ hΞ)

/-- `ColsNear.cosMul` is the case of `roundMul` for the word of `cos β`: the constant is
within `1 / 2^62` of `cos β`, which is at most `1`. -/
example (K : OperatorKernel) {a : ℕ} {β : ℝ}
    (h : NodeWords (K.sinB a) (K.cosB a) (Real.sin β) (Real.cos β)) {X : Fin L → ℝ}
    {x : Fin L → ℤ} {E Ξ : ℝ} (hx : ColsNear m x X E Ξ) :
    ColsNear m (fun l ↦ (K.cosB a * x l + 2 ^ (62 - 1)) / 2 ^ 62) (fun l ↦ Real.cos β * X l)
      ((Ξ + E) / 2 ^ 62 + E + L * (1 / 2 ^ (m + 1))) Ξ :=
  (hx.roundMul (abs_word_div_sub_le h.cos) h.hc).mono (le_of_eq (by ring))
    (le_of_eq (one_mul Ξ))

end ColsNear

/-- **The record of a first stage of exact data.** For data rows on the grid `2^-g`, numbers
`coef` at the bias `α` that stand for a family `φ` with natural weights `W` on the rows
(`ModesNear`), a shift `r ≥ 1` and the grid `2^-e` with `r + e = g + 62`: the entries of the
stage at the slots `idx l`, `l < L`, against the exact sums `∑_k (D_(k, idx l) / 2^g) φ_k(β)`
have the summed distance `S / 2^(g+62) + L / 2^(e+1)` and the summed size `S / 2^g`, with `S`
the weighted sum `slotWeightSum` of the block. For all widths, data rows and slot maps. -/
theorem colsNear_stageEntry {w rows α r g e L : ℕ} {coef data : ℕ → ℕ} (idx : ℕ → ℕ)
    (hr : 1 ≤ r) (he : r + e = g + 62) {φ : ℕ → ℝ → ℝ} {β : ℝ} {W : ℕ → ℕ}
    (hφ : ModesNear rows φ β coef α W) :
    ColsNear e (fun l : Fin L ↦ stageEntry 1 w rows α r coef data (idx l))
      (fun l ↦ ∑ k : Fin rows, (signedSlot w (idx l) (data k) : ℝ) / 2 ^ g * φ k β)
      (slotWeightSum w rows L idx data (fun k ↦ (W k : ℝ)) / 2 ^ (g + 62) +
        L / 2 ^ (e + 1))
      (slotWeightSum w rows L idx data (fun k ↦ (W k : ℝ)) / 2 ^ g) where
  near := sum_abs_sub_le_of_stage (idx := idx) fun l ↦
    abs_stageEntry_one_div_sub_sum_fin_le (w := w) (data := data) (idx l) hr he
      (fun k ↦ (signedSlot w (idx l) (data k) : ℝ) / 2 ^ g) (fun _ ↦ rfl) φ β hφ.near
  size := sum_abs_le_of_weighted (idx := idx) fun l ↦
    abs_sum_fin_mul_le_of_slots (w := w) (g := g) (data := data) (idx l)
      (fun k ↦ (signedSlot w (idx l) (data k) : ℝ) / 2 ^ g) (fun _ ↦ rfl) φ β hφ.size

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients angularEigenvalue)
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)

/-! ### The exact stages and their two numbers -/

/-- The transform of the index `t` of the program: `0` the value, `1` and `2` the first and
the second derivative in `β`, `3` the quotient by `sin β`, every other index the quotient by
`cos β` (the program has `4`). -/
def stageKind : ℕ → StageKind
  | 0 => .value
  | 1 => .deriv
  | 2 => .deriv2
  | 3 => .divSin
  | _ => .divCos

/-- The exact first stage of the source `c` of a stored odd field under the transform `t`, as
the program scales it: `4 μ_l` times the polar first-stage value for `c = 1`, with
`μ_l = (2l+1)(2l+2)`, the first-stage value `stageValue B c t` otherwise. -/
def sourceStage {M L : ℕ} (B : CandidateCoefficients M L) (c : ℕ) (t : StageKind) (β : ℝ)
    (l : Fin L) : ℝ :=
  match c with
  | 1 => 4 * angularEigenvalue l * stageValue B 1 t l β
  | _ => stageValue B c t l β

/-- **The exact seventeen first stages** from the exact stages `F c t` of the three sources
under the five transforms and `P t` of the pressure, in the order of
`RowKernel.stageRowFrom`: the sources for `t < 4`, `22 cos β P 1`, `22 P 0`, and `κ F c 4` for
the number `κ` of the eigenvalue term. Zero past the 17th. -/
def stageRealsOf {L : ℕ} (cosβ κ : ℝ) (F : ℕ → ℕ → Fin L → ℝ) (P : ℕ → Fin L → ℝ) (s : ℕ) :
    Fin L → ℝ :=
  match s with
  | 0 => F 0 0
  | 1 => F 1 0
  | 2 => F 2 0
  | 3 => F 0 1
  | 4 => F 1 1
  | 5 => F 2 1
  | 6 => F 0 2
  | 7 => F 1 2
  | 8 => F 2 2
  | 9 => F 0 3
  | 10 => F 1 3
  | 11 => F 2 3
  | 12 => fun l ↦ 22 * cosβ * P 1 l
  | 13 => fun l ↦ 22 * P 0 l
  | 14 => fun l ↦ κ * F 0 4 l
  | 15 => fun l ↦ κ * F 1 4 l
  | 16 => fun l ↦ κ * F 2 4 l
  | _ => fun _ ↦ 0

/-- **The exact seventeen first stages of a stored odd field** for the number `lam` at `β`.
`s = 3 t + c`, `t < 4`: the first-stage value of the source `c` under the transform `t`
(value, two derivatives, quotient by `sin β`), times `4 μ_l` for the polar source. `12`:
`22 cos β` times the derivative of the pressure column sum. `13`: `22` times the pressure
column sum. `14 + c`: `22² lam sin β` times the quotient by `cos β` of the source `c`, times
`4 μ_l` for the polar source. Zero past the 17th. -/
def stageReals {M L : ℕ} (B : CandidateCoefficients M L) (lam β : ℝ) : ℕ → Fin L → ℝ :=
  stageRealsOf (Real.cos β) (484 * lam * Real.sin β)
    (fun c t ↦ sourceStage B c (stageKind t) β)
    fun t l ↦ columnSum B.pressure (laterMode (stageKind t)) l β

/-- **The summed distance of the stage `s`** on the grid `2^-m` over `L` columns, from the
summed distances `EF c t`, `EP t` and sizes `ΞF c t`, `ΞP t` of the stages of the sources and
of the pressure, the distance `δ` and the size `γ` of the node constant of the eigenvalue
term: the number of the rule of the stage (`ColsNear.roundMul` with the constant `22 cos β`
for `12`, `ColsNear.constMul` for `13`, `ColsNear.roundMul` for `14, 15, 16`). -/
def stageErr (m L : ℕ) (δ γ : ℝ) (EF ΞF : ℕ → ℕ → ℝ) (EP ΞP : ℕ → ℝ) (s : ℕ) : ℝ :=
  match s with
  | 0 => EF 0 0
  | 1 => EF 1 0
  | 2 => EF 2 0
  | 3 => EF 0 1
  | 4 => EF 1 1
  | 5 => EF 2 1
  | 6 => EF 0 2
  | 7 => EF 1 2
  | 8 => EF 2 2
  | 9 => EF 0 3
  | 10 => EF 1 3
  | 11 => EF 2 3
  | 12 => 22 / 2 ^ 62 * (ΞP 1 + EP 1) + 22 * EP 1 + L * (1 / 2 ^ (m + 1))
  | 13 => 22 * EP 0
  | 14 => δ * (ΞF 0 4 + EF 0 4) + γ * EF 0 4 + L * (1 / 2 ^ (m + 1))
  | 15 => δ * (ΞF 1 4 + EF 1 4) + γ * EF 1 4 + L * (1 / 2 ^ (m + 1))
  | 16 => δ * (ΞF 2 4 + EF 2 4) + γ * EF 2 4 + L * (1 / 2 ^ (m + 1))
  | _ => 0

/-- **The summed size of the exact stage `s`** from the summed sizes `ΞF c t`, `ΞP t` of the
exact stages of the sources and of the pressure and the size `γ` of the number of the
eigenvalue term. -/
def stageSize (γ : ℝ) (ΞF : ℕ → ℕ → ℝ) (ΞP : ℕ → ℝ) (s : ℕ) : ℝ :=
  match s with
  | 0 => ΞF 0 0
  | 1 => ΞF 1 0
  | 2 => ΞF 2 0
  | 3 => ΞF 0 1
  | 4 => ΞF 1 1
  | 5 => ΞF 2 1
  | 6 => ΞF 0 2
  | 7 => ΞF 1 2
  | 8 => ΞF 2 2
  | 9 => ΞF 0 3
  | 10 => ΞF 1 3
  | 11 => ΞF 2 3
  | 12 => 22 * ΞP 1
  | 13 => 22 * ΞP 0
  | 14 => γ * ΞF 0 4
  | 15 => γ * ΞF 1 4
  | 16 => γ * ΞF 2 4
  | _ => 0

/-! ### The family of the polar stage, with its numbers and weights -/

/-- **The family of the polar stage has the numbers of the program.** If the families `κE`,
`κO` have the numbers `cE`, `cO` at the bias `betaBiasE M` and the natural weights `WE`, `WO`
on `M + 1` rows (`ModesNear`), and the numbers of the rows `m < M` are at most twice the bias,
then `polarMode M κE κO` has the numbers `polarCoef M cE cO` at the bias `polarBias M` and the
weights `polarStageWeight M WE WO` on `2M` rows. For all `M` and all pairs of families. -/
theorem modesNear_polarMode {M : ℕ} {κE κO : ℕ → ℝ → ℝ} {β : ℝ} {cE cO WE WO : ℕ → ℕ}
    (hE : ModesNear (M + 1) κE β cE (betaBiasE M) WE)
    (hO : ModesNear (M + 1) κO β cO (betaBiasE M) WO)
    (hcE : ∀ m < M, cE m ≤ 2 * betaBiasE M) (hcO : ∀ m < M, cO m ≤ 2 * betaBiasE M) :
    ModesNear (2 * M) (polarMode M κE κO) β (polarCoef M cE cO) (polarBias M)
      (polarStageWeight M WE WO) := by
  have hbias : 8 * betaBiasE M + polarPad M = polarBias M := by
    change 8 * betaBiasE M + 2 * betaBiasE M * (2 * M + 1) = (4 * M + 10) * betaBiasE M
    ring
  have hpE : ∀ i < M, (2 * i + 1) * (if i = 0 then betaBiasE M else cE (i - 1)) ≤
      6 * cE i + (2 * i + 3) * cE (i + 1) + polarPad M := fun i hi ↦
    mul_lower_le_add_pad (w₀ := 6) (wp := fun i ↦ 2 * i + 3) (wm := fun i ↦ 2 * i + 1)
      (c := cE) (α := betaBiasE M) (K := 2 * M + 1) (fun _ ↦ hcE (i - 1) (by omega))
      (by omega)
  have hpO : ∀ i < M, 2 * i * (if i = 0 then betaBiasE M else cO (i - 1)) ≤
      6 * cO i + (2 * i + 2) * cO (i + 1) + polarPad M := fun i hi ↦
    mul_lower_le_add_pad (w₀ := 6) (wp := fun i ↦ 2 * i + 2) (wm := fun i ↦ 2 * i)
      (c := cO) (α := betaBiasE M) (K := 2 * M + 1) (fun _ ↦ hcO (i - 1) (by omega))
      (by omega)
  have h := modesNear_mergedMode
    (modesNear_stencilMode hE (w₀ := 6) (b := 8) (pad := polarPad M)
      (wp := fun i ↦ 2 * i + 3) (wm := fun i ↦ 2 * i + 1) (fun i _ ↦ by omega) hpE)
    (modesNear_stencilMode hO (w₀ := 6) (b := 8) (pad := polarPad M)
      (wp := fun i ↦ 2 * i + 2) (wm := fun i ↦ 2 * i) (fun i _ ↦ by omega) hpO)
  rw [hbias] at h
  exact h

namespace RowKernel

variable (K : RowKernel)

/-! ### The weighted sums of the data of a field -/

/-- The weighted sum of the absolute values of the 150 slots of the data rows of the source
`c` of the field `j`, with the natural weight `W k` of the term `k`. -/
def dataWeightSum (j c : ℕ) (W : ℕ → ℕ) : ℝ :=
  slotWeightSum K.base.w (stageCount K.base.M c) 150 (fun l ↦ l)
    (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) fun k ↦ (W k : ℝ)

/-- The weighted sum of the absolute values of the 150 slots of the pressure rows of the field
`j`, with the natural weight `W m` of the row `m`. -/
def pressWeightSum (j : ℕ) (W : ℕ → ℕ) : ℝ :=
  slotWeightSum K.base.w K.base.M 150 (fun l ↦ l) (K.pr j) fun k ↦ (W k : ℝ)

/-- The natural weights of the terms of the stage of the source `c` from the weights `WE`,
`WO` of the two families: merged for the radial source, the stencils for the polar source,
`WE` for the swirl. -/
def sourceWeight (c : ℕ) (WE WO : ℕ → ℕ) : ℕ → ℕ :=
  match c with
  | 0 => mergedCoef K.base.M WE WO
  | 1 => polarStageWeight K.base.M WE WO
  | _ => WE

/-! ### The stages of the three sources and of the pressure -/

/-- **The record of the stage of a source of the field `j`** against the exact sum of its data
rows, for a record with 150 columns, numbers `coef` at the bias `off` that stand for a family
`φ` with weights `W` on the terms of the source, `1 ≤ K.base.r` and the grid `2^-e` with
`K.base.r + e = g + 62`: `colsNear_stageEntry` at the slots `L j + l` of `K.stageOf`. -/
theorem colsNear_stageOfEntry {c off : ℕ} {coef : ℕ → ℕ} (hL : K.base.L = 150) (j : ℕ)
    {g e : ℕ} (hr : 1 ≤ K.base.r) (he : K.base.r + e = g + 62) {φ : ℕ → ℝ → ℝ} {β : ℝ}
    {W : ℕ → ℕ} (hφ : ModesNear (stageCount K.base.M c) φ β coef off W) :
    ColsNear e (fun l : Fin 150 ↦ K.stageOfEntry c off coef (K.base.L * j + l))
      (fun l ↦ ∑ k : Fin (stageCount K.base.M c),
        (signedSlot K.base.w l (stageData K.base.w K.base.M (K.rad j) (K.sw j) c k) : ℝ) /
          2 ^ g * φ k β)
      (K.dataWeightSum j c W / 2 ^ (g + 62) + (150 : ℕ) / 2 ^ (e + 1))
      (K.dataWeightSum j c W / 2 ^ g) :=
  (colsNear_stageEntry (w := K.base.w) (L := 150)
    (data := stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (fun l ↦ l) hr he hφ).congr
    (fun l ↦ K.stageOfEntry_mul_add c off coef j (by have := l.isLt; omega)) fun _ ↦ rfl

variable {j : ℕ} {B : CandidateCoefficients K.base.M 150} {D d e : ℕ} {β : ℝ}
  {κE κO : ℕ → ℝ → ℝ} {cE cO WE WO : ℕ → ℕ}

/-- **The radial stage of the field `j`** against the radial column sums: for a field with
`FieldRows` and two families `κE`, `κO` with numbers `cE`, `cO` and weights `WE`, `WO` on the
`M` rows, the entries of `K.stageFrom 0 cE cO` at the slots of the field, over `2^e`, are near
`columnSum B.radial` against `κO` in column `0` and `κE` in the other columns, with the
weighted sum of the radial data against the merged weights. -/
theorem colsNear_stageFromEntry_zero (hL : K.base.L = 150)
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62) (hE : ModesNear K.base.M κE β cE (betaBiasE K.base.M) WE)
    (hO : ModesNear K.base.M κO β cO (betaBiasE K.base.M) WO) :
    ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry 0 cE cO (K.base.L * j + l))
      (fun l ↦ columnSum B.radial (if (l : ℕ) = 0 then κO else κE) l β)
      (K.dataWeightSum j 0 (mergedCoef K.base.M WE WO) / 2 ^ (D + 62) +
        (150 : ℕ) / 2 ^ (e + 1))
      (K.dataWeightSum j 0 (mergedCoef K.base.M WE WO) / 2 ^ D) := by
  have hφ : ModesNear (stageCount K.base.M 0) (mergedMode K.base.M κE κO) β
      (mergedCoef K.base.M cE cO) (betaBiasE K.base.M) (mergedCoef K.base.M WE WO) :=
    modesNear_mergedMode hE hO
  exact (K.colsNear_stageOfEntry hL j hr he hφ).congr (fun _ ↦ rfl)
    fun l ↦ (sum_stageData_div_mul_mergedMode (c := 0) hB (by norm_num) κE κO l β).symm

/-- **The polar stage of the field `j`** against `4 μ_l` times the polar column sums: for a
field with `FieldRows` and two families with numbers and weights on `M + 1` rows, whose numbers
on the rows `m < M` are at most twice the bias, the entries of `K.stageFrom 1 cE cO` at the
slots of the field, over `2^e`, are near `4 μ_l columnSum B.overwrittenPolar` against `κO` in
column `0` and `κE` in the other columns, with the weighted sum of the radial data against
`polarStageWeight`. -/
theorem colsNear_stageFromEntry_one (hL : K.base.L = 150)
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62)
    (hE : ModesNear (K.base.M + 1) κE β cE (betaBiasE K.base.M) WE)
    (hO : ModesNear (K.base.M + 1) κO β cO (betaBiasE K.base.M) WO)
    (hcE : ∀ m < K.base.M, cE m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ m < K.base.M, cO m ≤ 2 * betaBiasE K.base.M) :
    ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry 1 cE cO (K.base.L * j + l))
      (fun l ↦ 4 * angularEigenvalue l *
        columnSum B.overwrittenPolar (if (l : ℕ) = 0 then κO else κE) l β)
      (K.dataWeightSum j 1 (polarStageWeight K.base.M WE WO) / 2 ^ (D + 62) +
        (150 : ℕ) / 2 ^ (e + 1))
      (K.dataWeightSum j 1 (polarStageWeight K.base.M WE WO) / 2 ^ D) := by
  have hφ : ModesNear (stageCount K.base.M 1) (polarMode K.base.M κE κO) β
      (polarCoef K.base.M cE cO) (polarBias K.base.M) (polarStageWeight K.base.M WE WO) :=
    modesNear_polarMode hE hO hcE hcO
  have h1 := (K.colsNear_stageOfEntry hL j hr he hφ).neg
    (Y := fun l ↦ 4 * angularEigenvalue l *
      columnSum B.overwrittenPolar (if (l : ℕ) = 0 then κO else κE) l β)
    fun l ↦ by
      rw [sum_stageData_div_mul_polarMode (c := 1) hB (by norm_num) κE κO l β, neg_neg]
  exact h1

/-- **The swirl stage of the field `j`** against the swirl column sums: for a field with
`FieldRows` and a family `κE` with numbers `cE` and weights `WE` on the `M` rows, the entries
of `K.stageFrom 2 cE cO` at the slots of the field, over `2^e`, are near
`columnSum B.swirl κE`, with the weighted sum of the swirl data. -/
theorem colsNear_stageFromEntry_two (hL : K.base.L = 150)
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62) (hE : ModesNear K.base.M κE β cE (betaBiasE K.base.M) WE)
    (cO : ℕ → ℕ) :
    ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry 2 cE cO (K.base.L * j + l))
      (fun l ↦ columnSum B.swirl κE l β)
      (K.dataWeightSum j 2 WE / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
      (K.dataWeightSum j 2 WE / 2 ^ D) := by
  have hφ : ModesNear (stageCount K.base.M 2) κE β cE (betaBiasE K.base.M) WE := hE
  exact (K.colsNear_stageOfEntry hL j hr he hφ).congr (fun _ ↦ rfl)
    fun l ↦ (sum_stageData_two_div_mul hB κE l β).symm

/-- **The stage of the pressure of the field `j`** against the pressure column sums: for a
field with `PressureRows` on the grid `2^-Dp`, a family `κE` with numbers `cE` and weights `WE`
on the `M` rows, `1 ≤ K.base.rp` and `K.base.rp + e = Dp + 62`, the entries of
`K.pressFrom cE` at the slots of the field, over `2^e`, are near `columnSum B.pressure κE`,
with the weighted sum of the pressure rows. -/
theorem colsNear_pressFromEntry (hL : K.base.L = 150) {Dp dp : ℕ}
    (hP : PressureRows B Dp K.base.w dp (K.pr j)) (hrp : 1 ≤ K.base.rp)
    (hep : K.base.rp + e = Dp + 62)
    (hE : ModesNear K.base.M κE β cE (betaBiasE K.base.M) WE) :
    ColsNear e (fun l : Fin 150 ↦ K.pressFromEntry cE (K.base.L * j + l))
      (fun l ↦ columnSum B.pressure κE l β)
      (K.pressWeightSum j WE / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
      (K.pressWeightSum j WE / 2 ^ Dp) :=
  (colsNear_stageEntry (w := K.base.w) (L := 150) (data := K.pr j) (fun l ↦ l) hrp hep
    hE).congr (fun l ↦ K.pressFromEntry_mul_add cE j (by have := l.isLt; omega))
    fun l ↦ (sum_pressureRows_div_mul hP κE l β).symm

/-- **The stage of a source of the field `j` under a transform against its exact stage.** For
a field with `FieldRows`, a transform `k` and numbers `cE`, `cO` that stand for the mode
families `laterMode k`, `firstMode M k` at `β` with weights `WE`, `WO` on `M + 1` rows and are
at most twice the bias: the entries of `K.stageFrom c cE cO`, `c < 3`, at the slots of the
field, over `2^e`, have the record with the exact stage `sourceStage B c k β` and the weighted
sum of the data rows against the weights `sourceWeight c WE WO`. The three cases are
`colsNear_stageFromEntry_zero`, `_one`, `_two` at the mode families. -/
theorem colsNear_sourceStage (hL : K.base.L = 150)
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62) {k : StageKind}
    (hE : ModesNear (K.base.M + 1) (laterMode k) β cE (betaBiasE K.base.M) WE)
    (hO : ModesNear (K.base.M + 1) (firstMode K.base.M k) β cO (betaBiasE K.base.M) WO)
    (hcE : ∀ m < K.base.M, cE m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ m < K.base.M, cO m ≤ 2 * betaBiasE K.base.M) {c : ℕ} (hc : c < 3) :
    ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry c cE cO (K.base.L * j + l))
      (sourceStage B c k β)
      (K.dataWeightSum j c (K.sourceWeight c WE WO) / 2 ^ (D + 62) +
        (150 : ℕ) / 2 ^ (e + 1))
      (K.dataWeightSum j c (K.sourceWeight c WE WO) / 2 ^ D) := by
  interval_cases c
  · exact K.colsNear_stageFromEntry_zero hL hB hr he (hE.mono (Nat.le_add_right _ 1))
      (hO.mono (Nat.le_add_right _ 1))
  · exact K.colsNear_stageFromEntry_one hL hB hr he hE hO hcE hcO
  · exact K.colsNear_stageFromEntry_two hL hB hr he (hE.mono (Nat.le_add_right _ 1)) cO

/-! ### The node constant of the eigenvalue term -/

/-- **The node constant of the eigenvalue term is near `22² λ sin β`.** For node words of `β`,
`1 ≤ K.gl`, the number `K.lam` over `2^gl` within `δ` of a real number `lam` of size at most
`Λ`: `K.eigenConst a` over `2^62` is within `484 (δ (1 + 2⁻⁶²) + Λ 2⁻⁶²) + 2⁻⁶³` of
`484 lam sin β`. The product of the two approximations, rounded once. -/
theorem abs_eigenConst_sub_le {a : ℕ} {β lam δ Λ : ℝ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hgl : 1 ≤ K.gl) (hlam : |(K.lam : ℝ) / 2 ^ K.gl - lam| ≤ δ) (hΛ : |lam| ≤ Λ) :
    |(K.eigenConst a : ℝ) / 2 ^ 62 - 484 * lam * Real.sin β| ≤
      484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63 := by
  have hG : (2 : ℝ) ^ K.gl ≠ 0 := by positivity
  have hP : (2 : ℝ) ^ 62 ≠ 0 := by positivity
  have hT : (2 : ℝ) ^ (K.gl + 62) ≠ 0 := by positivity
  have hp : (0 : ℝ) < 484 * 2 ^ (K.gl + 62) := by positivity
  have hS : |(K.base.sinB a : ℝ) / 2 ^ 62 - Real.sin β| ≤ 1 / 2 ^ 62 :=
    abs_word_div_sub_le hw.sin
  have h1 := abs_mul_sub_mul_le_of_near hlam hΛ hS hw.hs
  have h3 : (2 : ℝ) ^ (K.gl + 62) *
      ((K.lam : ℝ) / 2 ^ K.gl * ((K.base.sinB a : ℝ) / 2 ^ 62)) =
      (K.lam : ℝ) * (K.base.sinB a : ℝ) := by
    rw [pow_add, div_mul_div_comm, mul_div_cancel₀ _ (mul_ne_zero hG hP)]
  have e : ((484 * (K.lam * K.base.sinB a) : ℤ) : ℝ) -
      484 * lam * Real.sin β * 2 ^ (K.gl + 62) =
      484 * 2 ^ (K.gl + 62) *
        ((K.lam : ℝ) / 2 ^ K.gl * ((K.base.sinB a : ℝ) / 2 ^ 62) - lam * Real.sin β) := by
    push_cast
    linear_combination (-484 : ℝ) * h3
  have hV : |((484 * (K.lam * K.base.sinB a) : ℤ) : ℝ) -
      484 * lam * Real.sin β * 2 ^ (K.gl + 62)| ≤
      484 * 2 ^ (K.gl + 62) * (δ * (1 + 1 / 2 ^ 62) + Λ * (1 / 2 ^ 62)) := by
    rw [e, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left h1 hp.le
  have h2 := abs_zShift_div_sub_le_of_abs_sub_le hgl 62 hV
  change |(zShift K.gl (484 * (K.lam * K.base.sinB a)) : ℝ) / 2 ^ 62 -
    484 * lam * Real.sin β| ≤ _
  refine h2.trans (le_of_eq ?_)
  rw [mul_assoc, mul_div_assoc, mul_div_cancel_left₀ _ hT, mul_one_div]
  ring

/-! ### The seventeen stages -/

/-- **The seventeen first stages of a field against their exact values, summed over the
columns.** At a node with node words, let the node constant of the eigenvalue term over `2^62`
be within `δ` of a number `κ` of size at most `γ`. If the stages of the three sources under
the five transforms and the two stages of the pressure have the records `ColsNear` with the
exact stages `F c t`, `P t` at the columns `idx l`, then every stage `s < 17` has the record
with the exact stage `stageRealsOf (cos β) κ F P s`, the summed distance `stageErr` and the
summed size `stageSize`. For every record, every grid `2^-m` and every number `L` of columns.
Each case is the rule of its stage. -/
theorem stageRowFrom_colsNear {a : ℕ} {β κ δ γ : ℝ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hκ : |(K.eigenConst a : ℝ) / 2 ^ 62 - κ| ≤ δ) (hγ : |κ| ≤ γ) {L m : ℕ}
    {idx : Fin L → ℕ} {cE cO : ℕ → ℕ → ℕ} {F : ℕ → ℕ → Fin L → ℝ} {P : ℕ → Fin L → ℝ}
    {EF ΞF : ℕ → ℕ → ℝ} {EP ΞP : ℕ → ℝ}
    (hF : ∀ c < 3, ∀ t < 5, ColsNear m (fun l ↦ K.stageFromEntry c (cE t) (cO t) (idx l))
      (F c t) (EF c t) (ΞF c t))
    (hP : ∀ t < 2, ColsNear m (fun l ↦ K.pressFromEntry (cE t) (idx l)) (P t) (EP t) (ΞP t))
    {s : ℕ} (hs : s < 17) :
    ColsNear m (fun l ↦ K.stageRowFrom a cE cO s (idx l)) (stageRealsOf (Real.cos β) κ F P s)
      (stageErr m L δ γ EF ΞF EP ΞP s) (stageSize γ ΞF ΞP s) := by
  have h22 : |22 * Real.cos β| ≤ 22 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 22)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one β)
  interval_cases s
  · exact hF 0 (by norm_num) 0 (by norm_num)
  · exact hF 1 (by norm_num) 0 (by norm_num)
  · exact hF 2 (by norm_num) 0 (by norm_num)
  · exact hF 0 (by norm_num) 1 (by norm_num)
  · exact hF 1 (by norm_num) 1 (by norm_num)
  · exact hF 2 (by norm_num) 1 (by norm_num)
  · exact hF 0 (by norm_num) 2 (by norm_num)
  · exact hF 1 (by norm_num) 2 (by norm_num)
  · exact hF 2 (by norm_num) 2 (by norm_num)
  · exact hF 0 (by norm_num) 3 (by norm_num)
  · exact hF 1 (by norm_num) 3 (by norm_num)
  · exact hF 2 (by norm_num) 3 (by norm_num)
  · exact (hP 1 (by norm_num)).roundMul
      (abs_mul_cosWord_sub_le hw (k := 22) (w := 22) (by norm_num) (by norm_num)) h22
  · exact (hP 0 (by norm_num)).constMul (k := 22) (w := 22) (by norm_num) (by norm_num)
  · exact (hF 0 (by norm_num) 4 (by norm_num)).roundMul hκ hγ
  · exact (hF 1 (by norm_num) 4 (by norm_num)).roundMul hκ hγ
  · exact (hF 2 (by norm_num) 4 (by norm_num)).roundMul hκ hγ

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
