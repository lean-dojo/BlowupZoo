/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddPrograms.StageNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorStageChecks
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The first stages of the row program of a stored odd field from checks of its data rows

## Motivation

The seventeen first stages of the fields of the row program of the residual of the stored odd
fields of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5, pp. 42-43) are packed rows when
their sums fit the slots (`RowKernel.StageFits`), and their distances from the exact stages
are weighted sums of the data rows (`StageNear.lean`). Which checks of the data rows, made once
and not at every node, give the fits and bound the weighted sums, and how large are the entries
of the stages?

## The idea

A sum of a stage is at most `X` times the weighted sum of its column, when the numbers of the
family are within `W_m X` of their bias; a family with words and weights has `X = 2^62 + 1`. A
weighted column sum is at most the weighted sum of the 150 slots of the field, which
`weightedBlockCheck` compares with a cap in the kernel. The weights `W` of a family do not
depend on the node, so one check of the rows of a field for each family serves every node:
the merged weights for the radial stage, the weights of the transposed stencil for the polar
stage, the weights of the family for the swirl and the pressure. The same check bounds the
weighted sum in the distance and in the size of the stage.

A stage whose sum fits a slot of width `w` after a shift by `r` has entries at most
`2^(w-1-r)`. So the products of the two rounded stages (the node constant of the eigenvalue
term times a stage, `22 cos β` times a stage of the pressure) fit when the constants are
bounded by a power of two and the slots are wide enough, and their entries are bounded in the
same way.

## Main results

* `InverseResidual.stageSum_fit_of_check` (scope: all widths, all rows of one block, all
  numbers with a bound `W_m X` of their distance from the bias): the fits of a stage from a
  passed check and a cap.
* `abs_blockEntry_le`, `abs_roundedProduct_le` (all widths, all data rows, all integers): the
  entries of stages side by side, and of a rounded product.
* `RowKernel.dataWeightSum_le_of_check`, `pressWeightSum_le_of_check` (all records, all
  fields, all weights): the weighted sums of `StageNear.lean` are at most the cap of a passed
  check.
* `RowKernel.abs_stageOfEntry_le`, `abs_stageFromEntry_le`, `abs_pressFromEntry_le` (all
  records with 150 columns): the entries of the stages of the sources and of the pressure are
  at most `2^(w-1-r)`.
* `abs_eigenvalueTerm_le` (all `λ`, all angles): `484 λ sin β` is at most `484 Λ` in absolute
  value; `RowKernel.abs_eigenConst_le` (all records with `1 ≤ gl`, all node words): the node
  constant of the eigenvalue term is at most any integer above `(484 Λ + its distance) 2^62`.
* `RowKernel.stageFits_of_fits`, `stageFits_of_checks` (all records with 150 columns, all
  nodes with node words): `StageFits` from the four kinds of fits of the sums, and from passed
  checks of the data rows of every field with the weights of the families.
* `RowKernel.abs_stageRowFrom_le_of_lt`, `abs_stageRowFrom_le_of_ge` (the same scope): the
  entries of the stages `s < 14` and of the stages `14 ≤ s < 17` are at most a power of two,
  each with its own exponent.
* `RowKernel.colsNear_sourceStage_of_check`, `colsNear_pressFromEntry_of_check`,
  `stageRowFrom_colsNear_of_checks` (all records with 150 columns, all fields with `FieldRows`
  and `PressureRows`): the records of `StageNear.lean` with the caps of passed checks in the
  place of the weighted sums.

## Relations

`weightedBlockCheck`, `weighted_col_le_of_check`, `weighted_col_le_of_nat`,
`slotWeightSum_id_le_of_check` (`Exact/InverseResidual/OperatorStageChecks.lean`);
`stageSum_fit_of_cap` (`OperatorStageEntries.lean`); `abs_stageEntry_le_of_fit`,
`ModesNear.coef_le` (`OperatorStageModes.lean`); `abs_add_half_lt`, `abs_nodeWords_le`,
`abs_le_of_abs_div_sub_le` (`OperatorVecSpec.lean`); `abs_mul_le_of_abs_le`
(`Exact/Transport/RowSizes.lean`); `Ball.abs_zShift_le_pow` (`Ball/QGram/NodeSound.lean`);
`modesNear_mergedMode` (`StageModes.lean`); `modesNear_polarMode`, `colsNear_sourceStage`,
`colsNear_pressFromEntry`, `abs_eigenConst_sub_le`, `stageRowFrom_colsNear`
(`StageNear.lean`); `StageFits`, `stageRowFrom` (`StageRows.lean`). `abs_eigenConst_le` is
`abs_le_of_abs_div_sub_le` (`OperatorVecSpec.lean`) at the distance of
`abs_eigenConst_sub_le` and the size `abs_eigenvalueTerm_le`. The even record has the same
steps for its own rows, which hold all fields side by side:
`November.opKernel_fit_fields`, `le_cap_of_field_check`
(`ExactCert/OperatorRows/StageNear.lean`). The bounds of the entries are the hypotheses `hbF`,
`hbT` of `OperatorKernel.scalars_getD_eq_zPack`.

## What stays open

No check is run here: the checks of the rows of the November data and their caps are
statements about the instance. The bound `2^g` of the node constant of the eigenvalue term is a
hypothesis of the fits; `RowKernel.abs_eigenConst_le` gives it from the distance of `K.lam` to
`λ`.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

/-- **The fits of a first stage of rows of one block from a passed check.** If the numbers are
within `W_m X` of their bias, the check of the weighted sum of the `L` slots of the rows with
the weights `W` passes with a cap at most `C`, and `X C + 2^(r-1) < 2^(w-1)`, then every sum of
the stage fits a slot of width `w` with the rounding offset: the hypothesis `hfit` of
`opStage_eq_zPack`. For all widths, rows and numbers; a column sum is at most the sum of its
block. -/
theorem stageSum_fit_of_check {w rows α r L : ℕ} {coef data W cap : ℕ → ℕ} {X C : ℕ}
    (hcoef : ∀ m < rows, |(coef m : ℤ) - α| ≤ (W m : ℤ) * X)
    (hcheck : weightedBlockCheck w rows L 1 data W cap = true) (hL : 0 < L) (hC : cap 0 ≤ C)
    (hcap : (X : ℤ) * C + 2 ^ (r - 1) < 2 ^ (w - 1)) :
    ∀ l < L, |stageSum w rows α coef data l| + 2 ^ (r - 1) < 2 ^ (w - 1) := fun l hl ↦
  stageSum_fit_of_cap hcoef
    (weighted_col_le_of_nat (weighted_col_le_of_check hcheck hL fun j hj ↦
      (le_of_eq (congrArg cap (Nat.lt_one_iff.mp hj))).trans hC)) hcap l
    (by rw [Nat.mul_one]; exact hl)

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.SpectralProfile.Eigenpair (CandidateCoefficients)
open NavierStokes.Nonuniqueness.Determinant (NodeWords)
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (abs_mul_le_of_abs_le)
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Exact.EigenResidual (betaBiasE)
open NavierStokes.Nonuniqueness.Exact.OddFields (FieldRows stageData stageCount)

/-! ### The sizes of entries -/

/-- **The entries of first stages side by side** are at most `2^b` in absolute value, when the
sums of every field fit a slot of width `w` with the rounding offset, `1 ≤ r` and
`w - 1 = b + r`. For `F` fields of `L > 0` slots and every slot `q < F L`. -/
theorem abs_blockEntry_le {w L F rows α r b : ℕ} {coef : ℕ → ℕ} {data : ℕ → ℕ → ℕ}
    (hL : 0 < L) (hr : 1 ≤ r) (hb : w - 1 = b + r)
    (hfit : ∀ j < F, ∀ l < L,
      |stageSum w rows α coef (data j) l| + 2 ^ (r - 1) < 2 ^ (w - 1)) {q : ℕ}
    (hq : q < F * L) : |blockEntry w L rows α r coef data q| ≤ 2 ^ b := by
  have hq' : q < L * F := by
    rw [Nat.mul_comm]
    exact hq
  rw [blockEntry]
  exact abs_stageEntry_le_of_fit hr hb (by
    rw [one_mul]
    exact hfit _ (Nat.div_lt_of_lt_mul hq') _ (Nat.mod_lt q hL))

/-- **The entries of a rounded product** are at most `2^k` in absolute value, for a constant
`C` at most `2^g`, an entry `x q` at most `2^b` and `g + b ≤ k + 62`. For all integers. -/
theorem abs_roundedProduct_le {C : ℤ} {x : ℕ → ℤ} {q g b k : ℕ} (hC : |C| ≤ 2 ^ g)
    (hx : |x q| ≤ 2 ^ b) (hk : g + b ≤ k + 62) : |roundedProduct C x q| ≤ 2 ^ k := by
  have h1 : |C * x q| ≤ 2 ^ (k + 62) :=
    (abs_mul_le_of_abs_le hC hx).trans (by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hk)
  have e : roundedProduct C x q = zShift 62 (C * x q) := (zShift_eq 62 (C * x q)).symm
  rw [e]
  exact NavierStokes.Nonuniqueness.Ball.abs_zShift_le_pow (by norm_num) h1

/-- The number `484 λ sin β` of the eigenvalue term is at most `484 Λ` in absolute value, for
every `λ` with `|λ| ≤ Λ` and every angle `β`. -/
theorem abs_eigenvalueTerm_le {lam Λ : ℝ} (hΛ : |lam| ≤ Λ) (β : ℝ) :
    |484 * lam * Real.sin β| ≤ 484 * Λ := by
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 484)]
  calc 484 * |lam| * |Real.sin β| ≤ 484 * Λ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hΛ (by norm_num)) (Real.abs_sin_le_one β)
          (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg lam).trans hΛ))
    _ = 484 * Λ := mul_one _

namespace RowKernel

variable (K : RowKernel)

/-! ### The weighted sums from a check -/

/-- **The weighted sum of the data rows of a source of the field `j` is at most the cap of a
passed check** of these rows with the same weights. -/
theorem dataWeightSum_le_of_check {j c : ℕ} {W cap : ℕ → ℕ}
    (h : weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) W cap = true) :
    K.dataWeightSum j c W ≤ cap 0 :=
  slotWeightSum_id_le_of_check h

/-- **The weighted sum of the pressure rows of the field `j` is at most the cap of a passed
check** of these rows with the same weights. -/
theorem pressWeightSum_le_of_check {j : ℕ} {W cap : ℕ → ℕ}
    (h : weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) W cap = true) :
    K.pressWeightSum j W ≤ cap 0 :=
  slotWeightSum_id_le_of_check h

/-! ### The entries of the stages of the sources and of the pressure -/

/-- **The entries of the stage of a source of all fields** are at most `2^b` in absolute
value, under the fits of the sums of every field, `1 ≤ K.base.r` and
`K.base.w - 1 = b + K.base.r`. For a record with 150 columns and every slot `q < K.base.nF`. -/
theorem abs_stageOfEntry_le {c off : ℕ} {coef : ℕ → ℕ} {b : ℕ} (hL : K.base.L = 150)
    (hr : 1 ≤ K.base.r) (hb : K.base.w - 1 = b + K.base.r)
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M c) off coef
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1)) {q : ℕ} (hq : q < K.base.nF) :
    |K.stageOfEntry c off coef q| ≤ 2 ^ b :=
  abs_blockEntry_le (w := K.base.w) (L := K.base.L) (F := K.base.F)
    (data := fun j ↦ stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (by omega) hr hb
    (fun j hj l hl ↦ hfit j hj l (by omega)) hq

/-- **The entries of the stages of the three sources** are at most `2^b` in absolute value,
under the fits of the radial, the polar and the swirl sums of every field. For a record with
150 columns, `c < 3` and every slot `q < K.base.nF`. -/
theorem abs_stageFromEntry_le {cE cO : ℕ → ℕ} {b : ℕ} (hL : K.base.L = 150)
    (hr : 1 ≤ K.base.r) (hb : K.base.w - 1 = b + K.base.r)
    (h0 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
          (mergedCoef K.base.M cE cO) (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (h1 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
          (polarCoef K.base.M cE cO) (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (h2 : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) cE
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| +
        2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    {c : ℕ} (hc : c < 3) {q : ℕ} (hq : q < K.base.nF) :
    |K.stageFromEntry c cE cO q| ≤ 2 ^ b := by
  interval_cases c
  · exact K.abs_stageOfEntry_le hL hr hb h0 hq
  · change |-K.stageOfEntry 1 (polarBias K.base.M) (polarCoef K.base.M cE cO) q| ≤ 2 ^ b
    rw [abs_neg]
    exact K.abs_stageOfEntry_le hL hr hb h1 hq
  · exact K.abs_stageOfEntry_le hL hr hb h2 hq

/-- **The entries of the stage of the pressure of all fields** are at most `2^bp` in absolute
value, under the fits of the sums of every field, `1 ≤ K.base.rp` and
`K.base.w - 1 = bp + K.base.rp`. For a record with 150 columns and every slot
`q < K.base.nF`. -/
theorem abs_pressFromEntry_le {cE : ℕ → ℕ} {bp : ℕ} (hL : K.base.L = 150)
    (hrp : 1 ≤ K.base.rp) (hbp : K.base.w - 1 = bp + K.base.rp)
    (hfit : ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w K.base.M (betaBiasE K.base.M) cE (K.pr j) l| + 2 ^ (K.base.rp - 1) <
        2 ^ (K.base.w - 1)) {q : ℕ} (hq : q < K.base.nF) :
    |K.pressFromEntry cE q| ≤ 2 ^ bp :=
  abs_blockEntry_le (w := K.base.w) (L := K.base.L) (F := K.base.F) (data := K.pr)
    (by omega) hrp hbp (fun j hj l hl ↦ hfit j hj l (by omega)) hq

/-! ### The size of the node constant of the eigenvalue term -/

/-- **The node constant of the eigenvalue term as an integer.** For node words of `β`,
`1 ≤ K.gl`, the number `K.lam` over `2^gl` within `δ` of a real number `lam` of size at most
`Λ`: `K.eigenConst a` is at most `N` in absolute value, for every integer `N` with
`(484 Λ + 484 (δ (1 + 2⁻⁶²) + Λ 2⁻⁶²) + 2⁻⁶³) 2^62 ≤ N`. With `N = 2^g` this is the hypothesis
`hg` of `stageFits_of_fits`. The constant over `2^62` is near `484 lam sin β`
(`abs_eigenConst_sub_le`), which is at most `484 Λ`. -/
theorem abs_eigenConst_le {a : ℕ} {β lam δ Λ : ℝ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hgl : 1 ≤ K.gl) (hlam : |(K.lam : ℝ) / 2 ^ K.gl - lam| ≤ δ) (hΛ : |lam| ≤ Λ) {N : ℤ}
    (hN : (484 * Λ + (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63)) * 2 ^ 62 ≤
      (N : ℝ)) : |K.eigenConst a| ≤ N := by
  have hd := K.abs_eigenConst_sub_le hw hgl hlam hΛ
  refine abs_le_of_abs_div_sub_le
    (e := (484 * (δ * (1 + 1 / 2 ^ 62) + Λ / 2 ^ 62) + 1 / 2 ^ 63) * 2 ^ 62) ?_
    (abs_eigenvalueTerm_le hΛ β) ?_
  · rwa [mul_div_cancel_right₀ _ (by positivity : (2 : ℝ) ^ 62 ≠ 0)]
  · rw [← add_mul]
    exact hN

/-! ### The fits of the seventeen stages -/

/-- **The fits of the seventeen stages from the fits of the sums.** For a record with 150
columns at a node with node words: if the sums of the radial, polar and swirl stages under the
five transforms and of the two stages of the pressure fit their slots (the first four fields
of `StageFits`), the node constant of the eigenvalue term is at most `2^g` with `62 ≤ g + 1`,
and the slots are wide enough (`K.base.w - 1 = b + K.base.r`, `b + g + 3 ≤ K.base.w`,
`K.base.w - 1 = bp + K.base.rp`, `bp + 70 ≤ K.base.w`), then the products of the two kinds of
rounded stages fit too. The entries of a stage are at most `2^b` or `2^bp`, and `22 cos β` on
the grid `2⁻⁶²` is at most `2^67`. -/
theorem stageFits_of_fits {a : ℕ} {β : ℝ} {cE cO : ℕ → ℕ → ℕ} (hL : K.base.L = 150)
    (hr : 1 ≤ K.base.r) (hrp : 1 ≤ K.base.rp)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β)) {b bp g : ℕ}
    (hb : K.base.w - 1 = b + K.base.r) (hbp : K.base.w - 1 = bp + K.base.rp)
    (hg : |K.eigenConst a| ≤ 2 ^ g) (hg62 : 62 ≤ g + 1) (hwg : b + g + 3 ≤ K.base.w)
    (hwp : bp + 70 ≤ K.base.w)
    (hrad : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 0) (betaBiasE K.base.M)
          (mergedCoef K.base.M (cE t) (cO t))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 0) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1))
    (hpol : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 1) (polarBias K.base.M)
          (polarCoef K.base.M (cE t) (cO t))
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 1) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1))
    (hsw : ∀ t < 5, ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w (stageCount K.base.M 2) (betaBiasE K.base.M) (cE t)
          (stageData K.base.w K.base.M (K.rad j) (K.sw j) 2) l| + 2 ^ (K.base.r - 1) <
        2 ^ (K.base.w - 1))
    (hpress : ∀ t < 2, ∀ j < K.base.F, ∀ l < 150,
      |stageSum K.base.w K.base.M (betaBiasE K.base.M) (cE t) (K.pr j) l| +
        2 ^ (K.base.rp - 1) < 2 ^ (K.base.w - 1)) :
    K.StageFits a cE cO where
  rad := hrad
  pol := hpol
  sw := hsw
  press := hpress
  eigen := fun c hc q hq ↦ abs_add_half_lt (s := 62)
    (abs_mul_le_of_abs_le hg (K.abs_stageFromEntry_le hL hr hb (hrad 4 (by norm_num))
      (hpol 4 (by norm_num)) (hsw 4 (by norm_num)) hc hq)) hg62 hwg
  cosPress := fun q hq ↦ abs_add_half_lt (s := 62) (g := 67)
    (abs_mul_le_of_abs_le
      ((abs_mul_le_of_abs_le (by norm_num : |(22 : ℤ)| ≤ 22) (abs_nodeWords_le hw).2).trans
        (by norm_num))
      (K.abs_pressFromEntry_le hL hrp hbp (hpress 1 (by norm_num)) hq)) (by norm_num)
    (by omega)

/-- **The fits of the seventeen stages from checks of the data rows.** For a record with 150
columns at a node with node words, numbers `cE t`, `cO t` of two families with words and
weights `WE t`, `WO t` on `M + 1` rows at the bias `betaBiasE M` (`ModesNear`), at most twice
the bias on the rows `m < M`: if for every field `j` the check of the data rows of each source
`c < 3` with the weights `sourceWeight c (WE t) (WO t)` and the check of the pressure rows
with the weights `WE t` pass with caps at most `C` and `Cp`, where
`(2^62 + 1) C + 2^(r-1) < 2^(w-1)` and `(2^62 + 1) Cp + 2^(rp-1) < 2^(w-1)`, and the constant
of the eigenvalue term and the widths are as in `stageFits_of_fits`, then `StageFits` holds.
The checks do not depend on the node when the weights do not. -/
theorem stageFits_of_checks {a : ℕ} {β : ℝ} {κE κO : ℕ → ℕ → ℝ → ℝ}
    {cE cO WE WO : ℕ → ℕ → ℕ} (hL : K.base.L = 150) (hr : 1 ≤ K.base.r)
    (hrp : 1 ≤ K.base.rp)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hE : ∀ t < 5, ModesNear (K.base.M + 1) (κE t) β (cE t) (betaBiasE K.base.M) (WE t))
    (hO : ∀ t < 5, ModesNear (K.base.M + 1) (κO t) β (cO t) (betaBiasE K.base.M) (WO t))
    (hcE : ∀ t < 5, ∀ m < K.base.M, cE t m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ t < 5, ∀ m < K.base.M, cO t m ≤ 2 * betaBiasE K.base.M)
    {capF : ℕ → ℕ → ℕ → ℕ → ℕ} {capQ : ℕ → ℕ → ℕ → ℕ} {C Cp : ℕ}
    (hcF : ∀ j < K.base.F, ∀ c < 3, ∀ t < 5,
      weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
        (stageData K.base.w K.base.M (K.rad j) (K.sw j) c)
        (K.sourceWeight c (WE t) (WO t)) (capF j c t) = true)
    (hcQ : ∀ j < K.base.F, ∀ t < 2,
      weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) (WE t) (capQ j t) = true)
    (hCF : ∀ j < K.base.F, ∀ c < 3, ∀ t < 5, capF j c t 0 ≤ C)
    (hCQ : ∀ j < K.base.F, ∀ t < 2, capQ j t 0 ≤ Cp)
    (hcap : ((2 ^ 62 + 1 : ℕ) : ℤ) * C + 2 ^ (K.base.r - 1) < 2 ^ (K.base.w - 1))
    (hcapp : ((2 ^ 62 + 1 : ℕ) : ℤ) * Cp + 2 ^ (K.base.rp - 1) < 2 ^ (K.base.w - 1))
    {b bp g : ℕ} (hb : K.base.w - 1 = b + K.base.r) (hbp : K.base.w - 1 = bp + K.base.rp)
    (hg : |K.eigenConst a| ≤ 2 ^ g) (hg62 : 62 ≤ g + 1) (hwg : b + g + 3 ≤ K.base.w)
    (hwp : bp + 70 ≤ K.base.w) : K.StageFits a cE cO :=
  K.stageFits_of_fits hL hr hrp hw hb hbp hg hg62 hwg hwp
    (fun t ht j hj ↦ stageSum_fit_of_check
      (modesNear_mergedMode ((hE t ht).mono (Nat.le_add_right _ 1))
        ((hO t ht).mono (Nat.le_add_right _ 1))).coef_le
      (hcF j hj 0 (by norm_num) t ht) (by norm_num) (hCF j hj 0 (by norm_num) t ht) hcap)
    (fun t ht j hj ↦ stageSum_fit_of_check
      (modesNear_polarMode (hE t ht) (hO t ht) (hcE t ht) (hcO t ht)).coef_le
      (hcF j hj 1 (by norm_num) t ht) (by norm_num) (hCF j hj 1 (by norm_num) t ht) hcap)
    (fun t ht j hj ↦ stageSum_fit_of_check ((hE t ht).mono (Nat.le_add_right _ 1)).coef_le
      (hcF j hj 2 (by norm_num) t ht) (by norm_num) (hCF j hj 2 (by norm_num) t ht) hcap)
    (fun t ht j hj ↦ stageSum_fit_of_check
      ((hE t (by omega)).mono (Nat.le_add_right _ 1)).coef_le (hcQ j hj t ht) (by norm_num)
      (hCQ j hj t ht) hcapp)

/-- **The entries of the stages `s < 14` are at most `2^B`.** For a record with 150 columns at
a node with node words, under `StageFits`, with `K.base.w - 1 = b + K.base.r` and
`K.base.w - 1 = bp + K.base.rp`: every entry of a stage `s < 14` (the twelve stages of the
sources and the two of the pressure) at a slot `q < K.base.nF` is at most `2^B`, for `b ≤ B`
and `bp + 5 ≤ B`. The stages of the sources are at most `2^b`, `22` times a stage of the
pressure at most `2^(bp+5)`, and the rounded product with `22 cos β` loses `62` of its
`67 + bp` bits. This is the hypothesis `hbF` of `OperatorKernel.scalars_getD_eq_zPack`. -/
theorem abs_stageRowFrom_le_of_lt {a : ℕ} {β : ℝ} {cE cO : ℕ → ℕ → ℕ} (hL : K.base.L = 150)
    (hr : 1 ≤ K.base.r) (hrp : 1 ≤ K.base.rp)
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    {b bp B : ℕ} (hb : K.base.w - 1 = b + K.base.r) (hbp : K.base.w - 1 = bp + K.base.rp)
    (hfit : K.StageFits a cE cO) (hB1 : b ≤ B) (hB2 : bp + 5 ≤ B) {s : ℕ} (hs : s < 14)
    {q : ℕ} (hq : q < K.base.nF) : |K.stageRowFrom a cE cO s q| ≤ 2 ^ B := by
  have hF : ∀ c < 3, ∀ t < 5, |K.stageFromEntry c (cE t) (cO t) q| ≤ 2 ^ b :=
    fun c hc t ht ↦ K.abs_stageFromEntry_le hL hr hb (hfit.rad t ht) (hfit.pol t ht)
      (hfit.sw t ht) hc hq
  have hP : ∀ t < 2, |K.pressFromEntry (cE t) q| ≤ 2 ^ bp := fun t ht ↦
    K.abs_pressFromEntry_le hL hrp hbp (hfit.press t ht) hq
  have hup : ∀ x : ℤ, |x| ≤ 2 ^ b → |x| ≤ 2 ^ B := fun x h ↦
    h.trans (pow_le_pow_right₀ (by norm_num) hB1)
  have h22 : |22 * K.base.cosB a| ≤ 2 ^ 67 :=
    (abs_mul_le_of_abs_le (by norm_num : |(22 : ℤ)| ≤ 22) (abs_nodeWords_le hw).2).trans
      (by norm_num)
  interval_cases s
  · exact hup _ (hF 0 (by norm_num) 0 (by norm_num))
  · exact hup _ (hF 1 (by norm_num) 0 (by norm_num))
  · exact hup _ (hF 2 (by norm_num) 0 (by norm_num))
  · exact hup _ (hF 0 (by norm_num) 1 (by norm_num))
  · exact hup _ (hF 1 (by norm_num) 1 (by norm_num))
  · exact hup _ (hF 2 (by norm_num) 1 (by norm_num))
  · exact hup _ (hF 0 (by norm_num) 2 (by norm_num))
  · exact hup _ (hF 1 (by norm_num) 2 (by norm_num))
  · exact hup _ (hF 2 (by norm_num) 2 (by norm_num))
  · exact hup _ (hF 0 (by norm_num) 3 (by norm_num))
  · exact hup _ (hF 1 (by norm_num) 3 (by norm_num))
  · exact hup _ (hF 2 (by norm_num) 3 (by norm_num))
  · exact abs_roundedProduct_le (x := K.pressFromEntry (cE 1)) (q := q) h22
      (hP 1 (by norm_num)) (by omega)
  · exact (abs_mul_le_of_abs_le (by norm_num : |(22 : ℤ)| ≤ 2 ^ 5) (hP 0 (by norm_num))).trans
      (by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega))

/-- **The entries of the three stages of the eigenvalue term are at most `2^B`.** For a record
with 150 columns, under `StageFits`, with the node constant of the eigenvalue term at most
`2^g` and `K.base.w - 1 = b + K.base.r`: every entry of a stage `14 ≤ s < 17` at a slot
`q < K.base.nF` is at most `2^B`, for `g + b ≤ B + 62`. The rounded product loses `62` of its
`g + b` bits. This is the hypothesis `hbT` of `OperatorKernel.scalars_getD_eq_zPack`. -/
theorem abs_stageRowFrom_le_of_ge {a : ℕ} {cE cO : ℕ → ℕ → ℕ} (hL : K.base.L = 150)
    (hr : 1 ≤ K.base.r) {b g B : ℕ} (hb : K.base.w - 1 = b + K.base.r)
    (hg : |K.eigenConst a| ≤ 2 ^ g) (hfit : K.StageFits a cE cO) (hB : g + b ≤ B + 62)
    {s : ℕ} (hs14 : 14 ≤ s) (hs : s < 17) {q : ℕ} (hq : q < K.base.nF) :
    |K.stageRowFrom a cE cO s q| ≤ 2 ^ B := by
  have hF : ∀ c < 3, |K.stageFromEntry c (cE 4) (cO 4) q| ≤ 2 ^ b := fun c hc ↦
    K.abs_stageFromEntry_le hL hr hb (hfit.rad 4 (by norm_num)) (hfit.pol 4 (by norm_num))
      (hfit.sw 4 (by norm_num)) hc hq
  interval_cases s
  · exact abs_roundedProduct_le (x := K.stageFromEntry 0 (cE 4) (cO 4)) (q := q) hg
      (hF 0 (by norm_num)) hB
  · exact abs_roundedProduct_le (x := K.stageFromEntry 1 (cE 4) (cO 4)) (q := q) hg
      (hF 1 (by norm_num)) hB
  · exact abs_roundedProduct_le (x := K.stageFromEntry 2 (cE 4) (cO 4)) (q := q) hg
      (hF 2 (by norm_num)) hB

/-! ### The records with the caps of checks -/

variable {j : ℕ} {B : CandidateCoefficients K.base.M 150} {D d e : ℕ} {β : ℝ}

/-- **The record of the stage of a source of the field `j` with the cap of a check**:
`colsNear_sourceStage` with the cap of a passed check of the data rows of the source, with the
weights `sourceWeight c WE WO`, in the place of the weighted sum. -/
theorem colsNear_sourceStage_of_check (hL : K.base.L = 150)
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62) {k : StageKind} {cE cO WE WO : ℕ → ℕ}
    (hE : ModesNear (K.base.M + 1) (laterMode k) β cE (betaBiasE K.base.M) WE)
    (hO : ModesNear (K.base.M + 1) (firstMode K.base.M k) β cO (betaBiasE K.base.M) WO)
    (hcE : ∀ m < K.base.M, cE m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ m < K.base.M, cO m ≤ 2 * betaBiasE K.base.M) {c : ℕ} (hc : c < 3)
    {cap : ℕ → ℕ}
    (hcheck : weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (K.sourceWeight c WE WO) cap = true) :
    ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry c cE cO (K.base.L * j + l))
      (sourceStage B c k β) ((cap 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
      ((cap 0 : ℝ) / 2 ^ D) :=
  (K.colsNear_sourceStage hL hB hr he hE hO hcE hcO hc).mono
    (add_le_add (div_le_div_of_nonneg_right (K.dataWeightSum_le_of_check hcheck)
      (by positivity)) le_rfl)
    (div_le_div_of_nonneg_right (K.dataWeightSum_le_of_check hcheck) (by positivity))

/-- **The record of the stage of the pressure of the field `j` with the cap of a check**:
`colsNear_pressFromEntry` with the cap of a passed check of the pressure rows, with the
weights `WE`, in the place of the weighted sum. -/
theorem colsNear_pressFromEntry_of_check (hL : K.base.L = 150) {Dp dp : ℕ}
    (hP : PressureRows B Dp K.base.w dp (K.pr j)) (hrp : 1 ≤ K.base.rp)
    (hep : K.base.rp + e = Dp + 62) {κE : ℕ → ℝ → ℝ} {cE WE : ℕ → ℕ}
    (hE : ModesNear K.base.M κE β cE (betaBiasE K.base.M) WE) {cap : ℕ → ℕ}
    (hcheck : weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) WE cap = true) :
    ColsNear e (fun l : Fin 150 ↦ K.pressFromEntry cE (K.base.L * j + l))
      (fun l ↦ columnSum B.pressure κE l β)
      ((cap 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1)) ((cap 0 : ℝ) / 2 ^ Dp) :=
  (K.colsNear_pressFromEntry hL hP hrp hep hE).mono
    (add_le_add (div_le_div_of_nonneg_right (K.pressWeightSum_le_of_check hcheck)
      (by positivity)) le_rfl)
    (div_le_div_of_nonneg_right (K.pressWeightSum_le_of_check hcheck) (by positivity))

/-- **The seventeen first stages of the field `j` against the exact stages of a stored odd
field, with the caps of checks.** For a record with 150 columns, a field with `FieldRows` on
the grid `2^-D` and `PressureRows` on the grid `2^-Dp`, shifts with `K.base.r + e = D + 62` and
`K.base.rp + e = Dp + 62`, a node with node words, the node constant of the eigenvalue term
within `δ` of `484 lam sin β` (of size at most `γ`), numbers `cE t`, `cO t` that stand for the
mode families `laterMode`, `firstMode` of the five transforms at `β` with weights `WE t`,
`WO t` on `M + 1` rows and are at most twice the bias, and caps `capF c t 0` of passed checks
of the data rows of the three sources (weights `sourceWeight c (WE t) (WO t)`) and `capQ t 0`
of the pressure rows (weights `WE t`): every stage `s < 17` at the slots `L j + l` of the
field, over `2^e`, has the record `ColsNear` with the exact stage `stageReals B lam β s`. The
stage of the source `c` under the transform `t` has the summed distance
`capF c t 0 / 2^(D+62) + 150 / 2^(e+1)` and the summed size `capF c t 0 / 2^D`, the stages of
the pressure the same with `capQ` and `Dp`, and the stages `12` to `16` the numbers of their
rules (`stageErr`, `stageSize`). At a node of the program the numbers are
`cE = K.laterCoef a`, `cO = K.firstCoef a`. -/
theorem stageRowFrom_colsNear_of_checks (hL : K.base.L = 150) {Dp dp : ℕ}
    (hB : FieldRows B D K.base.w d (K.rad j) (K.sw j))
    (hP : PressureRows B Dp K.base.w dp (K.pr j)) (hr : 1 ≤ K.base.r)
    (he : K.base.r + e = D + 62) (hrp : 1 ≤ K.base.rp) (hep : K.base.rp + e = Dp + 62)
    {a : ℕ} {lam δ γ : ℝ}
    (hw : NodeWords (K.base.sinB a) (K.base.cosB a) (Real.sin β) (Real.cos β))
    (hκ : |(K.eigenConst a : ℝ) / 2 ^ 62 - 484 * lam * Real.sin β| ≤ δ)
    (hγ : |484 * lam * Real.sin β| ≤ γ) {cE cO WE WO : ℕ → ℕ → ℕ}
    (hE : ∀ t < 5, ModesNear (K.base.M + 1) (laterMode (stageKind t)) β (cE t)
      (betaBiasE K.base.M) (WE t))
    (hO : ∀ t < 5, ModesNear (K.base.M + 1) (firstMode K.base.M (stageKind t)) β (cO t)
      (betaBiasE K.base.M) (WO t))
    (hcE : ∀ t < 5, ∀ m < K.base.M, cE t m ≤ 2 * betaBiasE K.base.M)
    (hcO : ∀ t < 5, ∀ m < K.base.M, cO t m ≤ 2 * betaBiasE K.base.M)
    {capF : ℕ → ℕ → ℕ → ℕ} {capQ : ℕ → ℕ → ℕ}
    (hcF : ∀ c < 3, ∀ t < 5, weightedBlockCheck K.base.w (stageCount K.base.M c) 150 1
      (stageData K.base.w K.base.M (K.rad j) (K.sw j) c) (K.sourceWeight c (WE t) (WO t))
      (capF c t) = true)
    (hcQ : ∀ t < 2,
      weightedBlockCheck K.base.w K.base.M 150 1 (K.pr j) (WE t) (capQ t) = true)
    {s : ℕ} (hs : s < 17) :
    ColsNear e (fun l : Fin 150 ↦ K.stageRowFrom a cE cO s (K.base.L * j + l))
      (stageReals B lam β s)
      (stageErr e 150 δ γ
        (fun c t ↦ (capF c t 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
        (fun c t ↦ (capF c t 0 : ℝ) / 2 ^ D)
        (fun t ↦ (capQ t 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
        (fun t ↦ (capQ t 0 : ℝ) / 2 ^ Dp) s)
      (stageSize γ (fun c t ↦ (capF c t 0 : ℝ) / 2 ^ D) (fun t ↦ (capQ t 0 : ℝ) / 2 ^ Dp)
        s) := by
  have hF : ∀ c < 3, ∀ t < 5,
      ColsNear e (fun l : Fin 150 ↦ K.stageFromEntry c (cE t) (cO t) (K.base.L * j + l))
        (sourceStage B c (stageKind t) β)
        ((capF c t 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
        ((capF c t 0 : ℝ) / 2 ^ D) := fun c hc t ht ↦
    K.colsNear_sourceStage_of_check hL hB hr he (hE t ht) (hO t ht) (hcE t ht) (hcO t ht) hc
      (hcF c hc t ht)
  have hP' : ∀ t < 2,
      ColsNear e (fun l : Fin 150 ↦ K.pressFromEntry (cE t) (K.base.L * j + l))
        (fun l ↦ columnSum B.pressure (laterMode (stageKind t)) l β)
        ((capQ t 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
        ((capQ t 0 : ℝ) / 2 ^ Dp) := fun t ht ↦
    K.colsNear_pressFromEntry_of_check hL hP hrp hep
      ((hE t (by omega)).mono (Nat.le_add_right _ 1)) (hcQ t ht)
  exact K.stageRowFrom_colsNear hw hκ hγ (idx := fun l : Fin 150 ↦ K.base.L * j + l)
    (F := fun c t ↦ sourceStage B c (stageKind t) β)
    (P := fun t l ↦ columnSum B.pressure (laterMode (stageKind t)) l β)
    (EF := fun c t ↦ (capF c t 0 : ℝ) / 2 ^ (D + 62) + (150 : ℕ) / 2 ^ (e + 1))
    (ΞF := fun c t ↦ (capF c t 0 : ℝ) / 2 ^ D)
    (EP := fun t ↦ (capQ t 0 : ℝ) / 2 ^ (Dp + 62) + (150 : ℕ) / 2 ^ (e + 1))
    (ΞP := fun t ↦ (capQ t 0 : ℝ) / 2 ^ Dp) hF hP' hs

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
