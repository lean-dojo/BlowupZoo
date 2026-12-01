/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddFields.BallRowSound
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallConvRows
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadial
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRadialConstants
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossRule
public import NavierStokes.Nonuniqueness.Exact.Forcing.CrossSector
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallCrossPrograms
public import NavierStokes.Nonuniqueness.Exact.OddFields.BallBlockPrograms
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallNode
public import NavierStokes.Nonuniqueness.Exact.Forcing.OddQRule
public import NavierStokes.Nonuniqueness.Exact.Candidates.Normalization
public import NavierStokes.Nonuniqueness.ExactCert.OddCross.ConvCheck
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.Bounds
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.EigenFields
public import NavierStokes.Nonuniqueness.ExactCert.OddFields.CoefficientSums
public import NavierStokes.Nonuniqueness.ExactCert.EigenResidual.OddSound
import FloatLib.Tactic.Interval

/-!
# The pairs `⟨Q ψ̄_a, Φ⟩` for a block of stored odd fields: the node and the rule

## Motivation

Two bounds of Hou, Wang and Yang (arXiv:2509.25116v3, Section 4.5.1) need pairings of the `25`
fields `Q ψ̄_a` with stored odd fields: the cross matrix behind `Θ_s^v ≤ 33.6` (pp. 40 and 46)
pairs them with the `25` odd inverse fields, and the centres of (4.87) (p. 43) pair them with
the stored eigenfunction. Both are computed by the same kernel on a list of `30` fields. What
do the two slots of a pair `(a, 25 + t)` of its output hold, and how far is
`∫_Ω 2^-σ ⟨Q ψ̄_a, Φ⟩` from the sums of these slots over the nodes, for any block of stored odd
fields?

## The idea

A block has `n ≤ 5` stored odd fields with data rows. The kernel runs on the `25` fields `ψ̄_a`
with zero tables and five fields without modes; the field `25 + t`, `t < n`, carries the table
of `-2^-σ` times the stored field `t`. The node theorem for a field with modes and a field
with a table (`nodeOut_cs_cross`) asks for facts about the inputs of the kernel. The entry
rows, the moment row and the rows of the `30` fields do not depend on the block. The table of
the field `25 + t` is within `ballRowError` of its exact rows, and the exact rows are bounded
by the test of the table sums; these statements hold for every stored odd field with data
rows. So the pair value is within the Cauchy-Schwarz error of `2π` times the angular integral
of `2^-σ ⟨Q ψ̄_a, Φ⟩` at the radius of the node. The radial rule for an axisymmetric integrand
sums the nodes, and its remainder is at most `2π / (10^7 · 2^σ)` when the sum of the absolute
numerators of the field is at most `16` on its grid. `Q` vanishes off the ball, so the pairing
on `ℝ³` is `2^σ` times the integral over the ball.

## Main results

* `crossPsiData_spec`, `abs_fieldTrig_crossPsi_sub_le`, `crossConvRows` (one example): the
  sector data of `30` fields and the conversion columns.
* `crossBlockTc` with `crossBlockTab_get`, `zFits_crossBlockTc`, `crossBlockTc_eq_zero_of_le`
  (all blocks): the tables of all fields of a block.
* `oddCrossRE`, `crossBlockRho`: the two errors of a node. `crossBlockRho_nonneg` (all
  arguments) and `crossBlockRho_le_of_ballRowError_le` (all sums, grids, roundings and scales,
  at the cap `2 ^ 55`): the second error is at most `5 · 10⁻¹²` when the error of the table rows
  is at most `10⁻¹²`.
* `crossBlock_node_cs` (all blocks of at most five stored odd fields with data rows of `300`
  radial modes and scale `22`, all widths, roundings, grids and scales that the row statements
  allow, all nodes and pairs; the flag and the table test of the node are hypotheses).
* `abs_integral_ball_crossBlock_sub_le` (the same blocks, with sums of absolute numerators at
  most `16` on the grid; the flags and the table tests of the `1280` nodes are hypotheses).
* `integral_inner_Q_psiOdd_eq` (all stored odd fields, all scales, no hypothesis).
* `abs_integral_ball_eigenCross_sub_le` (one example): the rule for the block of the stored
  eigenfunction.

## Relations

Uses `nodeOut_cs_cross` (`Forcing/CrossNode.lean`), `nodeOut_cs_table_diag`
(`Forcing/CrossRule.lean`), `RowSector.Valid.abs_fieldTrig_padNum_sub_le`, `crossRows_valid`,
`frame_crossCoeff_of_lt`, `frame_crossCoeff_of_not_lt`, `abs_rowCw_padNum_le`
(`Forcing/CrossSector.lean`), the table statements `ballTableRows_get`, `zFits_ballRowCoef`,
`ballRowCoef_eq_zero_of_le`, `abs_ballRowCoef_sub_reflect_le`,
`abs_tableTrig_ballRowCoef_sub_le`, `abs_ballTableExact_le`, `continuous_ballTableExact`,
`stage_abs_sum_le_of_check` (`OddFields/BallRowSound.lean`, `BallRowExact.lean`),
`BallConvRows.of_check` (`OddFields/BallConvRows.lean`), the integrand `Forcing.crossFun` with
its rotation invariance, integrability and radial function, the identities
`two_pi_mul_integral_psiOdd_crossFun_eq` and `sq_mul_integral_psiOdd_crossFun_eq` at a node and
on a sphere (`Forcing/CrossTarget.lean`, `CrossRadial.lean`), `cross_rule_constants_of_rows`
(`Forcing/CrossRadialConstants.lean`), `abs_integral_ball_sub_tabGramValue_le_of_radial`
(`Forcing/BallPairRule.lean`), `sectorQRE`, `sectorQRE_nonneg` (`Forcing/SectorQNode.lean`) and
`PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral`
(`Upstream/PDEAtlas/Analysis/MeasureTheory/Lp/InnerCombination.lean`). The programs are those
of `OddFields/BallBlockPrograms.lean`. The block of five odd inverse fields is the instance of
`OddFields/BallCrossNode.lean` (`oddCross_node_cs`, `abs_integral_ball_oddCross_sub_le`).

## What stays open

The flags and the table tests of the nodes are hypotheses here: they are the kernel checks of
the node modules of a block. The node theorem is stated for the sector data of the November
data; the general form for a valid row sector with table fields is not written. For the rule
the absolute numerators of a field must add up to at most `16` on its grid, the value of the
odd inverse fields, because the constants of the rule are proved under that condition.
-/

@[expose] public noncomputable section

open Real Finset CAS.Numerics MeasureTheory Metric
open PDE.Fluid.Stokes.Ball PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball NavierStokes.Nonuniqueness.Exact.Forcing
open NavierStokes.Nonuniqueness.Exact.OddFields NavierStokes.SpectralProfile.Eigenpair
open NavierStokes.Nonuniqueness.FiniteRank (massWidth)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

/-! ### The sector data of `30` fields -/

/-- The sector data of a block have `30` fields. -/
theorem crossPsiData_nFields : crossPsiData.nFields = 30 := rfl

/-- **The sector data of a block hold the odd sector at the strides `96`, `30`** for the
numerators of the `25` odd eigenvectors followed by `5` columns of zeros: the literal groups
are the groups of the sector with their rows, and the coefficients of the eigenvectors are at
most `2 ^ 163` by the kernel check of the odd family; the others are `0`. -/
theorem crossPsiData_spec : oddRows.Data 96 30 crossPsiNum crossPsiData where
  groups := crossPsiGroupLits_eq
  stride := rfl
  spread := rfl
  fields_le := by norm_num [crossPsiData]
  cw_le := fun k hk a _ ↦ abs_rowCw_padNum_le (m := 25) (num := oddPsiNum)
    (fun _ hb ↦ abs_le_of_cwRowOk (oddPsiCw_check ⟨k, hk⟩) hb) a

/-- **The rows of the `30` fields of a block against their frame components.** At a point
`u / v` of `[0, 1]`, for every field `a < 30`, every direction of the spherical frame and every
polar angle, the two-sided sum of the coefficients of the row is within `oddRowError` of
`1 / √(2/π)` times the frame component of the field with the coordinates `crossCoeff`: the
eigenfunction `a` for `a < 25`, and zero for the five fields without modes. It is
`RowSector.Valid.abs_fieldTrig_padNum_sub_le` with the three tests of the odd eigenvectors. -/
theorem abs_fieldTrig_crossPsi_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 30)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel crossPsiData (oddRows.nodeRow 0 u v % 2 ^ (80 * 1260))
        (oddRows.nodeRow 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf crossPsiNum 30 30) angA0Of
        angA1Of a) I θ -
      1 / √(2 / π) * oddRows.frame crossCoeff a (32 * u / v) θ I| ≤ oddRowError :=
  crossRows_valid.abs_fieldTrig_padNum_sub_le crossPsiData_spec (m := 25) (num := oddPsiNum)
    (C := oddCoeff) (δ := 1 / 2 ^ 97) (by positivity) abs_oddPsiNum_sub_le
    (fun b ↦ (sums_le_of_fieldSumsOk (oddPsiSums_check b)).1)
    (fun b ↦ (sums_le_of_fieldSumsOk (oddPsiSums_check b)).2)
    (sum_le_of_weightSumOk oddPsiWeight_check) hv huv a I θ

/-- The rows of the field `a < 25` of a block against the retained odd eigenfunction `a`, with
level 8's node rows: the hypothesis `hfa` of `nodeOut_cs_cross`. -/
theorem abs_fieldTrig_crossPsi_eigen_sub_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (a : Fin 25)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel crossPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf crossPsiNum 30 30) angA0Of
        angA1Of (a : ℕ)) I θ -
      1 / √(2 / π) * oddRows.frame oddCoeff a (32 * u / v) θ I| ≤ oddRowError := by
  have h := abs_fieldTrig_crossPsi_sub_le hv huv ⟨a, lt_trans a.isLt (by norm_num)⟩ I θ
  rw [oddRows_nodeRow,
    frame_crossCoeff_of_lt ⟨a, lt_trans a.isLt (by norm_num)⟩ a.isLt] at h
  exact h

/-- The rows of a field `25 + t` of a block are within `oddRowError` of zero, with level 8's
node rows: the hypothesis `hfb` of `nodeOut_cs_cross`. -/
theorem abs_fieldTrig_crossPsi_table_le {u v : ℕ} (hv : 0 < v) (huv : u ≤ v) (t : Fin 5)
    (I : Fin 3) (θ : ℝ) :
    |fieldTrig (psiModel crossPsiData (oddRadialValueAt 0 u v % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 u v % 2 ^ (80 * 1260)) (oddRows.cwOf crossPsiNum 30 30) angA0Of
        angA1Of (25 + (t : ℕ))) I θ| ≤ oddRowError := by
  have ht := t.isLt
  have h := abs_fieldTrig_crossPsi_sub_le hv huv ⟨25 + (t : ℕ), by omega⟩ I θ
  rw [oddRows_nodeRow, frame_crossCoeff_of_not_lt ⟨25 + (t : ℕ), by omega⟩
    (Nat.not_lt.mpr (Nat.le_add_right 25 (t : ℕ))), mul_zero, sub_zero] at h
  exact h

/-! ### The conversion columns -/

/-- **The conversion columns of the cross family are the conversion numbers of the odd layout**
on the grid `2^-60`, within one unit: the kernel check `crossConvCol_check` and the stored
exact numerators (`oddTables_sound`). -/
theorem crossConvRows :
    BallConvRows 60 (fun c j l' ↦ signedSlot massWidth (149 - j) (crossConvCol c l'))
      crossConvCol :=
  BallConvRows.of_check (g := 60) (wc := 840) (conv := EigenResidual.oddConvRows)
    (col := crossConvCol) (by norm_num)
    (fun l hl j hj ↦ EigenResidual.oddTables_sound.conv_slot l hl j hj) crossConvCol_check

/-! ### The tables of a block -/

/-- **The coefficients of the table rows of the field `a` of a block** of `n` stored odd
fields at the node `r = 32 u / v`: zero for the `25` fields `ψ̄_a`; for `a ≥ 25` the
coefficients `ballRowCoef` of the stored field `t = (a - 25) % 5` if `t < n`, and zero else. -/
def crossBlockTc (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (u v a : ℕ) (i : Fin 3) (τ : Bool)
    (q : ℕ) : ℤ :=
  if a < 25 then 0
  else if (a - 25) % 5 < n then
    ballRowCoef (fun k : Fin 3 ↦ ballCoefRow sh (crossConvCol k)
      (ballStage w r u v 300 (radOf ((a - 25) % 5)) (swOf ((a - 25) % 5)) k)) i τ q
  else 0

/-- The table rows of a field `a < 25` are zero. -/
theorem crossBlockTc_of_lt {a : ℕ} (ha : a < 25) {n w r sh : ℕ} {radOf swOf : ℕ → ℕ → ℕ}
    {u v : ℕ} : crossBlockTc n w r sh radOf swOf u v a = fun _ _ _ ↦ 0 := by
  funext i τ q
  simp only [crossBlockTc, ha, ↓reduceIte]

/-- The table rows of a field `a ≥ 25` that is not a stored field of the block are zero. -/
theorem crossBlockTc_of_ge {a n : ℕ} (ha : ¬a < 25) (hn : ¬(a - 25) % 5 < n) {w r sh : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} {u v : ℕ} :
    crossBlockTc n w r sh radOf swOf u v a = fun _ _ _ ↦ 0 := by
  funext i τ q
  simp only [crossBlockTc, ha, hn, ↓reduceIte]

/-- The table rows of a field `a ≥ 25` with `(a - 25) % 5 < n` are those of the stored field
`(a - 25) % 5` of the block. -/
theorem crossBlockTc_of_field {a n : ℕ} (ha : ¬a < 25) (hn : (a - 25) % 5 < n) {w r sh : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} {u v : ℕ} :
    crossBlockTc n w r sh radOf swOf u v a =
      ballRowCoef (fun k : Fin 3 ↦ ballCoefRow sh (crossConvCol k)
        (ballStage w r u v 300 (radOf ((a - 25) % 5)) (swOf ((a - 25) % 5)) k)) := by
  funext i τ q
  simp only [crossBlockTc, ha, hn, ↓reduceIte]

/-- The table rows of the field `25 + t`, `t < n`, of a block are those of its stored field
`t`. -/
theorem crossBlockTc_table {n t : ℕ} (ht : t < n) (ht5 : t < 5) {w r sh : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} (u v : ℕ) :
    crossBlockTc n w r sh radOf swOf u v (25 + t) =
      ballRowCoef (fun k : Fin 3 ↦ ballCoefRow sh (crossConvCol k)
        (ballStage w r u v 300 (radOf t) (swOf t) k)) := by
  have hidx : (25 + t - 25) % 5 = t := by omega
  rw [crossBlockTc_of_field (a := 25 + t) (n := n) (by omega) (by omega), hidx]

/-- The table of a field `a < 25` of a block is the zero table. -/
theorem crossBlockTab_of_lt {a : ℕ} (ha : a < 25) {n w r sh : ℕ} {radOf swOf : ℕ → ℕ → ℕ}
    {u v : ℕ} : crossBlockTab n w r sh radOf swOf u v a = zeroTable := by
  simp only [crossBlockTab, ha, ↓reduceIte]

/-- The table of a field `a ≥ 25` that is not a stored field of the block is the zero
table. -/
theorem crossBlockTab_of_ge {a n : ℕ} (ha : ¬a < 25) (hn : ¬(a - 25) % 5 < n) {w r sh : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} {u v : ℕ} :
    crossBlockTab n w r sh radOf swOf u v a = zeroTable := by
  simp only [crossBlockTab, ha, hn, ↓reduceIte]

/-- The table of a field `a ≥ 25` with `(a - 25) % 5 < n` holds the rows of the stored field
`(a - 25) % 5` of the block. -/
theorem crossBlockTab_of_field {a n : ℕ} (ha : ¬a < 25) (hn : (a - 25) % 5 < n) {w r sh : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} {u v : ℕ} :
    crossBlockTab n w r sh radOf swOf u v a =
      ballTableRows w r sh u v 300 crossConvCol (radOf ((a - 25) % 5))
        (swOf ((a - 25) % 5)) := by
  simp only [crossBlockTab, ha, hn, ↓reduceIte]

/-- **The tables of the kernel are the packed rows of `crossBlockTc`**, for every block and
every field `a`: the hypothesis `htab` of `nodeOut_cs_cross`. -/
theorem crossBlockTab_get (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (u v a : ℕ) (i : Fin 3)
    (τ : Bool) :
    (crossBlockTab n w r sh radOf swOf u v a).get i τ =
      zPack 128 601 (crossBlockTc n w r sh radOf swOf u v a i τ) := by
  by_cases ha : a < 25
  · rw [crossBlockTab_of_lt ha, crossBlockTc_of_lt ha]
    exact zeroTable_get i τ
  · by_cases hn : (a - 25) % 5 < n
    · rw [crossBlockTab_of_field ha hn, crossBlockTc_of_field ha hn]
      exact ballTableRows_get w r sh u v 300 crossConvCol _ _ i τ
    · rw [crossBlockTab_of_ge ha hn, crossBlockTc_of_ge ha hn]
      exact zeroTable_get i τ

/-- **The rows vanish from the slot `601`**, for every block and every field `a`: the
hypothesis `htsupp` of `nodeOut_cs_cross`. -/
theorem crossBlockTc_eq_zero_of_le (n w r sh : ℕ) (radOf swOf : ℕ → ℕ → ℕ) (u v a : ℕ)
    (i : Fin 3) (τ : Bool) {q : ℕ} (hq : 601 ≤ q) :
    crossBlockTc n w r sh radOf swOf u v a i τ q = 0 := by
  by_cases ha : a < 25
  · simp only [crossBlockTc, ha, ↓reduceIte]
  · by_cases hn : (a - 25) % 5 < n
    · rw [crossBlockTc_of_field ha hn]
      exact ballRowCoef_eq_zero_of_le _ i τ hq
    · simp only [crossBlockTc, ha, hn, ↓reduceIte]

/-- The test of the table sums of a node, for one stored field of a block. -/
theorem ballTableAbsOk_of_crossBlockAbsOk {n w r sh cap : ℕ} {radOf swOf : ℕ → ℕ → ℕ}
    {p i : ℕ} (habs : crossBlockAbsOk n w r sh cap radOf swOf p i = true) {t : ℕ}
    (ht : t < n) :
    ballTableAbsOk w r sh (gramNodeU p i) (gramNodeV 40 i) 300 crossConvCol (radOf t) (swOf t)
      cap = true := by
  unfold crossBlockAbsOk at habs
  exact CAS.Numerics.natAll_spec habs ht

/-- **The rows fit signed slots of `128` bits**, for every field `a` of a block, at a node
whose test of the table sums passes with a cap of at most `2 ^ 126`: the hypothesis `htfit` of
`nodeOut_cs_cross`. A zero row fits, and the rows of a stored field fit by
`zFits_ballRowCoef`. -/
theorem zFits_crossBlockTc {n w r sh cap : ℕ} {radOf swOf : ℕ → ℕ → ℕ} {p i : ℕ}
    (hcap : cap ≤ 2 ^ 126) (habs : crossBlockAbsOk n w r sh cap radOf swOf p i = true) (a : ℕ)
    (k : Fin 3) (τ : Bool) :
    ZFits 128 601
      (crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i) a k τ) := by
  by_cases ha : a < 25
  · rw [crossBlockTc_of_lt ha]
    exact zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp
  · by_cases hn : (a - 25) % 5 < n
    · rw [crossBlockTc_of_field ha hn]
      exact zFits_ballRowCoef hcap (ballTableAbsOk_of_crossBlockAbsOk habs hn) k τ
    · rw [crossBlockTc_of_ge ha hn]
      exact zFits_of_abs_le (g := 0) (by norm_num) fun _ _ ↦ by simp

/-! ### The two errors of a node -/

/-- The rounding of the pairings of the kernel of the cross pairs: rows with sums of absolute
values at most `4`, field rows within `1` unit of their reflections and entry rows with the
cap `12`, so rows of `Q ψ` within `37 = 1 + 3 · 1 · 12` units, and table rows equal to their
reflections. It is `sectorQRE 4`, the rounding of the odd Gram family (`oddCrossRE_eq`). -/
def oddCrossRE : ℝ := tableRoundErr 4 4 (1 + 3 * 1 * 12 + 642 * 0)

/-- The rounding of the pairings of the cross family is `sectorQRE` for rows with sums of
absolute values at most `4`, the rounding of the Gram family of the fields `Q ψ̄_a` of the odd
sector: the two expressions differ by the arithmetic `1 + 3 · 1 · 12 + 642 · 0 = 37`. -/
theorem oddCrossRE_eq : oddCrossRE = sectorQRE 4 := by
  unfold oddCrossRE sectorQRE
  norm_num

/-- The rounding of the pairings is nonnegative: `sectorQRE_nonneg` at `4`. -/
theorem oddCrossRE_nonneg : 0 ≤ oddCrossRE := by
  rw [oddCrossRE_eq]
  exact sectorQRE_nonneg (by norm_num)

/-- **The pointwise error of the rows of a field of a block at a node**, for stored fields
whose absolute numerators add up to at most `S` on the grid `2^-D`, with the rounding `2^r`
of the first stage, the scale `2^-σ` and the cap `cap` of the table sums: the error
`qRowsError` of the entry rows, `oddRowError` of the field rows, `ballRowError` of the table
rows, the caps `2` and `12`, and the bound `cap / 2^47 + ballRowError` of the exact tables. -/
def crossBlockRho (S D r σ cap : ℕ) : ℝ :=
  tableRowErr qRowsError oddRowError (ballRowError S 300 D r 60 σ) 2 12
    ((cap : ℝ) / 2 ^ 47 + ballRowError S 300 D r 60 σ)

/-- The pointwise error of the rows is nonnegative, for all arguments: the three errors of the
rows are (`qRowsError_nonneg`, `oddRowError_nonneg`, `ballRowError_nonneg`). -/
theorem crossBlockRho_nonneg (S D r σ cap : ℕ) : 0 ≤ crossBlockRho S D r σ cap := by
  have hε := ballRowError_nonneg S 300 D r 60 σ
  have h1 := qRowsError_nonneg
  have h2 := oddRowError_nonneg
  have h3 := Real.sqrt_nonneg (2 * π)
  unfold crossBlockRho tableRowErr
  positivity

/-- **The pointwise error of the rows of a field of a block is at most `5 · 10⁻¹²`**, when the
error of its table rows is at most `10⁻¹²` and the cap of the table sums is `2 ^ 55`, for every
sum `S` of the numerators, grid `D`, rounding `r` and scale `σ`: the errors `8 · 10⁻¹⁴` of the
entry rows and `5 · 10⁻¹⁴` of the field rows against the caps `2` and `12`, and `√(2π) ≤ 2.6`
times the error of the table rows. -/
theorem crossBlockRho_le_of_ballRowError_le {S D r σ : ℕ}
    (h : ballRowError S 300 D r 60 σ ≤ 1 / 10 ^ 12) :
    crossBlockRho S D r σ (2 ^ 55) ≤ 5 / 10 ^ 12 := by
  have h0 := ballRowError_nonneg S 300 D r 60 σ
  have h1 := qRowsError_le
  have h2 := oddRowError_le
  have h2' := oddRowError_nonneg
  have hs : √(2 * π) ≤ 26 / 10 := by interval
  unfold crossBlockRho tableRowErr
  -- the cap is a natural number in the definition of the error
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have a1 : qRowsError * 2 ≤ 8 / 10 ^ 14 * 2 := mul_le_mul_of_nonneg_right h1 (by norm_num)
  have a2 : 3 * (12 + qRowsError) * oddRowError ≤ 3 * (12 + 8 / 10 ^ 14) * (5 / 10 ^ 14) :=
    mul_le_mul (by linarith) h2 h2' (by positivity)
  have a3 : √(2 * π) * ballRowError S 300 D r 60 σ ≤ 26 / 10 * (1 / 10 ^ 12) :=
    mul_le_mul hs h h0 (by norm_num)
  have a4 : (799 : ℝ) / 2 ^ 56 + (2 ^ 55 / 2 ^ 47 + 1 / 10 ^ 12 + 1 / 10 ^ 12) / 2 ^ 60 +
      (8 / 10 ^ 14 * 2 + 3 * (12 + 8 / 10 ^ 14) * (5 / 10 ^ 14)) + 26 / 10 * (1 / 10 ^ 12) ≤
      5 / 10 ^ 12 := by interval
  linarith

/-! ### The node -/

/-- **The kernel of the pairs of a block at a node of the rule.** Let a block have `n` stored
odd fields `Bof t` of scale `22` with `300` radial modes, with data rows `radOf t`, `swOf t` on
the grid `2^-D` in slots of `w` bits whose absolute numerators pass `stageAbsSumCheck w S`, and
let the rounding `2^r`, the shift `sh` and the scale `2^-σ` satisfy the conditions of the row
statements. At node `i` of panel `p` of the rule with `40` panels, if the flag of
`crossBlockOut … p i` is `1` and the test `crossBlockAbsOk` of the table sums passes with a cap
of at most `2 ^ 126`, then for an eigenfunction `a < 25` and a stored field `t < n` the value
`K` of the pair `(a, 25 + t)` is within
`oddCrossRE + √6 ρ (√(K_aa + oddCrossRE) + √(K_bb + oddCrossRE)) + 6 ρ²`, with
`ρ = crossBlockRho S D r σ cap`, of `2π ∫₀^π 2^-σ ⟨Q ψ̄_a, Φ_t⟩ sin θ dθ` at the radius of the
node, and the two diagonal values plus `oddCrossRE` are nonnegative. It is `nodeOut_cs_cross`
and `nodeOut_cs_table_diag` with the rows of the fields, the tables and the node identity of
the integrand. -/
theorem crossBlock_node_cs {n w r D d S σ sh cap : ℕ} {radOf swOf : ℕ → ℕ → ℕ}
    {Bof : ℕ → CandidateCoefficients 300 150}
    (hB : ∀ t < n, OddFields.FieldRows (Bof t) D w d (radOf t) (swOf t))
    (hs : ∀ t < n, (Bof t).scale = 22) (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (hd : 4 * (2 * 300 * 2 ^ 63) * d < 2 ^ w) (hsh : sh + 47 = (D - r) + 60 + σ)
    (hsh₁ : 37 ≤ sh) (hsh₂ : sh < 368)
    (hS : ∀ t < n, stageAbsSumCheck w S (radOf t) (swOf t) = true) (hcap : cap ≤ 2 ^ 126)
    {p : ℕ} (hp : p < 40) (i : Fin 32)
    (hflag : slot 128 (30 * (30 + 1)) (crossBlockOut n w r sh radOf swOf p i) = 1)
    (habs : crossBlockAbsOk n w r sh cap radOf swOf p i = true) (a : Fin 25) {t : ℕ}
    (ht : t < n) (ht5 : t < 5) :
    |tabPairValue 30 (crossBlockOut n w r sh radOf swOf p i) a (25 + t) -
        2 * π * ∫ θ in (0 : ℝ)..π,
          crossFun compensation 32 (oddPsiFun a) (Bof t) σ
            (point (radialRule.panelNode 0 32 40 p i) θ 0) * sin θ| ≤
      oddCrossRE + √6 * (crossBlockRho S D r σ cap *
          √(tabPairValue 30 (crossBlockOut n w r sh radOf swOf p i) a a + oddCrossRE) +
        crossBlockRho S D r σ cap *
          √(tabPairValue 30 (crossBlockOut n w r sh radOf swOf p i) (25 + t) (25 + t) +
            oddCrossRE)) +
        6 * crossBlockRho S D r σ cap * crossBlockRho S D r σ cap ∧
    0 ≤ tabPairValue 30 (crossBlockOut n w r sh radOf swOf p i) a a + oddCrossRE ∧
    0 ≤ tabPairValue 30 (crossBlockOut n w r sh radOf swOf p i) (25 + t) (25 + t) +
      oddCrossRE := by
  obtain ⟨hu, hv, -⟩ := gramNode_bounds hp i
  obtain ⟨-, -, huv⟩ := gramNode_spec (P := 40) hp i
  have ha25 := a.isLt
  -- the inputs of the kernel: the entry rows, the sector data, the moment row
  have hER := entryRowsAt_compensation (u := gramNodeU p i) (v := gramNodeV 40 i) hv
  have hin := crossRows_valid.nodeInputs_of crossPsiData_spec
    (row0 := oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (row1 := oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
    (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hER.q_eq hER.q_fits
    hER.q_supp gramMomentZ_eq abs_momentFixed48_le
  have hQ : ∀ s, IsTwoSided 300 (entryKind s)
      fun x ↦ (entryRowCoeff (gramNodeU p i) (gramNodeV 40 i) s x : ℝ) := fun s ↦ by
    have h := hER.twoSided s
    rw [compensation_isSin] at h
    exact h
  have hE : ∀ s, ∀ θ ∈ Set.Icc 0 π,
      |entrySum entryKind (entryRowCoeff (gramNodeU p i) (gramNodeV 40 i)) s θ -
        2 * compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ| ≤
      qRowsError := fun s θ _ ↦ by
    have h := hER.abs_sub_le s θ
    rw [compensation_isSin] at h
    exact h
  have hEc : ∀ s, Continuous fun θ ↦
      compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ := fun s ↦
    compensation.continuous_normalizedEntry_right s _
  have hfc : ∀ I : Fin 3, Continuous fun θ ↦
      oddRows.frame oddCoeff a (32 * gramNodeU p i / gramNodeV 40 i) θ I := fun I ↦
    oddRows.continuous_frame oddCoeff a _ I
  have hflag' : slot 128 (crossPsiData.nFields * (crossPsiData.nFields + 1))
      (forcingNodeOut entryKind crossPsiData
        (nodeEntryRows (gramNodeU p i) (gramNodeV 40 i)) gramMomentZ
        (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
        (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
        (crossBlockTab n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i)) (2 ^ 57)
        (12 * 2 ^ 52) (2 ^ 58)) = 1 := by
    rw [crossPsiData_nFields]
    unfold crossBlockOut crossBlockNodeOut at hflag
    exact hflag
  -- the stored field `t` at the node
  have habst : ballTableAbsOk w r sh (gramNodeU p i) (gramNodeV 40 i) 300 crossConvCol
      (radOf t) (swOf t) cap = true := ballTableAbsOk_of_crossBlockAbsOk habs ht
  have hSt : ∀ c : Fin 3, ∑ l : Fin 150, ∑ k : Fin (stageCount 300 c),
      |(signedSlot w l (stageData w 300 (radOf t) (swOf t) c k) : ℝ)| ≤ (S : ℝ) :=
    fun c ↦ stage_abs_sum_le_of_check (hS t ht) c
  have hrow : ∀ (u' v' : ℕ), 0 < u' → 0 < v' → ∀ (k : Fin 3) (θ : ℝ),
      |tableTrig (ballRowCoef fun j : Fin 3 ↦ ballCoefRow sh (crossConvCol j)
          (ballStage w r u' v' 300 (radOf t) (swOf t) j)) k θ -
        (Bof t).ballTableExact σ u' v' k θ| ≤ ballRowError S 300 D r 60 σ :=
    fun u' v' hu' hv' k θ ↦ abs_tableTrig_ballRowCoef_sub_le (hB t ht) (hs t ht) le_rfl hr hrw
      hrD hd crossConvRows hsh hsh₁ hsh₂ hSt hu' hv' k θ
  have hεt : 0 ≤ ballRowError S 300 D r 60 σ := ballRowError_nonneg S 300 D r 60 σ
  have htcb : ∀ (k : Fin 3) (τ' : Bool), ∀ x < 601,
      |(crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i) (25 + t) k τ' x :
          ℝ) -
        (if τ' then
          -(crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i) (25 + t) k τ'
            (600 - x) : ℝ)
        else
          (crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i) (25 + t) k τ'
            (600 - x) : ℝ))| ≤
      0 := fun k τ' x hx ↦ by
    rw [crossBlockTc_table ht ht5]
    exact abs_ballRowCoef_sub_reflect_le _ k τ' hx
  have hpb : ∀ (I : Fin 3), ∀ x < 199,
      |(psiModel crossPsiData
          (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
          (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
          (oddRows.cwOf crossPsiNum 30 crossPsiData.nFields) angA0Of angA1Of (25 + t) I
          x : ℝ) -
        (if compIsSin I then
          -(psiModel crossPsiData
            (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
            (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
            (oddRows.cwOf crossPsiNum 30 crossPsiData.nFields) angA0Of angA1Of (25 + t) I
            (198 - x) : ℝ)
        else
          (psiModel crossPsiData
            (oddRadialValueAt 0 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
            (oddRadialValueAt 1 (gramNodeU p i) (gramNodeV 40 i) % 2 ^ (80 * 1260))
            (oddRows.cwOf crossPsiNum 30 crossPsiData.nFields) angA0Of angA1Of (25 + t) I
            (198 - x) : ℝ))| ≤ 1 := fun I x hx ↦
    psiModel_reflect_le crossPsiData _ _ _ (25 + t) I hx
  have hbn : 25 + t < crossPsiData.nFields := by
    rw [crossPsiData_nFields]
    omega
  -- the pair `(a, 25 + t)`
  have h := nodeOut_cs_cross
    (tab := crossBlockTab n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i))
    (tcOf := crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i)) (α := 2)
    (γ := 12) (ω := 4)
    hin (fun k _ ↦ abs_momentFixed48_sub_le k) hQ
    (fun a' k τ ↦ crossBlockTab_get n w r sh radOf swOf _ _ a' k τ)
    (fun a' k τ ↦ zFits_crossBlockTc hcap habs a' k τ)
    (fun a' k τ x hx ↦ crossBlockTc_eq_zero_of_le n w r sh radOf swOf _ _ a' k τ hx)
    hflag' (by norm_num) (by norm_num) (by norm_num) (a := (a : ℕ)) (b := 25 + t)
    (by omega) hbn
    (E := fun s θ ↦
      compensation.normalizedEntry s (gramNodeU p i * π / (2 * gramNodeV 40 i)) θ)
    (fa := fun θ I ↦ oddRows.frame oddCoeff a (32 * gramNodeU p i / gramNodeV 40 i) θ I)
    (tb := fun k θ ↦ (Bof t).ballTableExact σ (gramNodeU p i) (gramNodeV 40 i) k θ)
    (cψ := 1 / √(2 / π)) (εQ := qRowsError) (εψ := oddRowError)
    (εt := ballRowError S 300 D r 60 σ)
    (τ := (cap : ℝ) / 2 ^ 47 + ballRowError S 300 D r 60 σ) (Dp := 1) (Dt := 0)
    hEc hfc (fun k ↦ continuous_ballTableExact (Bof t) σ _ _ k) hE
    (fun I θ _ ↦ abs_fieldTrig_crossPsi_eigen_sub_le hv huv a I θ)
    (fun I θ _ ↦ abs_fieldTrig_crossPsi_table_le hv huv ⟨t, ht5⟩ I θ)
    (fun k θ _ ↦ by
      rw [crossBlockTc_of_lt ha25, tableTrig_zero, abs_zero]
      exact hεt)
    (fun k θ _ ↦ by
      rw [crossBlockTc_table ht ht5]
      exact hrow _ _ hu hv k θ)
    (fun k θ _ ↦ abs_ballTableExact_le (hB t ht) (hs t ht) le_rfl hr hrw hrD hd crossConvRows
      hsh hsh₁ hsh₂ hSt hu hv habst k θ)
    (fun I x hx ↦ psiModel_reflect_le crossPsiData _ _ _ (a : ℕ) I hx) hpb
    (fun k τ' x _ ↦ by
      rw [crossBlockTc_of_lt ha25]
      simp)
    htcb
  -- the diagonal value of the field `25 + t`
  have hdiag := nodeOut_cs_table_diag
    (tab := crossBlockTab n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i))
    (tcOf := crossBlockTc n w r sh radOf swOf (gramNodeU p i) (gramNodeV 40 i)) (γ := 12)
    (ω := 4) (Dp := 1) (Dt := 0) hin (fun k _ ↦ abs_momentFixed48_sub_le k) hQ
    (fun a' k τ ↦ crossBlockTab_get n w r sh radOf swOf _ _ a' k τ)
    (fun a' k τ ↦ zFits_crossBlockTc hcap habs a' k τ)
    (fun a' k τ x hx ↦ crossBlockTc_eq_zero_of_le n w r sh radOf swOf _ _ a' k τ hx)
    hflag' (by norm_num) (by norm_num) hbn hpb htcb
  rw [crossPsiData_nFields] at h hdiag
  rw [two_pi_mul_integral_psiOdd_crossFun_eq hp i σ a (Bof t), sub_neg_eq_add]
  unfold crossBlockOut crossBlockNodeOut oddCrossRE crossBlockRho
  exact ⟨h.1, h.2, hdiag⟩

/-! ### The integral over the ball -/

/-- **The integral of a pair of a block from its node family.** Let a block be as in
`crossBlock_node_cs`, with absolute numerators that add up to at most `16` on the grid
(`S / 2^D ≤ 16`), and let the flag of the kernel be `1` and the test of the table sums pass at
all `1280` nodes. Then for an eigenfunction `a` and a stored field `t < n` the integral
`∫_{B(0,32)} 2^-σ ⟨Q ψ̄_a, Φ_t⟩` is within
`tabGramError oddCrossRE (crossBlockRho S D r σ cap) G_aa G_bb + 2π / (10^7 · 2^σ)` of `G_ab`,
with `G = tabGramValue 30` of the outputs of the block and `b = 25 + t`. It is
`abs_integral_ball_sub_tabGramValue_le_of_radial` with `crossBlock_node_cs` and the constants
of the rule for the field (`cross_rule_constants_of_rows`). -/
theorem abs_integral_ball_crossBlock_sub_le {n w r D d S σ sh cap : ℕ}
    {radOf swOf : ℕ → ℕ → ℕ} {Bof : ℕ → CandidateCoefficients 300 150}
    (hB : ∀ t < n, OddFields.FieldRows (Bof t) D w d (radOf t) (swOf t))
    (hs : ∀ t < n, (Bof t).scale = 22) (hr : 1 ≤ r) (hrw : r + 127 = w) (hrD : r ≤ D)
    (hd : 4 * (2 * 300 * 2 ^ 63) * d < 2 ^ w) (hsh : sh + 47 = (D - r) + 60 + σ)
    (hsh₁ : 37 ≤ sh) (hsh₂ : sh < 368)
    (hS : ∀ t < n, stageAbsSumCheck w S (radOf t) (swOf t) = true) (hcap : cap ≤ 2 ^ 126)
    (hSD : (S : ℝ) / 2 ^ D ≤ 16)
    (hflags : ∀ p < 40, ∀ i < 32,
      slot 128 (30 * (30 + 1)) (crossBlockOut n w r sh radOf swOf p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, crossBlockAbsOk n w r sh cap radOf swOf p i = true)
    (a : Fin 25) {t : ℕ} (ht : t < n) (ht5 : t < 5) :
    |(∫ x in ball (0 : ℝ^3) 32, crossFun compensation 32 (oddPsiFun a) (Bof t) σ x) -
        tabGramValue 30 (crossBlockOut n w r sh radOf swOf) a (25 + t)| ≤
      tabGramError oddCrossRE (crossBlockRho S D r σ cap)
          (tabGramValue 30 (crossBlockOut n w r sh radOf swOf) a a)
          (tabGramValue 30 (crossBlockOut n w r sh radOf swOf) (25 + t) (25 + t)) +
        2 * π * (1 / (10 ^ 7 * 2 ^ σ)) := by
  have hnode := fun (p : ℕ) (hp : p < 40) (i : Fin 32) ↦
    crossBlock_node_cs hB hs hr hrw hrD hd hsh hsh₁ hsh₂ hS hcap hp i (hflags p hp i i.isLt)
      (habs p hp i i.isLt) a ht ht5
  -- the constants of the rule for the field
  obtain ⟨B₆₄, D₁, c, h64, h1, hc, hc'⟩ :=
    cross_rule_constants_of_rows (hB t ht) (hs t ht) (hS t ht) hSD σ a
  have hmain := abs_integral_ball_sub_tabGramValue_le_of_radial
    (isInvariantUnderAxisRotation_crossFun compensation 32
      (isEquivariantUnderAxisRotation_oddPsiFun a) (Bof t) σ)
    (integrableOn_ball_crossFun_of_continuous compensation radialDirichlet_compensation
      (R₀ := 32) (by norm_num) (continuous_oddPsiFun a) (Bof t)
      (by rw [hs t ht]; norm_num) σ 32)
    (contDiff_crossRadialFun compensation (fun m : Fin 1260 ↦ (oddMode m).kind)
      (fun m : Fin 1260 ↦ (oddMode m).degree) oddRoot (fun m ↦ oddCoeff m a) (Bof t) σ)
    (fun _ hr' ↦ sq_mul_integral_psiOdd_crossFun_eq σ a (Bof t) hr')
    h64 h1 hc 30 (crossBlockOut n w r sh radOf swOf) (a : ℕ) (25 + t) oddCrossRE_nonneg
    (crossBlockRho_nonneg S D r σ cap)
    (fun p hp i ↦ (hnode p hp i).1) (fun p hp i ↦ (hnode p hp i).2.1)
    (fun p hp i ↦ (hnode p hp i).2.2)
  exact hmain.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc' (by positivity)))

/-! ### The pairing on `ℝ³` -/

/-- **The pairing of `Q ψ̄_a` with a stored odd field is an integral over the ball**, for every
stored odd field `B` and every scale: `∫ ⟨Q ψ̄_a, Φ⟩ = 2^σ ∫_Ω 2^-σ ⟨Q ψ̄_a, Φ⟩` with the
smooth function `oddPsiFun a` of the retained odd eigenfunction on the right. `Q` vanishes
outside `Ω = B(0, 32)`, where `ψ̄_a` is its smooth function almost everywhere. -/
theorem integral_inner_Q_psiOdd_eq {M' L' : ℕ} (a : Fin 25) (B : CandidateCoefficients M' L')
    (σ : ℕ) :
    ∫ x, ⟪Q x (psiOdd a x), B.cartesianVelocity x⟫ =
      2 ^ σ * ∫ x in ball (0 : ℝ^3) 32, crossFun compensation 32 (oddPsiFun a) B σ x := by
  have h := PDE.Analysis.integral_inner_smul_apply_left_eq_setIntegral (μ := volume)
    (A := fun x ↦ ⇑(Q x)) Q_apply_eq_zero_of_notMem_ball 1 (psiOdd_ae a)
    (Filter.EventuallyEq.refl _ B.cartesianVelocity)
  simp only [one_smul, one_mul] at h
  have h2 : (2 : ℝ) ^ σ ≠ 0 := by positivity
  have hpt : ∀ x : ℝ^3, crossFun compensation 32 (oddPsiFun a) B σ x =
      ⟪Q x (oddPsiFun a x), B.cartesianVelocity x⟫ / 2 ^ σ := fun _ ↦ rfl
  have hI : (2 : ℝ) ^ σ * ∫ x in ball (0 : ℝ^3) 32,
        crossFun compensation 32 (oddPsiFun a) B σ x =
      ∫ x in ball (0 : ℝ^3) 32, ⟪Q x (oddPsiFun a x), B.cartesianVelocity x⟫ := by
    simp only [hpt]
    rw [integral_div, ← mul_div_assoc, mul_div_cancel_left₀ _ h2]
  rw [hI]
  exact h

/-! ### The block of the stored eigenfunction -/

/-- The kernel of the block of the eigenfunction is the kernel of a block of one stored field
with the rows of the eigenfunction in slots of `202` bits, the rounding `2 ^ 75` and the shift
`71`: both sides are the same program. -/
theorem eigenCrossOut_eq :
    eigenCrossOut =
      crossBlockOut 1 202 75 71 (fun _ ↦ OddFields.eigenRad) (fun _ ↦ OddFields.eigenSw) :=
  rfl

/-- The test of the table sums of the block of the eigenfunction is the test of a block of one
stored field with the cap `2 ^ 55`: both sides are the same program. -/
theorem eigenCrossAbsOk_eq :
    eigenCrossAbsOk =
      crossBlockAbsOk 1 202 75 71 (2 ^ 55) (fun _ ↦ OddFields.eigenRad)
        (fun _ ↦ OddFields.eigenSw) :=
  rfl

/-- **The integral of the pair of `Q ψ̄_a` with the stored eigenfunction from the node family
of its block.** Let the flag of the kernel be `1` and the test of the table sums pass at all
`1280` nodes of the block of the eigenfunction. Then for every `a` the integral
`∫_{B(0,32)} 2^-6 ⟨Q ψ̄_a, v_raw⟩` is within
`tabGramError oddCrossRE (crossBlockRho (2^126) 127 75 6 (2^55)) G_aa G_bb + 2π / (10^7 · 2^6)`
of `G_ab`, with `G = tabGramValue 30` of the outputs of the block and `b = 25`. It is
`abs_integral_ball_crossBlock_sub_le` for the block of one field: the data rows of the
eigenfunction are on the grid `2^-127` in slots of `202` bits, and its absolute numerators add
up to at most `2^126`, so `S / 2^D = 1/2`. -/
theorem abs_integral_ball_eigenCross_sub_le
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (30 * (30 + 1)) (eigenCrossOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, eigenCrossAbsOk p i = true) (a : Fin 25) :
    |(∫ x in ball (0 : ℝ^3) 32,
          crossFun compensation 32 (oddPsiFun a) rawEigenfunction 6 x) -
        tabGramValue 30 eigenCrossOut a 25| ≤
      tabGramError oddCrossRE (crossBlockRho (2 ^ 126) 127 75 6 (2 ^ 55))
          (tabGramValue 30 eigenCrossOut a a) (tabGramValue 30 eigenCrossOut 25 25) +
        2 * π * (1 / (10 ^ 7 * 2 ^ 6)) := by
  rw [eigenCrossOut_eq] at hflags ⊢
  rw [eigenCrossAbsOk_eq] at habs
  have h := abs_integral_ball_crossBlock_sub_le (n := 1) (w := 202) (r := 75) (D := 127)
    (d := 2 ^ 119) (S := 2 ^ 126) (σ := 6) (sh := 71) (cap := 2 ^ 55)
    (radOf := fun _ ↦ OddFields.eigenRad) (swOf := fun _ ↦ OddFields.eigenSw)
    (Bof := fun _ ↦ rawEigenfunction)
    (fun _ _ ↦ OddFields.eigenFieldRows) (fun _ _ ↦ rawEigenfunction_scale)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun _ _ ↦ OddFields.eigenAbsSum_check)
    (Nat.pow_le_pow_right (by norm_num) (by norm_num)) (by norm_num) hflags habs a
    (t := 0) (by norm_num) (by norm_num)
  -- the field of the table is the field `25 + 0` of the list
  rw [Nat.add_zero] at h
  exact h

end NavierStokes.Nonuniqueness.Exact.November
