/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LeafFacts
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSums
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The twenty rounded leaves of the November record of the operator rows

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) follows from one record `OpLeafNear` for each
of the 27 leaves of the row program, at every mesh row of every field
(`opRowsNear_of_leafRecords`). Twenty of the leaves are a series of a vector of scalars on a
family of stored angular rows, rounded to the grid `2^-80`: the leaves `3` to `12` of a field
and `13` to `22` of the profile. Do they satisfy `OpLeafNear` with the distance `2^-43` and
with the size of the cap of their kernel check?

## The idea

There are two kinds of rounded leaves, a series of a field on 150 columns and 601 slots and a
series of the profile on 350 columns and 1401 slots. Each kind is treated once, for every
vector and every family, and the four statements of the record come as follows.

* The leaf as a packed row. The vector of scalars is the packed row of its integers
  (`opKernel_scalars_eq_zPack`). The integers are at most `2^103` by the guards of the row
  check and the entries of the stored rows at most `2^99` by their kernel check, so every sum
  of products fits a slot of 224 bits with the rounding offset, and the general statement on
  a rounded series gives the entries `(∑_c x_c Λ_c k + 2^79) / 2^80`.
* The parity. Rounding keeps a zero, so a nonzero entry sits at a slot where a stored row is
  not zero, and the stored rows of a family are supported on the slots of one parity.
* The size. The kernel check of the row caps the sum of the absolute values of the leaf; a
  crude bound `2^300` of the entries makes the cap a statement about the integers.
* The distance. The leaf theorem of the leaf takes a record `SeriesNear` of its series: the
  summed distance `E` and size `Hs` of the vector, the factor `A` of the sums of the stored
  rows and the distance `2^-81` of a stored entry from the exact row. It gives
  `E A + Hs (n 2^-81) + n 2^-81` for `n` slots. For each of the twenty leaves this number is
  at most `2^-43`, a comparison of rational numbers.

The names of the record (`opLeafRow`, `opVecExact`, `opProfVecExact`, `opFieldSeries`,
`opProfSeries`) are unfolded by rewriting, not by the kernel: each leaf states that its exact
vector is the vector of its leaf theorem as an equation proved by `simp only`.

## Main results

For the record `opKernel` (scope: one example, the November data), every field `j` and every
mesh row `i`:

* `opLeaf_field_packed`, `opLeaf_prof_packed`: a rounded leaf of a field (vectors `v < 12`,
  families `f < 13`) and of the profile (vectors `17 ≤ v < 23`, families `f < 7`) is the
  packed row of the rounded sums `opFieldSeries`, `opProfSeries`.
* `opLeafNear_fieldSeries`, `opLeafNear_profSeries`: the two kinds. The record `OpLeafNear`
  of a rounded leaf from the form of the leaf in the program, its length, grid and parity, and
  a bound `ε` of its distance from the exact leaf.
* `opLeafNear_field`, `opLeafNear_prof`: the record `OpLeafNear` of a rounded leaf from its
  leaf theorem, the distance of the entries `angEntry` of its family from exact rows, the
  exact vector of the leaf theorem and the comparison of its number with `ε`.
* `opLeafEps_series`: `opLeafEps l = 2^-43` for `3 ≤ l ≤ 22`.
* `opLeafNear_fieldValues` (leaves `3` to `8`), `opLeafNear_fieldDerivs` (`9` to `12`),
  `opLeafNear_profValues` (`13` to `18`), `opLeafNear_profDerivs` (`19` to `22`): the leaves in
  four groups, with the distance `2^-43`.
* `opLeafNear_series`: the twenty leaves `3 ≤ l ≤ 22` satisfy
  `OpLeafNear j i l (opLeafRow i j l) (opLeafEps l) (opLeafSize l)`.

## Relations

`OpLeafNear` (`ExactCert/OperatorRows/RowNear.lean`); `opFieldSeries`, `opProfSeries`,
`opLeafRow`, `opLeafEps`, `opLeafSize`, `opVecRow`, `opVecExact`, `opProfVecExact`,
`opStageExact`, `opProfExact`, `opVecErr`, `opVecSize` (`NodeDefs.lean`); `vecExact`,
`profVecExact` (`Exact/InverseResidual/OperatorVecDefs.lean`); `opKernel_scalars_eq_zPack`,
`zFits_opVecRow` (`NodeVectors.lean`); `opKernel_lam_lt`, `opKernel_plam_lt`,
`abs_opVecRow_field_le`, `abs_opVecRow_prof_le`, `opLeaf_size`, `opSeriesNear_field`,
`opSeriesNear_prof` (`LeafFacts.lean`; the last two give the record `SeriesNear` of a series
from the distance `2^-81` of the entries of its family from exact rows);
`opKernel_lam_size`, `opKernel_plam_size`, `opLamFScale`, `opLamPScale`,
`signedSlot_opKernel_lam_parity`, `signedSlot_opKernel_plam_parity`,
`opBinomField_centralBinom`, `opBinomProfile_centralBinom` (`AngularNear.lean`). General
statements of `Exact/InverseResidual/`: `abs_round_series_le`,
`OperatorKernel.leafU_seriesOf_zPack`, `leafU_pseries_zPack`, `leaf_three` to
`leaf_twentyTwo` (`OperatorLeafSpec.lean`);
`parity_of_round_sum_mul_ne_zero`
(`AngularRowParity.lean`); `SeriesNear`, `sum_abs_leaf_three_sub_le` to
`sum_abs_leaf_five_sub_le` (`OperatorLeafNear.lean`), `sum_abs_leaf_six_sub_le` to
`sum_abs_leaf_twentyTwo_sub_le` (`OperatorLeafSums.lean`); `abs_sub_le_of_eq`
(`OperatorVecSums.lean`); `abs_angEntry_zero_sub_le`, `_one_`,
`_three_`, `_four_`, `_thirteen_`, `_fourteen_` (`AngularRowSound.lean`), `angEntry_six_div`,
`angEntry_seven_div`, `angEntry_eight_div` (`AngularRowExact.lean`). The seven other leaves
and the two pressure rows are in `LeafMoved.lean`; both modules are put together in
`EvenResidualBound.lean`.

## What stays open

Nothing for these twenty leaves. The bound (4.77) is not stated in this module: the records
are put together with the seven other leaves and the two pressure rows in `EvenResidualBound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode)
open NavierStokes.Nonuniqueness.EvenResidual
open PDE.Analysis

/-! ### The kind "rounded series of a field": the leaves `3` to `12` -/

/-- **A rounded leaf of a field of the record as a packed row.** If the leaf `l` of the field
`j` at the node `a` is, in the program, the rounded series of the vector `v < 12` of scalars
on the family `f < 13` of stored rows, and has 601 slots, then it is the packed row of the
integers `(opFieldSeries a v f j k + 2^79) / 2^80`. The scalars are at most `2^103` and the
entries of the stored rows at most `2^99`, so the sums fit the slots of 224 bits. -/
theorem opLeaf_field_packed {a j l v f : ℕ} (ha : a ≤ 1410) (hj : j < 18) (hv : v < 12)
    (hf : f < 13)
    (hleaf : opKernel.leaf a j l =
      opKernel.leafU opKernel.nA (opKernel.series f ((opKernel.scalars a).getD v 0) j))
    (hlen : opLeafLen 150 350 l = 601) :
    opKernel.leaf a j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ (opFieldSeries a v f j k + 2 ^ (80 - 1)) / 2 ^ 80 := by
  have hvw : opKernel.vecWidth v = opKernel.w := by interval_cases v <;> rfl
  have hvl : opKernel.vecLen v = opKernel.nF := by interval_cases v <;> rfl
  have hpack := opKernel_scalars_eq_zPack a (v := v) (by omega)
  have hfits := zFits_opVecRow a (v := v) (by omega)
  rw [hvw, hvl] at hpack hfits
  rw [hleaf, hpack, hlen]
  have h := opKernel.leafU_seriesOf_zPack (w := opKernel.w) (f := f) (gS := 103) (gΛ := 99)
    (j := j) (c := opVecRow a v) (by decide) (by decide) (by decide) (by decide) hfits hj
    (fun c _ ↦ opKernel_lam_lt f c)
    (fun c hc ↦ abs_opVecRow_field_le ha (by omega) hj hc)
    (fun c hc k hk ↦ (opKernel_lam_size hf hc).1 k hk)
    (by change 2 * 150 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num)
    (by change (150 : ℤ) * (2 ^ 103 * 2 ^ 99) + 2 ^ (80 - 1) < 2 ^ (224 - 1); norm_num)
  exact h

/-- **The kind "rounded series of a field".** Let the leaf `l < 27` of the field `j` at the
mesh row `i` be, in the program, the rounded series of the vector `v < 12` on the family
`f < 13` (`hleaf`, one of `OperatorKernel.leaf_three` to `leaf_twelve`), with 601 slots
(`hlen`), the grid `2^-80` (`hscale`) and the parity of the family (`hpar`). If the integers
`(opFieldSeries i v f j k + 2^79) / 2^80` over `2^80` lie within `ε` of the exact leaf in the
sum of absolute values (`hnear`), they satisfy `OpLeafNear` with the distance `ε` and the size
`opLeafSize l`. -/
theorem opLeafNear_fieldSeries (j : Fin 18) (i : Fin (1410 + 1)) {l v f : ℕ} (hl : l < 27)
    (hv : v < 12) (hf : f < 13)
    (hleaf : opKernel.leaf i j l =
      opKernel.leafU opKernel.nA (opKernel.series f ((opKernel.scalars i).getD v 0) j))
    (hlen : opLeafLen 150 350 l = 601) (hscale : opLeafScale l = 80)
    (hpar : opLeafParity l = angParity f) {ε : ℝ}
    (hnear : ∑ q ∈ range 601,
      |(((opFieldSeries i v f j q + 2 ^ (80 - 1)) / 2 ^ 80 : ℤ) : ℝ) / 2 ^ 80 -
        opLeaves (operatorEven j) profile (tableCoeffs inverseTableLayout inverseTableRow j)
          (betaNode 1410 i) l q| ≤ ε) :
    OpLeafNear j i l (fun k ↦ (opFieldSeries i v f j k + 2 ^ (80 - 1)) / 2 ^ 80) ε
      (opLeafSize l) := by
  have hi : (i : ℕ) ≤ 1410 := Nat.lt_add_one_iff.mp i.isLt
  have hpack : opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ (opFieldSeries i v f j k + 2 ^ (80 - 1)) / 2 ^ 80 :=
    opLeaf_field_packed hi j.isLt hv hf hleaf hlen
  refine ⟨hpack, fun q hq hne ↦ ?_, ?_, opLeaf_size hi j.isLt hl hpack fun q hq ↦ ?_⟩
  · rw [hpar]
    simp only [opFieldSeries] at hne
    exact parity_of_round_sum_mul_ne_zero (L := 150) (r := 80) (by norm_num)
      (c := fun c ↦ opVecRow i v (150 * j + c))
      (Λ := fun c ↦ signedSlot 224 q (opKernel.lam f c))
      (fun c hc ↦ signedSlot_opKernel_lam_parity hf hc (lt_of_lt_of_eq hq hlen)) hne
  · rw [hlen, hscale]
    exact hnear
  · simp only [opFieldSeries]
    exact (abs_round_series_le (L := 150) (gS := 103) (gΛ := 99) (r := 80) (W := 224)
      (x := fun c ↦ opVecRow i v (150 * j + c))
      (y := fun c ↦ signedSlot 224 q (opKernel.lam f c))
      (fun c hc ↦ abs_opVecRow_field_le hi (by omega) j.isLt hc)
      (fun c hc ↦ (opKernel_lam_size hf hc).1 q (lt_of_lt_of_eq hq hlen))
      (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-! ### The kind "rounded series of the profile": the leaves `13` to `22` -/

/-- **A rounded leaf of the profile of the record as a packed row.** If the leaf `l` at the
node `a` is, in the program, the rounded series of the vector `17 ≤ v < 23` of scalars of the
profile on the family `f < 7` of its stored rows, and has 1401 slots, then it is the packed
row of the integers `(opProfSeries a v f k + 2^79) / 2^80`. -/
theorem opLeaf_prof_packed {a j l v f : ℕ} (ha : a ≤ 1410) (h17 : 17 ≤ v) (hv : v < 23)
    (hf : f < 7)
    (hleaf : opKernel.leaf a j l =
      opKernel.leafU opKernel.nP (opKernel.pseries f ((opKernel.scalars a).getD v 0)))
    (hlen : opLeafLen 150 350 l = 1401) :
    opKernel.leaf a j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ (opProfSeries a v f k + 2 ^ (80 - 1)) / 2 ^ 80 := by
  have hvw : opKernel.vecWidth v = opKernel.v := by interval_cases v <;> rfl
  have hvl : opKernel.vecLen v = opKernel.K := by interval_cases v <;> rfl
  have hpack := opKernel_scalars_eq_zPack a (v := v) hv
  have hfits := zFits_opVecRow a (v := v) hv
  rw [hvw, hvl] at hpack hfits
  rw [hleaf, hpack, hlen]
  have h := opKernel.leafU_pseries_zPack (f := f) (gS := 103) (gΛ := 99) (c := opVecRow a v)
    (by decide) (by decide) (by decide) (by decide) hfits
    (fun c _ ↦ opKernel_plam_lt f c)
    (fun c hc ↦ abs_opVecRow_prof_le ha h17 hv hc)
    (fun c hc k hk ↦ (opKernel_plam_size hf hc).1 k hk)
    (by change 2 * 350 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num)
    (by change (350 : ℤ) * (2 ^ 103 * 2 ^ 99) + 2 ^ (80 - 1) < 2 ^ (224 - 1); norm_num)
  exact h

/-- **The kind "rounded series of the profile".** Let the leaf `l < 27` at the mesh row `i`
be, in the program, the rounded series of the vector `17 ≤ v < 23` of the profile on the
family `f < 7` of its stored rows (`hleaf`, one of `OperatorKernel.leaf_thirteen` to
`leaf_twentyTwo`), with 1401 slots (`hlen`), the grid `2^-80` (`hscale`) and the parity of the
family of the program that `f` reads (`hpar`). If the integers
`(opProfSeries i v f k + 2^79) / 2^80` over `2^80` lie within `ε` of the exact leaf in the sum
of absolute values (`hnear`), they satisfy `OpLeafNear` with the distance `ε` and the size
`opLeafSize l`. -/
theorem opLeafNear_profSeries (j : Fin 18) (i : Fin (1410 + 1)) {l v f : ℕ} (hl : l < 27)
    (h17 : 17 ≤ v) (hv : v < 23) (hf : f < 7)
    (hleaf : opKernel.leaf i j l =
      opKernel.leafU opKernel.nP (opKernel.pseries f ((opKernel.scalars i).getD v 0)))
    (hlen : opLeafLen 150 350 l = 1401) (hscale : opLeafScale l = 80)
    (hpar : opLeafParity l = angParity (opProfileKind f)) {ε : ℝ}
    (hnear : ∑ q ∈ range 1401,
      |(((opProfSeries i v f q + 2 ^ (80 - 1)) / 2 ^ 80 : ℤ) : ℝ) / 2 ^ 80 -
        opLeaves (operatorEven j) profile (tableCoeffs inverseTableLayout inverseTableRow j)
          (betaNode 1410 i) l q| ≤ ε) :
    OpLeafNear j i l (fun k ↦ (opProfSeries i v f k + 2 ^ (80 - 1)) / 2 ^ 80) ε
      (opLeafSize l) := by
  have hi : (i : ℕ) ≤ 1410 := Nat.lt_add_one_iff.mp i.isLt
  have hpack : opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ (opProfSeries i v f k + 2 ^ (80 - 1)) / 2 ^ 80 :=
    opLeaf_prof_packed hi h17 hv hf hleaf hlen
  refine ⟨hpack, fun q hq hne ↦ ?_, ?_, opLeaf_size hi j.isLt hl hpack fun q hq ↦ ?_⟩
  · rw [hpar]
    simp only [opProfSeries, opProfLam] at hne
    exact parity_of_round_sum_mul_ne_zero (L := 350) (r := 80) (by norm_num)
      (c := fun c ↦ opVecRow i v c) (Λ := fun c ↦ signedSlot 224 q (opKernel.plam f c))
      (fun c hc ↦ signedSlot_opKernel_plam_parity hf hc (lt_of_lt_of_eq hq hlen)) hne
  · rw [hlen, hscale]
    exact hnear
  · simp only [opProfSeries, opProfLam]
    exact (abs_round_series_le (L := 350) (gS := 103) (gΛ := 99) (r := 80) (W := 224)
      (x := fun c ↦ opVecRow i v c) (y := fun c ↦ signedSlot 224 q (opKernel.plam f c))
      (fun c hc ↦ abs_opVecRow_prof_le hi h17 hv hc)
      (fun c hc ↦ (opKernel_plam_size hf hc).1 q (lt_of_lt_of_eq hq hlen))
      (by norm_num)).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-! ### The distance of a rounded leaf from its leaf theorem -/

/-- **A rounded leaf of a field from its leaf theorem.** Under the hypotheses of
`opLeafNear_fieldSeries` on the form of the leaf, let `hR` be the distance `2^-81` of the
entries `angEntry` of the family `f` from exact rows `R`, `hthm` the leaf theorem (one of
`sum_abs_leaf_three_sub_le` to `sum_abs_leaf_twelve_sub_le`) at a record `SeriesNear` with the
exact scalars `H` and the numbers of `opSeriesNear_field`, `hH` the statement that the exact
vector `opVecExact j β_i v` of the record is `H`, and `hnum` the comparison of the bound
`opVecErr v · opLamFScale f + opVecSize v · 601 · 2^-81 + 601 · 2^-81` with `ε`. Then the leaf
satisfies `OpLeafNear` with the distance `ε` and the size `opLeafSize l`. -/
theorem opLeafNear_field (j : Fin 18) (i : Fin (1410 + 1)) {l v f : ℕ} (hl : l < 27)
    (hv : v < 12) (hf : f < 13)
    (hleaf : opKernel.leaf i j l =
      opKernel.leafU opKernel.nA (opKernel.series f ((opKernel.scalars i).getD v 0) j))
    (hlen : opLeafLen 150 350 l = 601) (hscale : opLeafScale l = 80)
    (hpar : opLeafParity l = angParity f) {H : Fin 150 → ℝ} {R : Fin 150 → ℕ → ℝ}
    (hR : ∀ c : Fin 150, ∀ k < 601,
      |(angEntry opBinomField 80 150 f c k : ℝ) / 2 ^ 80 - R c k| ≤ 1 / 2 ^ 81)
    (hthm : SeriesNear 80 80 601 (fun c ↦ opVecRow i v (150 * j + c))
        (fun c k ↦ signedSlot 224 k (opKernel.lam f c)) H R (opVecErr v) (opVecSize v)
        (opLamFScale f) (1 / 2 ^ 81) →
      ∑ q ∈ range 601,
        |(((opFieldSeries i v f j q + 2 ^ (80 - 1)) / 2 ^ 80 : ℤ) : ℝ) / 2 ^ 80 -
          opLeaves (operatorEven j) profile (tableCoeffs inverseTableLayout inverseTableRow j)
            (betaNode 1410 i) l q| ≤
        opVecErr v * (opLamFScale f : ℤ) + opVecSize v * (601 * (1 / 2 ^ 81)) +
          601 / 2 ^ (80 + 1))
    (hH : opVecExact j (betaNode 1410 i) v = H) {ε : ℝ}
    (hnum : opVecErr v * (opLamFScale f : ℤ) + opVecSize v * (601 * (1 / 2 ^ 81)) +
      601 / 2 ^ (80 + 1) ≤ ε) :
    OpLeafNear j i l (fun k ↦ (opFieldSeries i v f j k + 2 ^ (80 - 1)) / 2 ^ 80) ε
      (opLeafSize l) := by
  have hS := opSeriesNear_field i j (v := v) (by omega) hf hR
  rw [hH] at hS
  exact opLeafNear_fieldSeries j i hl hv hf hleaf hlen hscale hpar ((hthm hS).trans hnum)

/-- **A rounded leaf of the profile from its leaf theorem.** The statement of
`opLeafNear_field` for the profile: under the hypotheses of `opLeafNear_profSeries` on the
form of the leaf, with the family `κ = opProfileKind f` of the program (`hκ`), the distance
`hR` of its entries `angEntry` from exact rows `R`, the leaf theorem `hthm` (one of
`sum_abs_leaf_thirteen_sub_le` to `sum_abs_leaf_twentyTwo_sub_le`) at a record `SeriesNear`
with the exact scalars `H` and the numbers of `opSeriesNear_prof`, the statement `hH` that the
exact vector `opProfVecExact β_i v` of the record is `H`, and the comparison `hnum` of the
bound `opVecErr v · opLamPScale f + opVecSize v · 1401 · 2^-81 + 1401 · 2^-81` with `ε`. -/
theorem opLeafNear_prof (j : Fin 18) (i : Fin (1410 + 1)) {l v f : ℕ} (hl : l < 27)
    (h17 : 17 ≤ v) (hv : v < 23) (hf : f < 7)
    (hleaf : opKernel.leaf i j l =
      opKernel.leafU opKernel.nP (opKernel.pseries f ((opKernel.scalars i).getD v 0)))
    (hlen : opLeafLen 150 350 l = 1401) (hscale : opLeafScale l = 80)
    (hpar : opLeafParity l = angParity (opProfileKind f)) {κ : ℕ}
    (hκ : opProfileKind f = κ) {H : Fin 350 → ℝ} {R : Fin 350 → ℕ → ℝ}
    (hR : ∀ c : Fin 350, ∀ k < 1401,
      |(angEntry opBinomProfile 80 350 κ c k : ℝ) / 2 ^ 80 - R c k| ≤ 1 / 2 ^ 81)
    (hthm : SeriesNear 80 80 1401 (opVecRow i v) (opProfLam f) H R (opVecErr v) (opVecSize v)
        (opLamPScale f) (1 / 2 ^ 81) →
      ∑ q ∈ range 1401,
        |(((opProfSeries i v f q + 2 ^ (80 - 1)) / 2 ^ 80 : ℤ) : ℝ) / 2 ^ 80 -
          opLeaves (operatorEven j) profile (tableCoeffs inverseTableLayout inverseTableRow j)
            (betaNode 1410 i) l q| ≤
        opVecErr v * (opLamPScale f : ℤ) + opVecSize v * (((1401 : ℕ) : ℝ) * (1 / 2 ^ 81)) +
          ((1401 : ℕ) : ℝ) / 2 ^ (80 + 1))
    (hH : opProfVecExact (betaNode 1410 i) v = H) {ε : ℝ}
    (hnum : opVecErr v * (opLamPScale f : ℤ) + opVecSize v * (((1401 : ℕ) : ℝ) * (1 / 2 ^ 81)) +
      ((1401 : ℕ) : ℝ) / 2 ^ (80 + 1) ≤ ε) :
    OpLeafNear j i l (fun k ↦ (opProfSeries i v f k + 2 ^ (80 - 1)) / 2 ^ 80) ε
      (opLeafSize l) := by
  subst hκ
  have hS := opSeriesNear_prof i (v := v) h17 hv hf hR
  rw [hH] at hS
  exact opLeafNear_profSeries j i hl h17 hv hf hleaf hlen hscale hpar ((hthm hS).trans hnum)

/-! ### The twenty leaves -/

/-- The distance asked of a rounded leaf is `2^-43`: `opLeafEps l` for `3 ≤ l ≤ 22`. -/
theorem opLeafEps_series {l : ℕ} (h3 : 3 ≤ l) (hl : l ≤ 22) : opLeafEps l = 1 / 2 ^ 43 := by
  unfold opLeafEps
  rw [ite_eq_right (by omega : ¬ l ≤ 2), ite_eq_left hl]

/-- **The six leaves `3` to `8` of a field**, its three velocity series and their weighted
`β` derivatives: the integers `opLeafRow i j l` satisfy `OpLeafNear` with the distance `2^-43`
and the size `opLeafSize l`. Each leaf is `opLeafNear_field` with its vector (`0` to `5`), its
family, the distance of its stored rows, its leaf theorem and its number. The families are
the scalar rows (`0`), the polar rows over `4 μ_l` (`3`) and the exact swirl rows (`6`). -/
theorem opLeafNear_fieldValues (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (h3 : 3 ≤ l)
    (hl : l ≤ 8) : OpLeafNear j i l (opLeafRow i j l) (1 / 2 ^ 43) (opLeafSize l) := by
  interval_cases l <;> simp only [opLeafRow]
  · exact opLeafNear_field j i (l := 3) (v := 0) (f := 0) (by decide) (by decide)
      (by decide) (opKernel.leaf_three i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_zero_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_three_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 4) (v := 1) (f := 3) (by decide) (by decide)
      (by decide) (opKernel.leaf_four i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_three_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_four_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 5) (v := 2) (f := 6) (by decide) (by decide)
      (by decide) (opKernel.leaf_five i j) rfl rfl rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_six_div opBinomField (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_five_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 6) (v := 3) (f := 0) (by decide) (by decide)
      (by decide) (opKernel.leaf_six i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_zero_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_six_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 7) (v := 4) (f := 3) (by decide) (by decide)
      (by decide) (opKernel.leaf_seven i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_three_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_seven_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 8) (v := 5) (f := 6) (by decide) (by decide)
      (by decide) (opKernel.leaf_eight i j) rfl rfl rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_six_div opBinomField (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_eight_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])

/-- **The four leaves `9` to `12` of a field**, the `θ` derivatives of its three velocity
series and its swirl quotient: `OpLeafNear` with the distance `2^-43` and the size
`opLeafSize l`, as in `opLeafNear_fieldValues`. The vectors are `0`, `1`, `2`, `2`; the
families are the derivatives of the scalar rows (`1`), of the polar rows over `4 μ_l` (`4`)
and of the swirl rows (`7`), and the swirl quotients (`8`), the last two exact. -/
theorem opLeafNear_fieldDerivs (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (h9 : 9 ≤ l)
    (hl : l ≤ 12) : OpLeafNear j i l (opLeafRow i j l) (1 / 2 ^ 43) (opLeafSize l) := by
  interval_cases l <;> simp only [opLeafRow]
  · exact opLeafNear_field j i (l := 9) (v := 0) (f := 1) (by decide) (by decide)
      (by decide) (opKernel.leaf_nine i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_one_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_nine_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 10) (v := 1) (f := 4) (by decide) (by decide)
      (by decide) (opKernel.leaf_ten i j) rfl rfl rfl
      (fun c k _ ↦ abs_angEntry_four_sub_le opBinomField_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_ten_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 11) (v := 2) (f := 7) (by decide) (by decide)
      (by decide) (opKernel.leaf_eleven i j) rfl rfl rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_seven_div opBinomField (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_eleven_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])
  · exact opLeafNear_field j i (l := 12) (v := 2) (f := 8) (by decide) (by decide)
      (by decide) (opKernel.leaf_twelve i j) rfl rfl rfl
      (fun c k _ ↦ abs_sub_le_of_eq (angEntry_eight_div opBinomField 80 c k) (by positivity))
      (fun h ↦ sum_abs_leaf_twelve_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opVecExact, vecExact, opStageExact])
      (by norm_num [opVecErr, opVecSize, opLamFScale])

/-- **The six leaves `13` to `18` of the profile**, its three velocity series and their
weighted `β` derivatives: the integers `opLeafRow i j l` satisfy `OpLeafNear` with the
distance `2^-43` and the size `opLeafSize l`. Each leaf is `opLeafNear_prof` with its vector
(`17` to `22`), its family and the family of the program that it reads, the distance of its
stored rows, its leaf theorem and its number. The families of the profile are the scalar rows
(`0`), minus the polar rows over `2 μ_l` (`2`) and the exact swirl rows (`4`). -/
theorem opLeafNear_profValues (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (h13 : 13 ≤ l)
    (hl : l ≤ 18) : OpLeafNear j i l (opLeafRow i j l) (1 / 2 ^ 43) (opLeafSize l) := by
  interval_cases l <;> simp only [opLeafRow]
  · exact opLeafNear_prof j i (l := 13) (v := 17) (f := 0) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_thirteen i j) rfl rfl rfl (κ := 0) rfl
      (fun c k _ ↦ abs_angEntry_zero_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_thirteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 14) (v := 18) (f := 2) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_fourteen i j) rfl rfl rfl (κ := 13) rfl
      (fun c k _ ↦ abs_angEntry_thirteen_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_fourteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 15) (v := 19) (f := 4) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_fifteen i j) rfl rfl rfl (κ := 6) rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_six_div opBinomProfile (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_fifteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 16) (v := 20) (f := 0) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_sixteen i j) rfl rfl rfl (κ := 0) rfl
      (fun c k _ ↦ abs_angEntry_zero_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_sixteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 17) (v := 21) (f := 2) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_seventeen i j) rfl rfl rfl (κ := 13) rfl
      (fun c k _ ↦ abs_angEntry_thirteen_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_seventeen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 18) (v := 22) (f := 4) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_eighteen i j) rfl rfl rfl (κ := 6) rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_six_div opBinomProfile (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_eighteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])

/-- **The four leaves `19` to `22` of the profile**, the `θ` derivatives of its three velocity
series and its swirl quotient: `OpLeafNear` with the distance `2^-43` and the size
`opLeafSize l`, as in `opLeafNear_profValues`. The vectors are `17`, `18`, `19`, `19`; the
families of the profile are the derivatives of the scalar rows (`1`), of minus the polar rows
over `2 μ_l` (`3`) and of the swirl rows (`5`), and the swirl quotients (`6`), the last two
exact. -/
theorem opLeafNear_profDerivs (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (h19 : 19 ≤ l)
    (hl : l ≤ 22) : OpLeafNear j i l (opLeafRow i j l) (1 / 2 ^ 43) (opLeafSize l) := by
  interval_cases l <;> simp only [opLeafRow]
  · exact opLeafNear_prof j i (l := 19) (v := 17) (f := 1) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_nineteen i j) rfl rfl rfl (κ := 1) rfl
      (fun c k _ ↦ abs_angEntry_one_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_nineteen_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 20) (v := 18) (f := 3) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_twenty i j) rfl rfl rfl (κ := 14) rfl
      (fun c k _ ↦ abs_angEntry_fourteen_sub_le opBinomProfile_centralBinom 80 c k)
      (fun h ↦ sum_abs_leaf_twenty_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 21) (v := 19) (f := 5) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_twentyOne i j) rfl rfl rfl (κ := 7) rfl
      (fun c k _ ↦ abs_sub_le_of_eq
        (angEntry_seven_div opBinomProfile (q := 80) (by norm_num) c k) (by positivity))
      (fun h ↦ sum_abs_leaf_twentyOne_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])
  · exact opLeafNear_prof j i (l := 22) (v := 19) (f := 6) (by decide) (by decide)
      (by decide) (by decide) (opKernel.leaf_twentyTwo i j) rfl rfl rfl (κ := 8) rfl
      (fun c k _ ↦ abs_sub_le_of_eq (angEntry_eight_div opBinomProfile 80 c k)
        (by positivity))
      (fun h ↦ sum_abs_leaf_twentyTwo_sub_le (operatorEven j) profile
        (tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) (by norm_num)
        (by norm_num) h)
      (by simp only [opProfVecExact, profVecExact, opProfExact])
      (by norm_num [opVecErr, opVecSize, opLamPScale])

/-- **The twenty rounded leaves of the record**, `3 ≤ l ≤ 22`, at every mesh row `i` of every
field `j`: the integers `opLeafRow i j l` are the entries of the leaf of the program as a
packed row, with the parity of the leaf, within `opLeafEps l = 2^-43` of the exact leaf over
the grid `2^-80` in the sum of absolute values, and of size at most `opLeafSize l`. These are
twenty of the 27 records that `opRowsNear_of_leafRecords` asks for on the way to (4.77). -/
theorem opLeafNear_series (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ} (h3 : 3 ≤ l)
    (hl : l ≤ 22) : OpLeafNear j i l (opLeafRow i j l) (opLeafEps l) (opLeafSize l) := by
  rw [opLeafEps_series h3 hl]
  by_cases h8 : l ≤ 8
  · exact opLeafNear_fieldValues j i h3 h8
  · by_cases h12 : l ≤ 12
    · exact opLeafNear_fieldDerivs j i (by omega) h12
    · by_cases h18 : l ≤ 18
      · exact opLeafNear_profValues j i (by omega) h18
      · exact opLeafNear_profDerivs j i (by omega) hl

end NavierStokes.Nonuniqueness.Exact.November
