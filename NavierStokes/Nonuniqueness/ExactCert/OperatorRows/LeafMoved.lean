/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.ExactCert.OperatorRows.LeafFacts
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSums
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorPressNear
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs

/-!
# The leaves moved up, the row of `2 cos θ` and the two pressure rows of the November record

## Motivation

The bound (4.77) of arXiv:2509.25116v3 (p. 43) follows from one record for each of the 27
leaves of a mesh row of the row program (`OpLeafNear`) and one for each of its two pressure
rows (`OpPressNear`). Seven leaves and the two pressure rows are not rounded: the program holds
`2^62` times a series, or a fixed row. Do these nine rows of the record of the November data
have their records, with the distances `opLeafEps`, the sizes `opLeafSize` and, for the
pressure rows, the distance `2^-45`?

## The idea

A series of a field is, at each slot, the sum over the 150 columns of an entry of a vector of
scalars times a slot of a stored angular row. The entries of a vector are at most `2^103` and
the slots of a stored row at most `2^99`, so a series fits its slot of 224 bits and the program
holds it exactly. Its distance from the exact series is the distance of the vector, times the
size of the stored rows, plus the size of the exact vector, times the distance of the stored
rows (one record `SeriesNear`). There are three kinds of rows here.

* Two series moved up (the leaves `0`, `1`, `2`: the field-only parts). The program adds the
  series of two vectors on two families of stored rows of the same parity and multiplies by
  `2^62`.
* One series moved up (the leaves `24`, `25`, `26` of the table, whose vectors sit in the
  slots of the tables, and the two pressure rows, whose vectors sit in the slots of the fields).
* The row `(1, 0, 1)` of `2 cos θ` (the leaf `23`), which is exact.

For each kind the four statements of a record are proved once. The packed form is the
statement of the program for a vector that is a packed row. The parity is that of the stored
rows. The size is the cap that the kernel checked, which is read correctly because every entry
is at most `2^300` in absolute value. The distance is the leaf theorem of the kind, fed with
the records of the series. Each of the nine rows is then one application with its vector, its
family, its exact rows and one inequality between numbers.

## Main results

All for the record `opKernel` (scope: one example, the November data), every field `j` and
every mesh row `i`.

* `abs_opFieldSeries_le`: a series of a field is at most `2^237` at every slot.
* `opLeafNear_twoMoved`: the record of a leaf of two series moved up, from its distance.
  `opLeafNear_zero`, `opLeafNear_one`, `opLeafNear_two`: the leaves `0`, `1`, `2`.
* `opKernel_leafF_seriesOf`: one series moved up is the packed row of `2^62` times the series.
  `opLeafNear_oneMoved`: the record of a leaf of one series of a table, from its distance.
  `opLeafNear_twentyFour`, `opLeafNear_twentyFive`, `opLeafNear_twentySix`: the leaves `24`,
  `25`, `26`.
* `opLeafNear_twentyThree`: the leaf `23`, with the distance `0`.
* `opLeafNear_moved`: the seven leaves `0, 1, 2, 23, 24, 25, 26` have the records
  `OpLeafNear j i l (opLeafRow i j l) (opLeafEps l) (opLeafSize l)`.
* `opPressNear_of_moved`: the record of a pressure row, from its distance. `opPressNear_zero`,
  `opPressNear_one`: the two pressure rows, within `2^-45` of `22` times the exact rows.

## Relations

The records: `OpLeafNear`, `OpPressNear` (`RowNear.lean`), `SeriesNear`
(`Exact/InverseResidual/OperatorLeafNear.lean`). The names and the numbers: `opVecRow`,
`opVecExact`, `opVecErr`, `opVecSize`, `opFieldSeries`, `opLeafRow`, `opLeafEps`, `opLeafSize`,
`opStageExact` (`NodeDefs.lean`), `vecExact` (`Exact/InverseResidual/OperatorVecDefs.lean`).
The vectors: `opKernel_scalars_eq_zPack`, `zFits_opVecRow` (`NodeVectors.lean`). The side
facts: `opKernel_lam_lt`, `abs_opVecRow_field_le`, `opLeaf_size`, `opPress_size`, and the
record of a series, `opSeriesNear_field`, `opSeriesNear_field_of_eq` (`LeafFacts.lean`). The
stored rows: `opKernel_lam_size`, `opLamFScale`, `signedSlot_opKernel_lam_parity`,
`opBinomField_centralBinom` (`AngularNear.lean`); `abs_angEntry_zero_sub_le`,
`abs_angEntry_two_sub_le`, `abs_angEntry_three_sub_le`, `abs_angEntry_five_sub_le`
(`Exact/InverseResidual/AngularRowSound.lean`); `angEntry_six_div`, `angEntry_nine_div`,
`angEntry_ten_div`, `angEntry_eleven_div`, `angEntry_twelve_div`, `tabTheta_zero`,
`tabTheta_one` (`AngularRowExact.lean`). The program: `OperatorKernel.leafF_series_add_zPack`,
`leafF_seriesOf_zPack`, `leaf_zero`, `leaf_one`, `leaf_two`, `leaf_twentyFour`,
`leaf_twentyFive`, `leaf_twentySix` (`OperatorLeafSpec.lean`), `leaf_twentyThree`,
`abs_sum_mul_le` (`OperatorRowSpec.lean`), `abs_two_pow_mul_le` (`OperatorVecSpec.lean`),
`pressRow_zero`, `pressRow_one` (`OperatorPressNear.lean`). The distances:
`tabTheta_two`, `sum_abs_leaf_zero_sub_le`,
`sum_abs_leaf_one_sub_le`, `sum_abs_leaf_two_sub_le`, `sum_abs_leaf_twentyFour_sub_le`,
`sum_abs_leaf_twentyFive_sub_le`, `sum_abs_leaf_twentySix_sub_le`,
`sum_abs_leaf_twentyThree_sub` (`OperatorLeafSums.lean`), `sum_abs_evPressRow0_sub_le`,
`sum_abs_evPressRow1_sub_le` (`OperatorPressNear.lean`). The parities:
`parity_of_mul_add_ne_zero`, `parity_of_mul_sum_mul_ne_zero` (`AngularRowParity.lean`),
`twoCos_entry_parity`, `opLeafParity` (`OperatorRowParity.lean`). Used by `EvenResidualBound.lean`,
next to the records of the rounded leaves `3` to `22` (`LeafRounded.lean`).

## What stays open

Nothing for these nine rows. The bound (4.77) is not stated in this module: the rows are put
together in `EvenResidualBound.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.November

open CAS.Numerics NavierStokes.SpectralProfile NavierStokes.Nonuniqueness.FiniteRank Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual
open NavierStokes.Nonuniqueness.Determinant (betaNode profScalarLaurent profPolarLaurent
  profSwirlLaurent)
open NavierStokes.Nonuniqueness.EvenResidual
open PDE.Analysis

/-! ### A series of a field: its entries -/

/-- **A series of a field of the record is at most `2^237` at every slot.** For a vector
`v < 17` of scalars, a family `f < 13` of stored rows, a field `j < 18`, a mesh row `a ≤ 1410`
and a slot `q < 601`: the sum over the 150 columns of the entries of the vector, at most
`2^103`, times the slots of the stored rows, at most `2^99`, is at most `150 · 2^202`. -/
theorem abs_opFieldSeries_le {a j v f q : ℕ} (ha : a ≤ 1410) (hj : j < 18) (hv : v < 17)
    (hf : f < 13) (hq : q < 601) : |opFieldSeries a v f j q| ≤ 2 ^ 237 := by
  have h := abs_sum_mul_le (n := 150) (x := fun c ↦ opVecRow a v (150 * j + c))
    (y := fun c ↦ signedSlot 224 q (opKernel.lam f c)) (A := 2 ^ 103) (B := 2 ^ 99)
    (by positivity) (fun c hc ↦ abs_opVecRow_field_le ha hv hj hc)
    (fun c hc ↦ (opKernel_lam_size hf hc).1 q hq)
  have hn : ((150 : ℕ) : ℤ) * (2 ^ 103 * 2 ^ 99) ≤ 2 ^ 237 := by norm_num
  unfold opFieldSeries
  exact h.trans hn

/-! ### Two series moved up: the leaves `0`, `1`, `2` -/

/-- **The record of a leaf of two series moved up.** Let the leaf `l < 27` of the field `j` at
the mesh row `i` be the sum of the series of the vectors `v₁, v₂ < 12` on the families
`f₁, f₂ < 13`, moved up by `62` bits (`hleaf`), on `601` slots of the grid `2^-222` (`hlen`,
`hscale`), and let the two families have the parity of the leaf (`hpar`, `hpar₂`). If the
integers `2^62 (S₁ + S₂)` of the two series over `2^222` are within `ε` of the exact leaf in
the sum of absolute values (`hnear`), then the leaf has the record `OpLeafNear` with these
integers, the distance `ε` and the size `opLeafSize l`. -/
theorem opLeafNear_twoMoved (j : Fin 18) (i : Fin (1410 + 1)) {l v₁ v₂ f₁ f₂ : ℕ} {ε : ℝ}
    (hl : l < 27) (hv₁ : v₁ < 12) (hv₂ : v₂ < 12) (hf₁ : f₁ < 13) (hf₂ : f₂ < 13)
    (hleaf : opKernel.leaf i j l = opKernel.leafF opKernel.nA
      (Int.add (opKernel.series f₁ ((opKernel.scalars i).getD v₁ 0) j)
        (opKernel.series f₂ ((opKernel.scalars i).getD v₂ 0) j)))
    (hlen : opLeafLen 150 350 l = 601) (hscale : opLeafScale l = 80 + 80 + 62)
    (hpar : opLeafParity l = angParity f₁) (hpar₂ : angParity f₂ = angParity f₁)
    (hnear : ∑ q ∈ range 601,
      |((2 ^ 62 * (opFieldSeries i v₁ f₁ j q + opFieldSeries i v₂ f₂ j q) : ℤ) : ℝ) /
          2 ^ (80 + 80 + 62) - opLeaves (operatorEven j) profile
            (tableCoeffs inverseTableLayout inverseTableRow j) (betaNode 1410 i) l q| ≤ ε) :
    OpLeafNear j i l (fun k ↦ 2 ^ 62 * (opFieldSeries i v₁ f₁ j k + opFieldSeries i v₂ f₂ j k))
      ε (opLeafSize l) := by
  have ha : (i : ℕ) ≤ 1410 := Nat.le_of_lt_succ i.isLt
  have hw₁ : opKernel.vecWidth v₁ = opKernel.w := by interval_cases v₁ <;> rfl
  have hn₁ : opKernel.vecLen v₁ = opKernel.nF := by interval_cases v₁ <;> rfl
  have hw₂ : opKernel.vecWidth v₂ = opKernel.w := by interval_cases v₂ <;> rfl
  have hn₂ : opKernel.vecLen v₂ = opKernel.nF := by interval_cases v₂ <;> rfl
  have hpack₁ := opKernel_scalars_eq_zPack i (v := v₁) (by omega)
  have hfits₁ := zFits_opVecRow i (v := v₁) (by omega)
  have hpack₂ := opKernel_scalars_eq_zPack i (v := v₂) (by omega)
  have hfits₂ := zFits_opVecRow i (v := v₂) (by omega)
  rw [hw₁, hn₁] at hpack₁ hfits₁
  rw [hw₂, hn₂] at hpack₂ hfits₂
  have hpacked : opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ 2 ^ 62 * (opFieldSeries i v₁ f₁ j k + opFieldSeries i v₂ f₂ j k) := by
    rw [hleaf, hpack₁, hpack₂, hlen]
    have h := opKernel.leafF_series_add_zPack (f₁ := f₁) (f₂ := f₂) (gS₁ := 103) (gS₂ := 103)
      (gΛ₁ := 99) (gΛ₂ := 99) (j := (j : ℕ)) (c₁ := opVecRow i v₁) (c₂ := opVecRow i v₂)
      (by decide) (by decide) (by decide) (by decide) hfits₁ hfits₂ j.isLt
      (fun c _ ↦ opKernel_lam_lt f₁ c) (fun c _ ↦ opKernel_lam_lt f₂ c)
      (fun c hc ↦ abs_opVecRow_field_le ha (by omega) j.isLt hc)
      (fun c hc ↦ abs_opVecRow_field_le ha (by omega) j.isLt hc)
      (fun c hc k hk ↦ (opKernel_lam_size hf₁ hc).1 k hk)
      (fun c hc k hk ↦ (opKernel_lam_size hf₂ hc).1 k hk)
      (by change 2 * 150 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num)
      (by change 2 * 150 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num)
      (by
        change (150 : ℤ) * (2 ^ 103 * 2 ^ 99) + (150 : ℤ) * (2 ^ 103 * 2 ^ 99) < 2 ^ (224 - 1)
        norm_num)
    exact h
  refine ⟨hpacked, fun q hq hne ↦ ?_, ?_, ?_⟩
  · rw [hlen] at hq
    rw [hpar]
    simp only [opFieldSeries] at hne
    exact parity_of_mul_add_ne_zero (L := 150) (c₁ := fun c ↦ opVecRow i v₁ (150 * j + c))
      (c₂ := fun c ↦ opVecRow i v₂ (150 * j + c))
      (Λ₁ := fun c ↦ signedSlot 224 q (opKernel.lam f₁ c))
      (Λ₂ := fun c ↦ signedSlot 224 q (opKernel.lam f₂ c))
      (fun c hc ↦ signedSlot_opKernel_lam_parity hf₁ hc hq)
      (fun c hc h ↦ (signedSlot_opKernel_lam_parity hf₂ hc hq h).trans hpar₂) hne
  · rw [hlen, hscale]
    exact hnear
  · refine opLeaf_size ha j.isLt hl hpacked fun q hq ↦ ?_
    rw [hlen] at hq
    have h₁ := abs_opFieldSeries_le (v := v₁) (f := f₁) ha j.isLt (by omega) hf₁ hq
    have h₂ := abs_opFieldSeries_le (v := v₂) (f := f₂) ha j.isLt (by omega) hf₂ hq
    have hsum : |opFieldSeries i v₁ f₁ j q + opFieldSeries i v₂ f₂ j q| ≤ 2 ^ 238 :=
      (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans (by norm_num))
    exact abs_two_pow_mul_le hsum (by norm_num)

/-- **The leaf `0` of the November record: the radial field-only part.** The vectors `6` and
`7` on the families `0` (the scalar rows) and `2` (the scalar rows times the eigenvalue), both
within `2^-81` of the exact rows. The distance is at most
`2^-45 · 2 + 2^15 · 601 · 2^-81 + 2^-54 · 2^17 + 2^7 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_zero (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 0 (fun k ↦ 2 ^ 62 * (opFieldSeries i 6 0 j k + opFieldSeries i 7 2 j k))
      (opLeafEps 0) (opLeafSize 0) := by
  have h₁ := opSeriesNear_field i j (v := 6) (f := 0) (by norm_num) (by norm_num)
    (R := profScalarLaurent 150)
    fun l k _ ↦ abs_angEntry_zero_sub_le opBinomField_centralBinom 80 l k
  have h₂ := opSeriesNear_field i j (v := 7) (f := 2) (by norm_num) (by norm_num)
    (R := fun (l : Fin 150) (k : ℕ) ↦ evenAngularEigenvalue l * profScalarLaurent 150 l k)
    fun l k _ ↦ abs_angEntry_two_sub_le opBinomField_centralBinom 80 l k
  simp only [opVecExact, vecExact, opStageExact] at h₁ h₂
  have hnear := sum_abs_leaf_zero_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i)
    (operatorEven_scale_pos j).ne' 62 h₁ h₂
  have hnum : opVecErr 6 * (opLamFScale 0 : ℝ) + opVecSize 6 * ((601 : ℕ) * (1 / 2 ^ 81)) +
      (opVecErr 7 * (opLamFScale 2 : ℝ) + opVecSize 7 * ((601 : ℕ) * (1 / 2 ^ 81))) ≤
        opLeafEps 0 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_twoMoved j i (l := 0) (v₁ := 6) (v₂ := 7) (f₁ := 0) (f₂ := 2) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (opKernel.leaf_zero i j) rfl rfl rfl
    rfl (hnear.trans hnum)

/-- **The leaf `1` of the November record: the polar field-only part.** The vectors `8` and
`9` on the families `3` (the polar rows over `4 μ_l`) and `5` (a quarter of the polar rows),
both within `2^-81` of the exact rows. The distance is at most
`2^-38 + 2^22 · 601 · 2^-81 + 2^-47 · 2^6 + 2^14 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_one (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 1 (fun k ↦ 2 ^ 62 * (opFieldSeries i 8 3 j k + opFieldSeries i 9 5 j k))
      (opLeafEps 1) (opLeafSize 1) := by
  have h₁ := opSeriesNear_field i j (v := 8) (f := 3) (by norm_num) (by norm_num)
    (R := fun (l : Fin 150) (k : ℕ) ↦
      1 / (4 * evenAngularEigenvalue l) * profPolarLaurent 150 l k)
    fun l k _ ↦ abs_angEntry_three_sub_le opBinomField_centralBinom 80 l k
  have h₂ := opSeriesNear_field i j (v := 9) (f := 5) (by norm_num) (by norm_num)
    (R := fun (l : Fin 150) (k : ℕ) ↦ 1 / 4 * profPolarLaurent 150 l k)
    fun l k _ ↦ abs_angEntry_five_sub_le opBinomField_centralBinom 80 l k
  simp only [opVecExact, vecExact, opStageExact] at h₁ h₂
  have hnear := sum_abs_leaf_one_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i)
    (operatorEven_scale_pos j).ne' 62 h₁ h₂
  have hnum : opVecErr 8 * (opLamFScale 3 : ℝ) + opVecSize 8 * ((601 : ℕ) * (1 / 2 ^ 81)) +
      (opVecErr 9 * (opLamFScale 5 : ℝ) + opVecSize 9 * ((601 : ℕ) * (1 / 2 ^ 81))) ≤
        opLeafEps 1 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_twoMoved j i (l := 1) (v₁ := 8) (v₂ := 9) (f₁ := 3) (f₂ := 5) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (opKernel.leaf_one i j) rfl rfl rfl
    rfl (hnear.trans hnum)

/-- **The leaf `2` of the November record: the swirl field-only part.** The vectors `10`
and `11` on the families `6` (the swirl rows) and `9` (the rows of the angular Laplacian),
whose entries are exact. The distance is at most
`2^-51 · 2 + 2^9 · 601 · 2^-81 + 2^-60 · 2^18 + 2 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_two (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 2 (fun k ↦ 2 ^ 62 * (opFieldSeries i 10 6 j k + opFieldSeries i 11 9 j k))
      (opLeafEps 2) (opLeafSize 2) := by
  have h₁ := opSeriesNear_field_of_eq i j (v := 10) (f := 6) (by norm_num) (by norm_num)
    (R := profSwirlLaurent 150)
    fun l k _ ↦ angEntry_six_div opBinomField (q := 80) (by norm_num) l k
  have h₂ := opSeriesNear_field_of_eq i j (v := 11) (f := 9) (by norm_num) (by norm_num)
    (R := evenSwirlLapLaurent 150) fun l k _ ↦ angEntry_nine_div opBinomField 80 l k
  simp only [opVecExact, vecExact, opStageExact] at h₁ h₂
  have hnear := sum_abs_leaf_two_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i)
    (operatorEven_scale_pos j).ne' 62 h₁ h₂
  have hnum : opVecErr 10 * (opLamFScale 6 : ℝ) + opVecSize 10 * ((601 : ℕ) * (1 / 2 ^ 81)) +
      (opVecErr 11 * (opLamFScale 9 : ℝ) + opVecSize 11 * ((601 : ℕ) * (1 / 2 ^ 81))) ≤
        opLeafEps 2 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_twoMoved j i (l := 2) (v₁ := 10) (v₂ := 11) (f₁ := 6) (f₂ := 9)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (opKernel.leaf_two i j) rfl rfl rfl rfl (hnear.trans hnum)

/-! ### One series moved up: the leaves `24`, `25`, `26` -/

/-- **One series of a field moved up is the packed row of `2^62` times the series.** For a
vector `v < 17` of scalars of the record that sits in slots of the width `w > 0` (`hvw`), a
family `f < 13`, a field `j < 18` and a mesh row `a ≤ 1410`: the program `leafF` of the series
is the packed row, in the slots of the rows, of the integers `2^62 S_k` on `601` slots. The
leaves of the tables (`w` the width of the tables) and the two pressure rows (`w` the width of
the fields) are cases. -/
theorem opKernel_leafF_seriesOf {a j v f w : ℕ} (ha : a ≤ 1410) (hj : j < 18) (hv : v < 17)
    (hf : f < 13) (hw : 0 < w) (hvw : opKernel.vecWidth v = w) :
    opKernel.leafF opKernel.nA (opKernel.seriesOf w f ((opKernel.scalars a).getD v 0) j) =
      zPack opKernel.W 601 fun k ↦ 2 ^ 62 * opFieldSeries a v f j k := by
  have hvl : opKernel.vecLen v = opKernel.nF := by interval_cases v <;> rfl
  have hpack := opKernel_scalars_eq_zPack a (v := v) (by omega)
  have hfits := zFits_opVecRow a (v := v) (by omega)
  rw [hvw, hvl] at hpack hfits
  rw [hpack]
  have h := opKernel.leafF_seriesOf_zPack (w := w) (f := f) (gS := 103) (gΛ := 99) (j := j)
    (c := opVecRow a v) hw (by decide) (by decide) (by decide) hfits hj
    (fun c _ ↦ opKernel_lam_lt f c)
    (fun c hc ↦ abs_opVecRow_field_le ha hv hj hc)
    (fun c hc k hk ↦ (opKernel_lam_size hf hc).1 k hk)
    (by change 2 * 150 * 2 ^ 103 * 2 ^ 99 < 2 ^ 224; norm_num)
    (by change (150 : ℤ) * (2 ^ 103 * 2 ^ 99) < 2 ^ (224 - 1); norm_num)
  exact h

/-- **The record of a leaf of one series of a table, moved up.** Let the leaf `l < 27` of the
field `j` at the mesh row `i` be the series of the vector `v` of a table (`12 ≤ v ≤ 14`, in
the slots of the tables) on the family `f < 13`, moved up by `62` bits (`hleaf`), on `601`
slots of the grid `2^-222` (`hlen`, `hscale`), and let the family have the parity of the leaf
(`hpar`). If the integers `2^62 S` of the series over `2^222` are within `ε` of the exact leaf
in the sum of absolute values (`hnear`), then the leaf has the record `OpLeafNear` with these
integers, the distance `ε` and the size `opLeafSize l`. -/
theorem opLeafNear_oneMoved (j : Fin 18) (i : Fin (1410 + 1)) {l v f : ℕ} {ε : ℝ} (hl : l < 27)
    (h12 : 12 ≤ v) (h14 : v ≤ 14) (hf : f < 13)
    (hleaf : opKernel.leaf i j l = opKernel.leafF opKernel.nA
      (opKernel.seriesOf opKernel.wt f ((opKernel.scalars i).getD v 0) j))
    (hlen : opLeafLen 150 350 l = 601) (hscale : opLeafScale l = 80 + 80 + 62)
    (hpar : opLeafParity l = angParity f)
    (hnear : ∑ q ∈ range 601,
      |((2 ^ 62 * opFieldSeries i v f j q : ℤ) : ℝ) / 2 ^ (80 + 80 + 62) -
        opLeaves (operatorEven j) profile (tableCoeffs inverseTableLayout inverseTableRow j)
          (betaNode 1410 i) l q| ≤ ε) :
    OpLeafNear j i l (fun k ↦ 2 ^ 62 * opFieldSeries i v f j k) ε (opLeafSize l) := by
  have ha : (i : ℕ) ≤ 1410 := Nat.le_of_lt_succ i.isLt
  have hvw : opKernel.vecWidth v = opKernel.wt := by interval_cases v <;> rfl
  have hpacked : opKernel.leaf i j l = zPack opKernel.W (opLeafLen 150 350 l)
      fun k ↦ 2 ^ 62 * opFieldSeries i v f j k := by
    rw [hleaf, hlen]
    exact opKernel_leafF_seriesOf ha j.isLt (by omega) hf (by decide) hvw
  refine ⟨hpacked, fun q hq hne ↦ ?_, ?_, ?_⟩
  · rw [hlen] at hq
    rw [hpar]
    simp only [opFieldSeries] at hne
    exact parity_of_mul_sum_mul_ne_zero (L := 150) (c := fun c ↦ opVecRow i v (150 * j + c))
      (Λ := fun c ↦ signedSlot 224 q (opKernel.lam f c))
      (fun c hc ↦ signedSlot_opKernel_lam_parity hf hc hq) hne
  · rw [hlen, hscale]
    exact hnear
  · refine opLeaf_size ha j.isLt hl hpacked fun q hq ↦ ?_
    rw [hlen] at hq
    exact abs_two_pow_mul_le (abs_opFieldSeries_le (v := v) (f := f) ha j.isLt (by omega) hf hq)
      (by norm_num)

/-- **The leaf `24` of the November record: `22²` times the radial row of the table.** The
vector `12` on the family `10` (the rows `cos 2lθ`), whose entries are exact. The distance is
at most `2^-54 · 2 + 2^8 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_twentyFour (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 24 (fun k ↦ 2 ^ 62 * opFieldSeries i 12 10 j k) (opLeafEps 24)
      (opLeafSize 24) := by
  have h := opSeriesNear_field_of_eq i j (v := 12) (f := 10) (by norm_num) (by norm_num)
    (R := tabTheta 150 0) fun l k _ ↦
      (angEntry_ten_div opBinomField (q := 80) (by norm_num) l k).trans
        (congrFun (tabTheta_zero 150 l).symm k)
  simp only [opVecExact, vecExact, opStageExact] at h
  have hnear := sum_abs_leaf_twentyFour_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) 62 h
  have hnum : opVecErr 12 * (opLamFScale 10 : ℝ) + opVecSize 12 * ((601 : ℕ) * (1 / 2 ^ 81)) ≤
      opLeafEps 24 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_oneMoved j i (l := 24) (v := 12) (f := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (opKernel.leaf_twentyFour i j) rfl rfl rfl (hnear.trans hnum)

/-- **The leaf `25` of the November record: `22²` times the polar row of the table.** The
vector `13` on the family `11` (the rows `sin 2lθ`), whose entries are exact. The distance is
at most `2^-55 · 2 + 2^7 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_twentyFive (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 25 (fun k ↦ 2 ^ 62 * opFieldSeries i 13 11 j k) (opLeafEps 25)
      (opLeafSize 25) := by
  have h := opSeriesNear_field_of_eq i j (v := 13) (f := 11) (by norm_num) (by norm_num)
    (R := tabTheta 150 1) fun l k _ ↦
      (angEntry_eleven_div opBinomField (q := 80) (by norm_num) l k).trans
        (congrFun (tabTheta_one 150 l).symm k)
  simp only [opVecExact, vecExact, opStageExact] at h
  have hnear := sum_abs_leaf_twentyFive_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) 62 h
  have hnum : opVecErr 13 * (opLamFScale 11 : ℝ) + opVecSize 13 * ((601 : ℕ) * (1 / 2 ^ 81)) ≤
      opLeafEps 25 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_oneMoved j i (l := 25) (v := 13) (f := 11) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (opKernel.leaf_twentyFive i j) rfl rfl rfl (hnear.trans hnum)

/-- **The leaf `26` of the November record: `22²` times the swirl row of the table.** The
vector `14` on the family `6` (the swirl rows `sin (2l+1)θ`), whose entries are exact. The
distance is at most `2^-58 · 2 + 2^4 · 601 · 2^-81 ≤ 2^-36`. -/
theorem opLeafNear_twentySix (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 26 (fun k ↦ 2 ^ 62 * opFieldSeries i 14 6 j k) (opLeafEps 26)
      (opLeafSize 26) := by
  have h := opSeriesNear_field_of_eq i j (v := 14) (f := 6) (by norm_num) (by norm_num)
    (R := tabTheta 150 2) fun l k _ ↦
      (angEntry_six_div opBinomField (q := 80) (by norm_num) l k).trans
        (congrFun (tabTheta_two 150 l).symm k)
  simp only [opVecExact, vecExact, opStageExact] at h
  have hnear := sum_abs_leaf_twentySix_sub_le (B := operatorEven j) (A := profile)
    (c := tableCoeffs inverseTableLayout inverseTableRow j) (β := betaNode 1410 i) 62 h
  have hnum : opVecErr 14 * (opLamFScale 6 : ℝ) + opVecSize 14 * ((601 : ℕ) * (1 / 2 ^ 81)) ≤
      opLeafEps 26 := by
    norm_num [opVecErr, opVecSize, opLamFScale, opLeafEps]
  exact opLeafNear_oneMoved j i (l := 26) (v := 14) (f := 6) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (opKernel.leaf_twentySix i j) rfl rfl rfl (hnear.trans hnum)

/-! ### The row of `2 cos θ`: the leaf `23` -/

/-- **The leaf `23` of the November record: the row `(1, 0, 1)` of `2 cos θ`.** The leaf of
the program is the packed row of the integers `1, 0, 1` on three slots of the grid `2^0`. They
sit at the even slots `0` and `2`, they are the entries of the exact leaf, so the distance is
`0 = opLeafEps 23`, and their size is the cap of the kernel. -/
theorem opLeafNear_twentyThree (j : Fin 18) (i : Fin (1410 + 1)) :
    OpLeafNear j i 23 (fun k ↦ if k = 0 ∨ k = 2 then 1 else 0) (opLeafEps 23)
      (opLeafSize 23) := by
  have hlen : opLeafLen 150 350 23 = 3 := rfl
  have hscale : opLeafScale 23 = 0 := rfl
  have hpacked : opKernel.leaf i j 23 = zPack opKernel.W (opLeafLen 150 350 23)
      fun k ↦ if k = 0 ∨ k = 2 then 1 else 0 := by
    rw [hlen]
    exact opKernel.leaf_twentyThree i j
  refine ⟨hpacked, fun q _ hne ↦ ?_, ?_, ?_⟩
  · have hp : opLeafParity 23 = 0 := rfl
    rw [hp]
    exact twoCos_entry_parity hne
  · have hε : opLeafEps 23 = 0 := by norm_num [opLeafEps]
    rw [hlen, hscale, hε]
    exact le_of_eq (sum_abs_leaf_twentyThree_sub (B := operatorEven j) (A := profile)
      (c := tableCoeffs inverseTableLayout inverseTableRow j))
  · refine opLeaf_size (Nat.le_of_lt_succ i.isLt) j.isLt (by norm_num) hpacked fun q _ ↦ ?_
    split_ifs
    · rw [abs_one]
      exact one_le_pow₀ (by norm_num)
    · rw [abs_zero]
      positivity

/-! ### The seven leaves -/

/-- **The leaves `0, 1, 2, 23, 24, 25, 26` of the November record have their records.** For
every field `j` and every mesh row `i`: the leaf `l` of the program is the packed row of the
integers `opLeafRow i j l`, with the parity of the leaf, within `opLeafEps l` of the exact
leaf over its grid and of size at most `opLeafSize l`, in the sum of absolute values. With the
twenty rounded leaves (`opLeafNear_series`) these are the 27 records that the rows of (4.77)
ask for. The proof is one case for each leaf: the integers of the leaf are written out, and
the case is the theorem of the leaf. -/
theorem opLeafNear_moved (j : Fin 18) (i : Fin (1410 + 1)) {l : ℕ}
    (hl : l ≤ 2 ∨ l = 23 ∨ 24 ≤ l ∧ l ≤ 26) :
    OpLeafNear j i l (opLeafRow i j l) (opLeafEps l) (opLeafSize l) := by
  rcases hl with h2 | rfl | ⟨h24, h26⟩
  · interval_cases l <;> simp only [opLeafRow]
    · exact opLeafNear_zero j i
    · exact opLeafNear_one j i
    · exact opLeafNear_two j i
  · simp only [opLeafRow]
    exact opLeafNear_twentyThree j i
  · interval_cases l <;> simp only [opLeafRow]
    · exact opLeafNear_twentyFour j i
    · exact opLeafNear_twentyFive j i
    · exact opLeafNear_twentySix j i

/-! ### The two pressure rows -/

/-- **The record of a pressure row.** Let the pressure row `k < 2` of the field `j` at the
mesh row `i` be the series of the vector `v` (`15` or `16`, in the slots of the fields) on the
family `f < 13`, moved up by `62` bits (`hrow`), and let the family sit at even slots
(`hpar`). If the integers `2^62 S` of the series over `2^222` are within `Ey` of the scale of
the field times an exact row `X`, in the sum of absolute values over the `601` slots
(`hnear`), then the row has the record `OpPressNear` with the entries of the vector, the slots
of the stored rows, the row `X` and the distance `Ey`. The scale of the field is `22`. -/
theorem opPressNear_of_moved (j : Fin 18) (i : Fin (1410 + 1)) {k v f : ℕ} {X : ℕ → ℝ}
    {Ey : ℝ} (hk : k < 2) (h15 : 15 ≤ v) (h16 : v ≤ 16) (hf : f < 13) (hpar : angParity f = 0)
    (hrow : opKernel.pressRow i j k = opKernel.leafF opKernel.nA
      (opKernel.seriesOf opKernel.w f ((opKernel.scalars i).getD v 0) j))
    (hnear : ∑ q ∈ range 601,
      |((2 ^ 62 * ∑ l ∈ range 150,
            opVecRow i v (150 * j + l) * signedSlot 224 q (opKernel.lam f l) : ℤ) : ℝ) /
          2 ^ (80 + 80 + 62) - (operatorEven j).scale * X q| ≤ Ey) :
    OpPressNear j i k (fun l ↦ opVecRow i v (150 * j + l))
      (fun l q ↦ signedSlot 224 q (opKernel.lam f l)) X Ey := by
  have ha : (i : ℕ) ≤ 1410 := Nat.le_of_lt_succ i.isLt
  have hvw : opKernel.vecWidth v = opKernel.w := by interval_cases v <;> rfl
  have e601 : 2 * (2 * 150) + 1 = 601 := rfl
  have hpack := hrow.trans
    (opKernel_leafF_seriesOf (f := f) ha j.isLt (show v < 17 by omega) hf (by decide) hvw)
  simp only [opFieldSeries] at hpack
  have hpacked : opKernel.pressRow i j k = zPack opKernel.W (2 * (2 * 150) + 1) fun q ↦
      2 ^ 62 * ∑ l ∈ range 150,
        opVecRow i v (150 * j + l) * signedSlot 224 q (opKernel.lam f l) := by
    rw [e601]
    exact hpack
  refine ⟨hpacked, fun l hl q hq hne ↦ ?_, ?_, ?_⟩
  · exact (signedSlot_opKernel_lam_parity hf hl (lt_of_lt_of_eq hq e601) hne).trans hpar
  · refine opPress_size ha j.isLt hk hpacked fun q hq ↦ ?_
    have hb := abs_opFieldSeries_le (v := v) (f := f) ha j.isLt (by omega) hf
      (lt_of_lt_of_eq hq e601)
    simp only [opFieldSeries] at hb
    exact abs_two_pow_mul_le hb (by norm_num)
  · rw [operatorEven_scale j, show (80 + 80 + 62 : ℕ) = 222 from rfl] at hnear
    rw [e601]
    exact hnear

/-- **The radial pressure row of the November record.** For every field `j` and every mesh row
`i`: the row `0` of the program is the packed row of `2^62 ∑_l s_l Λ_l q` with the entries
`s_l` of the vector `15` at the columns of the field and the slots `Λ_l q` of the stored rows
of the family `10` (the rows `cos 2lθ`, exact, at even slots); the sum of the absolute values
is at most `2^235`; and the entries over `2^222` are within `2^-45` of `22` times
`evPressRow0`, in the sum of absolute values. The distance is at most
`2^-52 · 2 + 2^8 · 601 · 2^-81`. -/
theorem opPressNear_zero (j : Fin 18) (i : Fin (1410 + 1)) :
    OpPressNear j i 0 (fun l ↦ opVecRow i 15 (150 * j + l))
      (fun l q ↦ signedSlot 224 q (opKernel.lam 10 l))
      (evPressRow0 (operatorEven j) (betaNode 1410 i)) (1 / 2 ^ 45) := by
  have h := opSeriesNear_field_of_eq i j (v := 15) (f := 10) (by norm_num) (by norm_num)
    (R := pressLaurent 150)
    fun l k _ ↦ angEntry_ten_div opBinomField (q := 80) (by norm_num) l k
  simp only [opVecExact, vecExact, opStageExact] at h
  have hnear := sum_abs_evPressRow0_sub_le (B := operatorEven j) (β := betaNode 1410 i)
    (operatorEven_scale_pos j).ne' 62 h
  have hnum : opVecErr 15 * (opLamFScale 10 : ℝ) + opVecSize 15 * ((601 : ℕ) * (1 / 2 ^ 81)) ≤
      1 / 2 ^ 45 := by
    norm_num [opVecErr, opVecSize, opLamFScale]
  exact opPressNear_of_moved j i (k := 0) (v := 15) (f := 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl (opKernel.pressRow_zero i j) (hnear.trans hnum)

/-- **The polar pressure row of the November record.** The statement of `opPressNear_zero`
for the row `1`: the vector `16`, the stored rows of the family `12` (the rows `-2l sin 2lθ`,
exact, at even slots) and `evPressRow1`. The distance is at most
`2^-55 · 2^9 + 2^7 · 601 · 2^-81 ≤ 2^-45`. -/
theorem opPressNear_one (j : Fin 18) (i : Fin (1410 + 1)) :
    OpPressNear j i 1 (fun l ↦ opVecRow i 16 (150 * j + l))
      (fun l q ↦ signedSlot 224 q (opKernel.lam 12 l))
      (evPressRow1 (operatorEven j) (betaNode 1410 i)) (1 / 2 ^ 45) := by
  have h := opSeriesNear_field_of_eq i j (v := 16) (f := 12) (by norm_num) (by norm_num)
    (R := pressDerivLaurent 150) fun l k _ ↦ angEntry_twelve_div opBinomField 80 l k
  simp only [opVecExact, vecExact, opStageExact] at h
  have hnear := sum_abs_evPressRow1_sub_le (B := operatorEven j) (β := betaNode 1410 i)
    (operatorEven_scale_pos j).ne' 62 h
  have hnum : opVecErr 16 * (opLamFScale 12 : ℝ) + opVecSize 16 * ((601 : ℕ) * (1 / 2 ^ 81)) ≤
      1 / 2 ^ 45 := by
    norm_num [opVecErr, opVecSize, opLamFScale]
  exact opPressNear_of_moved j i (k := 1) (v := 16) (f := 12) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl (opKernel.pressRow_one i j) (hnear.trans hnum)

end NavierStokes.Nonuniqueness.Exact.November
