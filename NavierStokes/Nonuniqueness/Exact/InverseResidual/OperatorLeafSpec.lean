/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The vectors of scalars and the leaves of the row program of the operator as packed rows

## Motivation

The distances of the leaves of the row program of the operator part of (4.77) of
arXiv:2509.25116v3 (p. 43) are stated for integers given as sums and rounded quotients. Which
packed rows are the 23 vectors of scalars of the program and its 27 leaves, entry by entry, in
terms of the entries of the first stages, and under which fits?

## The idea

A vector of scalars is a first stage, or a combination of first stages with node constants
rounded in place. Sums, differences and integer multiples of packed rows are the packed rows
of the entries, with no condition, and rounding in place needs the entries to fit their slots
with the rounding offset, `|x| + 2 ^ (s - 1) < 2 ^ (w - 1)`. A leaf is a series of one field,
or a sum of two, rounded and spread (`leafU`) or spread and moved up (`leafF`); its entries are
those of `seriesOf_zPack`, `leafU_zPack`, `leafF_zPack`, and the fits follow from a bound
`2 ^ gS` of the scalars of the field and a bound `2 ^ gΛ` of the entries of the stored rows.
Which vector and which family a leaf uses is read from the program by `rfl`.

## Main results

All for every program record `K` (scope: all records, all nodes, all fields).

* `zRound_zPack_of_abs` (all widths, all entries): rounding in place under
  `|c q| + 2 ^ (s - 1) < 2 ^ (W - 1)`.
* `abs_round_series_le` (all integers, all sizes): a sum of `L` products rounded by `r` bits is
  at most `2 ^ (W - 1)` in absolute value, under the bounds of
  `OperatorKernel.leafU_seriesOf_zPack`.
* `OperatorKernel.driftVec_zPack`, `weightedVec_zPack`, `zRound_mul_zPack`,
  `zRound_neg_mul_zPack`, `zRound_mul_add_mul_zPack`, `zRound_driftVec_zPack`,
  `zRound_driftQuot_zPack`: the combinations of `scalarsOf` at packed rows are packed rows.
* `OperatorKernel.scalarsOf_getD_zero`, …, `scalarsOf_getD_twentyTwo`: the 23 vectors of
  `scalarsOf` as the program forms them.
* `OperatorKernel.leafU_seriesOf_zPack`, `leafU_pseries_zPack`, `leafF_seriesOf_zPack`,
  `leafF_series_add_zPack`: the four kinds of leaves as packed rows of the integers that
  `OperatorLeafNear.lean` and `OperatorLeafSums.lean` are about.
* `OperatorKernel.leaf_zero`, …, `leaf_twentySix` (without `23`, which is
  `leaf_twentyThree`): the 27 leaves as the program forms them.

## Relations

`OperatorKernel.seriesOf_zPack`, `pseries_zPack`, `leafU_zPack`, `leafF_zPack`,
`leaf_twentyThree`, `abs_sum_mul_le`, `zFits_round`
(`Exact/InverseResidual/OperatorRowSpec.lean`);
`OperatorKernel.scalarsOf`, `weightedVec`, `driftVec`, `leafList`, `profLeaves`, `leaf`
(`Exact/InverseResidual/OperatorRowPrograms.lean`); SymLean's `zRound_zPack`, `zPack_smul`,
`zPack_add`, `zPack_sub`, `zPack_neg`, `ZFits`. The first stages as packed rows are
`OperatorKernel.fieldStage_zero_eq_zPack` and its companions
(`Exact/InverseResidual/OperatorStageSound.lean`), with the same form of the fits. The
distances of the integers of the leaves from the exact leaves are in
`Exact/InverseResidual/OperatorLeafNear.lean` and `OperatorLeafSums.lean`; the rows of the
expressions at leaves that are packed rows are `OperatorKernel.velRow_eq_zPack`.

## What stays open

The fits are hypotheses: they come from the guards of `opRowCheck` and from kernel checks of
the stored rows. The 27 leaves are not composed with the 23 vectors into one statement, and
the pressure rows are not treated. For the November data the fits are proved and the leaves
are composed with the vectors in `ExactCert/OperatorRows/LeafRounded.lean` and
`LeafMoved.lean`; the pressure rows are in `OperatorPressNear.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

/-- **Rounding a packed row in place, from a bound of the entries.** If `s + 1 ≤ W` and every
entry satisfies `|c q| + 2 ^ (s - 1) < 2 ^ (W - 1)`, then `zRound W n s` of the row of `c` is
the row of the entries `(c q + 2 ^ (s - 1)) / 2 ^ s`. -/
theorem zRound_zPack_of_abs {W n s : ℕ} (hsW : s + 1 ≤ W) {c : ℕ → ℤ}
    (h : ∀ q < n, |c q| + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    zRound W n s (zPack W n c) = zPack W n fun q ↦ (c q + 2 ^ (s - 1)) / 2 ^ s :=
  zRound_zPack hsW fun q hq ↦ by
    have h0 := h q hq
    have h1 := neg_abs_le (c q)
    have h3 := le_abs_self (c q)
    have h4 : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
    constructor <;> linarith

/-- **The entries of a rounded series, crudely.** Let `x_l` and `y_l`, `l < L`, be integers
of absolute value at most `2 ^ gS` and `2 ^ gΛ` with
`L 2 ^ gS 2 ^ gΛ + 2 ^ (r - 1) < 2 ^ (W - 1)`, the hypothesis `hround` of
`OperatorKernel.leafU_seriesOf_zPack`. Then the sum of the `L` products, rounded by `r` bits,
is at most `2 ^ (W - 1)` in absolute value. -/
theorem abs_round_series_le {L gS gΛ r W : ℕ} {x y : ℕ → ℤ} (hx : ∀ l < L, |x l| ≤ 2 ^ gS)
    (hy : ∀ l < L, |y l| ≤ 2 ^ gΛ)
    (hround : (L : ℤ) * (2 ^ gS * 2 ^ gΛ) + 2 ^ (r - 1) < 2 ^ (W - 1)) :
    |(∑ l ∈ range L, x l * y l + 2 ^ (r - 1)) / 2 ^ r| ≤ 2 ^ (W - 1) := by
  have h1 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS) (B := 2 ^ gΛ) (by positivity) hx hy)
  have h2 : (0 : ℤ) ≤ 2 ^ (r - 1) := by positivity
  have hlo : -2 ^ (W - 1) ≤ ∑ l ∈ range L, x l * y l := by linarith [h1.1]
  have hhi : ∑ l ∈ range L, x l * y l + 2 ^ (r - 1) < 2 ^ (W - 1) := by linarith [h1.2]
  have hz : ZFits W 1 fun _ ↦ (∑ l ∈ range L, x l * y l + 2 ^ (r - 1)) / 2 ^ r :=
    zFits_round (W := W) (n := 1) (s := r) (c := fun _ ↦ ∑ l ∈ range L, x l * y l)
      fun _ _ ↦ ⟨hlo, hhi⟩
  exact abs_le.mpr ⟨(hz 0 Nat.one_pos).1, (hz 0 Nat.one_pos).2.le⟩

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### The combinations of `scalarsOf` at packed rows -/

/-- **A drift of three packed rows** is the packed row of the entries
`cu e_k + cd1 d_k + cd2 dd_k`, with no condition. -/
theorem driftVec_zPack (w n : ℕ) (cu cd1 cd2 : ℤ) (e d dd : ℕ → ℤ) :
    driftVec cu cd1 cd2 (zPack w n e) (zPack w n d) (zPack w n dd) =
      zPack w n fun k ↦ cu * e k + cd1 * d k + cd2 * dd k := by
  unfold driftVec
  change cu * zPack w n e + cd1 * zPack w n d + cd2 * zPack w n dd = _
  rw [zPack_smul, zPack_smul, zPack_smul, zPack_add, zPack_add]

/-- **A weighted derivative of two packed rows** (the vectors `3, 4, 5`, `15` and
`20, 21, 22` of `scalarsOf`) is the packed row of the entries `cb d_k - sb e_k` rounded by `62`
bits, when they fit with the rounding offset. -/
theorem weightedVec_zPack {w n : ℕ} (cb sb : ℤ) {d e : ℕ → ℤ} (hw : 62 + 1 ≤ w)
    (hfit : ∀ k < n, |cb * d k - sb * e k| + 2 ^ (62 - 1) < 2 ^ (w - 1)) :
    weightedVec w n cb sb (zPack w n d) (zPack w n e) =
      zPack w n fun k ↦ (cb * d k - sb * e k + 2 ^ (62 - 1)) / 2 ^ 62 := by
  unfold weightedVec
  change zRound w n 62 (cb * zPack w n d - sb * zPack w n e) = _
  rw [zPack_smul, zPack_smul, zPack_sub]
  exact zRound_zPack_of_abs hw hfit

/-- **A rounded multiple of a packed row** (the vector `7` of `scalarsOf`) is the packed row
of the entries `x c_k` rounded by `s` bits, when they fit with the rounding offset. -/
theorem zRound_mul_zPack {w n s : ℕ} (x : ℤ) {c : ℕ → ℤ} (hw : s + 1 ≤ w)
    (hfit : ∀ k < n, |x * c k| + 2 ^ (s - 1) < 2 ^ (w - 1)) :
    zRound w n s (Int.mul x (zPack w n c)) =
      zPack w n fun k ↦ (x * c k + 2 ^ (s - 1)) / 2 ^ s := by
  change zRound w n s (x * zPack w n c) = _
  rw [zPack_smul]
  exact zRound_zPack_of_abs hw hfit

/-- **A rounded negated multiple of a packed row** (the vector `11` of `scalarsOf`) is the
packed row of the entries `-(x c_k)` rounded by `s` bits, when they fit with the rounding
offset. -/
theorem zRound_neg_mul_zPack {w n s : ℕ} (x : ℤ) {c : ℕ → ℤ} (hw : s + 1 ≤ w)
    (hfit : ∀ k < n, |-(x * c k)| + 2 ^ (s - 1) < 2 ^ (w - 1)) :
    zRound w n s (Int.neg (Int.mul x (zPack w n c))) =
      zPack w n fun k ↦ (-(x * c k) + 2 ^ (s - 1)) / 2 ^ s := by
  change zRound w n s (-(x * zPack w n c)) = _
  rw [zPack_smul, zPack_neg]
  exact zRound_zPack_of_abs hw hfit

/-- **A rounded multiple of a sum of a packed row and a multiple of a second one** (the vector
`9` of `scalarsOf`) is the packed row of the entries `x (c₁_k + y c₀_k)` rounded by `s` bits,
when they fit with the rounding offset. -/
theorem zRound_mul_add_mul_zPack {w n s : ℕ} (x y : ℤ) {c₁ c₀ : ℕ → ℤ} (hw : s + 1 ≤ w)
    (hfit : ∀ k < n, |x * (c₁ k + y * c₀ k)| + 2 ^ (s - 1) < 2 ^ (w - 1)) :
    zRound w n s (Int.mul x (Int.add (zPack w n c₁) (Int.mul y (zPack w n c₀)))) =
      zPack w n fun k ↦ (x * (c₁ k + y * c₀ k) + 2 ^ (s - 1)) / 2 ^ s := by
  change zRound w n s (x * (zPack w n c₁ + y * zPack w n c₀)) = _
  rw [zPack_smul, zPack_add, zPack_smul]
  exact zRound_zPack_of_abs hw hfit

/-- **A rounded drift of three packed rows** (the vectors `8` and `10` of `scalarsOf`) is the
packed row of the entries `cu e_k + cd1 d_k + cd2 dd_k` rounded by `s` bits, when they fit
with the rounding offset. -/
theorem zRound_driftVec_zPack {w n s : ℕ} (cu cd1 cd2 : ℤ) {e d dd : ℕ → ℤ} (hw : s + 1 ≤ w)
    (hfit : ∀ k < n, |cu * e k + cd1 * d k + cd2 * dd k| + 2 ^ (s - 1) < 2 ^ (w - 1)) :
    zRound w n s (driftVec cu cd1 cd2 (zPack w n e) (zPack w n d) (zPack w n dd)) =
      zPack w n fun k ↦ (cu * e k + cd1 * d k + cd2 * dd k + 2 ^ (s - 1)) / 2 ^ s := by
  rw [driftVec_zPack]
  exact zRound_zPack_of_abs hw hfit

/-- **The radial field-only vector at packed rows** (the vector `6` of `scalarsOf`): twice a
drift plus `cb (4 q₀ + q₁)`, rounded by `s` bits, is the packed row of the entries
`2 (cu e_k + cd1 d_k + cd2 dd_k) + cb (4 q₀_k + q₁_k)` rounded by `s` bits, when they fit with
the rounding offset. -/
theorem zRound_driftQuot_zPack {w n s : ℕ} (cu cd1 cd2 cb : ℤ) {e d dd q₀ q₁ : ℕ → ℤ}
    (hw : s + 1 ≤ w)
    (hfit : ∀ k < n, |2 * (cu * e k + cd1 * d k + cd2 * dd k) + cb * (4 * q₀ k + q₁ k)| +
      2 ^ (s - 1) < 2 ^ (w - 1)) :
    zRound w n s (Int.add
        (Int.mul 2 (driftVec cu cd1 cd2 (zPack w n e) (zPack w n d) (zPack w n dd)))
        (Int.mul cb (Int.add (Int.mul 4 (zPack w n q₀)) (zPack w n q₁)))) =
      zPack w n fun k ↦
        (2 * (cu * e k + cd1 * d k + cd2 * dd k) + cb * (4 * q₀ k + q₁ k) + 2 ^ (s - 1)) /
          2 ^ s := by
  rw [driftVec_zPack]
  change zRound w n s (2 * zPack w n (fun k ↦ cu * e k + cd1 * d k + cd2 * dd k) +
    cb * (4 * zPack w n q₀ + zPack w n q₁)) = _
  rw [zPack_smul, zPack_smul, zPack_add, zPack_smul, zPack_add]
  exact zRound_zPack_of_abs hw hfit

/-! ### The 23 vectors of `scalarsOf`, as the program forms them -/

/-- The vector `0` of `scalarsOf` is the first stage `0`. -/
theorem scalarsOf_getD_zero (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 0 0 = st.getD 0 0 := rfl

/-- The vector `1` of `scalarsOf` is the first stage `1`. -/
theorem scalarsOf_getD_one (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 1 0 = st.getD 1 0 := rfl

/-- The vector `2` of `scalarsOf` is the first stage `2`. -/
theorem scalarsOf_getD_two (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 2 0 = st.getD 2 0 := rfl

/-- The vector `3` of `scalarsOf` is the weighted derivative of the first stages `3`, `0`. -/
theorem scalarsOf_getD_three (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 3 0 =
      weightedVec K.w K.nF (K.cosB a) (K.sinB a) (st.getD 3 0) (st.getD 0 0) := rfl

/-- The vector `4` of `scalarsOf` is the weighted derivative of the first stages `4`, `1`. -/
theorem scalarsOf_getD_four (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 4 0 =
      weightedVec K.w K.nF (K.cosB a) (K.sinB a) (st.getD 4 0) (st.getD 1 0) := rfl

/-- The vector `5` of `scalarsOf` is the weighted derivative of the first stages `5`, `2`. -/
theorem scalarsOf_getD_five (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 5 0 =
      weightedVec K.w K.nF (K.cosB a) (K.sinB a) (st.getD 5 0) (st.getD 2 0) := rfl

/-- The vector `6` of `scalarsOf`: twice the drift of the first stages `0`, `3`, `6` plus
`cosB` times `4` times the stage `9` plus the stage `10`, rounded by `63` bits. -/
theorem scalarsOf_getD_six (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 6 0 =
      zRound K.w K.nF 63 (Int.add
        (Int.mul 2 (driftVec (K.cu a) (K.cd1 a) (K.cd2 a) (st.getD 0 0) (st.getD 3 0)
          (st.getD 6 0)))
        (Int.mul (K.cosB a) (Int.add (Int.mul 4 (st.getD 9 0)) (st.getD 10 0)))) := rfl

/-- The vector `7` of `scalarsOf`: `cosB` times the first stage `9`, rounded by `62` bits. -/
theorem scalarsOf_getD_seven (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 7 0 =
      zRound K.w K.nF 62 (Int.mul (K.cosB a) (st.getD 9 0)) := rfl

/-- The vector `8` of `scalarsOf`: the drift of the first stages `1`, `4`, `7`, rounded by
`62` bits. -/
theorem scalarsOf_getD_eight (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 8 0 =
      zRound K.w K.nF 62 (driftVec (K.cu a) (K.cd1 a) (K.cd2 a) (st.getD 1 0) (st.getD 4 0)
        (st.getD 7 0)) := rfl

/-- The vector `9` of `scalarsOf`: `cosB` times the stage `10` plus `8` times the stage `9`,
rounded by `62` bits. -/
theorem scalarsOf_getD_nine (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 9 0 =
      zRound K.w K.nF 62 (Int.mul (K.cosB a)
        (Int.add (st.getD 10 0) (Int.mul 8 (st.getD 9 0)))) := rfl

/-- The vector `10` of `scalarsOf`: the drift of the first stages `2`, `5`, `8`, rounded by
`62` bits. -/
theorem scalarsOf_getD_ten (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 10 0 =
      zRound K.w K.nF 62 (driftVec (K.cu a) (K.cd1 a) (K.cd2 a) (st.getD 2 0) (st.getD 5 0)
        (st.getD 8 0)) := rfl

/-- The vector `11` of `scalarsOf`: minus `cosB` times the first stage `11`, rounded by `62`
bits. -/
theorem scalarsOf_getD_eleven (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 11 0 =
      zRound K.w K.nF 62 (Int.neg (Int.mul (K.cosB a) (st.getD 11 0))) := rfl

/-- The vector `12` of `scalarsOf` is the first stage `14` (the radial table). -/
theorem scalarsOf_getD_twelve (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 12 0 = st.getD 14 0 := rfl

/-- The vector `13` of `scalarsOf` is the first stage `15` (the polar table). -/
theorem scalarsOf_getD_thirteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 13 0 = st.getD 15 0 := rfl

/-- The vector `14` of `scalarsOf` is the first stage `16` (the azimuthal table). -/
theorem scalarsOf_getD_fourteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 14 0 = st.getD 16 0 := rfl

/-- The vector `15` of `scalarsOf`: `sinB` times the stage `12` minus `sinSq` times the stage
`13`, rounded by `62` bits; it is `weightedVec` with these two constants. -/
theorem scalarsOf_getD_fifteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 15 0 =
      weightedVec K.w K.nF (K.sinB a) (K.sinSq a) (st.getD 12 0) (st.getD 13 0) := rfl

/-- The vector `16` of `scalarsOf` is the first stage `13` (the quotient of the pressure). -/
theorem scalarsOf_getD_sixteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 16 0 = st.getD 13 0 := rfl

/-- The vector `17` of `scalarsOf` is the first stage `17` (the radial source of the
profile). -/
theorem scalarsOf_getD_seventeen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 17 0 = st.getD 17 0 := rfl

/-- The vector `18` of `scalarsOf` is the first stage `18` (the polar source of the
profile). -/
theorem scalarsOf_getD_eighteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 18 0 = st.getD 18 0 := rfl

/-- The vector `19` of `scalarsOf` is the first stage `19` (the swirl source of the
profile). -/
theorem scalarsOf_getD_nineteen (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 19 0 = st.getD 19 0 := rfl

/-- The vector `20` of `scalarsOf` is the weighted derivative of the first stages `20`,
`17`, in the slots of the profile. -/
theorem scalarsOf_getD_twenty (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 20 0 =
      weightedVec K.v K.K (K.cosB a) (K.sinB a) (st.getD 20 0) (st.getD 17 0) := rfl

/-- The vector `21` of `scalarsOf` is the weighted derivative of the first stages `21`,
`18`, in the slots of the profile. -/
theorem scalarsOf_getD_twentyOne (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 21 0 =
      weightedVec K.v K.K (K.cosB a) (K.sinB a) (st.getD 21 0) (st.getD 18 0) := rfl

/-- The vector `22` of `scalarsOf` is the weighted derivative of the first stages `22`,
`19`, in the slots of the profile. -/
theorem scalarsOf_getD_twentyTwo (a : ℕ) (st : List ℤ) :
    (K.scalarsOf a st).getD 22 0 =
      weightedVec K.v K.K (K.cosB a) (K.sinB a) (st.getD 22 0) (st.getD 19 0) := rfl

/-! ### The four kinds of leaves as packed rows -/

/-- **A rounded leaf of a field as a packed row.** For scalars `c` that fit the slots of width
`w`, of absolute value at most `2 ^ gS` on the columns of the field `j`, and angular rows below
`2 ^ (W₂ nA)` with entries at most `2 ^ gΛ`, with `2 L 2 ^ gS 2 ^ gΛ < 2 ^ W₂` and
`L 2 ^ gS 2 ^ gΛ + 2 ^ (r₂ - 1) < 2 ^ (W₂ - 1)`: the leaf is the packed row, in the slots of
width `W`, of the sums `∑_l c (L j + l) Λ_{l k}` rounded by `r₂` bits. -/
theorem leafU_seriesOf_zPack {w f gS gΛ j : ℕ} {c : ℕ → ℤ} (hw : 0 < w)
    (hr : K.r₂ + 1 ≤ K.W₂) (hW : K.W₂ ≤ K.W) (hn : K.nA ≤ 2 ^ K.lg) (h : ZFits w K.nF c)
    (hj : j < K.F) (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hS : ∀ l < K.L, |c (K.L * j + l)| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂)
    (hround : (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) + 2 ^ (K.r₂ - 1) < 2 ^ (K.W₂ - 1)) :
    K.leafU K.nA (K.seriesOf w f (zPack w K.nF c) j) =
      zPack K.W K.nA fun k ↦
        (∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) +
          2 ^ (K.r₂ - 1)) / 2 ^ K.r₂ := by
  have hW₂ : 0 < K.W₂ := by omega
  have hb : ∀ k < K.nA,
      -2 ^ (K.W₂ - 1) ≤ ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) ∧
        ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) +
          2 ^ (K.r₂ - 1) < 2 ^ (K.W₂ - 1) := fun k hk ↦ by
    have h1 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS) (B := 2 ^ gΛ) (by positivity) hS
      (fun l hl ↦ hΛ l hl k hk))
    have h2 : (0 : ℤ) ≤ 2 ^ (K.r₂ - 1) := by positivity
    constructor <;> linarith [h1.1, h1.2]
  rw [K.seriesOf_zPack hw hW₂ h hj hrows hS hΛ hfit, K.leafU_zPack hr hW hn hb]

/-- **A rounded leaf of the profile as a packed row**: the statement of
`leafU_seriesOf_zPack` for the `K` columns of the profile, its angular rows and its `nP`
slots. -/
theorem leafU_pseries_zPack {f gS gΛ : ℕ} {c : ℕ → ℤ} (hv : 0 < K.v) (hr : K.r₂ + 1 ≤ K.W₂)
    (hW : K.W₂ ≤ K.W) (hn : K.nP ≤ 2 ^ K.lg) (h : ZFits K.v K.K c)
    (hrows : ∀ l < K.K, K.plam f l < 2 ^ (K.W₂ * K.nP)) (hS : ∀ l < K.K, |c l| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.K, ∀ k < K.nP, |signedSlot K.W₂ k (K.plam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.K * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂)
    (hround : (K.K : ℤ) * (2 ^ gS * 2 ^ gΛ) + 2 ^ (K.r₂ - 1) < 2 ^ (K.W₂ - 1)) :
    K.leafU K.nP (K.pseries f (zPack K.v K.K c)) =
      zPack K.W K.nP fun k ↦
        (∑ l ∈ range K.K, c l * signedSlot K.W₂ k (K.plam f l) + 2 ^ (K.r₂ - 1)) /
          2 ^ K.r₂ := by
  have hW₂ : 0 < K.W₂ := by omega
  have hb : ∀ k < K.nP,
      -2 ^ (K.W₂ - 1) ≤ ∑ l ∈ range K.K, c l * signedSlot K.W₂ k (K.plam f l) ∧
        ∑ l ∈ range K.K, c l * signedSlot K.W₂ k (K.plam f l) + 2 ^ (K.r₂ - 1) <
          2 ^ (K.W₂ - 1) := fun k hk ↦ by
    have h1 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS) (B := 2 ^ gΛ) (by positivity) hS
      (fun l hl ↦ hΛ l hl k hk))
    have h2 : (0 : ℤ) ≤ 2 ^ (K.r₂ - 1) := by positivity
    constructor <;> linarith [h1.1, h1.2]
  rw [K.pseries_zPack hv hW₂ h hrows hS hΛ hfit, K.leafU_zPack hr hW hn hb]

/-- **A leaf of one series moved up as a packed row** (the leaves of the tables and the
pressure rows). Under the hypotheses of `seriesOf_zPack` and `L 2 ^ gS 2 ^ gΛ < 2 ^ (W₂ - 1)`:
the leaf is the packed row, in the slots of width `W`, of `2 ^ 62` times the sums
`∑_l c (L j + l) Λ_{l k}`. -/
theorem leafF_seriesOf_zPack {w f gS gΛ j : ℕ} {c : ℕ → ℤ} (hw : 0 < w) (hW₂ : 0 < K.W₂)
    (hW : K.W₂ ≤ K.W) (hn : K.nA ≤ 2 ^ K.lg) (h : ZFits w K.nF c) (hj : j < K.F)
    (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hS : ∀ l < K.L, |c (K.L * j + l)| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂)
    (hsize : (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) < 2 ^ (K.W₂ - 1)) :
    K.leafF K.nA (K.seriesOf w f (zPack w K.nF c) j) =
      zPack K.W K.nA fun k ↦
        2 ^ 62 * ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) := by
  have hb : ∀ k < K.nA,
      -2 ^ (K.W₂ - 1) ≤ ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) ∧
        ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) <
          2 ^ (K.W₂ - 1) := fun k hk ↦ by
    have h1 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS) (B := 2 ^ gΛ) (by positivity) hS
      (fun l hl ↦ hΛ l hl k hk))
    constructor <;> linarith [h1.1, h1.2]
  rw [K.seriesOf_zPack hw hW₂ h hj hrows hS hΛ hfit, K.leafF_zPack hW₂ hW hn hb]

/-- **A leaf of two series moved up as a packed row** (the leaves `0, 1, 2`). For two vectors
of scalars in the slots of the fields and two families of angular rows, each under the
hypotheses of `seriesOf_zPack`, and
`L 2 ^ gS₁ 2 ^ gΛ₁ + L 2 ^ gS₂ 2 ^ gΛ₂ < 2 ^ (W₂ - 1)`: the leaf is the packed row, in the
slots of width `W`, of `2 ^ 62` times the sums of the two series. -/
theorem leafF_series_add_zPack {f₁ f₂ gS₁ gS₂ gΛ₁ gΛ₂ j : ℕ} {c₁ c₂ : ℕ → ℤ} (hw : 0 < K.w)
    (hW₂ : 0 < K.W₂) (hW : K.W₂ ≤ K.W) (hn : K.nA ≤ 2 ^ K.lg) (h₁ : ZFits K.w K.nF c₁)
    (h₂ : ZFits K.w K.nF c₂) (hj : j < K.F)
    (hrows₁ : ∀ l < K.L, K.lam f₁ l < 2 ^ (K.W₂ * K.nA))
    (hrows₂ : ∀ l < K.L, K.lam f₂ l < 2 ^ (K.W₂ * K.nA))
    (hS₁ : ∀ l < K.L, |c₁ (K.L * j + l)| ≤ 2 ^ gS₁)
    (hS₂ : ∀ l < K.L, |c₂ (K.L * j + l)| ≤ 2 ^ gS₂)
    (hΛ₁ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f₁ l)| ≤ 2 ^ gΛ₁)
    (hΛ₂ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f₂ l)| ≤ 2 ^ gΛ₂)
    (hfit₁ : 2 * K.L * 2 ^ gS₁ * 2 ^ gΛ₁ < 2 ^ K.W₂)
    (hfit₂ : 2 * K.L * 2 ^ gS₂ * 2 ^ gΛ₂ < 2 ^ K.W₂)
    (hsize : (K.L : ℤ) * (2 ^ gS₁ * 2 ^ gΛ₁) + (K.L : ℤ) * (2 ^ gS₂ * 2 ^ gΛ₂) <
      2 ^ (K.W₂ - 1)) :
    K.leafF K.nA (Int.add (K.series f₁ (zPack K.w K.nF c₁) j)
        (K.series f₂ (zPack K.w K.nF c₂) j)) =
      zPack K.W K.nA fun k ↦
        2 ^ 62 * (∑ l ∈ range K.L, c₁ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₁ l) +
          ∑ l ∈ range K.L, c₂ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₂ l)) := by
  have hb : ∀ k < K.nA,
      -2 ^ (K.W₂ - 1) ≤
          ∑ l ∈ range K.L, c₁ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₁ l) +
            ∑ l ∈ range K.L, c₂ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₂ l) ∧
        ∑ l ∈ range K.L, c₁ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₁ l) +
            ∑ l ∈ range K.L, c₂ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₂ l) <
          2 ^ (K.W₂ - 1) := fun k hk ↦ by
    have a1 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS₁) (B := 2 ^ gΛ₁) (by positivity) hS₁
      (fun l hl ↦ hΛ₁ l hl k hk))
    have a2 := abs_le.mp (abs_sum_mul_le (A := 2 ^ gS₂) (B := 2 ^ gΛ₂) (by positivity) hS₂
      (fun l hl ↦ hΛ₂ l hl k hk))
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  unfold OperatorKernel.series
  rw [K.seriesOf_zPack hw hW₂ h₁ hj hrows₁ hS₁ hΛ₁ hfit₁,
    K.seriesOf_zPack hw hW₂ h₂ hj hrows₂ hS₂ hΛ₂ hfit₂]
  change K.leafF K.nA
    (zPack K.W₂ K.nA (fun k ↦
        ∑ l ∈ range K.L, c₁ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₁ l)) +
      zPack K.W₂ K.nA (fun k ↦
        ∑ l ∈ range K.L, c₂ (K.L * j + l) * signedSlot K.W₂ k (K.lam f₂ l))) = _
  rw [zPack_add, K.leafF_zPack hW₂ hW hn hb]

/-! ### The 27 leaves, as the program forms them -/

/-- The leaf `0`: the series of the vectors `6`, `7` on the families `0`, `2`, moved up. -/
theorem leaf_zero (a j : ℕ) :
    K.leaf a j 0 = K.leafF K.nA (Int.add (K.series 0 ((K.scalars a).getD 6 0) j)
      (K.series 2 ((K.scalars a).getD 7 0) j)) := rfl

/-- The leaf `1`: the series of the vectors `8`, `9` on the families `3`, `5`, moved up. -/
theorem leaf_one (a j : ℕ) :
    K.leaf a j 1 = K.leafF K.nA (Int.add (K.series 3 ((K.scalars a).getD 8 0) j)
      (K.series 5 ((K.scalars a).getD 9 0) j)) := rfl

/-- The leaf `2`: the series of the vectors `10`, `11` on the families `6`, `9`, moved up. -/
theorem leaf_two (a j : ℕ) :
    K.leaf a j 2 = K.leafF K.nA (Int.add (K.series 6 ((K.scalars a).getD 10 0) j)
      (K.series 9 ((K.scalars a).getD 11 0) j)) := rfl

/-- The leaf `3`: the series of the vector `0` on the family `0`, rounded. -/
theorem leaf_three (a j : ℕ) :
    K.leaf a j 3 = K.leafU K.nA (K.series 0 ((K.scalars a).getD 0 0) j) := rfl

/-- The leaf `4`: the series of the vector `1` on the family `3`, rounded. -/
theorem leaf_four (a j : ℕ) :
    K.leaf a j 4 = K.leafU K.nA (K.series 3 ((K.scalars a).getD 1 0) j) := rfl

/-- The leaf `5`: the series of the vector `2` on the family `6`, rounded. -/
theorem leaf_five (a j : ℕ) :
    K.leaf a j 5 = K.leafU K.nA (K.series 6 ((K.scalars a).getD 2 0) j) := rfl

/-- The leaf `6`: the series of the vector `3` on the family `0`, rounded. -/
theorem leaf_six (a j : ℕ) :
    K.leaf a j 6 = K.leafU K.nA (K.series 0 ((K.scalars a).getD 3 0) j) := rfl

/-- The leaf `7`: the series of the vector `4` on the family `3`, rounded. -/
theorem leaf_seven (a j : ℕ) :
    K.leaf a j 7 = K.leafU K.nA (K.series 3 ((K.scalars a).getD 4 0) j) := rfl

/-- The leaf `8`: the series of the vector `5` on the family `6`, rounded. -/
theorem leaf_eight (a j : ℕ) :
    K.leaf a j 8 = K.leafU K.nA (K.series 6 ((K.scalars a).getD 5 0) j) := rfl

/-- The leaf `9`: the series of the vector `0` on the family `1`, rounded. -/
theorem leaf_nine (a j : ℕ) :
    K.leaf a j 9 = K.leafU K.nA (K.series 1 ((K.scalars a).getD 0 0) j) := rfl

/-- The leaf `10`: the series of the vector `1` on the family `4`, rounded. -/
theorem leaf_ten (a j : ℕ) :
    K.leaf a j 10 = K.leafU K.nA (K.series 4 ((K.scalars a).getD 1 0) j) := rfl

/-- The leaf `11`: the series of the vector `2` on the family `7`, rounded. -/
theorem leaf_eleven (a j : ℕ) :
    K.leaf a j 11 = K.leafU K.nA (K.series 7 ((K.scalars a).getD 2 0) j) := rfl

/-- The leaf `12`: the series of the vector `2` on the family `8`, rounded. -/
theorem leaf_twelve (a j : ℕ) :
    K.leaf a j 12 = K.leafU K.nA (K.series 8 ((K.scalars a).getD 2 0) j) := rfl

/-- The leaf `13`: the series of the vector `17` on the profile family `0`, rounded. -/
theorem leaf_thirteen (a j : ℕ) :
    K.leaf a j 13 = K.leafU K.nP (K.pseries 0 ((K.scalars a).getD 17 0)) := rfl

/-- The leaf `14`: the series of the vector `18` on the profile family `2`, rounded. -/
theorem leaf_fourteen (a j : ℕ) :
    K.leaf a j 14 = K.leafU K.nP (K.pseries 2 ((K.scalars a).getD 18 0)) := rfl

/-- The leaf `15`: the series of the vector `19` on the profile family `4`, rounded. -/
theorem leaf_fifteen (a j : ℕ) :
    K.leaf a j 15 = K.leafU K.nP (K.pseries 4 ((K.scalars a).getD 19 0)) := rfl

/-- The leaf `16`: the series of the vector `20` on the profile family `0`, rounded. -/
theorem leaf_sixteen (a j : ℕ) :
    K.leaf a j 16 = K.leafU K.nP (K.pseries 0 ((K.scalars a).getD 20 0)) := rfl

/-- The leaf `17`: the series of the vector `21` on the profile family `2`, rounded. -/
theorem leaf_seventeen (a j : ℕ) :
    K.leaf a j 17 = K.leafU K.nP (K.pseries 2 ((K.scalars a).getD 21 0)) := rfl

/-- The leaf `18`: the series of the vector `22` on the profile family `4`, rounded. -/
theorem leaf_eighteen (a j : ℕ) :
    K.leaf a j 18 = K.leafU K.nP (K.pseries 4 ((K.scalars a).getD 22 0)) := rfl

/-- The leaf `19`: the series of the vector `17` on the profile family `1`, rounded. -/
theorem leaf_nineteen (a j : ℕ) :
    K.leaf a j 19 = K.leafU K.nP (K.pseries 1 ((K.scalars a).getD 17 0)) := rfl

/-- The leaf `20`: the series of the vector `18` on the profile family `3`, rounded. -/
theorem leaf_twenty (a j : ℕ) :
    K.leaf a j 20 = K.leafU K.nP (K.pseries 3 ((K.scalars a).getD 18 0)) := rfl

/-- The leaf `21`: the series of the vector `19` on the profile family `5`, rounded. -/
theorem leaf_twentyOne (a j : ℕ) :
    K.leaf a j 21 = K.leafU K.nP (K.pseries 5 ((K.scalars a).getD 19 0)) := rfl

/-- The leaf `22`: the series of the vector `19` on the profile family `6`, rounded. -/
theorem leaf_twentyTwo (a j : ℕ) :
    K.leaf a j 22 = K.leafU K.nP (K.pseries 6 ((K.scalars a).getD 19 0)) := rfl

/-- The leaf `24`: the series of the vector `12`, in the slots of the tables, on the family
`10`, moved up. -/
theorem leaf_twentyFour (a j : ℕ) :
    K.leaf a j 24 = K.leafF K.nA (K.seriesOf K.wt 10 ((K.scalars a).getD 12 0) j) := rfl

/-- The leaf `25`: the series of the vector `13`, in the slots of the tables, on the family
`11`, moved up. -/
theorem leaf_twentyFive (a j : ℕ) :
    K.leaf a j 25 = K.leafF K.nA (K.seriesOf K.wt 11 ((K.scalars a).getD 13 0) j) := rfl

/-- The leaf `26`: the series of the vector `14`, in the slots of the tables, on the family
`6`, moved up. -/
theorem leaf_twentySix (a j : ℕ) :
    K.leaf a j 26 = K.leafF K.nA (K.seriesOf K.wt 6 ((K.scalars a).getD 14 0) j) := rfl

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
