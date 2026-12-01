/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowPrograms
public import NavierStokes.Nonuniqueness.Exact.Transport.RowSpec
public import Upstream.SymLean.Numerics.SignedSpread
public import CAS.Numerics.PackedRowSums
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# The integers of the row program of the operator are the entries of its expressions

## Motivation

The kernel program of a row of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) holds
every row of coefficients as one integer. Which integers are the slots of its series, of its
leaves and of its three velocity rows, and under which conditions on the sizes?

## The idea

Every step of the program is one operation on packed rows whose value SymLean knows when the
entries fit their slots. A series is a packed combination of the stored angular rows with the
scalars of one field, read from a window of a vector over all fields: its slot `k` is
`∑_l s_l Λ_{l k}`. A leaf is a series rounded in place and spread to the wide slots, or spread
and multiplied by `2 ^ 62`. The velocity rows are the packed values of the expressions
`velExpr0`, `velExpr1`, `velExpr2` at the leaves, so they are the packed rows of the entries
of the expressions, with no condition: products of rows are products of integers. The scales
of the leaves and of the scalars add up to `2 ^ 222` in every term of the three expressions.

## Main results

All for every program record `K` (scope: all records, all nodes, all fields).

* `cast_slotBias`, `signedSlot_zPack_biased`, `zFits_round`, `abs_sum_mul_le`,
  `zOfBiased_packedRowCombination_slots`, `fitsSlot_sum_signedSlot_mul`,
  `pack_eq_zPack_of_len_le`: general facts about packed rows and row expressions.
* `OperatorKernel.seriesWin_eq`, `seriesWin_eq_of_bounds`, `pseriesWin_eq`,
  `pseriesWin_eq_of_bounds`: a series is the packed row of the sums `∑_l s_l Λ_{l k}`.
* `OperatorKernel.window_zPack`, `signedSlot_window`: the window of the field `j` of a packed
  vector holds the entries `c (L j + l)`.
* `OperatorKernel.seriesOf_zPack`, `pseries_zPack`: the series of a packed vector of scalars.
* `OperatorKernel.leafU_zPack`, `leafF_zPack`: the two kinds of leaves of a packed series.
* `OperatorKernel.velRow_eq_zPack`, `velRow_zero_eq_zPack`, `velRow_one_eq_zPack`,
  `velRow_two_eq_zPack`, `velRow_eq_zPack_of_len_le`: the velocity rows are the packed rows of
  the entries of the expressions at the entries of the leaves.
* `opLeafScale`, `opScalarScale`, `scale_velExpr0`, `scale_velExpr1`, `scale_velExpr2`,
  `scaled_velExpr0`, `scaled_velExpr1`, `scaled_velExpr2` (all `K`): every sum of the three
  expressions adds rows of the same scale, and the scale of each expression is `222`.
* `OperatorKernel.leaf_twentyThree`: the leaf `23` is the row `(1, 0, 1)`.

## Relations

`OperatorKernel` and its programs (`Exact/InverseResidual/OperatorRowPrograms.lean`);
`velExpr0`, `velExpr1`, `velExpr2`, `opLeafLen` (`Exact/InverseResidual/OperatorExprs.lean`);
`RowExpr.pack_eq_zPack`, `RowExpr.coeff_eq_zero`, `RowExpr.Scaled`, `RowExpr.scale`
(`Upstream/SymLean/Numerics/RowExpr.lean`); `zSpread_zPack`
(`Upstream/SymLean/Numerics/SignedSpread.lean`); `zOfBiased_eq_zPack`
(`Exact/Transport/RowSpec.lean`); SymLean's `signedSlot_packedRowCombination_slots`,
`fitsSlot_sum_mul`, `packedRowCombination_lt`, `zRound_zPack`, `zPack_biased_toNat`,
`shiftRight_packSlots`, `packSlots_land_slotMask`, `slot_packed_eq`, `zPack_smul`,
`zPack_extend`. `Exact/InverseResidual/OperatorLeafNear.lean` compares the entries of the
leaves with the exact series. The seven general facts are candidates for SymLean.

## What stays open

The first stages (`opStage`), the scalars (`scalarsOf`), the pressure rows and the forms are
not specified here. The sizes that the statements ask for are hypotheses: they come from the
guards of `opRowCheck` and from kernel checks of the stored rows.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank.Laurent (zOfBiased zOfBiased_eq_zPack)

/-! ### General facts about packed rows -/

/-- The bias of a slot of positive width `w` is `2 ^ (w - 1)`. -/
theorem cast_slotBias {w : ℕ} (hw : 0 < w) : (slotBias w : ℤ) = 2 ^ (w - 1) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
  rw [slotBias_succ, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]

/-- **A signed slot of the biased form of a packed row is its entry**, for entries that fit
their slots. -/
theorem signedSlot_zPack_biased {w n : ℕ} (hw : 0 < w) {c : ℕ → ℤ} (h : ZFits w n c) {q : ℕ}
    (hq : q < n) : signedSlot w q (Int.toNat (Int.add (zPack w n c) (zBias w n))) = c q := by
  have h0 : 0 ≤ c q + 2 ^ (w - 1) := by linarith [(h q hq).1]
  rw [zPack_biased_toNat hw h, signedSlot, slot_packed_eq (toNat_slots_lt hw h),
    ite_eq_left hq, Int.toNat_of_nonneg h0, cast_slotBias hw]
  ring

/-- **Rounded entries fit their slots**: under the hypothesis of `zRound_zPack`, the entries
`(c q + 2 ^ (s - 1)) / 2 ^ s` lie in `[-2 ^ (W - 1), 2 ^ (W - 1))`. -/
theorem zFits_round {W n s : ℕ} {c : ℕ → ℤ}
    (h : ∀ q < n, -2 ^ (W - 1) ≤ c q ∧ c q + 2 ^ (s - 1) < 2 ^ (W - 1)) :
    ZFits W n fun q ↦ (c q + 2 ^ (s - 1)) / 2 ^ s := by
  intro q hq
  obtain ⟨h1, h2⟩ := h q hq
  have hs : (0 : ℤ) < 2 ^ s := by positivity
  have hs1 : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hh : (0 : ℤ) ≤ 2 ^ (s - 1) := by positivity
  have hW : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
  have hprod : (2 : ℤ) ^ (W - 1) ≤ 2 ^ (W - 1) * 2 ^ s := le_mul_of_one_le_right hW hs1
  constructor
  · exact Int.le_ediv_of_mul_le hs (by linarith)
  · exact Int.ediv_lt_of_lt_mul hs (by linarith)

/-- A sum of `n` products of integers bounded by `A` and `B` is at most `n A B` in absolute
value. -/
theorem abs_sum_mul_le {n : ℕ} {x y : ℕ → ℤ} {A B : ℤ} (hA : 0 ≤ A) (hx : ∀ j < n, |x j| ≤ A)
    (hy : ∀ j < n, |y j| ≤ B) : |∑ j ∈ range n, x j * y j| ≤ n * (A * B) := by
  calc |∑ j ∈ range n, x j * y j| ≤ ∑ j ∈ range n, |x j * y j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range n, A * B := sum_le_sum fun j hj ↦ by
        rw [abs_mul]
        exact mul_le_mul (hx j (mem_range.mp hj)) (hy j (mem_range.mp hj)) (abs_nonneg _) hA
    _ = n * (A * B) := by rw [sum_const, card_range, nsmul_eq_mul]

/-- An integer of absolute value at most `2 ^ g` has `natAbs` at most `2 ^ g`. -/
theorem natAbs_le_two_pow_of_abs_le {x : ℤ} {g : ℕ} (h : |x| ≤ 2 ^ g) : x.natAbs ≤ 2 ^ g := by
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

/-- **The fit of a combination from bounds**: if the coefficients are at most `2 ^ gS` and
the entries of the rows at the slot `k` at most `2 ^ gΛ` in absolute value, and
`2 n 2 ^ gS 2 ^ gΛ < 2 ^ W`, the sum of the `n` products fits a slot of width `W`. -/
theorem fitsSlot_sum_signedSlot_mul {wc W n win gS gΛ k : ℕ} {rows : ℕ → ℕ}
    (hS : ∀ j < n, |signedSlot wc j win| ≤ 2 ^ gS)
    (hΛ : ∀ j < n, |signedSlot W k (rows j)| ≤ 2 ^ gΛ) (hw : 2 * n * 2 ^ gS * 2 ^ gΛ < 2 ^ W) :
    FitsSlot W (∑ j ∈ range n, signedSlot wc j win * signedSlot W k (rows j)) :=
  fitsSlot_sum_mul (fun j hj ↦ natAbs_le_two_pow_of_abs_le (hS j hj))
    (fun j hj ↦ natAbs_le_two_pow_of_abs_le (hΛ j hj)) hw

/-- **A packed combination with coefficients from the slots of a biased row, as a signed
row.** If every row is below `2 ^ (W q)` and every entry of the combination fits its slot, the
signed row of the combination is the packed row of the sums
`∑_j signedSlot wc j win * signedSlot W k (rows j)`. -/
theorem zOfBiased_packedRowCombination_slots {wc W q n win : ℕ} {rows : ℕ → ℕ} (hW : 0 < W)
    (hrows : ∀ j < n, rows j < 2 ^ (W * q))
    (hfit : ∀ k < q,
      FitsSlot W (∑ j ∈ range n, signedSlot wc j win * signedSlot W k (rows j))) :
    zOfBiased W q (packedRowCombination W q n (slotBias wc) (fun j ↦ slot wc j win) rows) =
      zPack W q fun k ↦ ∑ j ∈ range n, signedSlot wc j win * signedSlot W k (rows j) := by
  rw [zOfBiased_eq_zPack hW (packedRowCombination_lt (α := slotBias wc)
    (s := fun j ↦ slot wc j win) hrows hfit)]
  exact zPack_congr fun k hk ↦ signedSlot_packedRowCombination_slots hrows hfit hk

/-- **The packed value of an expression as a row of `N` slots**, for every `N` that holds the
expression: the entries past the length of the expression vanish. -/
theorem pack_eq_zPack_of_len_le {ι κ : Type} {W N : ℕ} {n : ι → ℕ} {x : ι → ℤ}
    {c : ι → ℕ → ℤ} (z : κ → ℤ) (hx : ∀ i, x i = zPack W (n i) (c i)) (e : RowExpr ι κ)
    (hN : RowExpr.len n e ≤ N) :
    RowExpr.pack W x z e = zPack W N (RowExpr.coeff n c z e) := by
  rw [RowExpr.pack_eq_zPack z hx e]
  exact (zPack_extend hN fun q hq _ ↦ RowExpr.coeff_eq_zero n c z e hq).symm

/-! ### The scales of the three expressions -/

/-- The exponent of the grid of the leaf `i`: `222` for the field-only leaves `0, 1, 2` and the
table leaves `24, 25, 26`, `80` for the series `3` to `22`, `0` for the row of `2 cos θ`. -/
def opLeafScale (i : ℕ) : ℕ :=
  cond (Nat.ble i 2) 222 (cond (Nat.ble i 22) 80 (cond (Nat.beq i 23) 0 222))

/-- The exponent of the grid of the scalar `k`: `62` for the scalars `0`, `1` and `4`, `0` for
the integers `-1` and `2`. -/
def opScalarScale (k : ℕ) : ℕ := cond (Nat.ble k 1) 62 (cond (Nat.beq k 4) 62 0)

/-- The scale of the radial expression is `222`. -/
theorem scale_velExpr0 (K : ℕ) : RowExpr.scale opLeafScale opScalarScale (velExpr0 K) = 222 :=
  rfl

/-- The scale of the polar expression is `222`. -/
theorem scale_velExpr1 (K : ℕ) : RowExpr.scale opLeafScale opScalarScale (velExpr1 K) = 222 :=
  rfl

/-- The scale of the azimuthal expression is `222`. -/
theorem scale_velExpr2 (K : ℕ) : RowExpr.scale opLeafScale opScalarScale (velExpr2 K) = 222 :=
  rfl

/-- Every sum of the radial expression adds rows of the same scale. -/
theorem scaled_velExpr0 (K : ℕ) : RowExpr.Scaled opLeafScale opScalarScale (velExpr0 K) := by
  simp only [velExpr0, prodE, widenE, RowExpr.Scaled, RowExpr.scale]
  decide

/-- Every sum of the polar expression adds rows of the same scale. -/
theorem scaled_velExpr1 (K : ℕ) : RowExpr.Scaled opLeafScale opScalarScale (velExpr1 K) := by
  simp only [velExpr1, prodE, prodCosE, widenE, RowExpr.Scaled, RowExpr.scale]
  decide

/-- Every sum of the azimuthal expression adds rows of the same scale. -/
theorem scaled_velExpr2 (K : ℕ) : RowExpr.Scaled opLeafScale opScalarScale (velExpr2 K) := by
  simp only [velExpr2, prodE, prodCosE, widenE, RowExpr.Scaled, RowExpr.scale]
  decide

namespace OperatorKernel

variable (K : OperatorKernel)

/-! ### Series -/

/-- **A series of a field is the packed row of its sums.** If the stored angular rows of the
family `f` are below `2 ^ (W₂ nA)` and every sum fits a slot of width `W₂`, the series with the
biased row `win` of scalars is the packed row of the sums `∑_l s_l Λ_{l k}` over the `L`
columns, with `s_l` the signed slot `l` of `win` and `Λ_{l k}` the signed slot `k` of the row
`l`. -/
theorem seriesWin_eq {w f win : ℕ} (hW : 0 < K.W₂)
    (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hfit : ∀ k < K.nA, FitsSlot K.W₂
      (∑ l ∈ range K.L, signedSlot w l win * signedSlot K.W₂ k (K.lam f l))) :
    K.seriesWin w f win = zPack K.W₂ K.nA fun k ↦
      ∑ l ∈ range K.L, signedSlot w l win * signedSlot K.W₂ k (K.lam f l) := by
  unfold OperatorKernel.seriesWin
  exact zOfBiased_packedRowCombination_slots hW hrows hfit

/-- A series of a field as the packed row of its sums, from the bounds `2 ^ gS` of the scalars
and `2 ^ gΛ` of the entries of the angular rows with `2 L 2 ^ gS 2 ^ gΛ < 2 ^ W₂`. -/
theorem seriesWin_eq_of_bounds {w f win gS gΛ : ℕ} (hW : 0 < K.W₂)
    (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hS : ∀ l < K.L, |signedSlot w l win| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f l)| ≤ 2 ^ gΛ)
    (hw : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂) :
    K.seriesWin w f win = zPack K.W₂ K.nA fun k ↦
      ∑ l ∈ range K.L, signedSlot w l win * signedSlot K.W₂ k (K.lam f l) :=
  K.seriesWin_eq hW hrows fun k hk ↦
    fitsSlot_sum_signedSlot_mul hS (fun l hl ↦ hΛ l hl k hk) hw

/-- **A series of the profile is the packed row of its sums**: the statement of
`seriesWin_eq` for the `K` columns of the profile, its angular rows and its `nP` slots. -/
theorem pseriesWin_eq {f win : ℕ} (hW : 0 < K.W₂)
    (hrows : ∀ l < K.K, K.plam f l < 2 ^ (K.W₂ * K.nP))
    (hfit : ∀ k < K.nP, FitsSlot K.W₂
      (∑ l ∈ range K.K, signedSlot K.v l win * signedSlot K.W₂ k (K.plam f l))) :
    K.pseriesWin f win = zPack K.W₂ K.nP fun k ↦
      ∑ l ∈ range K.K, signedSlot K.v l win * signedSlot K.W₂ k (K.plam f l) := by
  unfold OperatorKernel.pseriesWin
  exact zOfBiased_packedRowCombination_slots hW hrows hfit

/-- A series of the profile as the packed row of its sums, from the bounds `2 ^ gS` of the
scalars and `2 ^ gΛ` of the entries of the angular rows with `2 K 2 ^ gS 2 ^ gΛ < 2 ^ W₂`. -/
theorem pseriesWin_eq_of_bounds {f win gS gΛ : ℕ} (hW : 0 < K.W₂)
    (hrows : ∀ l < K.K, K.plam f l < 2 ^ (K.W₂ * K.nP))
    (hS : ∀ l < K.K, |signedSlot K.v l win| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.K, ∀ k < K.nP, |signedSlot K.W₂ k (K.plam f l)| ≤ 2 ^ gΛ)
    (hw : 2 * K.K * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂) :
    K.pseriesWin f win = zPack K.W₂ K.nP fun k ↦
      ∑ l ∈ range K.K, signedSlot K.v l win * signedSlot K.W₂ k (K.plam f l) :=
  K.pseriesWin_eq hW hrows fun k hk ↦
    fitsSlot_sum_signedSlot_mul hS (fun l hl ↦ hΛ l hl k hk) hw

/-! ### The window of a field -/

/-- The slots of the field `j` lie inside the vector over all fields. -/
theorem window_add_le {j : ℕ} (hj : j < K.F) : K.L * j + K.L ≤ K.nF := by
  have h1 : K.L * (j + 1) ≤ K.L * K.F := Nat.mul_le_mul_left K.L (Nat.succ_le_of_lt hj)
  have h2 : K.nF = K.L * K.F := Nat.mul_comm K.F K.L
  rw [h2]
  exact le_of_eq_of_le (Nat.mul_succ K.L j).symm h1

/-- **The window of a field in a packed vector**: for entries that fit the slots of width `w`
and `j < F`, the window of the field `j` is the packing of the biased entries
`c (L j), …, c (L j + L - 1)`. -/
theorem window_zPack {w : ℕ} (hw : 0 < w) {c : ℕ → ℤ} (h : ZFits w K.nF c) {j : ℕ}
    (hj : j < K.F) :
    K.window w (zPack w K.nF c) j =
      packSlots w K.L fun q ↦ (c (K.L * j + q) + 2 ^ (w - 1)).toNat := by
  have hlt := toNat_slots_lt hw h
  have hnF := K.window_add_le hj
  have hle : K.L ≤ K.nF - K.L * j := by omega
  have hlt' : ∀ q < K.nF - K.L * j, (c (q + K.L * j) + 2 ^ (w - 1)).toNat < 2 ^ w :=
    fun q hq ↦ hlt (q + K.L * j) (by omega)
  have hsh : Nat.mul (Nat.mul w K.L) j = w * (K.L * j) := Nat.mul_assoc w K.L j
  unfold OperatorKernel.window
  rw [zPack_biased_toNat hw h, hsh, shiftRight_packSlots w K.nF (K.L * j) _ hlt, Nat.mul_eq,
    packSlots_land_slotMask hle hlt']
  exact packSlots_congr fun q _ ↦ by rw [Nat.add_comm q (K.L * j)]

/-- **The scalars of a field in its window**: the signed slot `l` of the window of the field
`j` of a packed vector is the entry `c (L j + l)`, for `l < L` and `j < F`. -/
theorem signedSlot_window {w : ℕ} (hw : 0 < w) {c : ℕ → ℤ} (h : ZFits w K.nF c) {j l : ℕ}
    (hj : j < K.F) (hl : l < K.L) :
    signedSlot w l (K.window w (zPack w K.nF c) j) = c (K.L * j + l) := by
  have hnF := K.window_add_le hj
  have hlt : ∀ q < K.L, (c (K.L * j + q) + 2 ^ (w - 1)).toNat < 2 ^ w := fun q hq ↦
    toNat_slots_lt hw h _ (by omega)
  have h0 : 0 ≤ c (K.L * j + l) + 2 ^ (w - 1) := by linarith [(h (K.L * j + l) (by omega)).1]
  rw [K.window_zPack hw h hj, signedSlot, slot_packed_eq hlt, ite_eq_left hl,
    Int.toNat_of_nonneg h0, cast_slotBias hw]
  ring

/-- **The series of a field from a packed vector of scalars.** For scalars `c` that fit the
slots of width `w`, of absolute value at most `2 ^ gS` on the columns of the field `j`, and
angular rows below `2 ^ (W₂ nA)` with entries at most `2 ^ gΛ`, with
`2 L 2 ^ gS 2 ^ gΛ < 2 ^ W₂`: the series is the packed row of the sums
`∑_l c (L j + l) Λ_{l k}`. -/
theorem seriesOf_zPack {w f gS gΛ j : ℕ} {c : ℕ → ℤ} (hw : 0 < w) (hW : 0 < K.W₂)
    (h : ZFits w K.nF c) (hj : j < K.F) (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hS : ∀ l < K.L, |c (K.L * j + l)| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.L, ∀ k < K.nA, |signedSlot K.W₂ k (K.lam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂) :
    K.seriesOf w f (zPack w K.nF c) j = zPack K.W₂ K.nA fun k ↦
      ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam f l) := by
  have hS' : ∀ l < K.L, |signedSlot w l (K.window w (zPack w K.nF c) j)| ≤ 2 ^ gS :=
    fun l hl ↦ by
      rw [K.signedSlot_window hw h hj hl]
      exact hS l hl
  unfold OperatorKernel.seriesOf
  rw [K.seriesWin_eq_of_bounds hW hrows hS' hΛ hfit]
  exact zPack_congr fun k _ ↦ sum_congr rfl fun l hl ↦ by
    rw [K.signedSlot_window hw h hj (mem_range.mp hl)]

/-- **The series of the profile from a packed vector of scalars**: the statement of
`seriesOf_zPack` for the `K` columns of the profile. -/
theorem pseries_zPack {f gS gΛ : ℕ} {c : ℕ → ℤ} (hv : 0 < K.v) (hW : 0 < K.W₂)
    (h : ZFits K.v K.K c) (hrows : ∀ l < K.K, K.plam f l < 2 ^ (K.W₂ * K.nP))
    (hS : ∀ l < K.K, |c l| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.K, ∀ k < K.nP, |signedSlot K.W₂ k (K.plam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.K * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂) :
    K.pseries f (zPack K.v K.K c) = zPack K.W₂ K.nP fun k ↦
      ∑ l ∈ range K.K, c l * signedSlot K.W₂ k (K.plam f l) := by
  have hS' : ∀ l < K.K,
      |signedSlot K.v l (Int.toNat (Int.add (zPack K.v K.K c) (zBias K.v K.K)))| ≤ 2 ^ gS :=
    fun l hl ↦ by
      rw [signedSlot_zPack_biased hv h hl]
      exact hS l hl
  unfold OperatorKernel.pseries
  rw [K.pseriesWin_eq_of_bounds hW hrows hS' hΛ hfit]
  exact zPack_congr fun k _ ↦ sum_congr rfl fun l hl ↦ by
    rw [signedSlot_zPack_biased hv h (mem_range.mp hl)]

/-! ### Leaves -/

/-- **A rounded leaf.** For a series of `n ≤ 2 ^ lg` slots whose entries satisfy the bounds of
`zRound_zPack` at the width `W₂ ≥ r₂ + 1`, and `W₂ ≤ W`, the leaf is the packed row, in the
slots of width `W`, of the entries rounded from `2 ^ r₂` to `1`. -/
theorem leafU_zPack {n : ℕ} {c : ℕ → ℤ} (hr : K.r₂ + 1 ≤ K.W₂) (hW : K.W₂ ≤ K.W)
    (hn : n ≤ 2 ^ K.lg)
    (h : ∀ q < n, -2 ^ (K.W₂ - 1) ≤ c q ∧ c q + 2 ^ (K.r₂ - 1) < 2 ^ (K.W₂ - 1)) :
    K.leafU n (zPack K.W₂ n c) =
      zPack K.W n fun k ↦ (c k + 2 ^ (K.r₂ - 1)) / 2 ^ K.r₂ := by
  unfold OperatorKernel.leafU
  rw [zRound_zPack hr h, zSpread_zPack (by omega) hW hn (zFits_round h)]

/-- **A leaf moved up by `62` bits.** For a series of `n ≤ 2 ^ lg` slots whose entries fit the
slots of width `W₂ ≤ W`, the leaf is the packed row, in the slots of width `W`, of `2 ^ 62`
times the entries. -/
theorem leafF_zPack {n : ℕ} {c : ℕ → ℤ} (hw : 0 < K.W₂) (hW : K.W₂ ≤ K.W) (hn : n ≤ 2 ^ K.lg)
    (h : ZFits K.W₂ n c) : K.leafF n (zPack K.W₂ n c) = zPack K.W n fun k ↦ 2 ^ 62 * c k := by
  unfold OperatorKernel.leafF
  rw [zSpread_zPack hw hW hn h]
  change ((2 ^ 62 : ℕ) : ℤ) * zPack K.W n c = _
  rw [Nat.cast_pow, Nat.cast_ofNat]
  exact zPack_smul K.W n (2 ^ 62) c

/-- **The leaf `23` is the row `(1, 0, 1)`** of `2 cos θ`. -/
theorem leaf_twentyThree (a j : ℕ) :
    K.leaf a j 23 = zPack K.W 3 fun i ↦ if i = 0 ∨ i = 2 then 1 else 0 := by
  have h : K.leaf a j 23 = ((1 + 2 ^ (2 * K.W) : ℕ) : ℤ) := rfl
  rw [h, zPack, sum_range_succ, sum_range_succ, sum_range_one,
    ite_eq_left (show (0 : ℕ) = 0 ∨ (0 : ℕ) = 2 from Or.inl rfl),
    ite_eq_right (show ¬ ((1 : ℕ) = 0 ∨ (1 : ℕ) = 2) by omega),
    ite_eq_left (show (2 : ℕ) = 0 ∨ (2 : ℕ) = 2 from Or.inr rfl)]
  push_cast
  ring

/-! ### The velocity rows -/

/-- **The velocity rows are the packed rows of the entries of their expressions.** If every
leaf of the field `j` at the node `a` is the packed row of entries `c i` on `opLeafLen L K i`
slots, the velocity row `k` is the packed row of the entries of its expression at the entries
of the leaves and at the scalars of the node, with no condition on the sizes. -/
theorem velRow_eq_zPack {a j : ℕ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (c i)) (k : ℕ) :
    K.velRow a j k = zPack K.W
      (RowExpr.len (opLeafLen K.L K.K) (cond (Nat.beq k 0) (velExpr0 K.K)
        (cond (Nat.beq k 1) (velExpr1 K.K) (velExpr2 K.K))))
      (RowExpr.coeff (opLeafLen K.L K.K) c (K.scal a) (cond (Nat.beq k 0) (velExpr0 K.K)
        (cond (Nat.beq k 1) (velExpr1 K.K) (velExpr2 K.K)))) := by
  unfold OperatorKernel.velRow
  exact RowExpr.pack_eq_zPack (K.scal a) hx _

/-- The radial velocity row is the packed row of the entries of `velExpr0`. -/
theorem velRow_zero_eq_zPack {a j : ℕ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (c i)) :
    K.velRow a j 0 = zPack K.W (RowExpr.len (opLeafLen K.L K.K) (velExpr0 K.K))
      (RowExpr.coeff (opLeafLen K.L K.K) c (K.scal a) (velExpr0 K.K)) := by
  have h := K.velRow_eq_zPack hx 0
  rwa [show cond (Nat.beq 0 0) (velExpr0 K.K) (cond (Nat.beq 0 1) (velExpr1 K.K)
    (velExpr2 K.K)) = velExpr0 K.K from rfl] at h

/-- The polar velocity row is the packed row of the entries of `velExpr1`. -/
theorem velRow_one_eq_zPack {a j : ℕ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (c i)) :
    K.velRow a j 1 = zPack K.W (RowExpr.len (opLeafLen K.L K.K) (velExpr1 K.K))
      (RowExpr.coeff (opLeafLen K.L K.K) c (K.scal a) (velExpr1 K.K)) := by
  have h := K.velRow_eq_zPack hx 1
  rwa [show cond (Nat.beq 1 0) (velExpr0 K.K) (cond (Nat.beq 1 1) (velExpr1 K.K)
    (velExpr2 K.K)) = velExpr1 K.K from rfl] at h

/-- The azimuthal velocity row is the packed row of the entries of `velExpr2`. -/
theorem velRow_two_eq_zPack {a j : ℕ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (c i)) :
    K.velRow a j 2 = zPack K.W (RowExpr.len (opLeafLen K.L K.K) (velExpr2 K.K))
      (RowExpr.coeff (opLeafLen K.L K.K) c (K.scal a) (velExpr2 K.K)) := by
  have h := K.velRow_eq_zPack hx 2
  rwa [show cond (Nat.beq 2 0) (velExpr0 K.K) (cond (Nat.beq 2 1) (velExpr1 K.K)
    (velExpr2 K.K)) = velExpr2 K.K from rfl] at h

/-- The velocity row `k` as a packed row of `N` slots, for every `N` that holds its
expression. -/
theorem velRow_eq_zPack_of_len_le {a j N : ℕ} {c : ℕ → ℕ → ℤ}
    (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (c i)) (k : ℕ)
    (hN : RowExpr.len (opLeafLen K.L K.K) (cond (Nat.beq k 0) (velExpr0 K.K)
      (cond (Nat.beq k 1) (velExpr1 K.K) (velExpr2 K.K))) ≤ N) :
    K.velRow a j k = zPack K.W N
      (RowExpr.coeff (opLeafLen K.L K.K) c (K.scal a) (cond (Nat.beq k 0) (velExpr0 K.K)
        (cond (Nat.beq k 1) (velExpr1 K.K) (velExpr2 K.K)))) := by
  unfold OperatorKernel.velRow
  exact pack_eq_zPack_of_len_le (K.scal a) hx _ hN

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
