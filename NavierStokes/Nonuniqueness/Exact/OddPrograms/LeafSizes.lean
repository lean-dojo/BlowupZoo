/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorVecSpec
public import NavierStokes.Nonuniqueness.Exact.OddPrograms.LeafRows
public import Upstream.SymLean.Numerics.RowExprSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The sizes of the 27 leaves of the row program of stored odd fields

## Motivation

The distance of the three rows of the residual of a stored odd field (Hou, Wang and Yang,
arXiv:2509.25116v3, Section 4.5, pp. 42-43) from the exact rows is a formula in two numbers of
each of the 27 leaves: its distance from the exact leaf, and the sum of the absolute values of
its integer entries over its grid. The check of a node tests the second number on the packed
leaf against a cap. Is the sum of the absolute values of the entries `leafRow x j i` over the
grid of the leaf at most the cap over that grid?

## The idea

The check reads the sum of absolute values of a packed row slot by slot, and that reading is
the sum of the absolute values of the entries once the entries are far below the width of a
slot. A crude bound is enough for this. An entry of a series is a sum over the `L` columns of
products of a scalar, at most `2 ^ gS`, and an entry of a stored row, at most `2 ^ gΛ`; the
record `LeafSlots` says that two such sums and the rounding offset stay below
`2 ^ (W₂ - 1)`. So a rounded entry is at most `2 ^ (W₂ - 1)`, an entry moved up by `62` bits
at most `2 ^ (W₂ + 61)`, and the entries `(1, 0, 1)` of the leaf `23` are at most `1`. With
`W₂ + 62 < W` and `nX 2 ^ (W₂ + 61) < 2 ^ W - 1` the cap of the check is a bound of the sum
of the absolute values of the entries. From the 27th on the entries are zero.

## Main results

For every record with the sizes `LeafSlots` (scope: all records, all lists of scalars, all
fields `j`, all leaves).

* `OperatorKernel.abs_fieldSum_le`: an entry of a series of a field before rounding is at
  most `L 2 ^ gS 2 ^ gΛ`.
* `RowKernel.abs_leafRow_le`: every entry of `leafRow x j i` below the length of the leaf is
  at most `2 ^ (W₂ + 61)` in absolute value.
* `RowKernel.sum_abs_leafRow_div_le`: for `W₂ + 62 < W` and
  `nX 2 ^ (W₂ + 61) < 2 ^ W - 1`, if the check of the node bounds the sums of absolute values
  of the 27 leaves by the caps `cap i`, then for every `i` the absolute values of the entries
  `leafRow x j i` over `2 ^ opLeafScale i` add up to at most `cap i / 2 ^ opLeafScale i`.

## Relations

`RowKernel.leafRow`, `leafRow_of_moved_two`, …, `leaf_eq_zPack`, `OperatorKernel.fieldSum`,
`profSum`, `LeafSlots`, `opLeafLen_eq_nA`, `opLeafLen_eq_nP`, the tables `leafVec`, `leafFam`,
`leafVec₂`, `leafFam₂` (`LeafRows.lean`); `abs_sum_mul_le`, `opLeafScale`
(`Exact/InverseResidual/OperatorRowSpec.lean`), `abs_round_series_le`
(`OperatorLeafSpec.lean`), `abs_two_pow_mul_le` (`OperatorVecSpec.lean`),
`OperatorKernel.opLeafLen_le_nX` (`OperatorRowNear.lean`), `sum_abs_intCast_div_le`
(`OperatorFormSound.lean`); `sum_abs_le_of_zAbsSum_zPack_le`
(`Upstream/SymLean/Numerics/RowExprSize.lean`). The statement of the even family for one leaf
is `OperatorKernel.sum_abs_leaf_div_le` (`OperatorRowNear.lean`), with the bound of the
entries as a hypothesis; for its record the bound is proved in
`ExactCert/OperatorRows/LeafRounded.lean` and `LeafMoved.lean`. The conclusion of
`sum_abs_leafRow_div_le` is the hypothesis `hS` of `RowExpr.sum_abs_cast_coeff_div_sub_le`
(`Upstream/SymLean/Numerics/RowExprGrid.lean`); the distances, its hypothesis `hρ`, are in
`LeafNear.lean`.

## What stays open

The caps are hypotheses: they are the first conjunct of `RowKernel.sizeGuards` at a node whose
check passes. The vectors as packed rows and the bounds of their entries are hypotheses as in
`LeafRows.lean`.
-/

@[expose] public section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open CAS.Numerics Finset

namespace OperatorKernel

variable (K : OperatorKernel)

/-- **An entry of a series of a field before rounding** is at most `L 2 ^ gS 2 ^ gΛ` in
absolute value, for scalars at most `2 ^ gS` on the columns of the field `j` and a record with
the sizes `LeafSlots`, at a family `f < 13` and a slot `k < nA`. -/
theorem abs_fieldSum_le {gS gP gΛ gΛP : ℕ} (h : K.LeafSlots gS gP gΛ gΛP) {x : ℕ → ℤ}
    {f j k : ℕ} (hf : f < 13) (hk : k < K.nA) (hx : ∀ l < K.L, |x (K.L * j + l)| ≤ 2 ^ gS) :
    |K.fieldSum x f j k| ≤ (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by
  unfold OperatorKernel.fieldSum
  exact abs_sum_mul_le (x := fun l ↦ x (K.L * j + l))
    (y := fun l ↦ signedSlot K.W₂ k (K.lam f l)) (by positivity) hx
    fun l hl ↦ h.entries f hf l hl k hk

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace NavierStokes.Nonuniqueness.Exact.OddPrograms

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Exact.InverseResidual

namespace RowKernel

variable (K : RowKernel)

/-- **Every entry of a leaf is at most `2 ^ (W₂ + 61)`.** For a record with the sizes
`LeafSlots` at bounds `2 ^ gS`, `2 ^ gP`, `2 ^ gΛ`, `2 ^ gΛP`, and integer entries `x v` of the
vectors with the bounds of `leaf_eq_zPack` on the columns of the field `j`: every entry
`leafRow x j i q` below the length of the leaf is at most `2 ^ (W₂ + 61)` in absolute value. A
rounded entry is at most `2 ^ (W₂ - 1)`, an entry moved up `2 ^ 62` times a sum below
`2 ^ (W₂ - 1)`, an entry of the row `(1, 0, 1)` at most `1`, and the entries from the 27th
leaf on are zero. -/
theorem abs_leafRow_le {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    {x : ℕ → ℕ → ℤ} {j : ℕ}
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP) {i q : ℕ}
    (hq : q < opLeafLen K.base.L K.base.K i) :
    |K.leafRow x j i q| ≤ 2 ^ (K.base.W₂ + 61) := by
  have hW₂ : 0 < K.base.W₂ := by
    have := h.round
    omega
  have hL0 : (0 : ℤ) ≤ (K.base.L : ℤ) * (2 ^ gS * 2 ^ gΛ) := by positivity
  have hr0 : (0 : ℤ) ≤ 2 ^ (K.base.r₂ - 1) := by positivity
  have hsize := h.size
  have hpow : (2 : ℤ) ^ (K.base.W₂ - 1) ≤ 2 ^ (K.base.W₂ + 61) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  by_cases h27 : 27 ≤ i
  · -- past the 27th: zero
    have e : K.leafRow x j i q = 0 := congrFun (K.leafRow_of_le x j h27) q
    rw [e, abs_zero]
    positivity
  by_cases hA : i ≤ 2 ∨ i = 24 ∨ i = 25
  · -- two series, moved up
    obtain ⟨hv₁, hf₁, hv₂, hf₂⟩ := leafVec_lt_of_moved hA
    have hq' : q < K.base.nA := by
      rwa [K.base.opLeafLen_eq_nA (i := i) (by omega)] at hq
    have e : K.leafRow x j i q =
        2 ^ 62 * (K.base.fieldSum (x (leafVec i)) (leafFam i) j q +
          K.base.fieldSum (x (leafVec₂ i)) (leafFam₂ i) j q) :=
      congrFun (K.leafRow_of_moved_two x j hA) q
    have a₁ := abs_le.mp (K.base.abs_fieldSum_le h hf₁ hq' (hbF _ hv₁))
    have a₂ := abs_le.mp (K.base.abs_fieldSum_le h hf₂ hq' (hbF _ hv₂))
    have hsum : |K.base.fieldSum (x (leafVec i)) (leafFam i) j q +
        K.base.fieldSum (x (leafVec₂ i)) (leafFam₂ i) j q| ≤ 2 ^ (K.base.W₂ - 1) := by
      rw [abs_le]
      constructor <;> linarith [a₁.1, a₁.2, a₂.1, a₂.2]
    rw [e]
    exact abs_two_pow_mul_le hsum (by omega)
  by_cases h12 : i ≤ 12
  · -- one series of a field, rounded
    have h3 : 3 ≤ i := by omega
    obtain ⟨hv, hf⟩ := leafVec_lt_of_rounded h3 h12
    have hq' : q < K.base.nA := by
      rwa [K.base.opLeafLen_eq_nA (Or.inl h12)] at hq
    have e : K.leafRow x j i q =
        (K.base.fieldSum (x (leafVec i)) (leafFam i) j q + 2 ^ (K.base.r₂ - 1)) /
          2 ^ K.base.r₂ :=
      congrFun (K.leafRow_of_rounded_field x j h3 h12) q
    rw [e]
    exact (abs_round_series_le (L := K.base.L) (r := K.base.r₂) (W := K.base.W₂)
      (x := fun l ↦ x (leafVec i) (K.base.L * j + l))
      (y := fun l ↦ signedSlot K.base.W₂ q (K.base.lam (leafFam i) l)) (hbF _ hv)
      (fun l hl ↦ h.entries _ hf l hl q hq') (by linarith)).trans hpow
  by_cases h22 : i ≤ 22
  · -- one series of the profile, rounded
    have h13 : 13 ≤ i := by omega
    obtain ⟨h17, hv, hf⟩ := leafVec_of_profile h13 h22
    have hq' : q < K.base.nP := by
      rwa [K.base.opLeafLen_eq_nP h13 h22] at hq
    have e : K.leafRow x j i q =
        (K.base.profSum (x (leafVec i)) (leafFam i) q + 2 ^ (K.base.r₂ - 1)) /
          2 ^ K.base.r₂ :=
      congrFun (K.leafRow_of_rounded_profile x j h13 h22) q
    rw [e]
    exact (abs_round_series_le (L := K.base.K) (r := K.base.r₂) (W := K.base.W₂)
      (x := x (leafVec i)) (y := fun l ↦ signedSlot K.base.W₂ q (K.base.plam (leafFam i) l))
      (hbP _ h17 hv) (fun l hl ↦ h.pentries _ hf l hl q hq') h.psize).trans hpow
  by_cases h23 : i = 23
  · -- the row of `2 cos θ`
    subst h23
    have e : K.leafRow x j 23 q = if q = 0 ∨ q = 2 then 1 else 0 :=
      congrFun (K.leafRow_twentyThree x j) q
    rw [e]
    by_cases hq0 : q = 0 ∨ q = 2
    · rw [ite_eq_left hq0, abs_one]
      exact one_le_pow₀ (by norm_num)
    · rw [ite_eq_right hq0, abs_zero]
      positivity
  -- one series of a field, moved up
  have h26 : i = 26 := by omega
  subst h26
  have hq' : q < K.base.nA := by
    rwa [K.base.opLeafLen_eq_nA (i := 26) (Or.inr ⟨by norm_num, le_rfl⟩)] at hq
  have e : K.leafRow x j 26 q = 2 ^ 62 * K.base.fieldSum (x 14) 6 j q :=
    congrFun (K.leafRow_twentySix x j) q
  have hS : |K.base.fieldSum (x 14) 6 j q| ≤ 2 ^ (K.base.W₂ - 1) :=
    (K.base.abs_fieldSum_le h (by norm_num) hq' (hbF 14 (by norm_num))).trans (by linarith)
  rw [e]
  exact abs_two_pow_mul_le hS (by omega)

/-- **The sizes of the 27 leaves of a field at a node, from the caps of the check.** For a
record with the sizes `LeafSlots`, `W₂ + 62 < W` and `nX 2 ^ (W₂ + 61) < 2 ^ W - 1`, a field
`j < F` and a node `a`: let the vectors of the node be the packed rows of the integers `x v`
with the fits and the bounds of `leaf_eq_zPack`, and let the sum of absolute values that the
check computes on the `nX` slots of each leaf `i < 27` be at most the cap `cap i` (the first
conjunct of `sizeGuards a j`). Then for every `i` the absolute values of the entries
`leafRow x j i` over the grid `2 ^ opLeafScale i` of the leaf add up to at most
`cap i / 2 ^ opLeafScale i`. From the 27th on the entries are zero. -/
theorem sum_abs_leafRow_div_le {gS gP gΛ gΛP : ℕ} (h : K.base.LeafSlots gS gP gΛ gΛP)
    (hW : K.base.W₂ + 62 < K.base.W)
    (hX : K.base.nX * 2 ^ (K.base.W₂ + 61) < 2 ^ K.base.W - 1) {a j : ℕ} {x : ℕ → ℕ → ℤ}
    (hj : j < K.base.F)
    (hF : ∀ v < 17, (K.scalars a).getD v 0 = zPack K.base.w K.base.nF (x v) ∧
      ZFits K.base.w K.base.nF (x v))
    (hP : ∀ v, 17 ≤ v → v < 23 → (K.scalars a).getD v 0 = zPack K.base.v K.base.K (x v) ∧
      ZFits K.base.v K.base.K (x v))
    (hbF : ∀ v < 17, ∀ l < K.base.L, |x v (K.base.L * j + l)| ≤ 2 ^ gS)
    (hbP : ∀ v, 17 ≤ v → v < 23 → ∀ l < K.base.K, |x v l| ≤ 2 ^ gP)
    (hcap : ∀ i < 27, zAbsSum K.base.W K.base.nX (K.leaf a j i) ≤ K.base.cap i) (i : ℕ) :
    ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
        |(K.leafRow x j i q : ℝ) / 2 ^ opLeafScale i| ≤
      (K.base.cap i : ℝ) / 2 ^ opLeafScale i := by
  by_cases h27 : 27 ≤ i
  · -- past the 27th: the entries are zero
    have e : ∀ q, K.leafRow x j i q = 0 := fun q ↦ congrFun (K.leafRow_of_le x j h27) q
    have h0 : ∑ q ∈ range (opLeafLen K.base.L K.base.K i),
        |(K.leafRow x j i q : ℝ) / 2 ^ opLeafScale i| = 0 :=
      sum_eq_zero fun q _ ↦ by rw [e q, Int.cast_zero, zero_div, abs_zero]
    rw [h0]
    positivity
  · have hc := hcap i (by omega)
    rw [K.leaf_eq_zPack h hj hF hP hbF hbP i] at hc
    have h1 := sum_abs_le_of_zAbsSum_zPack_le (g := K.base.W₂ + 61) (by omega)
      (K.base.opLeafLen_le_nX i) (fun q hq ↦ K.abs_leafRow_le h hbF hbP hq) hX hc
    have h2 := sum_abs_intCast_div_le (g := opLeafScale i) h1
    rwa [Int.cast_natCast] at h2

end RowKernel

end NavierStokes.Nonuniqueness.Exact.OddPrograms
