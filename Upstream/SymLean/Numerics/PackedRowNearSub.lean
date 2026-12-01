/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.PackedRowNear
public import Upstream.SymLean.Numerics.PackedRowWindow

/-!
# A packed row minus a multiple of a shorter packed row, near the difference of the real rows

## Motivation

A kernel program has two packed rows near two real rows (`PackedRowNear`): a row `X` of `n`
slots near `φ` at the scale `σ`, and a shorter row `Y` of `m` slots near `ψ` at another scale
`σy`. It forms, on integers, `X - c · Y · 2^(W d)`: the row `Y` moved up by `d` slots, times an
integer `c`, taken off `X`. Near which real row is that integer, at which scale, with which cap
and distance?

## The idea

Signed packed rows add without carries, so the integer is the packed row of the entries
`cx q - c · cy (q - d)` for `d ≤ q < d + m` and `cx q` elsewhere; no bound on the entries is
needed for this. If `c σy = μ σ`, the entry over `σ` is `cx q / σ - μ · cy (q - d) / σy`, so the
row is near `φ q - μ ψ (q - d)` (with `ψ` read as zero off its `m` slots) within `εx + |μ| εy`.
The sums of the moved row are sums over its `m` slots (`sum_range_ite_sub`). The occupied slots
keep the parity of `X` if the parity of `Y` moved by `d` is that of `X`.

## Main results

All for every slot width, all lengths, shifts, scales, parities, caps, integers and rows
(scope: all).

* `zUp_zPack_of_le`: a packed row of `m` slots moved up by `d` slots is the packed row of `N`
  slots with the entries `c (q - d)` at `d ≤ q`, `q - d < m` and zero elsewhere, for
  `d + m ≤ N`.
* `PackedRowNear.sub_mul_zUp`: the statement of the idea.

## Relations

`PackedRowNear`, `PackedRowNear.of_zPack` (`PackedRowNear.lean`); `sum_range_ite_sub`
(`PackedRowWindow.lean`: a sum over `q < N` of `g (q - d)` at the slots `d ≤ q`, `q - d < m`, and
of zero elsewhere, is the sum of `g` over `x < m`, in every additive commutative monoid);
`zUp_zPack`, `zPack_truncate`,
`zPack_smul`, `zPack_sub`, `zPack_congr` (SymLean's `CAS/Numerics/PackedSignedRows.lean`).
`zUp_zPack` pads below only; `zSum_zUp_zPack` (`PackedBlocks.lean`) puts rows side by side. The
condition `d ≤ q ∧ q - d < m` is written as in PDEAtlas's `laurentShift`, so that for
`m = 2 S + 1` the real row of the statement is `φ q - μ * laurentShift S d ψ q` by unfolding.
The cap `capx + |c| capy` is replaced by a checked size with `PackedRowNear.of_zAbsSum_le`
(`PackedRowNearSize.lean`). The first user is the row of a difference of two tables on windows
of different sizes in the nonuniqueness proof of Hou, Wang and Yang in BlowupZoo
(`NavierStokes/Nonuniqueness/Exact/RowPairing/`).

## What stays open

Nothing here.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **A packed row moved up, as a row of a given length.** For `d + m ≤ N`, every width `W` and
all integer entries: the row `zPack W m c` moved up by `d` slots is the packed row of `N` slots
whose entry `q` is `c (q - d)` for `d ≤ q`, `q - d < m`, and zero elsewhere. No bound on the
entries is needed. -/
theorem zUp_zPack_of_le {W d m N : ℕ} (h : d + m ≤ N) (c : ℕ → ℤ) :
    zUp W d (zPack W m c) =
      zPack W N fun q ↦ if d ≤ q ∧ q - d < m then c (q - d) else 0 := by
  rw [zUp_zPack, zPack_truncate (show m + d ≤ N by omega)]
  refine zPack_congr fun q _ ↦ ?_
  by_cases h1 : q < m + d
  · by_cases h2 : d ≤ q
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (show d ≤ q ∧ q - d < m by omega)]
    · rw [ite_eq_left h1, ite_eq_right h2,
        ite_eq_right (show ¬(d ≤ q ∧ q - d < m) by omega)]
  · rw [ite_eq_right h1, ite_eq_right (show ¬(d ≤ q ∧ q - d < m) by omega)]

/-- **A packed row minus a multiple of a shorter packed row moved up.** Let `X` be a packed row
of `n` slots of width `W` near `φ` at the scale `σ ≠ 0`, with the parity `r`, the cap `capx` and
the distance `εx`, and `Y` a packed row of `m` slots near `ψ` at the scale `σy ≠ 0`, with the
parity `r'`, the cap `capy` and the distance `εy`. Let `d + m ≤ n`, `(r' + d) % 2 = r`, and let
the integer `c` and the real number `μ` satisfy `c σy = μ σ`. Then the integer
`X - c * zUp W d Y` is a packed row of `n` slots near the row
`q ↦ φ q - μ ψ (q - d)` for `d ≤ q`, `q - d < m` and `q ↦ φ q` elsewhere, at the scale `σ`,
with the parity `r`, the cap `capx + |c| capy` and the distance `εx + |μ| εy`. Nothing is asked
of the sizes of the entries: signed rows add without carries. -/
theorem PackedRowNear.sub_mul_zUp {W n m d r r' capx capy : ℕ} {σ σy εx εy μ : ℝ} {c X Y : ℤ}
    {φ ψ : ℕ → ℝ} (hX : PackedRowNear W n σ r capx X φ εx)
    (hY : PackedRowNear W m σy r' capy Y ψ εy) (hd : d + m ≤ n) (hr : (r' + d) % 2 = r)
    (hσ : σ ≠ 0) (hσy : σy ≠ 0) (hc : (c : ℝ) * σy = μ * σ) :
    PackedRowNear W n σ r (capx + c.natAbs * capy) (X - c * zUp W d Y)
      (fun q ↦ φ q - μ * (if d ≤ q ∧ q - d < m then ψ (q - d) else 0)) (εx + |μ| * εy) := by
  obtain ⟨cx, rfl, hrx, hcx, hdx⟩ := hX
  obtain ⟨cy, rfl, hry, hcy, hdy⟩ := hY
  -- the integer is a packed row
  have hrow : zPack W n cx - c * zUp W d (zPack W m cy) =
      zPack W n fun q ↦ cx q - c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0) := by
    rw [zUp_zPack_of_le hd cy, zPack_smul, zPack_sub]
  rw [hrow]
  refine PackedRowNear.of_zPack (fun q hq ↦ ?_) ?_ ?_
  · -- the parity of the occupied slots
    have hq' : cx q - c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0) ≠ 0 := hq
    by_cases h : d ≤ q ∧ q - d < m
    · rw [ite_eq_left h] at hq'
      by_cases hx : cx q = 0
      · have hy : cy (q - d) ≠ 0 := fun h0 ↦ hq' (by rw [hx, h0, mul_zero, sub_zero])
        have h3 := hry (q - d) hy
        omega
      · exact hrx q hx
    · rw [ite_eq_right h, mul_zero, sub_zero] at hq'
      exact hrx q hq'
  · -- the cap
    have hy : ∑ q ∈ range n, |c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0)| =
        |c| * ∑ x ∈ range m, |cy x| := by
      rw [mul_sum, ← sum_range_ite_sub (show m + d ≤ n by omega) fun x ↦ |c| * |cy x|]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases h : d ≤ q ∧ q - d < m
      · rw [ite_eq_left h, ite_eq_left h, abs_mul]
      · rw [ite_eq_right h, ite_eq_right h, mul_zero, abs_zero]
    calc ∑ q ∈ range n, |cx q - c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0)|
        ≤ ∑ q ∈ range n,
            (|cx q| + |c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0)|) :=
          sum_le_sum fun q _ ↦ abs_sub _ _
      _ = ∑ q ∈ range n, |cx q| + |c| * ∑ x ∈ range m, |cy x| := by
          rw [sum_add_distrib, hy]
      _ ≤ (capx : ℤ) + |c| * (capy : ℤ) :=
          add_le_add hcx (mul_le_mul_of_nonneg_left hcy (abs_nonneg c))
      _ = ((capx + c.natAbs * capy : ℕ) : ℤ) := by
          rw [Nat.cast_add, Nat.cast_mul, Int.natCast_natAbs]
  · -- the distance
    have hcσ : (c : ℝ) / σ = μ / σy := by
      rw [div_eq_div_iff hσ hσy]
      exact hc
    have hpt : ∀ (z : ℤ) (p : ℝ) (q : ℕ),
        ((cx q - c * z : ℤ) : ℝ) / σ - (φ q - μ * p) =
          ((cx q : ℝ) / σ - φ q) - μ * ((z : ℝ) / σy - p) := fun z p q ↦ by
      rw [Int.cast_sub, Int.cast_mul, sub_div, mul_div_right_comm, hcσ]
      ring
    have hy : ∑ q ∈ range n,
        |μ * (((if d ≤ q ∧ q - d < m then cy (q - d) else 0 : ℤ) : ℝ) / σy -
          (if d ≤ q ∧ q - d < m then ψ (q - d) else 0))| =
        |μ| * ∑ x ∈ range m, |(cy x : ℝ) / σy - ψ x| := by
      rw [mul_sum, ← sum_range_ite_sub (show m + d ≤ n by omega)
        fun x ↦ |μ| * |(cy x : ℝ) / σy - ψ x|]
      refine sum_congr rfl fun q _ ↦ ?_
      by_cases h : d ≤ q ∧ q - d < m
      · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, abs_mul]
      · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h, Int.cast_zero, zero_div, sub_zero,
          mul_zero, abs_zero]
    calc ∑ q ∈ range n,
          |((cx q - c * (if d ≤ q ∧ q - d < m then cy (q - d) else 0) : ℤ) : ℝ) / σ -
            (φ q - μ * (if d ≤ q ∧ q - d < m then ψ (q - d) else 0))|
        = ∑ q ∈ range n, |((cx q : ℝ) / σ - φ q) -
            μ * (((if d ≤ q ∧ q - d < m then cy (q - d) else 0 : ℤ) : ℝ) / σy -
              (if d ≤ q ∧ q - d < m then ψ (q - d) else 0))| :=
          sum_congr rfl fun q _ ↦ congrArg (fun z : ℝ ↦ |z|) (hpt _ _ q)
      _ ≤ ∑ q ∈ range n, (|(cx q : ℝ) / σ - φ q| +
            |μ * (((if d ≤ q ∧ q - d < m then cy (q - d) else 0 : ℤ) : ℝ) / σy -
              (if d ≤ q ∧ q - d < m then ψ (q - d) else 0))|) :=
          sum_le_sum fun q _ ↦ abs_sub _ _
      _ = ∑ q ∈ range n, |(cx q : ℝ) / σ - φ q| +
            |μ| * ∑ x ∈ range m, |(cy x : ℝ) / σy - ψ x| := by
          rw [sum_add_distrib, hy]
      _ ≤ εx + |μ| * εy :=
          add_le_add hdx (mul_le_mul_of_nonneg_left hdy (abs_nonneg μ))

end CAS.Numerics
