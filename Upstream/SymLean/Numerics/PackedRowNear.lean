/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Upstream.SymLean.Numerics.RowExprGrid

/-!
# A packed row of integers near a row of real numbers

## Motivation

A kernel program hands over a row of coefficients as one integer, with signed entries in slots
of a fixed width. Whoever uses the row (a quadrature rule, a node program that takes it as a
table) needs four facts: it is a packed row, where its entries can be nonzero, how large they
are, and how far they are, over a scale, from the exact real row. In which form do the program
and its users share these facts as one proposition?

## The idea

`PackedRowNear W n σ r cap X φ ε` says that `X` is the packed row `zPack W n c` of integers `c`
that vanish off the slots of parity `r`, with `∑ |c q| ≤ cap` and
`∑ |c q / σ - φ q| ≤ ε`. The integers stay behind an existential, so a user never names the
internals of the program. The distance is in the sum of absolute values: against weights of
size at most `m` (the modes `cos (d θ)`, `sin (d θ)` of a trigonometric sum, or the entries of
a second row) the weighted sum of the scaled entries is within `ε m` of the weighted sum of
`φ`.

## Main results

All for every slot width, length, scale, parity, cap and row (scope: all).

* `PackedRowNear`: the proposition.
* `PackedRowNear.of_zPack_of_lt`: the row of given integers with the three facts below its
  length; `PackedRowNear.of_zPack` is the case of the parity at every index.
* `PackedRowNear.mono`: a larger cap and a larger distance.
* `PackedRowNear.abs_sum_mul_sub_le`: the weighted sums of the scaled entries and of `φ`
  differ by at most `ε m` for weights of absolute value at most `m`.

## Relations

`zPack` of SymLean's `CAS/Numerics/PackedSignedRows.lean`. The rows of a row expression are
packed rows (`RowExpr.pack_eq_zPack`), their distance in the sum of absolute values is
`RowExpr.sum_abs_cast_coeff_div_sub_le` (`RowExprGrid.lean`), their parity is
`RowExpr.coeff_parity` (`RowExprParity.lean`) and their size comes from a kernel check
(`RowExpr.sum_abs_le_of_zAbsSum_zPack_le`, `RowExprSize.lean`): these four are the four parts.
The first user is the row program of the residual of a stored odd field of the nonuniqueness
proof of Hou, Wang and Yang in BlowupZoo (`NavierStokes/Nonuniqueness/Exact/OddPrograms/`).

## What stays open

Nothing.
-/

@[expose] public section

namespace CAS.Numerics

open Finset

/-- **A packed row of integers near a real row.** The integer `X` is the row `zPack W n c` of
integers `c q`, `q < n`, in slots of width `W`; the `c q` vanish off the slots of parity `r`,
their absolute values add up to at most `cap`, and over the scale `σ` they are within `ε` of the
real row `φ` in the sum of absolute values. -/
def PackedRowNear (W n : ℕ) (σ : ℝ) (r cap : ℕ) (X : ℤ) (φ : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ c : ℕ → ℤ, X = zPack W n c ∧ (∀ q, c q ≠ 0 → q % 2 = r) ∧
    ∑ q ∈ range n, |c q| ≤ (cap : ℤ) ∧ ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| ≤ ε

namespace PackedRowNear

variable {W n r cap : ℕ} {σ ε : ℝ} {X : ℤ} {φ : ℕ → ℝ}

/-- **A packed row with the three facts below its length is near `φ`.** For integers `c` whose
nonzero entries below the length `n` sit on the slots of parity `r`, with
`∑_{q < n} |c q| ≤ cap` and `∑_{q < n} |c q / σ - φ q| ≤ ε`: the packed row `zPack W n c` is
near `φ`. Nothing is asked of the entries from the index `n` on: the row does not read them,
and the proposition is formed with the entries cut at `n`. For all slot widths, lengths,
scales, parities, caps and rows. -/
theorem of_zPack_of_lt {c : ℕ → ℤ} (hr : ∀ q < n, c q ≠ 0 → q % 2 = r)
    (hcap : ∑ q ∈ range n, |c q| ≤ (cap : ℤ))
    (hε : ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| ≤ ε) :
    PackedRowNear W n σ r cap (zPack W n c) φ ε := by
  have e : ∀ q < n, (if q < n then c q else 0) = c q := fun q hq ↦ ite_eq_left hq
  refine ⟨fun q ↦ if q < n then c q else 0, zPack_congr fun q hq ↦ (e q hq).symm,
    fun q hq ↦ ?_, ?_, ?_⟩
  · by_cases hqn : q < n
    · exact hr q hqn fun h0 ↦ hq ((e q hqn).trans h0)
    · have e0 : (if q < n then c q else 0) = 0 := ite_eq_right hqn
      exact absurd e0 hq
  · exact le_of_eq_of_le
      (sum_congr rfl fun q hq ↦ congrArg (fun z : ℤ ↦ |z|) (e q (mem_range.mp hq))) hcap
  · exact le_of_eq_of_le (sum_congr rfl fun q hq ↦
      congrArg (fun z : ℤ ↦ |(z : ℝ) / σ - φ q|) (e q (mem_range.mp hq))) hε

/-- The packed row of integers with the three facts is near `φ`: the case of
`of_zPack_of_lt` with the parity at every index. -/
theorem of_zPack {c : ℕ → ℤ} (hr : ∀ q, c q ≠ 0 → q % 2 = r)
    (hcap : ∑ q ∈ range n, |c q| ≤ (cap : ℤ))
    (hε : ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| ≤ ε) :
    PackedRowNear W n σ r cap (zPack W n c) φ ε :=
  of_zPack_of_lt (fun q _ ↦ hr q) hcap hε

/-- A packed row near `φ` stays near it with a larger cap and a larger distance. -/
theorem mono (h : PackedRowNear W n σ r cap X φ ε) {cap' : ℕ} {ε' : ℝ} (hcap : cap ≤ cap')
    (hε : ε ≤ ε') : PackedRowNear W n σ r cap' X φ ε' := by
  obtain ⟨c, hX, hr, hc, hd⟩ := h
  exact ⟨c, hX, hr, hc.trans (Int.ofNat_le.mpr hcap), hd.trans hε⟩

/-- **Weighted sums of a packed row near `φ`.** For weights `w q` of absolute value at most
`m`, the weighted sum of the scaled entries of the row is within `ε m` of the weighted sum of
`φ`. With `w q = cos ((q - T) θ)` or `sin ((q - T) θ)` and `m = 1` this is the distance of two
trigonometric sums at `θ`. -/
theorem abs_sum_mul_sub_le (h : PackedRowNear W n σ r cap X φ ε) {w : ℕ → ℝ} {m : ℝ}
    (hm : 0 ≤ m) (hw : ∀ q < n, |w q| ≤ m) :
    ∃ c : ℕ → ℤ, X = zPack W n c ∧
      |∑ q ∈ range n, (c q : ℝ) / σ * w q - ∑ q ∈ range n, φ q * w q| ≤ ε * m := by
  obtain ⟨c, hX, -, -, hd⟩ := h
  refine ⟨c, hX, ?_⟩
  rw [← sum_sub_distrib]
  calc |∑ q ∈ range n, ((c q : ℝ) / σ * w q - φ q * w q)|
      ≤ ∑ q ∈ range n, |(c q : ℝ) / σ - φ q| * m :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq ↦ by
          rw [← sub_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (hw q (mem_range.mp hq)) (abs_nonneg _))
    _ = (∑ q ∈ range n, |(c q : ℝ) / σ - φ q|) * m := (sum_mul _ _ _).symm
    _ ≤ ε * m := mul_le_mul_of_nonneg_right hd hm

end PackedRowNear

end CAS.Numerics
