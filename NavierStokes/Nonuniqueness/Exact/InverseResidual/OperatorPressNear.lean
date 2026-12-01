/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorLeafSpec

/-!
# The two pressure rows of the row program of the operator, in the sum of absolute values

## Motivation

The forms of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43) pair the two rows of the
reduced pressure gradient of a field, `evPressRow0` and `evPressRow1`, with each other and with
the velocity rows. The row program holds two integer rows for them. How far are these, over
their grid, from `B.scale` times the exact rows, in the sum of the absolute values over the
slots?

## The idea

With the scale cleared each exact row is one combination of angular rows (`smul_evPressRow0`,
`smul_evPressRow1`): the radial row combines the rows `cos (2lθ)` with the scalars
`sin β P'_l - sin² β Q_l`, the polar row combines the rows `-2l sin (2lθ)` with the scalars
`Q_l`, where `P'_l` and `Q_l` are the first stages of the pressure with the derivative of the
mode and with the quotient mode. The program holds the sums of products of the integers of a
vector of scalars (`15`, `16` of `scalarsOf`) and of a family of stored rows (`10`, `12`),
moved up by `62` bits. So both rows are cases of `sum_abs_cast_mul_div_sub_le_of_stored`: the
distance is at most `E A₁ + Hs (n η)`, where `E` bounds the sum over the columns of the
distances of the scalars, `Hs` the sum of the sizes of the exact scalars, `A₁ 2 ^ b` the sums
of the absolute values of the integers of a stored row, and `η` the distance of an entry of a
stored row from the exact row.

## Main results

* `sum_abs_evPressRow0_sub_le`, `sum_abs_evPressRow1_sub_le` (scope: all even fields of nonzero
  scale, all `β`, all integer data `s`, `Λ`): the program minus `B.scale` times the exact row,
  summed over `n` slots, is at most `E A₁ + Hs (n η)`. The hypothesis is one record
  `SeriesNear` with the exact scalars and the exact rows of the row, as for the leaves.
* `OperatorKernel.pressRow_zero`, `OperatorKernel.pressRow_one` (scope: all records): the two
  pressure rows of the program are the leaves of the series of the vectors `15`, `16` of
  scalars on the families `10`, `12`.
* `OperatorKernel.pressRow_eq_zPack` (scope: all records, both rows, under the fits of
  `leafF_seriesOf_zPack`): a pressure row is the packed row of the integers
  `2 ^ 62 ∑_l c (L j + l) Λ_{l i}`.
* `OperatorKernel.sum_abs_pressRow_zero_sub_le`, `OperatorKernel.sum_abs_pressRow_one_sub_le`
  (scope: all records, all even fields of nonzero scale with `K.L` columns, all `β`): the two
  bounds for these integers over the `K.nA` slots of the rows.

## Relations

`sum_abs_cast_mul_div_sub_le_of_stored` (`Exact/InverseResidual/OperatorLeafNear.lean`);
`smul_evPressRow0`, `smul_evPressRow1` (`Exact/InverseResidual/OperatorLeavesCleared.lean`);
`OperatorKernel.leafF_seriesOf_zPack` (`Exact/InverseResidual/OperatorLeafSpec.lean`);
`EvenResidual.pressRow`, `pressModeDeriv`, `cosQuotMode`, `pressLaurent`, `pressDerivLaurent`,
`evPressRow0`, `evPressRow1` (`EvenResidual/PressureLaurent.lean`); `OperatorKernel.pressRow`,
`pressRowOf` (`Exact/InverseResidual/OperatorRowPrograms.lean`). The hypotheses on the stored
rows have the form of `angEntry_ten_div`, `angEntry_twelve_div`
(`Exact/InverseResidual/AngularRowExact.lean`, with `η = 0`); those on the scalars come from
`OperatorKernel.abs_pressure_sub_le` (the vector `15`) and from the first stage `13` (the
vector `16`). The bounds are the distances `ey` of `polar_program_row_le`
(`Exact/InverseResidual/OperatorRowProgram.lean`) after a division by `B.scale`.

## What stays open

The hypotheses are not proved here: the distances and the sizes of the scalars for the record
of the November data, and the fits. The field `B` is the operator field, whose pressure is
minus the stored one; nothing here depends on that.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients rowCombination)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The two rows for any integer data -/

section Rows

variable {M L : ℕ} (B : DecayingCoefficients M L) {β : ℝ} {a b n : ℕ} {s : ℕ → ℤ}
  {Λ : ℕ → ℕ → ℤ} {E Hs η : ℝ} {A₁ : ℤ}

/-- **`B.scale` times the radial pressure row.** Let `s_l` be the integers of the vector `15`
of `scalarsOf` and `Λ_l k` those of the stored rows of the family `10` (`cos 2lθ`), with the
numbers of `SeriesNear` against the exact scalars `sin β P'_l - sin² β Q_l` and the rows
`pressLaurent L l`. Then the series moved up by `u` bits, over `2 ^ (a + b + u)`, is within
`E A₁ + Hs (n η)` of `B.scale` times `evPressRow0 B β`, in the sum over the `n` slots. -/
theorem sum_abs_evPressRow0_sub_le (hs : B.scale ≠ 0) (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ Real.sin β * pressRow B pressModeDeriv l β -
      Real.sin β ^ 2 * pressRow B cosQuotMode l β) (pressLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          B.scale * evPressRow0 B β k| ≤
      E * A₁ + Hs * (n * η) := by
  have h' := sum_abs_cast_mul_div_sub_le_of_stored u h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg
  rw [← smul_evPressRow0 B hs β] at h'
  exact h'

/-- **`B.scale` times the polar pressure row.** Let `s_l` be the integers of the vector `16`
of `scalarsOf` (the first stage of the pressure with the quotient mode) and `Λ_l k` those of
the stored rows of the family `12` (`-2l sin 2lθ`), with the numbers of `SeriesNear` against
the exact scalars `Q_l` and the rows `pressDerivLaurent L l`. Then the series moved up by `u`
bits, over `2 ^ (a + b + u)`, is within `E A₁ + Hs (n η)` of `B.scale` times
`evPressRow1 B β`, in the sum over the `n` slots. -/
theorem sum_abs_evPressRow1_sub_le (hs : B.scale ≠ 0) (u : ℕ)
    (h : SeriesNear a b n s Λ (fun l : Fin L ↦ pressRow B cosQuotMode l β)
      (pressDerivLaurent L) E Hs A₁ η) :
    ∑ k ∈ range n,
        |((2 ^ u * (∑ l ∈ range L, s l * Λ l k) : ℤ) : ℝ) / 2 ^ (a + b + u) -
          B.scale * evPressRow1 B β k| ≤
      E * A₁ + Hs * (n * η) := by
  have h' := sum_abs_cast_mul_div_sub_le_of_stored u h.scal h.size h.rows h.rows_nonneg h.near
    h.near_nonneg
  rw [← smul_evPressRow1 B hs β] at h'
  exact h'

end Rows

/-! ### The two rows of a program record -/

namespace OperatorKernel

variable (K : OperatorKernel)

/-- The radial pressure row of the program: the series of the vector `15` of scalars on the
family `10`, moved up. -/
theorem pressRow_zero (a j : ℕ) :
    K.pressRow a j 0 = K.leafF K.nA (K.seriesOf K.w 10 ((K.scalars a).getD 15 0) j) := rfl

/-- The polar pressure row of the program: the series of the vector `16` of scalars on the
family `12`, moved up. -/
theorem pressRow_one (a j : ℕ) :
    K.pressRow a j 1 = K.leafF K.nA (K.seriesOf K.w 12 ((K.scalars a).getD 16 0) j) := rfl

/-- **A pressure row as a packed row.** If the row `k` is the leaf of the series of the vector
`v` of scalars on the family `f` (`pressRow_zero` with `v = 15`, `f = 10`; `pressRow_one` with
`v = 16`, `f = 12`) and that vector at the node `a` is the packed row of the integers `c`, then
under the fits of `leafF_seriesOf_zPack` the row is the packed row, in the slots of width `W`,
of `2 ^ 62 ∑_l c (L j + l) Λ_{l i}` with the signed slots `Λ_{l i}` of the stored rows of the
family `f`. -/
theorem pressRow_eq_zPack {gS gΛ a j k f v : ℕ} {c : ℕ → ℤ}
    (hk : K.pressRow a j k = K.leafF K.nA (K.seriesOf K.w f ((K.scalars a).getD v 0) j))
    (hw : 0 < K.w) (hW₂ : 0 < K.W₂) (hW : K.W₂ ≤ K.W) (hn : K.nA ≤ 2 ^ K.lg)
    (hc : (K.scalars a).getD v 0 = zPack K.w K.nF c) (h : ZFits K.w K.nF c) (hj : j < K.F)
    (hrows : ∀ l < K.L, K.lam f l < 2 ^ (K.W₂ * K.nA))
    (hS : ∀ l < K.L, |c (K.L * j + l)| ≤ 2 ^ gS)
    (hΛ : ∀ l < K.L, ∀ i < K.nA, |signedSlot K.W₂ i (K.lam f l)| ≤ 2 ^ gΛ)
    (hfit : 2 * K.L * 2 ^ gS * 2 ^ gΛ < 2 ^ K.W₂)
    (hsize : (K.L : ℤ) * (2 ^ gS * 2 ^ gΛ) < 2 ^ (K.W₂ - 1)) :
    K.pressRow a j k =
      zPack K.W K.nA fun i ↦
        2 ^ 62 * ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ i (K.lam f l) := by
  rw [hk, hc]
  exact K.leafF_seriesOf_zPack hw hW₂ hW hn h hj hrows hS hΛ hfit hsize

variable {M : ℕ} (B : DecayingCoefficients M K.L) {β : ℝ} {g b j : ℕ} {c : ℕ → ℤ}
  {E Hs η : ℝ} {A₁ : ℤ}

/-- **The radial pressure row of a record against `B.scale` times the exact row.** For the
integers `c` of the vector `15` of scalars on the grid `2 ^ -g` and the stored rows of the
family `10` on the grid `2 ^ -b`, with the numbers of `SeriesNear` for the columns `K.L j + l`
of the field `j`: the entries of `pressRow_eq_zPack` over `2 ^ (g + b + 62)` are within
`E A₁ + Hs (nA η)` of `B.scale` times `evPressRow0 B β`, in the sum over the `K.nA` slots. -/
theorem sum_abs_pressRow_zero_sub_le (hs : B.scale ≠ 0)
    (h : SeriesNear g b K.nA (fun l ↦ c (K.L * j + l))
      (fun l k ↦ signedSlot K.W₂ k (K.lam 10 l))
      (fun l : Fin K.L ↦ Real.sin β * EvenResidual.pressRow B pressModeDeriv l β -
        Real.sin β ^ 2 * EvenResidual.pressRow B cosQuotMode l β) (pressLaurent K.L)
      E Hs A₁ η) :
    ∑ k ∈ range K.nA,
        |((2 ^ 62 * ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam 10 l) : ℤ) :
            ℝ) / 2 ^ (g + b + 62) - B.scale * evPressRow0 B β k| ≤
      E * A₁ + Hs * (K.nA * η) :=
  sum_abs_evPressRow0_sub_le B hs 62 h

/-- **The polar pressure row of a record against `B.scale` times the exact row**: the
statement of `sum_abs_pressRow_zero_sub_le` for the vector `16` of scalars, the family `12`
and `evPressRow1 B β`. -/
theorem sum_abs_pressRow_one_sub_le (hs : B.scale ≠ 0)
    (h : SeriesNear g b K.nA (fun l ↦ c (K.L * j + l))
      (fun l k ↦ signedSlot K.W₂ k (K.lam 12 l))
      (fun l : Fin K.L ↦ EvenResidual.pressRow B cosQuotMode l β) (pressDerivLaurent K.L)
      E Hs A₁ η) :
    ∑ k ∈ range K.nA,
        |((2 ^ 62 * ∑ l ∈ range K.L, c (K.L * j + l) * signedSlot K.W₂ k (K.lam 12 l) : ℤ) :
            ℝ) / 2 ^ (g + b + 62) - B.scale * evPressRow1 B β k| ≤
      E * A₁ + Hs * (K.nA * η) :=
  sum_abs_evPressRow1_sub_le B hs 62 h

end OperatorKernel

end NavierStokes.Nonuniqueness.Exact.InverseResidual
