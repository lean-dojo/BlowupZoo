/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowParity
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowScaled

/-!
# A pressure row of the row program, cut at its slots

## Motivation

The bound of one mesh row of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43),
`polar_program_row_le`, asks the parity of an integer pressure row at every slot. The entries
`2 ^ u ∑_l s_l Λ_l k` of a pressure row of the program are known for the slots `k < n` only:
past its end a stored row `Λ_l` reads the bias, not zero. Which integer row has the packed
row, the parity and the distance that the bound needs?

## The idea

The row cut at its `n` slots, `opPressCoeff`: the same entries below `n` and `0` past the end.
A packed row of `n` slots, and a sum over `n` slots, do not see the cut; the parity holds at
every slot because the entries past the end are zero.

## Main results

* `opPressCoeff` (definition), `opPressCoeff_of_lt`: the cut row and its entries below `n`.
* `zPack_opPressCoeff` (all widths, all integer data): the packed row of the cut row is the
  packed row of the entries.
* `hasLaurentParity_opPressCoeff` (all integer scalars, stored rows with nonzero entries at
  even slots below `n`): the cut row has the parity `0`.
* `sum_abs_scaledRow_opPressCoeff_sub_le` (all integer data, all real rows, all `a > 0`): if the
  entries over `2 ^ g` are within `E` of `a x` in the sum over the `n` slots, then the real row
  `scaledRow a g` of the cut row is within `E / a` of `x`.

## Relations

`hasLaurentParity_cut_mul_sum` (`Exact/InverseResidual/OperatorRowParity.lean`);
`sum_abs_scaledRow_sub_le` (`Exact/InverseResidual/OperatorRowScaled.lean`); SymLean
`zPack_congr`. The entries are those of `OperatorKernel.pressRow_eq_zPack` (for
the two pressure rows) and the hypothesis of the last statement is the conclusion of
`OperatorKernel.sum_abs_pressRow_zero_sub_le`, `sum_abs_pressRow_one_sub_le`
(`Exact/InverseResidual/OperatorPressNear.lean`), with `a = B.scale`. The three statements are
the hypotheses `hF` (through the packed rows), `hpy0`, `hpy1`, `hy0`, `hy1` of
`polar_program_row_le` (`Exact/InverseResidual/OperatorRowProgram.lean`).

## What stays open

The bound `Sy` of the sum of the absolute values of a pressure row is not stated here.
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset

/-- The integer entries of a pressure row of the row program, cut at its `n` slots:
`2 ^ u ∑_l s_l Λ_l k` for `k < n`, and `0` past the end, where a stored row reads the bias. -/
def opPressCoeff (n u L : ℕ) (s : ℕ → ℤ) (Λ : ℕ → ℕ → ℤ) (k : ℕ) : ℤ :=
  if k < n then 2 ^ u * ∑ l ∈ range L, s l * Λ l k else 0

variable {n u L : ℕ} {s : ℕ → ℤ} {Λ : ℕ → ℕ → ℤ}

/-- Below `n` the cut row has the entries of the program. -/
theorem opPressCoeff_of_lt {k : ℕ} (hk : k < n) :
    opPressCoeff n u L s Λ k = 2 ^ u * ∑ l ∈ range L, s l * Λ l k := by
  unfold opPressCoeff
  exact ite_eq_left hk

/-- **The packed row of the cut row is the packed row of the entries of the program.** -/
theorem zPack_opPressCoeff (W : ℕ) :
    zPack W n (opPressCoeff n u L s Λ) =
      zPack W n fun k ↦ 2 ^ u * ∑ l ∈ range L, s l * Λ l k :=
  zPack_congr fun _ hk ↦ opPressCoeff_of_lt hk

/-- **The cut pressure row has the parity `0`**, if every nonzero entry of a stored row below
`n` sits at an even slot. -/
theorem hasLaurentParity_opPressCoeff (hΛ : ∀ l < L, ∀ k < n, Λ l k ≠ 0 → k % 2 = 0) :
    HasLaurentParity 0 fun k ↦ (opPressCoeff n u L s Λ k : ℝ) :=
  hasLaurentParity_cut_mul_sum (u := u) (s := s) hΛ

/-- **The real row of the cut pressure row near the exact row.** For `a > 0`: if the entries
of the program over `2 ^ g` are within `E` of `a x k` in the sum of the absolute differences
over the `n` slots, then `scaledRow a g` of the cut row is within `E / a` of `x`. -/
theorem sum_abs_scaledRow_opPressCoeff_sub_le {a E : ℝ} {g : ℕ} {x : ℕ → ℝ} (ha : 0 < a)
    (h : ∑ k ∈ range n,
      |((2 ^ u * ∑ l ∈ range L, s l * Λ l k : ℤ) : ℝ) / 2 ^ g - a * x k| ≤ E) :
    ∑ k ∈ range n, |scaledRow a g (opPressCoeff n u L s Λ) k - x k| ≤ E / a := by
  refine sum_abs_scaledRow_sub_le ha (le_of_eq_of_le (sum_congr rfl fun k hk ↦ ?_) h)
  rw [opPressCoeff_of_lt (mem_range.mp hk)]

end NavierStokes.Nonuniqueness.Exact.InverseResidual
