/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowNear
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowParity
public import NavierStokes.Nonuniqueness.Exact.InverseResidual.OperatorRowScaled
public import Upstream.SymLean.Numerics.RowExprSize
import Mathlib.Tactic.FinCases

/-!
# The three integer velocity rows of the row program as one family

## Motivation

The bound of one mesh row of the operator part of (4.77) of arXiv:2509.25116v3 (p. 43),
`polar_program_row_le`, takes the three integer velocity rows as one family `cx : Fin 3 → ℕ → ℤ`
with, for every `k`, a parity, a bound of the sum of absolute values and a distance of the real
row `scaledRow a g (cx k)` from the exact row. The statements about the rows of the program are
about the three expressions `velExpr0`, `velExpr1`, `velExpr2` one by one. What is the family,
and are the three hypotheses true for it?

## The idea

The program chooses the expression of the row `k` by two tests (`OperatorKernel.velRow`);
`velExprOf K k` is that choice and `opVelCoeff L K cl z k` its integer entries at the leaves
`cl` and the scalars `z`. For `k : Fin 3` the three cases are the three expressions, so each
hypothesis is the statement already proved for `velExpr0`, `velExpr1`, `velExpr2`: the parity
is `evParity k`, the size comes from `RowExpr.size`, and the distance over `B.scale ^ 2` is the
bound `RowExpr.err1` divided by `B.scale ^ 2`.

## Main results

* `velExprOf`, `opVelCoeff` (definitions), `scaled_velExprOf`, `scale_velExprOf`,
  `len_velExprOf_le` (all `K`, all `k`): the expression of the row `k`, its scale `222` and
  its length.
* `OperatorKernel.velRow_eq_zPack_opVelCoeff` (scope: all records, nodes, fields and rows
  `k : Fin 3`, leaves that are packed rows): the row `k` of the program is the packed row of
  `opVelCoeff … k` on `2 (2L + 2K + 1) + 1` slots.
* `hasLaurentParity_opVelCoeff` (all `L`, `K`, leaves with the parities `opLeafParity` below
  their lengths, all scalars, all `k : Fin 3`): the row `k` has the parity `evParity k`.
* `sum_abs_opVelCoeff_le` (all integer leaves and scalars with sizes over their grids, every
  integer `Sx` above `2 ^ 222` times the three sizes): `∑_q |opVelCoeff … k q| ≤ Sx`.
* `sum_abs_scaledRow_opVelCoeff_sub_le` (all even fields of positive scale, profiles and
  tables, all `β`, every `E` above the three bounds `RowExpr.err1`): the real row
  `scaledRow (B.scale ^ 2) 222 (opVelCoeff … k)` is within `E / B.scale ^ 2` of the exact row
  `evVelRow B A (tableLaurentRow c) k β`, in the sum over `2 (2L + 2K + 1) + 1` slots.

## Relations

`OperatorKernel.velRow`, `velRow_eq_zPack_of_len_le`, `scaled_velExpr0`, `scale_velExpr0`
(`Exact/InverseResidual/OperatorRowPrograms.lean`, `OperatorRowSpec.lean`);
`sum_abs_coeff_velExpr0_sub_le`, `len_velExpr0_le` and their two companions
(`Exact/InverseResidual/OperatorRowNear.lean`); `hasLaurentParity_coeff_velExpr0` and its two
companions (`Exact/InverseResidual/OperatorRowParity.lean`); `sum_abs_scaledRow_sub_le`
(`Exact/InverseResidual/OperatorRowScaled.lean`); `RowExpr.sum_abs_coeff_le_of_size`
(`Upstream/SymLean/Numerics/RowExprSize.lean`); `EvenResidual.evParity`. The four statements
are the hypotheses `hF` (through the packed rows), `hpx`, `hSx` and `hx` of
`polar_program_row_le` (`Exact/InverseResidual/OperatorRowProgram.lean`).

## What stays open

The same for the two pressure rows is not written as a family: they are two rows with their
own statements (`Exact/InverseResidual/OperatorPressNear.lean`, `OperatorPressCut.lean`).
-/

@[expose] public noncomputable section

namespace NavierStokes.Nonuniqueness.Exact.InverseResidual

open PDE.Analysis CAS.Numerics Finset
open NavierStokes.SpectralProfile (CandidateCoefficients)
open NavierStokes.Nonuniqueness.FiniteRank (DecayingCoefficients)
open NavierStokes.Nonuniqueness.EvenResidual

/-! ### The expression of the row `k` -/

/-- The expression of the velocity row `k` of the row program, chosen as in
`OperatorKernel.velRow`: `velExpr0` for `k = 0`, `velExpr1` for `k = 1`, `velExpr2` for the
other `k`. -/
def velExprOf (K k : ℕ) : RowExpr ℕ ℕ :=
  cond (Nat.beq k 0) (velExpr0 K) (cond (Nat.beq k 1) (velExpr1 K) (velExpr2 K))

/-- Every sum of the expression of the row `k` adds rows of the same scale. -/
theorem scaled_velExprOf (K k : ℕ) :
    RowExpr.Scaled opLeafScale opScalarScale (velExprOf K k) := by
  unfold velExprOf
  cases Nat.beq k 0
  · cases Nat.beq k 1
    · exact scaled_velExpr2 K
    · exact scaled_velExpr1 K
  · exact scaled_velExpr0 K

/-- The scale of the expression of the row `k` is `222`. -/
theorem scale_velExprOf (K k : ℕ) :
    RowExpr.scale opLeafScale opScalarScale (velExprOf K k) = 222 := by
  unfold velExprOf
  cases Nat.beq k 0
  · cases Nat.beq k 1
    · exact scale_velExpr2 K
    · exact scale_velExpr1 K
  · exact scale_velExpr0 K

/-- The expression of the row `k` has at most `2 (2L + 2K + 1) + 1` slots. -/
theorem len_velExprOf_le (L K k : ℕ) :
    RowExpr.len (opLeafLen L K) (velExprOf K k) ≤ 2 * (2 * L + 2 * K + 1) + 1 := by
  unfold velExprOf
  cases Nat.beq k 0
  · cases Nat.beq k 1
    · exact len_velExpr2_le L K
    · exact len_velExpr1_le L K
  · exact len_velExpr0_le L K

/-- The integer entries of the velocity row `k` at the integer leaves `cl` and scalars `z`,
as one family over `k : Fin 3`. -/
def opVelCoeff (L K : ℕ) (cl : ℕ → ℕ → ℤ) (z : ℕ → ℤ) (k : Fin 3) : ℕ → ℤ :=
  RowExpr.coeff (opLeafLen L K) cl z (velExprOf K k)

/-- **The velocity row `k` of a program is the packed row of the family.** If every leaf of
the field `j` at the node `a` is the packed row of the integers `cl i`, then the row `k` is the
packed row of `opVelCoeff K.L K.K cl (K.scal a) k` on `2 (2L + 2K + 1) + 1` slots. -/
theorem OperatorKernel.velRow_eq_zPack_opVelCoeff (K : OperatorKernel) {a j : ℕ}
    {cl : ℕ → ℕ → ℤ} (hx : ∀ i, K.leaf a j i = zPack K.W (opLeafLen K.L K.K i) (cl i))
    (k : Fin 3) :
    K.velRow a j k = zPack K.W (2 * (2 * K.L + 2 * K.K + 1) + 1)
      (opVelCoeff K.L K.K cl (K.scal a) k) :=
  K.velRow_eq_zPack_of_len_le hx k (len_velExprOf_le K.L K.K k)

/-! ### The three hypotheses of one mesh row, for the family -/

/-- **The parities of the family.** For integer leaves whose nonzero entries below their
lengths sit at slots of the parities `opLeafParity`, and any integer scalars: the row `k` of
the family, read as real numbers, has the parity `evParity k` of the exact row. -/
theorem hasLaurentParity_opVelCoeff {L K : ℕ} {cl : ℕ → ℕ → ℤ} (z : ℕ → ℤ)
    (hc : ∀ i, ∀ q < opLeafLen L K i, cl i q ≠ 0 → q % 2 = opLeafParity i) (k : Fin 3) :
    HasLaurentParity (evParity k) fun q ↦ (opVelCoeff L K cl z k q : ℝ) := by
  fin_cases k
  · exact hasLaurentParity_coeff_velExpr0 z hc
  · exact hasLaurentParity_coeff_velExpr1 z hc
  · exact hasLaurentParity_coeff_velExpr2 z hc

section Family

variable {M L N K Kt : ℕ} (B : DecayingCoefficients M L) (A : CandidateCoefficients N K)
  (c : Fin 3 → Fin (Kt + 1) → Fin L → ℝ) {β : ℝ} {cl : ℕ → ℕ → ℤ} {z : ℕ → ℤ}
  {ε₁ S δ Z : ℕ → ℝ}

/-- **The sizes of the family.** If the integer leaves over their grids have sums of absolute
values at most `S i`, the integer scalars over their grids are at most `Z k`, and the integer
`Sx` is at least `2 ^ 222` times `RowExpr.size S Z` of each of the three expressions, then the
sum of the absolute values of the row `k` over `2 (2L + 2K + 1) + 1` slots is at most `Sx`. -/
theorem sum_abs_opVelCoeff_le
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k| ≤ Z k) {Sx : ℤ}
    (hSx : ∀ k : Fin 3, 2 ^ 222 * RowExpr.size S Z (velExprOf K k) ≤ Sx) (k : Fin 3) :
    ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1), |opVelCoeff L K cl z k q| ≤ Sx := by
  refine RowExpr.sum_abs_coeff_le_of_size hS hZ (velExprOf K k) (scaled_velExprOf K k)
    (len_velExprOf_le L K k) ?_
  rw [scale_velExprOf]
  exact hSx k

/-- **The distances of the family.** Under the hypotheses of `sum_abs_coeff_velExpr0_sub_le`
on the integer leaves and scalars, for a field of positive scale and every `E` at least
`RowExpr.err1 ε₁ S δ Z` of each of the three expressions: the real row
`scaledRow (B.scale ^ 2) 222 (opVelCoeff L K cl z k)` is within `E / B.scale ^ 2` of the exact
velocity row `k` less the table, in the sum over `2 (2L + 2K + 1) + 1` slots. -/
theorem sum_abs_scaledRow_opVelCoeff_sub_le (hs : 0 < B.scale)
    (hρ : ∀ i, ∑ q ∈ range (opLeafLen L K i),
      |(cl i q : ℝ) / 2 ^ opLeafScale i - opLeaves B A c β i q| ≤ ε₁ i)
    (hS : ∀ i, ∑ q ∈ range (opLeafLen L K i), |(cl i q : ℝ) / 2 ^ opLeafScale i| ≤ S i)
    (hζ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k - opScalars B.scale β k| ≤ δ k)
    (hZ : ∀ k, |(z k : ℝ) / 2 ^ opScalarScale k| ≤ Z k) {E : ℝ}
    (hE : ∀ k : Fin 3, RowExpr.err1 ε₁ S δ Z (velExprOf K k) ≤ E) (k : Fin 3) :
    ∑ q ∈ range (2 * (2 * L + 2 * K + 1) + 1),
        |scaledRow (B.scale ^ 2) 222 (opVelCoeff L K cl z k) q -
          evVelRow B A (tableLaurentRow c) k β q| ≤
      E / B.scale ^ 2 := by
  refine sum_abs_scaledRow_sub_le (pow_pos hs 2) (le_trans ?_ (hE k))
  fin_cases k
  · exact sum_abs_coeff_velExpr0_sub_le B A c hs.ne' hρ hS hζ hZ (len_velExpr0_le L K)
  · exact sum_abs_coeff_velExpr1_sub_le B A c hs.ne' hρ hS hζ hZ (len_velExpr1_le L K)
  · exact sum_abs_coeff_velExpr2_sub_le B A c hs.ne' hρ hS hζ hZ (len_velExpr2_le L K)

end Family

end NavierStokes.Nonuniqueness.Exact.InverseResidual
