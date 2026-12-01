/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.InverseResidual.BallRadialNumbers
public import NavierStokes.Nonuniqueness.ExactCert.InverseResidualTable.CoefSums

/-!
# The Gram matrix on the ball of the fields `Q ψ̄_a + P_a`, from the flags of the node family

## Motivation

`November.even_residual_le_of_tables` asks, as its hypothesis `hG`, for an enclosure of the Gram
matrix on the ball of radius `32` of the fields `P_a + Q ψ̄_a`, for (4.77) of Hou, Wang and Yang
(arXiv:2509.25116v3, p. 43). Which enclosure do the flags of the node family give, with no
other hypothesis?

## The idea

The node family gives the entries up to the error of the nodes and the remainder of the radial
rule (`abs_integral_ball_inversePairing_sub_le_of_coefSums`). The remainder needed a bound of
the sums of the absolute values of the coefficients of the stored table, which the kernel
checks (`inverseTableCoefAbs_check`). The kernel has the pairs `a ≤ b`; the symmetry of the
matrix gives the others (`abs_integral_ball_sub_inverseBallGram_le`).

## Main results

All for one example, the November data and the stored table.

* `inverseCoefSum_eq`, `inverseCoefSum_le`: the sums of the absolute values of the coefficients
  of the stored table are the natural sums over `2 ^ 40`, and at most `33 / 100`.
* `abs_integral_ball_inversePairing_sub_le_of_flags` (conditional on the flags and the table
  tests of the `1280` nodes): for `a ≤ b` the entry is within
  `tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
  G_bb + 2π / 2 ^ 38` of `G_ab = tabGramValue 18 inverseBallOut a b`.
* `abs_integral_ball_sub_inverseBallGram_le_of_flags` (same condition): the statement for all
  pairs `(i, j)`, in the form of the hypothesis `hG` of `even_residual_le_of_tables`.

## Relations

`abs_integral_ball_inversePairing_sub_le_of_coefSums` (`BallRadialNumbers.lean`),
`inverseTableCoefAbs_check` (`ExactCert/InverseResidualTable/CoefSums.lean`),
`sum_abs_tableCoeffs_eq` (`TableCoefSums.lean`), `abs_integral_ball_sub_inverseBallGram_le`,
`inverseBallGram` (`BallAssembly.lean`), `Forcing.tabGramErrorOf` (`Forcing/BallPairRule.lean`).
The twin for the fields `Q ψ̄_a` alone is `abs_integral_ball_evenQ_sub_le`
(`Forcing/EvenQRule.lean`).

## What stays open

The flags and the table tests of the node family are hypotheses: they are the theorems of the
library `ExactCert/InverseResidualBall/` once its total is built. The error is not evaluated:
`tabGramErrorOf` has to be bounded with bounds of `inverseBallRE`, `inverseBallRho` and of the
diagonal numbers, as for `evenQValue`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Metric Real CAS.Numerics
open PDE.CoordinateSystems PDE.CoordinateSystems.Spherical
open NavierStokes.Nonuniqueness.Ball (natAll natAll_eq_true)
open NavierStokes.Nonuniqueness.FiniteRank (tableField)
open scoped RealInnerProductSpace

namespace NavierStokes.Nonuniqueness.Exact.November

open NavierStokes.Nonuniqueness.Exact.Forcing NavierStokes.Nonuniqueness.Exact.InverseResidual

/-- The sum of the absolute values of the coefficients of the component `k` of the stored table
of the field `c` is the natural sum of the program over `2 ^ 40`. -/
theorem inverseCoefSum_eq (c : Fin 18) (k : Fin 3) :
    inverseCoefSum c k =
      (tableCoefAbsNat inverseTableLayout (inverseTableRow k) c : ℝ) / 2 ^ 40 := by
  unfold inverseCoefSum
  exact sum_abs_tableCoeffs_eq inverseTableLayout inverseTableRow c k

/-- **The sums of the absolute values of the coefficients of the stored table are at most
`33 / 100`**, for every field and every frame component. -/
theorem inverseCoefSum_le (c : Fin 18) (k : Fin 3) : inverseCoefSum c k ≤ 33 / 100 := by
  have hN : tableCoefAbsNat inverseTableLayout (inverseTableRow k) c ≤ 362838837166 :=
    Nat.le_of_ble_eq_true (natAll_eq_true.mp (inverseTableCoefAbs_check k) (c : ℕ) c.isLt)
  have h' : (tableCoefAbsNat inverseTableLayout (inverseTableRow k) c : ℝ) ≤ 362838837166 := by
    exact_mod_cast hN
  rw [inverseCoefSum_eq, div_le_iff₀ (by positivity)]
  exact h'.trans (by norm_num)

/-- **The Gram entries on the ball of the fields `P_a + Q ψ̄_a` from the flags of the node
family.** If the flag of the kernel is `1` and the test of the table sums passes at all `1280`
nodes, then for `a ≤ b` the integral over the ball of `inversePairing a b` is within
`tabGramErrorOf (1280 (6 / 32² + inverseBallRE) / 2 ^ 65) inverseBallRE inverseBallRho G_aa
G_bb + 2π / 2 ^ 38` of `G_ab = tabGramValue 18 inverseBallOut a b`. -/
theorem abs_integral_ball_inversePairing_sub_le_of_flags
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) {a b : Fin 18} (hab : a ≤ b) :
    |(∫ y in ball (0 : ℝ^3) 32, inversePairing a b y) - tabGramValue 18 inverseBallOut a b| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * (1 / 2 ^ 38) :=
  abs_integral_ball_inversePairing_sub_le_of_coefSums hflags habs inverseCoefSum_le hab

/-- **The hypothesis `hG` of `even_residual_le_of_tables` from the flags of the node family.** If
the flag of the kernel is `1` and the test of the table sums passes at all `1280` nodes, then for
all `i`, `j` the integral over the ball of the pairing of `P_i + Q ψ̄_i` and `P_j + Q ψ̄_j` is
within the error of `abs_integral_ball_inversePairing_sub_le_of_flags` at the pair
`(min i j, max i j)` of `inverseBallGram i j`. -/
theorem abs_integral_ball_sub_inverseBallGram_le_of_flags
    (hflags : ∀ p < 40, ∀ i < 32, slot 128 (18 * (18 + 1)) (inverseBallOut p i) = 1)
    (habs : ∀ p < 40, ∀ i < 32, inverseBallAbsOk p i = true) (i j : Fin 18) :
    |(∫ y in ball (0 : ℝ^3) 32,
        ⟪tableField 22 (inverseTable i) y + Q y (psiEven i y),
          tableField 22 (inverseTable j) y + Q y (psiEven j y)⟫) - inverseBallGram i j| ≤
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho
          (tabGramValue 18 inverseBallOut (min i j : Fin 18) (min i j : Fin 18))
          (tabGramValue 18 inverseBallOut (max i j : Fin 18) (max i j : Fin 18)) +
        2 * π * (1 / 2 ^ 38) :=
  abs_integral_ball_sub_inverseBallGram_le
    (η := fun a b : Fin 18 ↦
      tabGramErrorOf (1280 * (6 * (1 / 32 : ℝ) ^ 2 + inverseBallRE) / 2 ^ 65) inverseBallRE
          inverseBallRho (tabGramValue 18 inverseBallOut a a)
          (tabGramValue 18 inverseBallOut b b) + 2 * π * (1 / 2 ^ 38))
    (fun _ _ hab ↦ abs_integral_ball_inversePairing_sub_le_of_flags hflags habs hab) i j

end NavierStokes.Nonuniqueness.Exact.November
