/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Exact.OddBall.TableRowPrograms
public import NavierStokes.Nonuniqueness.Determinant.OddBallRowsSpec
public import NavierStokes.Nonuniqueness.Profile.FiniteRank.IntermediateBallSound
public import Upstream.SymLean.Numerics.NatSqrtQuotient
public import PDE.Analysis.Scalar.ElementaryBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weight of a node of the ball rule as the integer of the table rows

## Motivation

The table rows of a field at the node `r = 32 u / v` of the ball rule are the rows of its tables
times the weight `cos² β / sin β` at the compactified radius `β = arctan (16 u / (11 v))`. The
program multiplies by the integer `tableWeight u v`, an integer square root that stands for
`2^88 cos² β / (484 sin β)`, or by this integer shifted right by `s` bits where the kernel runs
on fields divided by `2^s`. How far is the integer from the real number it stands for?

## The idea

`cos² β / sin β = 121 v² / (16 u √D)` with `D = 121 v² + 256 u²`, so the square of
`2^88 cos² β / (484 sin β)` is the quotient `v⁴ 2^176 / (4096 u² D)` of two natural numbers.
The integer square root of the floor of a quotient is within one unit of the real square root
of the quotient. A right shift by `s` bits is the floor of the quotient by `2^s`: it costs one
more unit, and the first unit is divided by `2^s`.

## Main results

* `abs_tableWeight_sub_le` (scope: all nodes `u > 0`, `v > 0`): `tableWeight u v` is within `1`
  of `2^88 (cos² β / sin β) / 484`.
* `abs_shiftRight_tableWeight_sub_le` (scope: all nodes `u > 0`, `v > 0`, all shifts `s`):
  `tableWeight u v` shifted right by `s` bits is within `2` of
  `2^88 ((cos² β / sin β) / 2^s) / 484`.

## Relations

`tableWeight` (`TableRowPrograms.lean`); `Determinant.ballBeta`
(`Determinant/OddBallRowsSpec.lean`); `FiniteRank.cos_sq_div_sin_ballNodeBeta`,
`ballNodeDen_cast` (`Profile/FiniteRank/IntermediateBallSound.lean`), whose
`abs_ballWeight_sub_le` is the same statement for level 8's weight on the grid `2^-79`, with
the bound `2`; `CAS.Numerics.abs_natSqrt_div_sub_le` (staged for SymLean,
`Upstream/SymLean/Numerics/NatSqrtQuotient.lean`); `PDE.Analysis.abs_natCast_div_sub_le`
(PDEAtlas). The two statements are the hypothesis on the weight of `rowTable_sound`
(`TableRowSound.lean`) and of `columnTable_sound` (`ColumnTableSound.lean`), with `δ = 1` and
`w = cos² β / sin β`, and with `δ = 2` and `w = (cos² β / sin β) / 2^s`.

## What stays open

Nothing for the weight. The bound `2` of the shifted weight is `1 + 2^(-s)`; the sharper form
is not stated.
-/

@[expose] public noncomputable section

open NavierStokes.Nonuniqueness.Determinant (ballBeta)
open NavierStokes.Nonuniqueness.FiniteRank (ballNodeDen ballNodeDen_cast
  cos_sq_div_sin_ballNodeBeta)
open CAS.Numerics (abs_natSqrt_div_sub_le)
open PDE.Analysis (abs_natCast_div_sub_le)

namespace NavierStokes.Nonuniqueness.Exact.OddBall

/-- **The integer weight of a node is within one unit of the exact weight.** For the node
`r = 32 u / v` with `u > 0`, `v > 0` and `β = arctan (16 u / (11 v))`: `tableWeight u v` is
within `1` of `2^88 (cos² β / sin β) / 484`. The square of the exact number is the quotient
`v⁴ 2^176 / (4096 u² (121 v² + 256 u²))` of two natural numbers, and the program takes the
integer square root of its floor. -/
theorem abs_tableWeight_sub_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    |(tableWeight u v : ℝ) -
      2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v)) / 484| ≤ 1 := by
  have hD : (0 : ℝ) < 121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 :=
    add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr hv) 2))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hs2 : Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) ^ 2 =
      121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2 := Real.sq_sqrt hD.le
  have hW : tableWeight u v =
      Nat.sqrt (v * v * (v * v) * 2 ^ 176 / (4096 * (u * u) * ballNodeDen u v)) := rfl
  have hcs : Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) =
      121 * (v : ℝ) ^ 2 / (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) :=
    cos_sq_div_sin_ballNodeBeta hu hv
  have hcast : ((v * v * (v * v) * 2 ^ 176 : ℕ) : ℝ) /
        ((4096 * (u * u) * ballNodeDen u v : ℕ) : ℝ) =
      (v : ℝ) * v * (v * v) * 2 ^ 176 /
        (4096 * (u * u) * (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, ballNodeDen_cast]
  have hy : (2 ^ 88 * (121 * (v : ℝ) ^ 2 /
        (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2))) / 484) ^ 2 =
      (v : ℝ) * v * (v * v) * 2 ^ 176 /
        (4096 * (u * u) * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2) ^ 2) := by
    ring
  have hy0 : (0 : ℝ) ≤ 2 ^ 88 * (121 * (v : ℝ) ^ 2 /
      (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2))) / 484 := by positivity
  have hfrac : (v : ℝ) * v * (v * v) * 2 ^ 176 /
        (4096 * (u * u) * (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2)) =
      (2 ^ 88 * (121 * (v : ℝ) ^ 2 /
        (16 * u * Real.sqrt (121 * (v : ℝ) ^ 2 + 256 * (u : ℝ) ^ 2))) / 484) ^ 2 := by
    rw [hy, hs2]
  have hex : 2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v)) / 484 =
      Real.sqrt (((v * v * (v * v) * 2 ^ 176 : ℕ) : ℝ) /
        ((4096 * (u * u) * ballNodeDen u v : ℕ) : ℝ)) := by
    rw [hcs, hcast, hfrac, Real.sqrt_sq hy0]
  rw [hW, hex]
  exact abs_natSqrt_div_sub_le _ _

/-- **The integer weight of a node shifted right by `s` bits.** For the node `r = 32 u / v`
with `u > 0`, `v > 0`, `β = arctan (16 u / (11 v))` and every `s`: the integer
`tableWeight u v` shifted right by `s` bits is within `2` of
`2^88 ((cos² β / sin β) / 2^s) / 484`. The shift is the floor of the quotient by `2^s`, which
costs at most one unit, and the unit of `abs_tableWeight_sub_le` is divided by `2^s`. -/
theorem abs_shiftRight_tableWeight_sub_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (s : ℕ) :
    |((Nat.shiftRight (tableWeight u v) s : ℕ) : ℝ) -
      2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) / 484| ≤ 2 := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hs1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have h1 := abs_tableWeight_sub_le hu hv
  have h2 : |((tableWeight u v / 2 ^ s : ℕ) : ℝ) - (tableWeight u v : ℝ) / 2 ^ s| ≤ 1 := by
    have h := abs_natCast_div_sub_le (tableWeight u v) (2 ^ s) (by positivity)
    rw [Nat.cast_pow, Nat.cast_ofNat] at h
    exact h
  have h3 : |(tableWeight u v : ℝ) / 2 ^ s -
      2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) / 484| ≤ 1 := by
    have e : (tableWeight u v : ℝ) / 2 ^ s -
        2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v) / 2 ^ s) / 484 =
        ((tableWeight u v : ℝ) -
          2 ^ 88 * (Real.cos (ballBeta u v) ^ 2 / Real.sin (ballBeta u v)) / 484) / 2 ^ s := by
      ring
    rw [e, abs_div, abs_of_pos hs]
    exact (div_le_div_of_nonneg_right h1 hs.le).trans ((div_le_one hs).mpr hs1)
  have hshift : Nat.shiftRight (tableWeight u v) s = tableWeight u v / 2 ^ s :=
    Nat.shiftRight_eq_div_pow (tableWeight u v) s
  rw [hshift]
  rw [abs_le] at h2 h3 ⊢
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

end NavierStokes.Nonuniqueness.Exact.OddBall
