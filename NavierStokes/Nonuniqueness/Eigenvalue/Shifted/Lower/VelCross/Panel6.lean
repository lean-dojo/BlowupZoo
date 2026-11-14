/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P6G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `6`

The flags of the `32` nodes of panel `6` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `6`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP6 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP6N0, velCrossFlagP6N1, velCrossFlagP6N2, velCrossFlagP6N3,
    velCrossFlagP6N4, velCrossFlagP6N5, velCrossFlagP6N6, velCrossFlagP6N7,
    velCrossFlagP6N8, velCrossFlagP6N9, velCrossFlagP6N10, velCrossFlagP6N11,
    velCrossFlagP6N12, velCrossFlagP6N13, velCrossFlagP6N14, velCrossFlagP6N15,
    velCrossFlagP6N16, velCrossFlagP6N17, velCrossFlagP6N18, velCrossFlagP6N19,
    velCrossFlagP6N20, velCrossFlagP6N21, velCrossFlagP6N22, velCrossFlagP6N23,
    velCrossFlagP6N24, velCrossFlagP6N25, velCrossFlagP6N26, velCrossFlagP6N27,
    velCrossFlagP6N28, velCrossFlagP6N29, velCrossFlagP6N30, velCrossFlagP6N31]

/-- The pair rows of the `32` nodes of panel `6` with the node weights, plus the bias. -/
def velCrossPanelLitP6 : ℕ := precomputed% 40000 0x4d24e20d6ff5a4a6
  computed_nat% (Int.toNat (
      (gramNodeWeight 6 0 : ℤ) * pairsWide1250 velCrossLitP6N0 +
      (gramNodeWeight 6 1 : ℤ) * pairsWide1250 velCrossLitP6N1 +
      (gramNodeWeight 6 2 : ℤ) * pairsWide1250 velCrossLitP6N2 +
      (gramNodeWeight 6 3 : ℤ) * pairsWide1250 velCrossLitP6N3 +
      (gramNodeWeight 6 4 : ℤ) * pairsWide1250 velCrossLitP6N4 +
      (gramNodeWeight 6 5 : ℤ) * pairsWide1250 velCrossLitP6N5 +
      (gramNodeWeight 6 6 : ℤ) * pairsWide1250 velCrossLitP6N6 +
      (gramNodeWeight 6 7 : ℤ) * pairsWide1250 velCrossLitP6N7 +
      (gramNodeWeight 6 8 : ℤ) * pairsWide1250 velCrossLitP6N8 +
      (gramNodeWeight 6 9 : ℤ) * pairsWide1250 velCrossLitP6N9 +
      (gramNodeWeight 6 10 : ℤ) * pairsWide1250 velCrossLitP6N10 +
      (gramNodeWeight 6 11 : ℤ) * pairsWide1250 velCrossLitP6N11 +
      (gramNodeWeight 6 12 : ℤ) * pairsWide1250 velCrossLitP6N12 +
      (gramNodeWeight 6 13 : ℤ) * pairsWide1250 velCrossLitP6N13 +
      (gramNodeWeight 6 14 : ℤ) * pairsWide1250 velCrossLitP6N14 +
      (gramNodeWeight 6 15 : ℤ) * pairsWide1250 velCrossLitP6N15 +
      (gramNodeWeight 6 16 : ℤ) * pairsWide1250 velCrossLitP6N16 +
      (gramNodeWeight 6 17 : ℤ) * pairsWide1250 velCrossLitP6N17 +
      (gramNodeWeight 6 18 : ℤ) * pairsWide1250 velCrossLitP6N18 +
      (gramNodeWeight 6 19 : ℤ) * pairsWide1250 velCrossLitP6N19 +
      (gramNodeWeight 6 20 : ℤ) * pairsWide1250 velCrossLitP6N20 +
      (gramNodeWeight 6 21 : ℤ) * pairsWide1250 velCrossLitP6N21 +
      (gramNodeWeight 6 22 : ℤ) * pairsWide1250 velCrossLitP6N22 +
      (gramNodeWeight 6 23 : ℤ) * pairsWide1250 velCrossLitP6N23 +
      (gramNodeWeight 6 24 : ℤ) * pairsWide1250 velCrossLitP6N24 +
      (gramNodeWeight 6 25 : ℤ) * pairsWide1250 velCrossLitP6N25 +
      (gramNodeWeight 6 26 : ℤ) * pairsWide1250 velCrossLitP6N26 +
      (gramNodeWeight 6 27 : ℤ) * pairsWide1250 velCrossLitP6N27 +
      (gramNodeWeight 6 28 : ℤ) * pairsWide1250 velCrossLitP6N28 +
      (gramNodeWeight 6 29 : ℤ) * pairsWide1250 velCrossLitP6N29 +
      (gramNodeWeight 6 30 : ℤ) * pairsWide1250 velCrossLitP6N30 +
      (gramNodeWeight 6 31 : ℤ) * pairsWide1250 velCrossLitP6N31 +
      zBias 256 1250))

/-- The panel `6` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP6 :
    (velCrossPanelLitP6 : ℤ) = velCrossPanelSum velKernel 6 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP6N0, velCrossP6N1, velCrossP6N2, velCrossP6N3,
    velCrossP6N4, velCrossP6N5, velCrossP6N6, velCrossP6N7,
    velCrossP6N8, velCrossP6N9, velCrossP6N10, velCrossP6N11,
    velCrossP6N12, velCrossP6N13, velCrossP6N14, velCrossP6N15,
    velCrossP6N16, velCrossP6N17, velCrossP6N18, velCrossP6N19,
    velCrossP6N20, velCrossP6N21, velCrossP6N22, velCrossP6N23,
    velCrossP6N24, velCrossP6N25, velCrossP6N26, velCrossP6N27,
    velCrossP6N28, velCrossP6N29, velCrossP6N30, velCrossP6N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
