/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P0G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `0`

The flags of the `32` nodes of panel `0` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `0`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP0 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 0 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP0N0, velCrossFlagP0N1, velCrossFlagP0N2, velCrossFlagP0N3,
    velCrossFlagP0N4, velCrossFlagP0N5, velCrossFlagP0N6, velCrossFlagP0N7,
    velCrossFlagP0N8, velCrossFlagP0N9, velCrossFlagP0N10, velCrossFlagP0N11,
    velCrossFlagP0N12, velCrossFlagP0N13, velCrossFlagP0N14, velCrossFlagP0N15,
    velCrossFlagP0N16, velCrossFlagP0N17, velCrossFlagP0N18, velCrossFlagP0N19,
    velCrossFlagP0N20, velCrossFlagP0N21, velCrossFlagP0N22, velCrossFlagP0N23,
    velCrossFlagP0N24, velCrossFlagP0N25, velCrossFlagP0N26, velCrossFlagP0N27,
    velCrossFlagP0N28, velCrossFlagP0N29, velCrossFlagP0N30, velCrossFlagP0N31]

/-- The pair rows of the `32` nodes of panel `0` with the node weights, plus the bias. -/
def velCrossPanelLitP0 : ℕ := precomputed% 40000 0x11c356c36097ec06
  computed_nat% (Int.toNat (
      (gramNodeWeight 0 0 : ℤ) * pairsWide1250 velCrossLitP0N0 +
      (gramNodeWeight 0 1 : ℤ) * pairsWide1250 velCrossLitP0N1 +
      (gramNodeWeight 0 2 : ℤ) * pairsWide1250 velCrossLitP0N2 +
      (gramNodeWeight 0 3 : ℤ) * pairsWide1250 velCrossLitP0N3 +
      (gramNodeWeight 0 4 : ℤ) * pairsWide1250 velCrossLitP0N4 +
      (gramNodeWeight 0 5 : ℤ) * pairsWide1250 velCrossLitP0N5 +
      (gramNodeWeight 0 6 : ℤ) * pairsWide1250 velCrossLitP0N6 +
      (gramNodeWeight 0 7 : ℤ) * pairsWide1250 velCrossLitP0N7 +
      (gramNodeWeight 0 8 : ℤ) * pairsWide1250 velCrossLitP0N8 +
      (gramNodeWeight 0 9 : ℤ) * pairsWide1250 velCrossLitP0N9 +
      (gramNodeWeight 0 10 : ℤ) * pairsWide1250 velCrossLitP0N10 +
      (gramNodeWeight 0 11 : ℤ) * pairsWide1250 velCrossLitP0N11 +
      (gramNodeWeight 0 12 : ℤ) * pairsWide1250 velCrossLitP0N12 +
      (gramNodeWeight 0 13 : ℤ) * pairsWide1250 velCrossLitP0N13 +
      (gramNodeWeight 0 14 : ℤ) * pairsWide1250 velCrossLitP0N14 +
      (gramNodeWeight 0 15 : ℤ) * pairsWide1250 velCrossLitP0N15 +
      (gramNodeWeight 0 16 : ℤ) * pairsWide1250 velCrossLitP0N16 +
      (gramNodeWeight 0 17 : ℤ) * pairsWide1250 velCrossLitP0N17 +
      (gramNodeWeight 0 18 : ℤ) * pairsWide1250 velCrossLitP0N18 +
      (gramNodeWeight 0 19 : ℤ) * pairsWide1250 velCrossLitP0N19 +
      (gramNodeWeight 0 20 : ℤ) * pairsWide1250 velCrossLitP0N20 +
      (gramNodeWeight 0 21 : ℤ) * pairsWide1250 velCrossLitP0N21 +
      (gramNodeWeight 0 22 : ℤ) * pairsWide1250 velCrossLitP0N22 +
      (gramNodeWeight 0 23 : ℤ) * pairsWide1250 velCrossLitP0N23 +
      (gramNodeWeight 0 24 : ℤ) * pairsWide1250 velCrossLitP0N24 +
      (gramNodeWeight 0 25 : ℤ) * pairsWide1250 velCrossLitP0N25 +
      (gramNodeWeight 0 26 : ℤ) * pairsWide1250 velCrossLitP0N26 +
      (gramNodeWeight 0 27 : ℤ) * pairsWide1250 velCrossLitP0N27 +
      (gramNodeWeight 0 28 : ℤ) * pairsWide1250 velCrossLitP0N28 +
      (gramNodeWeight 0 29 : ℤ) * pairsWide1250 velCrossLitP0N29 +
      (gramNodeWeight 0 30 : ℤ) * pairsWide1250 velCrossLitP0N30 +
      (gramNodeWeight 0 31 : ℤ) * pairsWide1250 velCrossLitP0N31 +
      zBias 256 1250))

/-- The panel `0` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP0 :
    (velCrossPanelLitP0 : ℤ) = velCrossPanelSum velKernel 0 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP0N0, velCrossP0N1, velCrossP0N2, velCrossP0N3,
    velCrossP0N4, velCrossP0N5, velCrossP0N6, velCrossP0N7,
    velCrossP0N8, velCrossP0N9, velCrossP0N10, velCrossP0N11,
    velCrossP0N12, velCrossP0N13, velCrossP0N14, velCrossP0N15,
    velCrossP0N16, velCrossP0N17, velCrossP0N18, velCrossP0N19,
    velCrossP0N20, velCrossP0N21, velCrossP0N22, velCrossP0N23,
    velCrossP0N24, velCrossP0N25, velCrossP0N26, velCrossP0N27,
    velCrossP0N28, velCrossP0N29, velCrossP0N30, velCrossP0N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
