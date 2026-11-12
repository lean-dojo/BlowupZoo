/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P1G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `1`

The flags of the `32` nodes of panel `1` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `1`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP1 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP1N0, velCrossFlagP1N1, velCrossFlagP1N2, velCrossFlagP1N3,
    velCrossFlagP1N4, velCrossFlagP1N5, velCrossFlagP1N6, velCrossFlagP1N7,
    velCrossFlagP1N8, velCrossFlagP1N9, velCrossFlagP1N10, velCrossFlagP1N11,
    velCrossFlagP1N12, velCrossFlagP1N13, velCrossFlagP1N14, velCrossFlagP1N15,
    velCrossFlagP1N16, velCrossFlagP1N17, velCrossFlagP1N18, velCrossFlagP1N19,
    velCrossFlagP1N20, velCrossFlagP1N21, velCrossFlagP1N22, velCrossFlagP1N23,
    velCrossFlagP1N24, velCrossFlagP1N25, velCrossFlagP1N26, velCrossFlagP1N27,
    velCrossFlagP1N28, velCrossFlagP1N29, velCrossFlagP1N30, velCrossFlagP1N31]

/-- The pair rows of the `32` nodes of panel `1` with the node weights, plus the bias. -/
def velCrossPanelLitP1 : ℕ := precomputed% 40000 0xc49423176b375d8a
  computed_nat% (Int.toNat (
      (gramNodeWeight 1 0 : ℤ) * pairsWide1250 velCrossLitP1N0 +
      (gramNodeWeight 1 1 : ℤ) * pairsWide1250 velCrossLitP1N1 +
      (gramNodeWeight 1 2 : ℤ) * pairsWide1250 velCrossLitP1N2 +
      (gramNodeWeight 1 3 : ℤ) * pairsWide1250 velCrossLitP1N3 +
      (gramNodeWeight 1 4 : ℤ) * pairsWide1250 velCrossLitP1N4 +
      (gramNodeWeight 1 5 : ℤ) * pairsWide1250 velCrossLitP1N5 +
      (gramNodeWeight 1 6 : ℤ) * pairsWide1250 velCrossLitP1N6 +
      (gramNodeWeight 1 7 : ℤ) * pairsWide1250 velCrossLitP1N7 +
      (gramNodeWeight 1 8 : ℤ) * pairsWide1250 velCrossLitP1N8 +
      (gramNodeWeight 1 9 : ℤ) * pairsWide1250 velCrossLitP1N9 +
      (gramNodeWeight 1 10 : ℤ) * pairsWide1250 velCrossLitP1N10 +
      (gramNodeWeight 1 11 : ℤ) * pairsWide1250 velCrossLitP1N11 +
      (gramNodeWeight 1 12 : ℤ) * pairsWide1250 velCrossLitP1N12 +
      (gramNodeWeight 1 13 : ℤ) * pairsWide1250 velCrossLitP1N13 +
      (gramNodeWeight 1 14 : ℤ) * pairsWide1250 velCrossLitP1N14 +
      (gramNodeWeight 1 15 : ℤ) * pairsWide1250 velCrossLitP1N15 +
      (gramNodeWeight 1 16 : ℤ) * pairsWide1250 velCrossLitP1N16 +
      (gramNodeWeight 1 17 : ℤ) * pairsWide1250 velCrossLitP1N17 +
      (gramNodeWeight 1 18 : ℤ) * pairsWide1250 velCrossLitP1N18 +
      (gramNodeWeight 1 19 : ℤ) * pairsWide1250 velCrossLitP1N19 +
      (gramNodeWeight 1 20 : ℤ) * pairsWide1250 velCrossLitP1N20 +
      (gramNodeWeight 1 21 : ℤ) * pairsWide1250 velCrossLitP1N21 +
      (gramNodeWeight 1 22 : ℤ) * pairsWide1250 velCrossLitP1N22 +
      (gramNodeWeight 1 23 : ℤ) * pairsWide1250 velCrossLitP1N23 +
      (gramNodeWeight 1 24 : ℤ) * pairsWide1250 velCrossLitP1N24 +
      (gramNodeWeight 1 25 : ℤ) * pairsWide1250 velCrossLitP1N25 +
      (gramNodeWeight 1 26 : ℤ) * pairsWide1250 velCrossLitP1N26 +
      (gramNodeWeight 1 27 : ℤ) * pairsWide1250 velCrossLitP1N27 +
      (gramNodeWeight 1 28 : ℤ) * pairsWide1250 velCrossLitP1N28 +
      (gramNodeWeight 1 29 : ℤ) * pairsWide1250 velCrossLitP1N29 +
      (gramNodeWeight 1 30 : ℤ) * pairsWide1250 velCrossLitP1N30 +
      (gramNodeWeight 1 31 : ℤ) * pairsWide1250 velCrossLitP1N31 +
      zBias 256 1250))

/-- The panel `1` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP1 :
    (velCrossPanelLitP1 : ℤ) = velCrossPanelSum velKernel 1 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP1N0, velCrossP1N1, velCrossP1N2, velCrossP1N3,
    velCrossP1N4, velCrossP1N5, velCrossP1N6, velCrossP1N7,
    velCrossP1N8, velCrossP1N9, velCrossP1N10, velCrossP1N11,
    velCrossP1N12, velCrossP1N13, velCrossP1N14, velCrossP1N15,
    velCrossP1N16, velCrossP1N17, velCrossP1N18, velCrossP1N19,
    velCrossP1N20, velCrossP1N21, velCrossP1N22, velCrossP1N23,
    velCrossP1N24, velCrossP1N25, velCrossP1N26, velCrossP1N27,
    velCrossP1N28, velCrossP1N29, velCrossP1N30, velCrossP1N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
