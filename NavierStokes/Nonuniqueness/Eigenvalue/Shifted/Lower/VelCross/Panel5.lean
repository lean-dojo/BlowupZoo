/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P5G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `5`

The flags of the `32` nodes of panel `5` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `5`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP5 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP5N0, velCrossFlagP5N1, velCrossFlagP5N2, velCrossFlagP5N3,
    velCrossFlagP5N4, velCrossFlagP5N5, velCrossFlagP5N6, velCrossFlagP5N7,
    velCrossFlagP5N8, velCrossFlagP5N9, velCrossFlagP5N10, velCrossFlagP5N11,
    velCrossFlagP5N12, velCrossFlagP5N13, velCrossFlagP5N14, velCrossFlagP5N15,
    velCrossFlagP5N16, velCrossFlagP5N17, velCrossFlagP5N18, velCrossFlagP5N19,
    velCrossFlagP5N20, velCrossFlagP5N21, velCrossFlagP5N22, velCrossFlagP5N23,
    velCrossFlagP5N24, velCrossFlagP5N25, velCrossFlagP5N26, velCrossFlagP5N27,
    velCrossFlagP5N28, velCrossFlagP5N29, velCrossFlagP5N30, velCrossFlagP5N31]

/-- The pair rows of the `32` nodes of panel `5` with the node weights, plus the bias. -/
def velCrossPanelLitP5 : ℕ := precomputed% 40000 0xc160fc931ef03e97
  computed_nat% (Int.toNat (
      (gramNodeWeight 5 0 : ℤ) * pairsWide1250 velCrossLitP5N0 +
      (gramNodeWeight 5 1 : ℤ) * pairsWide1250 velCrossLitP5N1 +
      (gramNodeWeight 5 2 : ℤ) * pairsWide1250 velCrossLitP5N2 +
      (gramNodeWeight 5 3 : ℤ) * pairsWide1250 velCrossLitP5N3 +
      (gramNodeWeight 5 4 : ℤ) * pairsWide1250 velCrossLitP5N4 +
      (gramNodeWeight 5 5 : ℤ) * pairsWide1250 velCrossLitP5N5 +
      (gramNodeWeight 5 6 : ℤ) * pairsWide1250 velCrossLitP5N6 +
      (gramNodeWeight 5 7 : ℤ) * pairsWide1250 velCrossLitP5N7 +
      (gramNodeWeight 5 8 : ℤ) * pairsWide1250 velCrossLitP5N8 +
      (gramNodeWeight 5 9 : ℤ) * pairsWide1250 velCrossLitP5N9 +
      (gramNodeWeight 5 10 : ℤ) * pairsWide1250 velCrossLitP5N10 +
      (gramNodeWeight 5 11 : ℤ) * pairsWide1250 velCrossLitP5N11 +
      (gramNodeWeight 5 12 : ℤ) * pairsWide1250 velCrossLitP5N12 +
      (gramNodeWeight 5 13 : ℤ) * pairsWide1250 velCrossLitP5N13 +
      (gramNodeWeight 5 14 : ℤ) * pairsWide1250 velCrossLitP5N14 +
      (gramNodeWeight 5 15 : ℤ) * pairsWide1250 velCrossLitP5N15 +
      (gramNodeWeight 5 16 : ℤ) * pairsWide1250 velCrossLitP5N16 +
      (gramNodeWeight 5 17 : ℤ) * pairsWide1250 velCrossLitP5N17 +
      (gramNodeWeight 5 18 : ℤ) * pairsWide1250 velCrossLitP5N18 +
      (gramNodeWeight 5 19 : ℤ) * pairsWide1250 velCrossLitP5N19 +
      (gramNodeWeight 5 20 : ℤ) * pairsWide1250 velCrossLitP5N20 +
      (gramNodeWeight 5 21 : ℤ) * pairsWide1250 velCrossLitP5N21 +
      (gramNodeWeight 5 22 : ℤ) * pairsWide1250 velCrossLitP5N22 +
      (gramNodeWeight 5 23 : ℤ) * pairsWide1250 velCrossLitP5N23 +
      (gramNodeWeight 5 24 : ℤ) * pairsWide1250 velCrossLitP5N24 +
      (gramNodeWeight 5 25 : ℤ) * pairsWide1250 velCrossLitP5N25 +
      (gramNodeWeight 5 26 : ℤ) * pairsWide1250 velCrossLitP5N26 +
      (gramNodeWeight 5 27 : ℤ) * pairsWide1250 velCrossLitP5N27 +
      (gramNodeWeight 5 28 : ℤ) * pairsWide1250 velCrossLitP5N28 +
      (gramNodeWeight 5 29 : ℤ) * pairsWide1250 velCrossLitP5N29 +
      (gramNodeWeight 5 30 : ℤ) * pairsWide1250 velCrossLitP5N30 +
      (gramNodeWeight 5 31 : ℤ) * pairsWide1250 velCrossLitP5N31 +
      zBias 256 1250))

/-- The panel `5` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP5 :
    (velCrossPanelLitP5 : ℤ) = velCrossPanelSum velKernel 5 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP5N0, velCrossP5N1, velCrossP5N2, velCrossP5N3,
    velCrossP5N4, velCrossP5N5, velCrossP5N6, velCrossP5N7,
    velCrossP5N8, velCrossP5N9, velCrossP5N10, velCrossP5N11,
    velCrossP5N12, velCrossP5N13, velCrossP5N14, velCrossP5N15,
    velCrossP5N16, velCrossP5N17, velCrossP5N18, velCrossP5N19,
    velCrossP5N20, velCrossP5N21, velCrossP5N22, velCrossP5N23,
    velCrossP5N24, velCrossP5N25, velCrossP5N26, velCrossP5N27,
    velCrossP5N28, velCrossP5N29, velCrossP5N30, velCrossP5N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
