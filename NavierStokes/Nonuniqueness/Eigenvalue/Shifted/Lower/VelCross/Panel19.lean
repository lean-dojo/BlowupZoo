/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P19G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `19`

The flags of the `32` nodes of panel `19` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `19`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP19 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP19N0, velCrossFlagP19N1, velCrossFlagP19N2, velCrossFlagP19N3,
    velCrossFlagP19N4, velCrossFlagP19N5, velCrossFlagP19N6, velCrossFlagP19N7,
    velCrossFlagP19N8, velCrossFlagP19N9, velCrossFlagP19N10, velCrossFlagP19N11,
    velCrossFlagP19N12, velCrossFlagP19N13, velCrossFlagP19N14, velCrossFlagP19N15,
    velCrossFlagP19N16, velCrossFlagP19N17, velCrossFlagP19N18, velCrossFlagP19N19,
    velCrossFlagP19N20, velCrossFlagP19N21, velCrossFlagP19N22, velCrossFlagP19N23,
    velCrossFlagP19N24, velCrossFlagP19N25, velCrossFlagP19N26, velCrossFlagP19N27,
    velCrossFlagP19N28, velCrossFlagP19N29, velCrossFlagP19N30, velCrossFlagP19N31]

/-- The pair rows of the `32` nodes of panel `19` with the node weights, plus the bias. -/
def velCrossPanelLitP19 : ℕ := precomputed% 40000 0xa5ec6b1145b7c06d
  computed_nat% (Int.toNat (
      (gramNodeWeight 19 0 : ℤ) * pairsWide1250 velCrossLitP19N0 +
      (gramNodeWeight 19 1 : ℤ) * pairsWide1250 velCrossLitP19N1 +
      (gramNodeWeight 19 2 : ℤ) * pairsWide1250 velCrossLitP19N2 +
      (gramNodeWeight 19 3 : ℤ) * pairsWide1250 velCrossLitP19N3 +
      (gramNodeWeight 19 4 : ℤ) * pairsWide1250 velCrossLitP19N4 +
      (gramNodeWeight 19 5 : ℤ) * pairsWide1250 velCrossLitP19N5 +
      (gramNodeWeight 19 6 : ℤ) * pairsWide1250 velCrossLitP19N6 +
      (gramNodeWeight 19 7 : ℤ) * pairsWide1250 velCrossLitP19N7 +
      (gramNodeWeight 19 8 : ℤ) * pairsWide1250 velCrossLitP19N8 +
      (gramNodeWeight 19 9 : ℤ) * pairsWide1250 velCrossLitP19N9 +
      (gramNodeWeight 19 10 : ℤ) * pairsWide1250 velCrossLitP19N10 +
      (gramNodeWeight 19 11 : ℤ) * pairsWide1250 velCrossLitP19N11 +
      (gramNodeWeight 19 12 : ℤ) * pairsWide1250 velCrossLitP19N12 +
      (gramNodeWeight 19 13 : ℤ) * pairsWide1250 velCrossLitP19N13 +
      (gramNodeWeight 19 14 : ℤ) * pairsWide1250 velCrossLitP19N14 +
      (gramNodeWeight 19 15 : ℤ) * pairsWide1250 velCrossLitP19N15 +
      (gramNodeWeight 19 16 : ℤ) * pairsWide1250 velCrossLitP19N16 +
      (gramNodeWeight 19 17 : ℤ) * pairsWide1250 velCrossLitP19N17 +
      (gramNodeWeight 19 18 : ℤ) * pairsWide1250 velCrossLitP19N18 +
      (gramNodeWeight 19 19 : ℤ) * pairsWide1250 velCrossLitP19N19 +
      (gramNodeWeight 19 20 : ℤ) * pairsWide1250 velCrossLitP19N20 +
      (gramNodeWeight 19 21 : ℤ) * pairsWide1250 velCrossLitP19N21 +
      (gramNodeWeight 19 22 : ℤ) * pairsWide1250 velCrossLitP19N22 +
      (gramNodeWeight 19 23 : ℤ) * pairsWide1250 velCrossLitP19N23 +
      (gramNodeWeight 19 24 : ℤ) * pairsWide1250 velCrossLitP19N24 +
      (gramNodeWeight 19 25 : ℤ) * pairsWide1250 velCrossLitP19N25 +
      (gramNodeWeight 19 26 : ℤ) * pairsWide1250 velCrossLitP19N26 +
      (gramNodeWeight 19 27 : ℤ) * pairsWide1250 velCrossLitP19N27 +
      (gramNodeWeight 19 28 : ℤ) * pairsWide1250 velCrossLitP19N28 +
      (gramNodeWeight 19 29 : ℤ) * pairsWide1250 velCrossLitP19N29 +
      (gramNodeWeight 19 30 : ℤ) * pairsWide1250 velCrossLitP19N30 +
      (gramNodeWeight 19 31 : ℤ) * pairsWide1250 velCrossLitP19N31 +
      zBias 256 1250))

/-- The panel `19` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP19 :
    (velCrossPanelLitP19 : ℤ) = velCrossPanelSum velKernel 19 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP19N0, velCrossP19N1, velCrossP19N2, velCrossP19N3,
    velCrossP19N4, velCrossP19N5, velCrossP19N6, velCrossP19N7,
    velCrossP19N8, velCrossP19N9, velCrossP19N10, velCrossP19N11,
    velCrossP19N12, velCrossP19N13, velCrossP19N14, velCrossP19N15,
    velCrossP19N16, velCrossP19N17, velCrossP19N18, velCrossP19N19,
    velCrossP19N20, velCrossP19N21, velCrossP19N22, velCrossP19N23,
    velCrossP19N24, velCrossP19N25, velCrossP19N26, velCrossP19N27,
    velCrossP19N28, velCrossP19N29, velCrossP19N30, velCrossP19N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
