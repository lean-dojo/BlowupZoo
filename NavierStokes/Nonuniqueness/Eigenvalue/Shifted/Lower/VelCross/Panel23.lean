/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P23G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `23`

The flags of the `32` nodes of panel `23` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `23`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP23 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP23N0, velCrossFlagP23N1, velCrossFlagP23N2, velCrossFlagP23N3,
    velCrossFlagP23N4, velCrossFlagP23N5, velCrossFlagP23N6, velCrossFlagP23N7,
    velCrossFlagP23N8, velCrossFlagP23N9, velCrossFlagP23N10, velCrossFlagP23N11,
    velCrossFlagP23N12, velCrossFlagP23N13, velCrossFlagP23N14, velCrossFlagP23N15,
    velCrossFlagP23N16, velCrossFlagP23N17, velCrossFlagP23N18, velCrossFlagP23N19,
    velCrossFlagP23N20, velCrossFlagP23N21, velCrossFlagP23N22, velCrossFlagP23N23,
    velCrossFlagP23N24, velCrossFlagP23N25, velCrossFlagP23N26, velCrossFlagP23N27,
    velCrossFlagP23N28, velCrossFlagP23N29, velCrossFlagP23N30, velCrossFlagP23N31]

/-- The pair rows of the `32` nodes of panel `23` with the node weights, plus the bias. -/
def velCrossPanelLitP23 : ℕ := precomputed% 40000 0x5d9d6faaa2bd8036
  computed_nat% (Int.toNat (
      (gramNodeWeight 23 0 : ℤ) * pairsWide1250 velCrossLitP23N0 +
      (gramNodeWeight 23 1 : ℤ) * pairsWide1250 velCrossLitP23N1 +
      (gramNodeWeight 23 2 : ℤ) * pairsWide1250 velCrossLitP23N2 +
      (gramNodeWeight 23 3 : ℤ) * pairsWide1250 velCrossLitP23N3 +
      (gramNodeWeight 23 4 : ℤ) * pairsWide1250 velCrossLitP23N4 +
      (gramNodeWeight 23 5 : ℤ) * pairsWide1250 velCrossLitP23N5 +
      (gramNodeWeight 23 6 : ℤ) * pairsWide1250 velCrossLitP23N6 +
      (gramNodeWeight 23 7 : ℤ) * pairsWide1250 velCrossLitP23N7 +
      (gramNodeWeight 23 8 : ℤ) * pairsWide1250 velCrossLitP23N8 +
      (gramNodeWeight 23 9 : ℤ) * pairsWide1250 velCrossLitP23N9 +
      (gramNodeWeight 23 10 : ℤ) * pairsWide1250 velCrossLitP23N10 +
      (gramNodeWeight 23 11 : ℤ) * pairsWide1250 velCrossLitP23N11 +
      (gramNodeWeight 23 12 : ℤ) * pairsWide1250 velCrossLitP23N12 +
      (gramNodeWeight 23 13 : ℤ) * pairsWide1250 velCrossLitP23N13 +
      (gramNodeWeight 23 14 : ℤ) * pairsWide1250 velCrossLitP23N14 +
      (gramNodeWeight 23 15 : ℤ) * pairsWide1250 velCrossLitP23N15 +
      (gramNodeWeight 23 16 : ℤ) * pairsWide1250 velCrossLitP23N16 +
      (gramNodeWeight 23 17 : ℤ) * pairsWide1250 velCrossLitP23N17 +
      (gramNodeWeight 23 18 : ℤ) * pairsWide1250 velCrossLitP23N18 +
      (gramNodeWeight 23 19 : ℤ) * pairsWide1250 velCrossLitP23N19 +
      (gramNodeWeight 23 20 : ℤ) * pairsWide1250 velCrossLitP23N20 +
      (gramNodeWeight 23 21 : ℤ) * pairsWide1250 velCrossLitP23N21 +
      (gramNodeWeight 23 22 : ℤ) * pairsWide1250 velCrossLitP23N22 +
      (gramNodeWeight 23 23 : ℤ) * pairsWide1250 velCrossLitP23N23 +
      (gramNodeWeight 23 24 : ℤ) * pairsWide1250 velCrossLitP23N24 +
      (gramNodeWeight 23 25 : ℤ) * pairsWide1250 velCrossLitP23N25 +
      (gramNodeWeight 23 26 : ℤ) * pairsWide1250 velCrossLitP23N26 +
      (gramNodeWeight 23 27 : ℤ) * pairsWide1250 velCrossLitP23N27 +
      (gramNodeWeight 23 28 : ℤ) * pairsWide1250 velCrossLitP23N28 +
      (gramNodeWeight 23 29 : ℤ) * pairsWide1250 velCrossLitP23N29 +
      (gramNodeWeight 23 30 : ℤ) * pairsWide1250 velCrossLitP23N30 +
      (gramNodeWeight 23 31 : ℤ) * pairsWide1250 velCrossLitP23N31 +
      zBias 256 1250))

/-- The panel `23` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP23 :
    (velCrossPanelLitP23 : ℤ) = velCrossPanelSum velKernel 23 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP23N0, velCrossP23N1, velCrossP23N2, velCrossP23N3,
    velCrossP23N4, velCrossP23N5, velCrossP23N6, velCrossP23N7,
    velCrossP23N8, velCrossP23N9, velCrossP23N10, velCrossP23N11,
    velCrossP23N12, velCrossP23N13, velCrossP23N14, velCrossP23N15,
    velCrossP23N16, velCrossP23N17, velCrossP23N18, velCrossP23N19,
    velCrossP23N20, velCrossP23N21, velCrossP23N22, velCrossP23N23,
    velCrossP23N24, velCrossP23N25, velCrossP23N26, velCrossP23N27,
    velCrossP23N28, velCrossP23N29, velCrossP23N30, velCrossP23N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
