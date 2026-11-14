/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P24G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `24`

The flags of the `32` nodes of panel `24` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `24`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP24 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP24N0, velCrossFlagP24N1, velCrossFlagP24N2, velCrossFlagP24N3,
    velCrossFlagP24N4, velCrossFlagP24N5, velCrossFlagP24N6, velCrossFlagP24N7,
    velCrossFlagP24N8, velCrossFlagP24N9, velCrossFlagP24N10, velCrossFlagP24N11,
    velCrossFlagP24N12, velCrossFlagP24N13, velCrossFlagP24N14, velCrossFlagP24N15,
    velCrossFlagP24N16, velCrossFlagP24N17, velCrossFlagP24N18, velCrossFlagP24N19,
    velCrossFlagP24N20, velCrossFlagP24N21, velCrossFlagP24N22, velCrossFlagP24N23,
    velCrossFlagP24N24, velCrossFlagP24N25, velCrossFlagP24N26, velCrossFlagP24N27,
    velCrossFlagP24N28, velCrossFlagP24N29, velCrossFlagP24N30, velCrossFlagP24N31]

/-- The pair rows of the `32` nodes of panel `24` with the node weights, plus the bias. -/
def velCrossPanelLitP24 : ℕ := precomputed% 40000 0x861060e05116dfd1
  computed_nat% (Int.toNat (
      (gramNodeWeight 24 0 : ℤ) * pairsWide1250 velCrossLitP24N0 +
      (gramNodeWeight 24 1 : ℤ) * pairsWide1250 velCrossLitP24N1 +
      (gramNodeWeight 24 2 : ℤ) * pairsWide1250 velCrossLitP24N2 +
      (gramNodeWeight 24 3 : ℤ) * pairsWide1250 velCrossLitP24N3 +
      (gramNodeWeight 24 4 : ℤ) * pairsWide1250 velCrossLitP24N4 +
      (gramNodeWeight 24 5 : ℤ) * pairsWide1250 velCrossLitP24N5 +
      (gramNodeWeight 24 6 : ℤ) * pairsWide1250 velCrossLitP24N6 +
      (gramNodeWeight 24 7 : ℤ) * pairsWide1250 velCrossLitP24N7 +
      (gramNodeWeight 24 8 : ℤ) * pairsWide1250 velCrossLitP24N8 +
      (gramNodeWeight 24 9 : ℤ) * pairsWide1250 velCrossLitP24N9 +
      (gramNodeWeight 24 10 : ℤ) * pairsWide1250 velCrossLitP24N10 +
      (gramNodeWeight 24 11 : ℤ) * pairsWide1250 velCrossLitP24N11 +
      (gramNodeWeight 24 12 : ℤ) * pairsWide1250 velCrossLitP24N12 +
      (gramNodeWeight 24 13 : ℤ) * pairsWide1250 velCrossLitP24N13 +
      (gramNodeWeight 24 14 : ℤ) * pairsWide1250 velCrossLitP24N14 +
      (gramNodeWeight 24 15 : ℤ) * pairsWide1250 velCrossLitP24N15 +
      (gramNodeWeight 24 16 : ℤ) * pairsWide1250 velCrossLitP24N16 +
      (gramNodeWeight 24 17 : ℤ) * pairsWide1250 velCrossLitP24N17 +
      (gramNodeWeight 24 18 : ℤ) * pairsWide1250 velCrossLitP24N18 +
      (gramNodeWeight 24 19 : ℤ) * pairsWide1250 velCrossLitP24N19 +
      (gramNodeWeight 24 20 : ℤ) * pairsWide1250 velCrossLitP24N20 +
      (gramNodeWeight 24 21 : ℤ) * pairsWide1250 velCrossLitP24N21 +
      (gramNodeWeight 24 22 : ℤ) * pairsWide1250 velCrossLitP24N22 +
      (gramNodeWeight 24 23 : ℤ) * pairsWide1250 velCrossLitP24N23 +
      (gramNodeWeight 24 24 : ℤ) * pairsWide1250 velCrossLitP24N24 +
      (gramNodeWeight 24 25 : ℤ) * pairsWide1250 velCrossLitP24N25 +
      (gramNodeWeight 24 26 : ℤ) * pairsWide1250 velCrossLitP24N26 +
      (gramNodeWeight 24 27 : ℤ) * pairsWide1250 velCrossLitP24N27 +
      (gramNodeWeight 24 28 : ℤ) * pairsWide1250 velCrossLitP24N28 +
      (gramNodeWeight 24 29 : ℤ) * pairsWide1250 velCrossLitP24N29 +
      (gramNodeWeight 24 30 : ℤ) * pairsWide1250 velCrossLitP24N30 +
      (gramNodeWeight 24 31 : ℤ) * pairsWide1250 velCrossLitP24N31 +
      zBias 256 1250))

/-- The panel `24` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP24 :
    (velCrossPanelLitP24 : ℤ) = velCrossPanelSum velKernel 24 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP24N0, velCrossP24N1, velCrossP24N2, velCrossP24N3,
    velCrossP24N4, velCrossP24N5, velCrossP24N6, velCrossP24N7,
    velCrossP24N8, velCrossP24N9, velCrossP24N10, velCrossP24N11,
    velCrossP24N12, velCrossP24N13, velCrossP24N14, velCrossP24N15,
    velCrossP24N16, velCrossP24N17, velCrossP24N18, velCrossP24N19,
    velCrossP24N20, velCrossP24N21, velCrossP24N22, velCrossP24N23,
    velCrossP24N24, velCrossP24N25, velCrossP24N26, velCrossP24N27,
    velCrossP24N28, velCrossP24N29, velCrossP24N30, velCrossP24N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
