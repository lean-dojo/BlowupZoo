/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P15G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `15`

The flags of the `32` nodes of panel `15` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `15`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP15 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP15N0, velCrossFlagP15N1, velCrossFlagP15N2, velCrossFlagP15N3,
    velCrossFlagP15N4, velCrossFlagP15N5, velCrossFlagP15N6, velCrossFlagP15N7,
    velCrossFlagP15N8, velCrossFlagP15N9, velCrossFlagP15N10, velCrossFlagP15N11,
    velCrossFlagP15N12, velCrossFlagP15N13, velCrossFlagP15N14, velCrossFlagP15N15,
    velCrossFlagP15N16, velCrossFlagP15N17, velCrossFlagP15N18, velCrossFlagP15N19,
    velCrossFlagP15N20, velCrossFlagP15N21, velCrossFlagP15N22, velCrossFlagP15N23,
    velCrossFlagP15N24, velCrossFlagP15N25, velCrossFlagP15N26, velCrossFlagP15N27,
    velCrossFlagP15N28, velCrossFlagP15N29, velCrossFlagP15N30, velCrossFlagP15N31]

/-- The pair rows of the `32` nodes of panel `15` with the node weights, plus the bias. -/
def velCrossPanelLitP15 : ℕ := precomputed% 40000 0xcf4e3fd0d9a2c557
  computed_nat% (Int.toNat (
      (gramNodeWeight 15 0 : ℤ) * pairsWide1250 velCrossLitP15N0 +
      (gramNodeWeight 15 1 : ℤ) * pairsWide1250 velCrossLitP15N1 +
      (gramNodeWeight 15 2 : ℤ) * pairsWide1250 velCrossLitP15N2 +
      (gramNodeWeight 15 3 : ℤ) * pairsWide1250 velCrossLitP15N3 +
      (gramNodeWeight 15 4 : ℤ) * pairsWide1250 velCrossLitP15N4 +
      (gramNodeWeight 15 5 : ℤ) * pairsWide1250 velCrossLitP15N5 +
      (gramNodeWeight 15 6 : ℤ) * pairsWide1250 velCrossLitP15N6 +
      (gramNodeWeight 15 7 : ℤ) * pairsWide1250 velCrossLitP15N7 +
      (gramNodeWeight 15 8 : ℤ) * pairsWide1250 velCrossLitP15N8 +
      (gramNodeWeight 15 9 : ℤ) * pairsWide1250 velCrossLitP15N9 +
      (gramNodeWeight 15 10 : ℤ) * pairsWide1250 velCrossLitP15N10 +
      (gramNodeWeight 15 11 : ℤ) * pairsWide1250 velCrossLitP15N11 +
      (gramNodeWeight 15 12 : ℤ) * pairsWide1250 velCrossLitP15N12 +
      (gramNodeWeight 15 13 : ℤ) * pairsWide1250 velCrossLitP15N13 +
      (gramNodeWeight 15 14 : ℤ) * pairsWide1250 velCrossLitP15N14 +
      (gramNodeWeight 15 15 : ℤ) * pairsWide1250 velCrossLitP15N15 +
      (gramNodeWeight 15 16 : ℤ) * pairsWide1250 velCrossLitP15N16 +
      (gramNodeWeight 15 17 : ℤ) * pairsWide1250 velCrossLitP15N17 +
      (gramNodeWeight 15 18 : ℤ) * pairsWide1250 velCrossLitP15N18 +
      (gramNodeWeight 15 19 : ℤ) * pairsWide1250 velCrossLitP15N19 +
      (gramNodeWeight 15 20 : ℤ) * pairsWide1250 velCrossLitP15N20 +
      (gramNodeWeight 15 21 : ℤ) * pairsWide1250 velCrossLitP15N21 +
      (gramNodeWeight 15 22 : ℤ) * pairsWide1250 velCrossLitP15N22 +
      (gramNodeWeight 15 23 : ℤ) * pairsWide1250 velCrossLitP15N23 +
      (gramNodeWeight 15 24 : ℤ) * pairsWide1250 velCrossLitP15N24 +
      (gramNodeWeight 15 25 : ℤ) * pairsWide1250 velCrossLitP15N25 +
      (gramNodeWeight 15 26 : ℤ) * pairsWide1250 velCrossLitP15N26 +
      (gramNodeWeight 15 27 : ℤ) * pairsWide1250 velCrossLitP15N27 +
      (gramNodeWeight 15 28 : ℤ) * pairsWide1250 velCrossLitP15N28 +
      (gramNodeWeight 15 29 : ℤ) * pairsWide1250 velCrossLitP15N29 +
      (gramNodeWeight 15 30 : ℤ) * pairsWide1250 velCrossLitP15N30 +
      (gramNodeWeight 15 31 : ℤ) * pairsWide1250 velCrossLitP15N31 +
      zBias 256 1250))

/-- The panel `15` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP15 :
    (velCrossPanelLitP15 : ℤ) = velCrossPanelSum velKernel 15 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP15N0, velCrossP15N1, velCrossP15N2, velCrossP15N3,
    velCrossP15N4, velCrossP15N5, velCrossP15N6, velCrossP15N7,
    velCrossP15N8, velCrossP15N9, velCrossP15N10, velCrossP15N11,
    velCrossP15N12, velCrossP15N13, velCrossP15N14, velCrossP15N15,
    velCrossP15N16, velCrossP15N17, velCrossP15N18, velCrossP15N19,
    velCrossP15N20, velCrossP15N21, velCrossP15N22, velCrossP15N23,
    velCrossP15N24, velCrossP15N25, velCrossP15N26, velCrossP15N27,
    velCrossP15N28, velCrossP15N29, velCrossP15N30, velCrossP15N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
