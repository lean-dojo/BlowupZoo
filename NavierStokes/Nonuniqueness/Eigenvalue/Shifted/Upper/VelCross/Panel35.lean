/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P35G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `35`

The flags of the `32` nodes of panel `35` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `35`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP35 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP35N0, velCrossFlagP35N1, velCrossFlagP35N2, velCrossFlagP35N3,
    velCrossFlagP35N4, velCrossFlagP35N5, velCrossFlagP35N6, velCrossFlagP35N7,
    velCrossFlagP35N8, velCrossFlagP35N9, velCrossFlagP35N10, velCrossFlagP35N11,
    velCrossFlagP35N12, velCrossFlagP35N13, velCrossFlagP35N14, velCrossFlagP35N15,
    velCrossFlagP35N16, velCrossFlagP35N17, velCrossFlagP35N18, velCrossFlagP35N19,
    velCrossFlagP35N20, velCrossFlagP35N21, velCrossFlagP35N22, velCrossFlagP35N23,
    velCrossFlagP35N24, velCrossFlagP35N25, velCrossFlagP35N26, velCrossFlagP35N27,
    velCrossFlagP35N28, velCrossFlagP35N29, velCrossFlagP35N30, velCrossFlagP35N31]

/-- The pair rows of the `32` nodes of panel `35` with the node weights, plus the bias. -/
def velCrossPanelLitP35 : ℕ := precomputed% 40000 0xe003d147f2b16ab0
  computed_nat% (Int.toNat (
      (gramNodeWeight 35 0 : ℤ) * pairsWide1250 velCrossLitP35N0 +
      (gramNodeWeight 35 1 : ℤ) * pairsWide1250 velCrossLitP35N1 +
      (gramNodeWeight 35 2 : ℤ) * pairsWide1250 velCrossLitP35N2 +
      (gramNodeWeight 35 3 : ℤ) * pairsWide1250 velCrossLitP35N3 +
      (gramNodeWeight 35 4 : ℤ) * pairsWide1250 velCrossLitP35N4 +
      (gramNodeWeight 35 5 : ℤ) * pairsWide1250 velCrossLitP35N5 +
      (gramNodeWeight 35 6 : ℤ) * pairsWide1250 velCrossLitP35N6 +
      (gramNodeWeight 35 7 : ℤ) * pairsWide1250 velCrossLitP35N7 +
      (gramNodeWeight 35 8 : ℤ) * pairsWide1250 velCrossLitP35N8 +
      (gramNodeWeight 35 9 : ℤ) * pairsWide1250 velCrossLitP35N9 +
      (gramNodeWeight 35 10 : ℤ) * pairsWide1250 velCrossLitP35N10 +
      (gramNodeWeight 35 11 : ℤ) * pairsWide1250 velCrossLitP35N11 +
      (gramNodeWeight 35 12 : ℤ) * pairsWide1250 velCrossLitP35N12 +
      (gramNodeWeight 35 13 : ℤ) * pairsWide1250 velCrossLitP35N13 +
      (gramNodeWeight 35 14 : ℤ) * pairsWide1250 velCrossLitP35N14 +
      (gramNodeWeight 35 15 : ℤ) * pairsWide1250 velCrossLitP35N15 +
      (gramNodeWeight 35 16 : ℤ) * pairsWide1250 velCrossLitP35N16 +
      (gramNodeWeight 35 17 : ℤ) * pairsWide1250 velCrossLitP35N17 +
      (gramNodeWeight 35 18 : ℤ) * pairsWide1250 velCrossLitP35N18 +
      (gramNodeWeight 35 19 : ℤ) * pairsWide1250 velCrossLitP35N19 +
      (gramNodeWeight 35 20 : ℤ) * pairsWide1250 velCrossLitP35N20 +
      (gramNodeWeight 35 21 : ℤ) * pairsWide1250 velCrossLitP35N21 +
      (gramNodeWeight 35 22 : ℤ) * pairsWide1250 velCrossLitP35N22 +
      (gramNodeWeight 35 23 : ℤ) * pairsWide1250 velCrossLitP35N23 +
      (gramNodeWeight 35 24 : ℤ) * pairsWide1250 velCrossLitP35N24 +
      (gramNodeWeight 35 25 : ℤ) * pairsWide1250 velCrossLitP35N25 +
      (gramNodeWeight 35 26 : ℤ) * pairsWide1250 velCrossLitP35N26 +
      (gramNodeWeight 35 27 : ℤ) * pairsWide1250 velCrossLitP35N27 +
      (gramNodeWeight 35 28 : ℤ) * pairsWide1250 velCrossLitP35N28 +
      (gramNodeWeight 35 29 : ℤ) * pairsWide1250 velCrossLitP35N29 +
      (gramNodeWeight 35 30 : ℤ) * pairsWide1250 velCrossLitP35N30 +
      (gramNodeWeight 35 31 : ℤ) * pairsWide1250 velCrossLitP35N31 +
      zBias 256 1250))

/-- The panel `35` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP35 :
    (velCrossPanelLitP35 : ℤ) = velCrossPanelSum velKernel 35 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP35N0, velCrossP35N1, velCrossP35N2, velCrossP35N3,
    velCrossP35N4, velCrossP35N5, velCrossP35N6, velCrossP35N7,
    velCrossP35N8, velCrossP35N9, velCrossP35N10, velCrossP35N11,
    velCrossP35N12, velCrossP35N13, velCrossP35N14, velCrossP35N15,
    velCrossP35N16, velCrossP35N17, velCrossP35N18, velCrossP35N19,
    velCrossP35N20, velCrossP35N21, velCrossP35N22, velCrossP35N23,
    velCrossP35N24, velCrossP35N25, velCrossP35N26, velCrossP35N27,
    velCrossP35N28, velCrossP35N29, velCrossP35N30, velCrossP35N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
