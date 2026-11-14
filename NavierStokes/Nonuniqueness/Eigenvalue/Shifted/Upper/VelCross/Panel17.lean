/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P17G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `17`

The flags of the `32` nodes of panel `17` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `17`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP17 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP17N0, velCrossFlagP17N1, velCrossFlagP17N2, velCrossFlagP17N3,
    velCrossFlagP17N4, velCrossFlagP17N5, velCrossFlagP17N6, velCrossFlagP17N7,
    velCrossFlagP17N8, velCrossFlagP17N9, velCrossFlagP17N10, velCrossFlagP17N11,
    velCrossFlagP17N12, velCrossFlagP17N13, velCrossFlagP17N14, velCrossFlagP17N15,
    velCrossFlagP17N16, velCrossFlagP17N17, velCrossFlagP17N18, velCrossFlagP17N19,
    velCrossFlagP17N20, velCrossFlagP17N21, velCrossFlagP17N22, velCrossFlagP17N23,
    velCrossFlagP17N24, velCrossFlagP17N25, velCrossFlagP17N26, velCrossFlagP17N27,
    velCrossFlagP17N28, velCrossFlagP17N29, velCrossFlagP17N30, velCrossFlagP17N31]

/-- The pair rows of the `32` nodes of panel `17` with the node weights, plus the bias. -/
def velCrossPanelLitP17 : ℕ := precomputed% 40000 0xd0fe7a7e67fb276b
  computed_nat% (Int.toNat (
      (gramNodeWeight 17 0 : ℤ) * pairsWide1250 velCrossLitP17N0 +
      (gramNodeWeight 17 1 : ℤ) * pairsWide1250 velCrossLitP17N1 +
      (gramNodeWeight 17 2 : ℤ) * pairsWide1250 velCrossLitP17N2 +
      (gramNodeWeight 17 3 : ℤ) * pairsWide1250 velCrossLitP17N3 +
      (gramNodeWeight 17 4 : ℤ) * pairsWide1250 velCrossLitP17N4 +
      (gramNodeWeight 17 5 : ℤ) * pairsWide1250 velCrossLitP17N5 +
      (gramNodeWeight 17 6 : ℤ) * pairsWide1250 velCrossLitP17N6 +
      (gramNodeWeight 17 7 : ℤ) * pairsWide1250 velCrossLitP17N7 +
      (gramNodeWeight 17 8 : ℤ) * pairsWide1250 velCrossLitP17N8 +
      (gramNodeWeight 17 9 : ℤ) * pairsWide1250 velCrossLitP17N9 +
      (gramNodeWeight 17 10 : ℤ) * pairsWide1250 velCrossLitP17N10 +
      (gramNodeWeight 17 11 : ℤ) * pairsWide1250 velCrossLitP17N11 +
      (gramNodeWeight 17 12 : ℤ) * pairsWide1250 velCrossLitP17N12 +
      (gramNodeWeight 17 13 : ℤ) * pairsWide1250 velCrossLitP17N13 +
      (gramNodeWeight 17 14 : ℤ) * pairsWide1250 velCrossLitP17N14 +
      (gramNodeWeight 17 15 : ℤ) * pairsWide1250 velCrossLitP17N15 +
      (gramNodeWeight 17 16 : ℤ) * pairsWide1250 velCrossLitP17N16 +
      (gramNodeWeight 17 17 : ℤ) * pairsWide1250 velCrossLitP17N17 +
      (gramNodeWeight 17 18 : ℤ) * pairsWide1250 velCrossLitP17N18 +
      (gramNodeWeight 17 19 : ℤ) * pairsWide1250 velCrossLitP17N19 +
      (gramNodeWeight 17 20 : ℤ) * pairsWide1250 velCrossLitP17N20 +
      (gramNodeWeight 17 21 : ℤ) * pairsWide1250 velCrossLitP17N21 +
      (gramNodeWeight 17 22 : ℤ) * pairsWide1250 velCrossLitP17N22 +
      (gramNodeWeight 17 23 : ℤ) * pairsWide1250 velCrossLitP17N23 +
      (gramNodeWeight 17 24 : ℤ) * pairsWide1250 velCrossLitP17N24 +
      (gramNodeWeight 17 25 : ℤ) * pairsWide1250 velCrossLitP17N25 +
      (gramNodeWeight 17 26 : ℤ) * pairsWide1250 velCrossLitP17N26 +
      (gramNodeWeight 17 27 : ℤ) * pairsWide1250 velCrossLitP17N27 +
      (gramNodeWeight 17 28 : ℤ) * pairsWide1250 velCrossLitP17N28 +
      (gramNodeWeight 17 29 : ℤ) * pairsWide1250 velCrossLitP17N29 +
      (gramNodeWeight 17 30 : ℤ) * pairsWide1250 velCrossLitP17N30 +
      (gramNodeWeight 17 31 : ℤ) * pairsWide1250 velCrossLitP17N31 +
      zBias 256 1250))

/-- The panel `17` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP17 :
    (velCrossPanelLitP17 : ℤ) = velCrossPanelSum velKernel 17 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP17N0, velCrossP17N1, velCrossP17N2, velCrossP17N3,
    velCrossP17N4, velCrossP17N5, velCrossP17N6, velCrossP17N7,
    velCrossP17N8, velCrossP17N9, velCrossP17N10, velCrossP17N11,
    velCrossP17N12, velCrossP17N13, velCrossP17N14, velCrossP17N15,
    velCrossP17N16, velCrossP17N17, velCrossP17N18, velCrossP17N19,
    velCrossP17N20, velCrossP17N21, velCrossP17N22, velCrossP17N23,
    velCrossP17N24, velCrossP17N25, velCrossP17N26, velCrossP17N27,
    velCrossP17N28, velCrossP17N29, velCrossP17N30, velCrossP17N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
