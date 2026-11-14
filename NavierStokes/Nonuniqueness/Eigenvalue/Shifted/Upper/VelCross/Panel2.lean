/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P2G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `2`

The flags of the `32` nodes of panel `2` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `2`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP2 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP2N0, velCrossFlagP2N1, velCrossFlagP2N2, velCrossFlagP2N3,
    velCrossFlagP2N4, velCrossFlagP2N5, velCrossFlagP2N6, velCrossFlagP2N7,
    velCrossFlagP2N8, velCrossFlagP2N9, velCrossFlagP2N10, velCrossFlagP2N11,
    velCrossFlagP2N12, velCrossFlagP2N13, velCrossFlagP2N14, velCrossFlagP2N15,
    velCrossFlagP2N16, velCrossFlagP2N17, velCrossFlagP2N18, velCrossFlagP2N19,
    velCrossFlagP2N20, velCrossFlagP2N21, velCrossFlagP2N22, velCrossFlagP2N23,
    velCrossFlagP2N24, velCrossFlagP2N25, velCrossFlagP2N26, velCrossFlagP2N27,
    velCrossFlagP2N28, velCrossFlagP2N29, velCrossFlagP2N30, velCrossFlagP2N31]

/-- The pair rows of the `32` nodes of panel `2` with the node weights, plus the bias. -/
def velCrossPanelLitP2 : ℕ := precomputed% 40000 0x0493db7077e916be
  computed_nat% (Int.toNat (
      (gramNodeWeight 2 0 : ℤ) * pairsWide1250 velCrossLitP2N0 +
      (gramNodeWeight 2 1 : ℤ) * pairsWide1250 velCrossLitP2N1 +
      (gramNodeWeight 2 2 : ℤ) * pairsWide1250 velCrossLitP2N2 +
      (gramNodeWeight 2 3 : ℤ) * pairsWide1250 velCrossLitP2N3 +
      (gramNodeWeight 2 4 : ℤ) * pairsWide1250 velCrossLitP2N4 +
      (gramNodeWeight 2 5 : ℤ) * pairsWide1250 velCrossLitP2N5 +
      (gramNodeWeight 2 6 : ℤ) * pairsWide1250 velCrossLitP2N6 +
      (gramNodeWeight 2 7 : ℤ) * pairsWide1250 velCrossLitP2N7 +
      (gramNodeWeight 2 8 : ℤ) * pairsWide1250 velCrossLitP2N8 +
      (gramNodeWeight 2 9 : ℤ) * pairsWide1250 velCrossLitP2N9 +
      (gramNodeWeight 2 10 : ℤ) * pairsWide1250 velCrossLitP2N10 +
      (gramNodeWeight 2 11 : ℤ) * pairsWide1250 velCrossLitP2N11 +
      (gramNodeWeight 2 12 : ℤ) * pairsWide1250 velCrossLitP2N12 +
      (gramNodeWeight 2 13 : ℤ) * pairsWide1250 velCrossLitP2N13 +
      (gramNodeWeight 2 14 : ℤ) * pairsWide1250 velCrossLitP2N14 +
      (gramNodeWeight 2 15 : ℤ) * pairsWide1250 velCrossLitP2N15 +
      (gramNodeWeight 2 16 : ℤ) * pairsWide1250 velCrossLitP2N16 +
      (gramNodeWeight 2 17 : ℤ) * pairsWide1250 velCrossLitP2N17 +
      (gramNodeWeight 2 18 : ℤ) * pairsWide1250 velCrossLitP2N18 +
      (gramNodeWeight 2 19 : ℤ) * pairsWide1250 velCrossLitP2N19 +
      (gramNodeWeight 2 20 : ℤ) * pairsWide1250 velCrossLitP2N20 +
      (gramNodeWeight 2 21 : ℤ) * pairsWide1250 velCrossLitP2N21 +
      (gramNodeWeight 2 22 : ℤ) * pairsWide1250 velCrossLitP2N22 +
      (gramNodeWeight 2 23 : ℤ) * pairsWide1250 velCrossLitP2N23 +
      (gramNodeWeight 2 24 : ℤ) * pairsWide1250 velCrossLitP2N24 +
      (gramNodeWeight 2 25 : ℤ) * pairsWide1250 velCrossLitP2N25 +
      (gramNodeWeight 2 26 : ℤ) * pairsWide1250 velCrossLitP2N26 +
      (gramNodeWeight 2 27 : ℤ) * pairsWide1250 velCrossLitP2N27 +
      (gramNodeWeight 2 28 : ℤ) * pairsWide1250 velCrossLitP2N28 +
      (gramNodeWeight 2 29 : ℤ) * pairsWide1250 velCrossLitP2N29 +
      (gramNodeWeight 2 30 : ℤ) * pairsWide1250 velCrossLitP2N30 +
      (gramNodeWeight 2 31 : ℤ) * pairsWide1250 velCrossLitP2N31 +
      zBias 256 1250))

/-- The panel `2` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP2 :
    (velCrossPanelLitP2 : ℤ) = velCrossPanelSum velKernel 2 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP2N0, velCrossP2N1, velCrossP2N2, velCrossP2N3,
    velCrossP2N4, velCrossP2N5, velCrossP2N6, velCrossP2N7,
    velCrossP2N8, velCrossP2N9, velCrossP2N10, velCrossP2N11,
    velCrossP2N12, velCrossP2N13, velCrossP2N14, velCrossP2N15,
    velCrossP2N16, velCrossP2N17, velCrossP2N18, velCrossP2N19,
    velCrossP2N20, velCrossP2N21, velCrossP2N22, velCrossP2N23,
    velCrossP2N24, velCrossP2N25, velCrossP2N26, velCrossP2N27,
    velCrossP2N28, velCrossP2N29, velCrossP2N30, velCrossP2N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
