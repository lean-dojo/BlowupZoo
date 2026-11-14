/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P20G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `20`

The flags of the `32` nodes of panel `20` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `20`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP20 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP20N0, velCrossFlagP20N1, velCrossFlagP20N2, velCrossFlagP20N3,
    velCrossFlagP20N4, velCrossFlagP20N5, velCrossFlagP20N6, velCrossFlagP20N7,
    velCrossFlagP20N8, velCrossFlagP20N9, velCrossFlagP20N10, velCrossFlagP20N11,
    velCrossFlagP20N12, velCrossFlagP20N13, velCrossFlagP20N14, velCrossFlagP20N15,
    velCrossFlagP20N16, velCrossFlagP20N17, velCrossFlagP20N18, velCrossFlagP20N19,
    velCrossFlagP20N20, velCrossFlagP20N21, velCrossFlagP20N22, velCrossFlagP20N23,
    velCrossFlagP20N24, velCrossFlagP20N25, velCrossFlagP20N26, velCrossFlagP20N27,
    velCrossFlagP20N28, velCrossFlagP20N29, velCrossFlagP20N30, velCrossFlagP20N31]

/-- The pair rows of the `32` nodes of panel `20` with the node weights, plus the bias. -/
def velCrossPanelLitP20 : ℕ := precomputed% 40000 0x2c897ca084bcb109
  computed_nat% (Int.toNat (
      (gramNodeWeight 20 0 : ℤ) * pairsWide1250 velCrossLitP20N0 +
      (gramNodeWeight 20 1 : ℤ) * pairsWide1250 velCrossLitP20N1 +
      (gramNodeWeight 20 2 : ℤ) * pairsWide1250 velCrossLitP20N2 +
      (gramNodeWeight 20 3 : ℤ) * pairsWide1250 velCrossLitP20N3 +
      (gramNodeWeight 20 4 : ℤ) * pairsWide1250 velCrossLitP20N4 +
      (gramNodeWeight 20 5 : ℤ) * pairsWide1250 velCrossLitP20N5 +
      (gramNodeWeight 20 6 : ℤ) * pairsWide1250 velCrossLitP20N6 +
      (gramNodeWeight 20 7 : ℤ) * pairsWide1250 velCrossLitP20N7 +
      (gramNodeWeight 20 8 : ℤ) * pairsWide1250 velCrossLitP20N8 +
      (gramNodeWeight 20 9 : ℤ) * pairsWide1250 velCrossLitP20N9 +
      (gramNodeWeight 20 10 : ℤ) * pairsWide1250 velCrossLitP20N10 +
      (gramNodeWeight 20 11 : ℤ) * pairsWide1250 velCrossLitP20N11 +
      (gramNodeWeight 20 12 : ℤ) * pairsWide1250 velCrossLitP20N12 +
      (gramNodeWeight 20 13 : ℤ) * pairsWide1250 velCrossLitP20N13 +
      (gramNodeWeight 20 14 : ℤ) * pairsWide1250 velCrossLitP20N14 +
      (gramNodeWeight 20 15 : ℤ) * pairsWide1250 velCrossLitP20N15 +
      (gramNodeWeight 20 16 : ℤ) * pairsWide1250 velCrossLitP20N16 +
      (gramNodeWeight 20 17 : ℤ) * pairsWide1250 velCrossLitP20N17 +
      (gramNodeWeight 20 18 : ℤ) * pairsWide1250 velCrossLitP20N18 +
      (gramNodeWeight 20 19 : ℤ) * pairsWide1250 velCrossLitP20N19 +
      (gramNodeWeight 20 20 : ℤ) * pairsWide1250 velCrossLitP20N20 +
      (gramNodeWeight 20 21 : ℤ) * pairsWide1250 velCrossLitP20N21 +
      (gramNodeWeight 20 22 : ℤ) * pairsWide1250 velCrossLitP20N22 +
      (gramNodeWeight 20 23 : ℤ) * pairsWide1250 velCrossLitP20N23 +
      (gramNodeWeight 20 24 : ℤ) * pairsWide1250 velCrossLitP20N24 +
      (gramNodeWeight 20 25 : ℤ) * pairsWide1250 velCrossLitP20N25 +
      (gramNodeWeight 20 26 : ℤ) * pairsWide1250 velCrossLitP20N26 +
      (gramNodeWeight 20 27 : ℤ) * pairsWide1250 velCrossLitP20N27 +
      (gramNodeWeight 20 28 : ℤ) * pairsWide1250 velCrossLitP20N28 +
      (gramNodeWeight 20 29 : ℤ) * pairsWide1250 velCrossLitP20N29 +
      (gramNodeWeight 20 30 : ℤ) * pairsWide1250 velCrossLitP20N30 +
      (gramNodeWeight 20 31 : ℤ) * pairsWide1250 velCrossLitP20N31 +
      zBias 256 1250))

/-- The panel `20` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP20 :
    (velCrossPanelLitP20 : ℤ) = velCrossPanelSum velKernel 20 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP20N0, velCrossP20N1, velCrossP20N2, velCrossP20N3,
    velCrossP20N4, velCrossP20N5, velCrossP20N6, velCrossP20N7,
    velCrossP20N8, velCrossP20N9, velCrossP20N10, velCrossP20N11,
    velCrossP20N12, velCrossP20N13, velCrossP20N14, velCrossP20N15,
    velCrossP20N16, velCrossP20N17, velCrossP20N18, velCrossP20N19,
    velCrossP20N20, velCrossP20N21, velCrossP20N22, velCrossP20N23,
    velCrossP20N24, velCrossP20N25, velCrossP20N26, velCrossP20N27,
    velCrossP20N28, velCrossP20N29, velCrossP20N30, velCrossP20N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
