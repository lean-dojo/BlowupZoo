/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P13G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `13`

The flags of the `32` nodes of panel `13` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `13`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP13 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP13N0, velCrossFlagP13N1, velCrossFlagP13N2, velCrossFlagP13N3,
    velCrossFlagP13N4, velCrossFlagP13N5, velCrossFlagP13N6, velCrossFlagP13N7,
    velCrossFlagP13N8, velCrossFlagP13N9, velCrossFlagP13N10, velCrossFlagP13N11,
    velCrossFlagP13N12, velCrossFlagP13N13, velCrossFlagP13N14, velCrossFlagP13N15,
    velCrossFlagP13N16, velCrossFlagP13N17, velCrossFlagP13N18, velCrossFlagP13N19,
    velCrossFlagP13N20, velCrossFlagP13N21, velCrossFlagP13N22, velCrossFlagP13N23,
    velCrossFlagP13N24, velCrossFlagP13N25, velCrossFlagP13N26, velCrossFlagP13N27,
    velCrossFlagP13N28, velCrossFlagP13N29, velCrossFlagP13N30, velCrossFlagP13N31]

/-- The pair rows of the `32` nodes of panel `13` with the node weights, plus the bias. -/
def velCrossPanelLitP13 : ℕ := precomputed% 40000 0x1aef5a39c1bafdcd
  computed_nat% (Int.toNat (
      (gramNodeWeight 13 0 : ℤ) * pairsWide1250 velCrossLitP13N0 +
      (gramNodeWeight 13 1 : ℤ) * pairsWide1250 velCrossLitP13N1 +
      (gramNodeWeight 13 2 : ℤ) * pairsWide1250 velCrossLitP13N2 +
      (gramNodeWeight 13 3 : ℤ) * pairsWide1250 velCrossLitP13N3 +
      (gramNodeWeight 13 4 : ℤ) * pairsWide1250 velCrossLitP13N4 +
      (gramNodeWeight 13 5 : ℤ) * pairsWide1250 velCrossLitP13N5 +
      (gramNodeWeight 13 6 : ℤ) * pairsWide1250 velCrossLitP13N6 +
      (gramNodeWeight 13 7 : ℤ) * pairsWide1250 velCrossLitP13N7 +
      (gramNodeWeight 13 8 : ℤ) * pairsWide1250 velCrossLitP13N8 +
      (gramNodeWeight 13 9 : ℤ) * pairsWide1250 velCrossLitP13N9 +
      (gramNodeWeight 13 10 : ℤ) * pairsWide1250 velCrossLitP13N10 +
      (gramNodeWeight 13 11 : ℤ) * pairsWide1250 velCrossLitP13N11 +
      (gramNodeWeight 13 12 : ℤ) * pairsWide1250 velCrossLitP13N12 +
      (gramNodeWeight 13 13 : ℤ) * pairsWide1250 velCrossLitP13N13 +
      (gramNodeWeight 13 14 : ℤ) * pairsWide1250 velCrossLitP13N14 +
      (gramNodeWeight 13 15 : ℤ) * pairsWide1250 velCrossLitP13N15 +
      (gramNodeWeight 13 16 : ℤ) * pairsWide1250 velCrossLitP13N16 +
      (gramNodeWeight 13 17 : ℤ) * pairsWide1250 velCrossLitP13N17 +
      (gramNodeWeight 13 18 : ℤ) * pairsWide1250 velCrossLitP13N18 +
      (gramNodeWeight 13 19 : ℤ) * pairsWide1250 velCrossLitP13N19 +
      (gramNodeWeight 13 20 : ℤ) * pairsWide1250 velCrossLitP13N20 +
      (gramNodeWeight 13 21 : ℤ) * pairsWide1250 velCrossLitP13N21 +
      (gramNodeWeight 13 22 : ℤ) * pairsWide1250 velCrossLitP13N22 +
      (gramNodeWeight 13 23 : ℤ) * pairsWide1250 velCrossLitP13N23 +
      (gramNodeWeight 13 24 : ℤ) * pairsWide1250 velCrossLitP13N24 +
      (gramNodeWeight 13 25 : ℤ) * pairsWide1250 velCrossLitP13N25 +
      (gramNodeWeight 13 26 : ℤ) * pairsWide1250 velCrossLitP13N26 +
      (gramNodeWeight 13 27 : ℤ) * pairsWide1250 velCrossLitP13N27 +
      (gramNodeWeight 13 28 : ℤ) * pairsWide1250 velCrossLitP13N28 +
      (gramNodeWeight 13 29 : ℤ) * pairsWide1250 velCrossLitP13N29 +
      (gramNodeWeight 13 30 : ℤ) * pairsWide1250 velCrossLitP13N30 +
      (gramNodeWeight 13 31 : ℤ) * pairsWide1250 velCrossLitP13N31 +
      zBias 256 1250))

/-- The panel `13` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP13 :
    (velCrossPanelLitP13 : ℤ) = velCrossPanelSum velKernel 13 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP13N0, velCrossP13N1, velCrossP13N2, velCrossP13N3,
    velCrossP13N4, velCrossP13N5, velCrossP13N6, velCrossP13N7,
    velCrossP13N8, velCrossP13N9, velCrossP13N10, velCrossP13N11,
    velCrossP13N12, velCrossP13N13, velCrossP13N14, velCrossP13N15,
    velCrossP13N16, velCrossP13N17, velCrossP13N18, velCrossP13N19,
    velCrossP13N20, velCrossP13N21, velCrossP13N22, velCrossP13N23,
    velCrossP13N24, velCrossP13N25, velCrossP13N26, velCrossP13N27,
    velCrossP13N28, velCrossP13N29, velCrossP13N30, velCrossP13N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
