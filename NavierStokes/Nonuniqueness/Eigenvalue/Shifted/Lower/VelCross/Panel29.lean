/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P29G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `29`

The flags of the `32` nodes of panel `29` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `29`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP29 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP29N0, velCrossFlagP29N1, velCrossFlagP29N2, velCrossFlagP29N3,
    velCrossFlagP29N4, velCrossFlagP29N5, velCrossFlagP29N6, velCrossFlagP29N7,
    velCrossFlagP29N8, velCrossFlagP29N9, velCrossFlagP29N10, velCrossFlagP29N11,
    velCrossFlagP29N12, velCrossFlagP29N13, velCrossFlagP29N14, velCrossFlagP29N15,
    velCrossFlagP29N16, velCrossFlagP29N17, velCrossFlagP29N18, velCrossFlagP29N19,
    velCrossFlagP29N20, velCrossFlagP29N21, velCrossFlagP29N22, velCrossFlagP29N23,
    velCrossFlagP29N24, velCrossFlagP29N25, velCrossFlagP29N26, velCrossFlagP29N27,
    velCrossFlagP29N28, velCrossFlagP29N29, velCrossFlagP29N30, velCrossFlagP29N31]

/-- The pair rows of the `32` nodes of panel `29` with the node weights, plus the bias. -/
def velCrossPanelLitP29 : ℕ := precomputed% 40000 0x211e010cb511d62f
  computed_nat% (Int.toNat (
      (gramNodeWeight 29 0 : ℤ) * pairsWide1250 velCrossLitP29N0 +
      (gramNodeWeight 29 1 : ℤ) * pairsWide1250 velCrossLitP29N1 +
      (gramNodeWeight 29 2 : ℤ) * pairsWide1250 velCrossLitP29N2 +
      (gramNodeWeight 29 3 : ℤ) * pairsWide1250 velCrossLitP29N3 +
      (gramNodeWeight 29 4 : ℤ) * pairsWide1250 velCrossLitP29N4 +
      (gramNodeWeight 29 5 : ℤ) * pairsWide1250 velCrossLitP29N5 +
      (gramNodeWeight 29 6 : ℤ) * pairsWide1250 velCrossLitP29N6 +
      (gramNodeWeight 29 7 : ℤ) * pairsWide1250 velCrossLitP29N7 +
      (gramNodeWeight 29 8 : ℤ) * pairsWide1250 velCrossLitP29N8 +
      (gramNodeWeight 29 9 : ℤ) * pairsWide1250 velCrossLitP29N9 +
      (gramNodeWeight 29 10 : ℤ) * pairsWide1250 velCrossLitP29N10 +
      (gramNodeWeight 29 11 : ℤ) * pairsWide1250 velCrossLitP29N11 +
      (gramNodeWeight 29 12 : ℤ) * pairsWide1250 velCrossLitP29N12 +
      (gramNodeWeight 29 13 : ℤ) * pairsWide1250 velCrossLitP29N13 +
      (gramNodeWeight 29 14 : ℤ) * pairsWide1250 velCrossLitP29N14 +
      (gramNodeWeight 29 15 : ℤ) * pairsWide1250 velCrossLitP29N15 +
      (gramNodeWeight 29 16 : ℤ) * pairsWide1250 velCrossLitP29N16 +
      (gramNodeWeight 29 17 : ℤ) * pairsWide1250 velCrossLitP29N17 +
      (gramNodeWeight 29 18 : ℤ) * pairsWide1250 velCrossLitP29N18 +
      (gramNodeWeight 29 19 : ℤ) * pairsWide1250 velCrossLitP29N19 +
      (gramNodeWeight 29 20 : ℤ) * pairsWide1250 velCrossLitP29N20 +
      (gramNodeWeight 29 21 : ℤ) * pairsWide1250 velCrossLitP29N21 +
      (gramNodeWeight 29 22 : ℤ) * pairsWide1250 velCrossLitP29N22 +
      (gramNodeWeight 29 23 : ℤ) * pairsWide1250 velCrossLitP29N23 +
      (gramNodeWeight 29 24 : ℤ) * pairsWide1250 velCrossLitP29N24 +
      (gramNodeWeight 29 25 : ℤ) * pairsWide1250 velCrossLitP29N25 +
      (gramNodeWeight 29 26 : ℤ) * pairsWide1250 velCrossLitP29N26 +
      (gramNodeWeight 29 27 : ℤ) * pairsWide1250 velCrossLitP29N27 +
      (gramNodeWeight 29 28 : ℤ) * pairsWide1250 velCrossLitP29N28 +
      (gramNodeWeight 29 29 : ℤ) * pairsWide1250 velCrossLitP29N29 +
      (gramNodeWeight 29 30 : ℤ) * pairsWide1250 velCrossLitP29N30 +
      (gramNodeWeight 29 31 : ℤ) * pairsWide1250 velCrossLitP29N31 +
      zBias 256 1250))

/-- The panel `29` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP29 :
    (velCrossPanelLitP29 : ℤ) = velCrossPanelSum velKernel 29 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP29N0, velCrossP29N1, velCrossP29N2, velCrossP29N3,
    velCrossP29N4, velCrossP29N5, velCrossP29N6, velCrossP29N7,
    velCrossP29N8, velCrossP29N9, velCrossP29N10, velCrossP29N11,
    velCrossP29N12, velCrossP29N13, velCrossP29N14, velCrossP29N15,
    velCrossP29N16, velCrossP29N17, velCrossP29N18, velCrossP29N19,
    velCrossP29N20, velCrossP29N21, velCrossP29N22, velCrossP29N23,
    velCrossP29N24, velCrossP29N25, velCrossP29N26, velCrossP29N27,
    velCrossP29N28, velCrossP29N29, velCrossP29N30, velCrossP29N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
