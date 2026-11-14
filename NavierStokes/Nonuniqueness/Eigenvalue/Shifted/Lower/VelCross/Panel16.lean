/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P16G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `16`

The flags of the `32` nodes of panel `16` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `16`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP16 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP16N0, velCrossFlagP16N1, velCrossFlagP16N2, velCrossFlagP16N3,
    velCrossFlagP16N4, velCrossFlagP16N5, velCrossFlagP16N6, velCrossFlagP16N7,
    velCrossFlagP16N8, velCrossFlagP16N9, velCrossFlagP16N10, velCrossFlagP16N11,
    velCrossFlagP16N12, velCrossFlagP16N13, velCrossFlagP16N14, velCrossFlagP16N15,
    velCrossFlagP16N16, velCrossFlagP16N17, velCrossFlagP16N18, velCrossFlagP16N19,
    velCrossFlagP16N20, velCrossFlagP16N21, velCrossFlagP16N22, velCrossFlagP16N23,
    velCrossFlagP16N24, velCrossFlagP16N25, velCrossFlagP16N26, velCrossFlagP16N27,
    velCrossFlagP16N28, velCrossFlagP16N29, velCrossFlagP16N30, velCrossFlagP16N31]

/-- The pair rows of the `32` nodes of panel `16` with the node weights, plus the bias. -/
def velCrossPanelLitP16 : ℕ := precomputed% 40000 0xc8f58e315f795dfb
  computed_nat% (Int.toNat (
      (gramNodeWeight 16 0 : ℤ) * pairsWide1250 velCrossLitP16N0 +
      (gramNodeWeight 16 1 : ℤ) * pairsWide1250 velCrossLitP16N1 +
      (gramNodeWeight 16 2 : ℤ) * pairsWide1250 velCrossLitP16N2 +
      (gramNodeWeight 16 3 : ℤ) * pairsWide1250 velCrossLitP16N3 +
      (gramNodeWeight 16 4 : ℤ) * pairsWide1250 velCrossLitP16N4 +
      (gramNodeWeight 16 5 : ℤ) * pairsWide1250 velCrossLitP16N5 +
      (gramNodeWeight 16 6 : ℤ) * pairsWide1250 velCrossLitP16N6 +
      (gramNodeWeight 16 7 : ℤ) * pairsWide1250 velCrossLitP16N7 +
      (gramNodeWeight 16 8 : ℤ) * pairsWide1250 velCrossLitP16N8 +
      (gramNodeWeight 16 9 : ℤ) * pairsWide1250 velCrossLitP16N9 +
      (gramNodeWeight 16 10 : ℤ) * pairsWide1250 velCrossLitP16N10 +
      (gramNodeWeight 16 11 : ℤ) * pairsWide1250 velCrossLitP16N11 +
      (gramNodeWeight 16 12 : ℤ) * pairsWide1250 velCrossLitP16N12 +
      (gramNodeWeight 16 13 : ℤ) * pairsWide1250 velCrossLitP16N13 +
      (gramNodeWeight 16 14 : ℤ) * pairsWide1250 velCrossLitP16N14 +
      (gramNodeWeight 16 15 : ℤ) * pairsWide1250 velCrossLitP16N15 +
      (gramNodeWeight 16 16 : ℤ) * pairsWide1250 velCrossLitP16N16 +
      (gramNodeWeight 16 17 : ℤ) * pairsWide1250 velCrossLitP16N17 +
      (gramNodeWeight 16 18 : ℤ) * pairsWide1250 velCrossLitP16N18 +
      (gramNodeWeight 16 19 : ℤ) * pairsWide1250 velCrossLitP16N19 +
      (gramNodeWeight 16 20 : ℤ) * pairsWide1250 velCrossLitP16N20 +
      (gramNodeWeight 16 21 : ℤ) * pairsWide1250 velCrossLitP16N21 +
      (gramNodeWeight 16 22 : ℤ) * pairsWide1250 velCrossLitP16N22 +
      (gramNodeWeight 16 23 : ℤ) * pairsWide1250 velCrossLitP16N23 +
      (gramNodeWeight 16 24 : ℤ) * pairsWide1250 velCrossLitP16N24 +
      (gramNodeWeight 16 25 : ℤ) * pairsWide1250 velCrossLitP16N25 +
      (gramNodeWeight 16 26 : ℤ) * pairsWide1250 velCrossLitP16N26 +
      (gramNodeWeight 16 27 : ℤ) * pairsWide1250 velCrossLitP16N27 +
      (gramNodeWeight 16 28 : ℤ) * pairsWide1250 velCrossLitP16N28 +
      (gramNodeWeight 16 29 : ℤ) * pairsWide1250 velCrossLitP16N29 +
      (gramNodeWeight 16 30 : ℤ) * pairsWide1250 velCrossLitP16N30 +
      (gramNodeWeight 16 31 : ℤ) * pairsWide1250 velCrossLitP16N31 +
      zBias 256 1250))

/-- The panel `16` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP16 :
    (velCrossPanelLitP16 : ℤ) = velCrossPanelSum velKernel 16 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP16N0, velCrossP16N1, velCrossP16N2, velCrossP16N3,
    velCrossP16N4, velCrossP16N5, velCrossP16N6, velCrossP16N7,
    velCrossP16N8, velCrossP16N9, velCrossP16N10, velCrossP16N11,
    velCrossP16N12, velCrossP16N13, velCrossP16N14, velCrossP16N15,
    velCrossP16N16, velCrossP16N17, velCrossP16N18, velCrossP16N19,
    velCrossP16N20, velCrossP16N21, velCrossP16N22, velCrossP16N23,
    velCrossP16N24, velCrossP16N25, velCrossP16N26, velCrossP16N27,
    velCrossP16N28, velCrossP16N29, velCrossP16N30, velCrossP16N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
