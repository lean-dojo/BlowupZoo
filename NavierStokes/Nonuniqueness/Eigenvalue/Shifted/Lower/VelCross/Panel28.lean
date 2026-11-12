/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P28G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `28`

The flags of the `32` nodes of panel `28` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `28`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP28 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP28N0, velCrossFlagP28N1, velCrossFlagP28N2, velCrossFlagP28N3,
    velCrossFlagP28N4, velCrossFlagP28N5, velCrossFlagP28N6, velCrossFlagP28N7,
    velCrossFlagP28N8, velCrossFlagP28N9, velCrossFlagP28N10, velCrossFlagP28N11,
    velCrossFlagP28N12, velCrossFlagP28N13, velCrossFlagP28N14, velCrossFlagP28N15,
    velCrossFlagP28N16, velCrossFlagP28N17, velCrossFlagP28N18, velCrossFlagP28N19,
    velCrossFlagP28N20, velCrossFlagP28N21, velCrossFlagP28N22, velCrossFlagP28N23,
    velCrossFlagP28N24, velCrossFlagP28N25, velCrossFlagP28N26, velCrossFlagP28N27,
    velCrossFlagP28N28, velCrossFlagP28N29, velCrossFlagP28N30, velCrossFlagP28N31]

/-- The pair rows of the `32` nodes of panel `28` with the node weights, plus the bias. -/
def velCrossPanelLitP28 : ℕ := precomputed% 40000 0x314fd10b6faa71b6
  computed_nat% (Int.toNat (
      (gramNodeWeight 28 0 : ℤ) * pairsWide1250 velCrossLitP28N0 +
      (gramNodeWeight 28 1 : ℤ) * pairsWide1250 velCrossLitP28N1 +
      (gramNodeWeight 28 2 : ℤ) * pairsWide1250 velCrossLitP28N2 +
      (gramNodeWeight 28 3 : ℤ) * pairsWide1250 velCrossLitP28N3 +
      (gramNodeWeight 28 4 : ℤ) * pairsWide1250 velCrossLitP28N4 +
      (gramNodeWeight 28 5 : ℤ) * pairsWide1250 velCrossLitP28N5 +
      (gramNodeWeight 28 6 : ℤ) * pairsWide1250 velCrossLitP28N6 +
      (gramNodeWeight 28 7 : ℤ) * pairsWide1250 velCrossLitP28N7 +
      (gramNodeWeight 28 8 : ℤ) * pairsWide1250 velCrossLitP28N8 +
      (gramNodeWeight 28 9 : ℤ) * pairsWide1250 velCrossLitP28N9 +
      (gramNodeWeight 28 10 : ℤ) * pairsWide1250 velCrossLitP28N10 +
      (gramNodeWeight 28 11 : ℤ) * pairsWide1250 velCrossLitP28N11 +
      (gramNodeWeight 28 12 : ℤ) * pairsWide1250 velCrossLitP28N12 +
      (gramNodeWeight 28 13 : ℤ) * pairsWide1250 velCrossLitP28N13 +
      (gramNodeWeight 28 14 : ℤ) * pairsWide1250 velCrossLitP28N14 +
      (gramNodeWeight 28 15 : ℤ) * pairsWide1250 velCrossLitP28N15 +
      (gramNodeWeight 28 16 : ℤ) * pairsWide1250 velCrossLitP28N16 +
      (gramNodeWeight 28 17 : ℤ) * pairsWide1250 velCrossLitP28N17 +
      (gramNodeWeight 28 18 : ℤ) * pairsWide1250 velCrossLitP28N18 +
      (gramNodeWeight 28 19 : ℤ) * pairsWide1250 velCrossLitP28N19 +
      (gramNodeWeight 28 20 : ℤ) * pairsWide1250 velCrossLitP28N20 +
      (gramNodeWeight 28 21 : ℤ) * pairsWide1250 velCrossLitP28N21 +
      (gramNodeWeight 28 22 : ℤ) * pairsWide1250 velCrossLitP28N22 +
      (gramNodeWeight 28 23 : ℤ) * pairsWide1250 velCrossLitP28N23 +
      (gramNodeWeight 28 24 : ℤ) * pairsWide1250 velCrossLitP28N24 +
      (gramNodeWeight 28 25 : ℤ) * pairsWide1250 velCrossLitP28N25 +
      (gramNodeWeight 28 26 : ℤ) * pairsWide1250 velCrossLitP28N26 +
      (gramNodeWeight 28 27 : ℤ) * pairsWide1250 velCrossLitP28N27 +
      (gramNodeWeight 28 28 : ℤ) * pairsWide1250 velCrossLitP28N28 +
      (gramNodeWeight 28 29 : ℤ) * pairsWide1250 velCrossLitP28N29 +
      (gramNodeWeight 28 30 : ℤ) * pairsWide1250 velCrossLitP28N30 +
      (gramNodeWeight 28 31 : ℤ) * pairsWide1250 velCrossLitP28N31 +
      zBias 256 1250))

/-- The panel `28` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP28 :
    (velCrossPanelLitP28 : ℤ) = velCrossPanelSum velKernel 28 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP28N0, velCrossP28N1, velCrossP28N2, velCrossP28N3,
    velCrossP28N4, velCrossP28N5, velCrossP28N6, velCrossP28N7,
    velCrossP28N8, velCrossP28N9, velCrossP28N10, velCrossP28N11,
    velCrossP28N12, velCrossP28N13, velCrossP28N14, velCrossP28N15,
    velCrossP28N16, velCrossP28N17, velCrossP28N18, velCrossP28N19,
    velCrossP28N20, velCrossP28N21, velCrossP28N22, velCrossP28N23,
    velCrossP28N24, velCrossP28N25, velCrossP28N26, velCrossP28N27,
    velCrossP28N28, velCrossP28N29, velCrossP28N30, velCrossP28N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
