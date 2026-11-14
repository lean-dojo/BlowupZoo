/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P14G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `14`

The flags of the `32` nodes of panel `14` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `14`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP14 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP14N0, velCrossFlagP14N1, velCrossFlagP14N2, velCrossFlagP14N3,
    velCrossFlagP14N4, velCrossFlagP14N5, velCrossFlagP14N6, velCrossFlagP14N7,
    velCrossFlagP14N8, velCrossFlagP14N9, velCrossFlagP14N10, velCrossFlagP14N11,
    velCrossFlagP14N12, velCrossFlagP14N13, velCrossFlagP14N14, velCrossFlagP14N15,
    velCrossFlagP14N16, velCrossFlagP14N17, velCrossFlagP14N18, velCrossFlagP14N19,
    velCrossFlagP14N20, velCrossFlagP14N21, velCrossFlagP14N22, velCrossFlagP14N23,
    velCrossFlagP14N24, velCrossFlagP14N25, velCrossFlagP14N26, velCrossFlagP14N27,
    velCrossFlagP14N28, velCrossFlagP14N29, velCrossFlagP14N30, velCrossFlagP14N31]

/-- The pair rows of the `32` nodes of panel `14` with the node weights, plus the bias. -/
def velCrossPanelLitP14 : ℕ := precomputed% 40000 0x138ed30bb9d27bc1
  computed_nat% (Int.toNat (
      (gramNodeWeight 14 0 : ℤ) * pairsWide1250 velCrossLitP14N0 +
      (gramNodeWeight 14 1 : ℤ) * pairsWide1250 velCrossLitP14N1 +
      (gramNodeWeight 14 2 : ℤ) * pairsWide1250 velCrossLitP14N2 +
      (gramNodeWeight 14 3 : ℤ) * pairsWide1250 velCrossLitP14N3 +
      (gramNodeWeight 14 4 : ℤ) * pairsWide1250 velCrossLitP14N4 +
      (gramNodeWeight 14 5 : ℤ) * pairsWide1250 velCrossLitP14N5 +
      (gramNodeWeight 14 6 : ℤ) * pairsWide1250 velCrossLitP14N6 +
      (gramNodeWeight 14 7 : ℤ) * pairsWide1250 velCrossLitP14N7 +
      (gramNodeWeight 14 8 : ℤ) * pairsWide1250 velCrossLitP14N8 +
      (gramNodeWeight 14 9 : ℤ) * pairsWide1250 velCrossLitP14N9 +
      (gramNodeWeight 14 10 : ℤ) * pairsWide1250 velCrossLitP14N10 +
      (gramNodeWeight 14 11 : ℤ) * pairsWide1250 velCrossLitP14N11 +
      (gramNodeWeight 14 12 : ℤ) * pairsWide1250 velCrossLitP14N12 +
      (gramNodeWeight 14 13 : ℤ) * pairsWide1250 velCrossLitP14N13 +
      (gramNodeWeight 14 14 : ℤ) * pairsWide1250 velCrossLitP14N14 +
      (gramNodeWeight 14 15 : ℤ) * pairsWide1250 velCrossLitP14N15 +
      (gramNodeWeight 14 16 : ℤ) * pairsWide1250 velCrossLitP14N16 +
      (gramNodeWeight 14 17 : ℤ) * pairsWide1250 velCrossLitP14N17 +
      (gramNodeWeight 14 18 : ℤ) * pairsWide1250 velCrossLitP14N18 +
      (gramNodeWeight 14 19 : ℤ) * pairsWide1250 velCrossLitP14N19 +
      (gramNodeWeight 14 20 : ℤ) * pairsWide1250 velCrossLitP14N20 +
      (gramNodeWeight 14 21 : ℤ) * pairsWide1250 velCrossLitP14N21 +
      (gramNodeWeight 14 22 : ℤ) * pairsWide1250 velCrossLitP14N22 +
      (gramNodeWeight 14 23 : ℤ) * pairsWide1250 velCrossLitP14N23 +
      (gramNodeWeight 14 24 : ℤ) * pairsWide1250 velCrossLitP14N24 +
      (gramNodeWeight 14 25 : ℤ) * pairsWide1250 velCrossLitP14N25 +
      (gramNodeWeight 14 26 : ℤ) * pairsWide1250 velCrossLitP14N26 +
      (gramNodeWeight 14 27 : ℤ) * pairsWide1250 velCrossLitP14N27 +
      (gramNodeWeight 14 28 : ℤ) * pairsWide1250 velCrossLitP14N28 +
      (gramNodeWeight 14 29 : ℤ) * pairsWide1250 velCrossLitP14N29 +
      (gramNodeWeight 14 30 : ℤ) * pairsWide1250 velCrossLitP14N30 +
      (gramNodeWeight 14 31 : ℤ) * pairsWide1250 velCrossLitP14N31 +
      zBias 256 1250))

/-- The panel `14` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP14 :
    (velCrossPanelLitP14 : ℤ) = velCrossPanelSum velKernel 14 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP14N0, velCrossP14N1, velCrossP14N2, velCrossP14N3,
    velCrossP14N4, velCrossP14N5, velCrossP14N6, velCrossP14N7,
    velCrossP14N8, velCrossP14N9, velCrossP14N10, velCrossP14N11,
    velCrossP14N12, velCrossP14N13, velCrossP14N14, velCrossP14N15,
    velCrossP14N16, velCrossP14N17, velCrossP14N18, velCrossP14N19,
    velCrossP14N20, velCrossP14N21, velCrossP14N22, velCrossP14N23,
    velCrossP14N24, velCrossP14N25, velCrossP14N26, velCrossP14N27,
    velCrossP14N28, velCrossP14N29, velCrossP14N30, velCrossP14N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
