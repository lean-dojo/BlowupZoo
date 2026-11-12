/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P34G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `34`

The flags of the `32` nodes of panel `34` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `34`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP34 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP34N0, velCrossFlagP34N1, velCrossFlagP34N2, velCrossFlagP34N3,
    velCrossFlagP34N4, velCrossFlagP34N5, velCrossFlagP34N6, velCrossFlagP34N7,
    velCrossFlagP34N8, velCrossFlagP34N9, velCrossFlagP34N10, velCrossFlagP34N11,
    velCrossFlagP34N12, velCrossFlagP34N13, velCrossFlagP34N14, velCrossFlagP34N15,
    velCrossFlagP34N16, velCrossFlagP34N17, velCrossFlagP34N18, velCrossFlagP34N19,
    velCrossFlagP34N20, velCrossFlagP34N21, velCrossFlagP34N22, velCrossFlagP34N23,
    velCrossFlagP34N24, velCrossFlagP34N25, velCrossFlagP34N26, velCrossFlagP34N27,
    velCrossFlagP34N28, velCrossFlagP34N29, velCrossFlagP34N30, velCrossFlagP34N31]

/-- The pair rows of the `32` nodes of panel `34` with the node weights, plus the bias. -/
def velCrossPanelLitP34 : ℕ := precomputed% 40000 0xbd4537059711ef8c
  computed_nat% (Int.toNat (
      (gramNodeWeight 34 0 : ℤ) * pairsWide1250 velCrossLitP34N0 +
      (gramNodeWeight 34 1 : ℤ) * pairsWide1250 velCrossLitP34N1 +
      (gramNodeWeight 34 2 : ℤ) * pairsWide1250 velCrossLitP34N2 +
      (gramNodeWeight 34 3 : ℤ) * pairsWide1250 velCrossLitP34N3 +
      (gramNodeWeight 34 4 : ℤ) * pairsWide1250 velCrossLitP34N4 +
      (gramNodeWeight 34 5 : ℤ) * pairsWide1250 velCrossLitP34N5 +
      (gramNodeWeight 34 6 : ℤ) * pairsWide1250 velCrossLitP34N6 +
      (gramNodeWeight 34 7 : ℤ) * pairsWide1250 velCrossLitP34N7 +
      (gramNodeWeight 34 8 : ℤ) * pairsWide1250 velCrossLitP34N8 +
      (gramNodeWeight 34 9 : ℤ) * pairsWide1250 velCrossLitP34N9 +
      (gramNodeWeight 34 10 : ℤ) * pairsWide1250 velCrossLitP34N10 +
      (gramNodeWeight 34 11 : ℤ) * pairsWide1250 velCrossLitP34N11 +
      (gramNodeWeight 34 12 : ℤ) * pairsWide1250 velCrossLitP34N12 +
      (gramNodeWeight 34 13 : ℤ) * pairsWide1250 velCrossLitP34N13 +
      (gramNodeWeight 34 14 : ℤ) * pairsWide1250 velCrossLitP34N14 +
      (gramNodeWeight 34 15 : ℤ) * pairsWide1250 velCrossLitP34N15 +
      (gramNodeWeight 34 16 : ℤ) * pairsWide1250 velCrossLitP34N16 +
      (gramNodeWeight 34 17 : ℤ) * pairsWide1250 velCrossLitP34N17 +
      (gramNodeWeight 34 18 : ℤ) * pairsWide1250 velCrossLitP34N18 +
      (gramNodeWeight 34 19 : ℤ) * pairsWide1250 velCrossLitP34N19 +
      (gramNodeWeight 34 20 : ℤ) * pairsWide1250 velCrossLitP34N20 +
      (gramNodeWeight 34 21 : ℤ) * pairsWide1250 velCrossLitP34N21 +
      (gramNodeWeight 34 22 : ℤ) * pairsWide1250 velCrossLitP34N22 +
      (gramNodeWeight 34 23 : ℤ) * pairsWide1250 velCrossLitP34N23 +
      (gramNodeWeight 34 24 : ℤ) * pairsWide1250 velCrossLitP34N24 +
      (gramNodeWeight 34 25 : ℤ) * pairsWide1250 velCrossLitP34N25 +
      (gramNodeWeight 34 26 : ℤ) * pairsWide1250 velCrossLitP34N26 +
      (gramNodeWeight 34 27 : ℤ) * pairsWide1250 velCrossLitP34N27 +
      (gramNodeWeight 34 28 : ℤ) * pairsWide1250 velCrossLitP34N28 +
      (gramNodeWeight 34 29 : ℤ) * pairsWide1250 velCrossLitP34N29 +
      (gramNodeWeight 34 30 : ℤ) * pairsWide1250 velCrossLitP34N30 +
      (gramNodeWeight 34 31 : ℤ) * pairsWide1250 velCrossLitP34N31 +
      zBias 256 1250))

/-- The panel `34` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP34 :
    (velCrossPanelLitP34 : ℤ) = velCrossPanelSum velKernel 34 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP34N0, velCrossP34N1, velCrossP34N2, velCrossP34N3,
    velCrossP34N4, velCrossP34N5, velCrossP34N6, velCrossP34N7,
    velCrossP34N8, velCrossP34N9, velCrossP34N10, velCrossP34N11,
    velCrossP34N12, velCrossP34N13, velCrossP34N14, velCrossP34N15,
    velCrossP34N16, velCrossP34N17, velCrossP34N18, velCrossP34N19,
    velCrossP34N20, velCrossP34N21, velCrossP34N22, velCrossP34N23,
    velCrossP34N24, velCrossP34N25, velCrossP34N26, velCrossP34N27,
    velCrossP34N28, velCrossP34N29, velCrossP34N30, velCrossP34N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
