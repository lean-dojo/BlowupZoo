/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P9G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `9`

The flags of the `32` nodes of panel `9` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `9`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP9 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP9N0, velCrossFlagP9N1, velCrossFlagP9N2, velCrossFlagP9N3,
    velCrossFlagP9N4, velCrossFlagP9N5, velCrossFlagP9N6, velCrossFlagP9N7,
    velCrossFlagP9N8, velCrossFlagP9N9, velCrossFlagP9N10, velCrossFlagP9N11,
    velCrossFlagP9N12, velCrossFlagP9N13, velCrossFlagP9N14, velCrossFlagP9N15,
    velCrossFlagP9N16, velCrossFlagP9N17, velCrossFlagP9N18, velCrossFlagP9N19,
    velCrossFlagP9N20, velCrossFlagP9N21, velCrossFlagP9N22, velCrossFlagP9N23,
    velCrossFlagP9N24, velCrossFlagP9N25, velCrossFlagP9N26, velCrossFlagP9N27,
    velCrossFlagP9N28, velCrossFlagP9N29, velCrossFlagP9N30, velCrossFlagP9N31]

/-- The pair rows of the `32` nodes of panel `9` with the node weights, plus the bias. -/
def velCrossPanelLitP9 : ℕ := precomputed% 40000 0x564102e8e572e340
  computed_nat% (Int.toNat (
      (gramNodeWeight 9 0 : ℤ) * pairsWide1250 velCrossLitP9N0 +
      (gramNodeWeight 9 1 : ℤ) * pairsWide1250 velCrossLitP9N1 +
      (gramNodeWeight 9 2 : ℤ) * pairsWide1250 velCrossLitP9N2 +
      (gramNodeWeight 9 3 : ℤ) * pairsWide1250 velCrossLitP9N3 +
      (gramNodeWeight 9 4 : ℤ) * pairsWide1250 velCrossLitP9N4 +
      (gramNodeWeight 9 5 : ℤ) * pairsWide1250 velCrossLitP9N5 +
      (gramNodeWeight 9 6 : ℤ) * pairsWide1250 velCrossLitP9N6 +
      (gramNodeWeight 9 7 : ℤ) * pairsWide1250 velCrossLitP9N7 +
      (gramNodeWeight 9 8 : ℤ) * pairsWide1250 velCrossLitP9N8 +
      (gramNodeWeight 9 9 : ℤ) * pairsWide1250 velCrossLitP9N9 +
      (gramNodeWeight 9 10 : ℤ) * pairsWide1250 velCrossLitP9N10 +
      (gramNodeWeight 9 11 : ℤ) * pairsWide1250 velCrossLitP9N11 +
      (gramNodeWeight 9 12 : ℤ) * pairsWide1250 velCrossLitP9N12 +
      (gramNodeWeight 9 13 : ℤ) * pairsWide1250 velCrossLitP9N13 +
      (gramNodeWeight 9 14 : ℤ) * pairsWide1250 velCrossLitP9N14 +
      (gramNodeWeight 9 15 : ℤ) * pairsWide1250 velCrossLitP9N15 +
      (gramNodeWeight 9 16 : ℤ) * pairsWide1250 velCrossLitP9N16 +
      (gramNodeWeight 9 17 : ℤ) * pairsWide1250 velCrossLitP9N17 +
      (gramNodeWeight 9 18 : ℤ) * pairsWide1250 velCrossLitP9N18 +
      (gramNodeWeight 9 19 : ℤ) * pairsWide1250 velCrossLitP9N19 +
      (gramNodeWeight 9 20 : ℤ) * pairsWide1250 velCrossLitP9N20 +
      (gramNodeWeight 9 21 : ℤ) * pairsWide1250 velCrossLitP9N21 +
      (gramNodeWeight 9 22 : ℤ) * pairsWide1250 velCrossLitP9N22 +
      (gramNodeWeight 9 23 : ℤ) * pairsWide1250 velCrossLitP9N23 +
      (gramNodeWeight 9 24 : ℤ) * pairsWide1250 velCrossLitP9N24 +
      (gramNodeWeight 9 25 : ℤ) * pairsWide1250 velCrossLitP9N25 +
      (gramNodeWeight 9 26 : ℤ) * pairsWide1250 velCrossLitP9N26 +
      (gramNodeWeight 9 27 : ℤ) * pairsWide1250 velCrossLitP9N27 +
      (gramNodeWeight 9 28 : ℤ) * pairsWide1250 velCrossLitP9N28 +
      (gramNodeWeight 9 29 : ℤ) * pairsWide1250 velCrossLitP9N29 +
      (gramNodeWeight 9 30 : ℤ) * pairsWide1250 velCrossLitP9N30 +
      (gramNodeWeight 9 31 : ℤ) * pairsWide1250 velCrossLitP9N31 +
      zBias 256 1250))

/-- The panel `9` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP9 :
    (velCrossPanelLitP9 : ℤ) = velCrossPanelSum velKernel 9 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP9N0, velCrossP9N1, velCrossP9N2, velCrossP9N3,
    velCrossP9N4, velCrossP9N5, velCrossP9N6, velCrossP9N7,
    velCrossP9N8, velCrossP9N9, velCrossP9N10, velCrossP9N11,
    velCrossP9N12, velCrossP9N13, velCrossP9N14, velCrossP9N15,
    velCrossP9N16, velCrossP9N17, velCrossP9N18, velCrossP9N19,
    velCrossP9N20, velCrossP9N21, velCrossP9N22, velCrossP9N23,
    velCrossP9N24, velCrossP9N25, velCrossP9N26, velCrossP9N27,
    velCrossP9N28, velCrossP9N29, velCrossP9N30, velCrossP9N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
