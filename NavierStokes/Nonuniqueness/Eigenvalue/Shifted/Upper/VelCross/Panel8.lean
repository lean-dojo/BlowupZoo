/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P8G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `8`

The flags of the `32` nodes of panel `8` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `8`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP8 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP8N0, velCrossFlagP8N1, velCrossFlagP8N2, velCrossFlagP8N3,
    velCrossFlagP8N4, velCrossFlagP8N5, velCrossFlagP8N6, velCrossFlagP8N7,
    velCrossFlagP8N8, velCrossFlagP8N9, velCrossFlagP8N10, velCrossFlagP8N11,
    velCrossFlagP8N12, velCrossFlagP8N13, velCrossFlagP8N14, velCrossFlagP8N15,
    velCrossFlagP8N16, velCrossFlagP8N17, velCrossFlagP8N18, velCrossFlagP8N19,
    velCrossFlagP8N20, velCrossFlagP8N21, velCrossFlagP8N22, velCrossFlagP8N23,
    velCrossFlagP8N24, velCrossFlagP8N25, velCrossFlagP8N26, velCrossFlagP8N27,
    velCrossFlagP8N28, velCrossFlagP8N29, velCrossFlagP8N30, velCrossFlagP8N31]

/-- The pair rows of the `32` nodes of panel `8` with the node weights, plus the bias. -/
def velCrossPanelLitP8 : ℕ := precomputed% 40000 0x1ad324f444922941
  computed_nat% (Int.toNat (
      (gramNodeWeight 8 0 : ℤ) * pairsWide1250 velCrossLitP8N0 +
      (gramNodeWeight 8 1 : ℤ) * pairsWide1250 velCrossLitP8N1 +
      (gramNodeWeight 8 2 : ℤ) * pairsWide1250 velCrossLitP8N2 +
      (gramNodeWeight 8 3 : ℤ) * pairsWide1250 velCrossLitP8N3 +
      (gramNodeWeight 8 4 : ℤ) * pairsWide1250 velCrossLitP8N4 +
      (gramNodeWeight 8 5 : ℤ) * pairsWide1250 velCrossLitP8N5 +
      (gramNodeWeight 8 6 : ℤ) * pairsWide1250 velCrossLitP8N6 +
      (gramNodeWeight 8 7 : ℤ) * pairsWide1250 velCrossLitP8N7 +
      (gramNodeWeight 8 8 : ℤ) * pairsWide1250 velCrossLitP8N8 +
      (gramNodeWeight 8 9 : ℤ) * pairsWide1250 velCrossLitP8N9 +
      (gramNodeWeight 8 10 : ℤ) * pairsWide1250 velCrossLitP8N10 +
      (gramNodeWeight 8 11 : ℤ) * pairsWide1250 velCrossLitP8N11 +
      (gramNodeWeight 8 12 : ℤ) * pairsWide1250 velCrossLitP8N12 +
      (gramNodeWeight 8 13 : ℤ) * pairsWide1250 velCrossLitP8N13 +
      (gramNodeWeight 8 14 : ℤ) * pairsWide1250 velCrossLitP8N14 +
      (gramNodeWeight 8 15 : ℤ) * pairsWide1250 velCrossLitP8N15 +
      (gramNodeWeight 8 16 : ℤ) * pairsWide1250 velCrossLitP8N16 +
      (gramNodeWeight 8 17 : ℤ) * pairsWide1250 velCrossLitP8N17 +
      (gramNodeWeight 8 18 : ℤ) * pairsWide1250 velCrossLitP8N18 +
      (gramNodeWeight 8 19 : ℤ) * pairsWide1250 velCrossLitP8N19 +
      (gramNodeWeight 8 20 : ℤ) * pairsWide1250 velCrossLitP8N20 +
      (gramNodeWeight 8 21 : ℤ) * pairsWide1250 velCrossLitP8N21 +
      (gramNodeWeight 8 22 : ℤ) * pairsWide1250 velCrossLitP8N22 +
      (gramNodeWeight 8 23 : ℤ) * pairsWide1250 velCrossLitP8N23 +
      (gramNodeWeight 8 24 : ℤ) * pairsWide1250 velCrossLitP8N24 +
      (gramNodeWeight 8 25 : ℤ) * pairsWide1250 velCrossLitP8N25 +
      (gramNodeWeight 8 26 : ℤ) * pairsWide1250 velCrossLitP8N26 +
      (gramNodeWeight 8 27 : ℤ) * pairsWide1250 velCrossLitP8N27 +
      (gramNodeWeight 8 28 : ℤ) * pairsWide1250 velCrossLitP8N28 +
      (gramNodeWeight 8 29 : ℤ) * pairsWide1250 velCrossLitP8N29 +
      (gramNodeWeight 8 30 : ℤ) * pairsWide1250 velCrossLitP8N30 +
      (gramNodeWeight 8 31 : ℤ) * pairsWide1250 velCrossLitP8N31 +
      zBias 256 1250))

/-- The panel `8` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP8 :
    (velCrossPanelLitP8 : ℤ) = velCrossPanelSum velKernel 8 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP8N0, velCrossP8N1, velCrossP8N2, velCrossP8N3,
    velCrossP8N4, velCrossP8N5, velCrossP8N6, velCrossP8N7,
    velCrossP8N8, velCrossP8N9, velCrossP8N10, velCrossP8N11,
    velCrossP8N12, velCrossP8N13, velCrossP8N14, velCrossP8N15,
    velCrossP8N16, velCrossP8N17, velCrossP8N18, velCrossP8N19,
    velCrossP8N20, velCrossP8N21, velCrossP8N22, velCrossP8N23,
    velCrossP8N24, velCrossP8N25, velCrossP8N26, velCrossP8N27,
    velCrossP8N28, velCrossP8N29, velCrossP8N30, velCrossP8N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
