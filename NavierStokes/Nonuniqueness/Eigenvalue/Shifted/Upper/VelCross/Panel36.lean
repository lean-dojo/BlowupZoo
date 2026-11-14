/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P36G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `36`

The flags of the `32` nodes of panel `36` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `36`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP36 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP36N0, velCrossFlagP36N1, velCrossFlagP36N2, velCrossFlagP36N3,
    velCrossFlagP36N4, velCrossFlagP36N5, velCrossFlagP36N6, velCrossFlagP36N7,
    velCrossFlagP36N8, velCrossFlagP36N9, velCrossFlagP36N10, velCrossFlagP36N11,
    velCrossFlagP36N12, velCrossFlagP36N13, velCrossFlagP36N14, velCrossFlagP36N15,
    velCrossFlagP36N16, velCrossFlagP36N17, velCrossFlagP36N18, velCrossFlagP36N19,
    velCrossFlagP36N20, velCrossFlagP36N21, velCrossFlagP36N22, velCrossFlagP36N23,
    velCrossFlagP36N24, velCrossFlagP36N25, velCrossFlagP36N26, velCrossFlagP36N27,
    velCrossFlagP36N28, velCrossFlagP36N29, velCrossFlagP36N30, velCrossFlagP36N31]

/-- The pair rows of the `32` nodes of panel `36` with the node weights, plus the bias. -/
def velCrossPanelLitP36 : ℕ := precomputed% 40000 0xfe1a2fc46fac6b5d
  computed_nat% (Int.toNat (
      (gramNodeWeight 36 0 : ℤ) * pairsWide1250 velCrossLitP36N0 +
      (gramNodeWeight 36 1 : ℤ) * pairsWide1250 velCrossLitP36N1 +
      (gramNodeWeight 36 2 : ℤ) * pairsWide1250 velCrossLitP36N2 +
      (gramNodeWeight 36 3 : ℤ) * pairsWide1250 velCrossLitP36N3 +
      (gramNodeWeight 36 4 : ℤ) * pairsWide1250 velCrossLitP36N4 +
      (gramNodeWeight 36 5 : ℤ) * pairsWide1250 velCrossLitP36N5 +
      (gramNodeWeight 36 6 : ℤ) * pairsWide1250 velCrossLitP36N6 +
      (gramNodeWeight 36 7 : ℤ) * pairsWide1250 velCrossLitP36N7 +
      (gramNodeWeight 36 8 : ℤ) * pairsWide1250 velCrossLitP36N8 +
      (gramNodeWeight 36 9 : ℤ) * pairsWide1250 velCrossLitP36N9 +
      (gramNodeWeight 36 10 : ℤ) * pairsWide1250 velCrossLitP36N10 +
      (gramNodeWeight 36 11 : ℤ) * pairsWide1250 velCrossLitP36N11 +
      (gramNodeWeight 36 12 : ℤ) * pairsWide1250 velCrossLitP36N12 +
      (gramNodeWeight 36 13 : ℤ) * pairsWide1250 velCrossLitP36N13 +
      (gramNodeWeight 36 14 : ℤ) * pairsWide1250 velCrossLitP36N14 +
      (gramNodeWeight 36 15 : ℤ) * pairsWide1250 velCrossLitP36N15 +
      (gramNodeWeight 36 16 : ℤ) * pairsWide1250 velCrossLitP36N16 +
      (gramNodeWeight 36 17 : ℤ) * pairsWide1250 velCrossLitP36N17 +
      (gramNodeWeight 36 18 : ℤ) * pairsWide1250 velCrossLitP36N18 +
      (gramNodeWeight 36 19 : ℤ) * pairsWide1250 velCrossLitP36N19 +
      (gramNodeWeight 36 20 : ℤ) * pairsWide1250 velCrossLitP36N20 +
      (gramNodeWeight 36 21 : ℤ) * pairsWide1250 velCrossLitP36N21 +
      (gramNodeWeight 36 22 : ℤ) * pairsWide1250 velCrossLitP36N22 +
      (gramNodeWeight 36 23 : ℤ) * pairsWide1250 velCrossLitP36N23 +
      (gramNodeWeight 36 24 : ℤ) * pairsWide1250 velCrossLitP36N24 +
      (gramNodeWeight 36 25 : ℤ) * pairsWide1250 velCrossLitP36N25 +
      (gramNodeWeight 36 26 : ℤ) * pairsWide1250 velCrossLitP36N26 +
      (gramNodeWeight 36 27 : ℤ) * pairsWide1250 velCrossLitP36N27 +
      (gramNodeWeight 36 28 : ℤ) * pairsWide1250 velCrossLitP36N28 +
      (gramNodeWeight 36 29 : ℤ) * pairsWide1250 velCrossLitP36N29 +
      (gramNodeWeight 36 30 : ℤ) * pairsWide1250 velCrossLitP36N30 +
      (gramNodeWeight 36 31 : ℤ) * pairsWide1250 velCrossLitP36N31 +
      zBias 256 1250))

/-- The panel `36` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP36 :
    (velCrossPanelLitP36 : ℤ) = velCrossPanelSum velKernel 36 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP36N0, velCrossP36N1, velCrossP36N2, velCrossP36N3,
    velCrossP36N4, velCrossP36N5, velCrossP36N6, velCrossP36N7,
    velCrossP36N8, velCrossP36N9, velCrossP36N10, velCrossP36N11,
    velCrossP36N12, velCrossP36N13, velCrossP36N14, velCrossP36N15,
    velCrossP36N16, velCrossP36N17, velCrossP36N18, velCrossP36N19,
    velCrossP36N20, velCrossP36N21, velCrossP36N22, velCrossP36N23,
    velCrossP36N24, velCrossP36N25, velCrossP36N26, velCrossP36N27,
    velCrossP36N28, velCrossP36N29, velCrossP36N30, velCrossP36N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
