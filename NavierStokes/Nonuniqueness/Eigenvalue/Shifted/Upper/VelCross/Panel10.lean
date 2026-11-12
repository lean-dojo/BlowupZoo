/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P10G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `10`

The flags of the `32` nodes of panel `10` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `10`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP10 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP10N0, velCrossFlagP10N1, velCrossFlagP10N2, velCrossFlagP10N3,
    velCrossFlagP10N4, velCrossFlagP10N5, velCrossFlagP10N6, velCrossFlagP10N7,
    velCrossFlagP10N8, velCrossFlagP10N9, velCrossFlagP10N10, velCrossFlagP10N11,
    velCrossFlagP10N12, velCrossFlagP10N13, velCrossFlagP10N14, velCrossFlagP10N15,
    velCrossFlagP10N16, velCrossFlagP10N17, velCrossFlagP10N18, velCrossFlagP10N19,
    velCrossFlagP10N20, velCrossFlagP10N21, velCrossFlagP10N22, velCrossFlagP10N23,
    velCrossFlagP10N24, velCrossFlagP10N25, velCrossFlagP10N26, velCrossFlagP10N27,
    velCrossFlagP10N28, velCrossFlagP10N29, velCrossFlagP10N30, velCrossFlagP10N31]

/-- The pair rows of the `32` nodes of panel `10` with the node weights, plus the bias. -/
def velCrossPanelLitP10 : ℕ := precomputed% 40000 0x83804a69297df5dd
  computed_nat% (Int.toNat (
      (gramNodeWeight 10 0 : ℤ) * pairsWide1250 velCrossLitP10N0 +
      (gramNodeWeight 10 1 : ℤ) * pairsWide1250 velCrossLitP10N1 +
      (gramNodeWeight 10 2 : ℤ) * pairsWide1250 velCrossLitP10N2 +
      (gramNodeWeight 10 3 : ℤ) * pairsWide1250 velCrossLitP10N3 +
      (gramNodeWeight 10 4 : ℤ) * pairsWide1250 velCrossLitP10N4 +
      (gramNodeWeight 10 5 : ℤ) * pairsWide1250 velCrossLitP10N5 +
      (gramNodeWeight 10 6 : ℤ) * pairsWide1250 velCrossLitP10N6 +
      (gramNodeWeight 10 7 : ℤ) * pairsWide1250 velCrossLitP10N7 +
      (gramNodeWeight 10 8 : ℤ) * pairsWide1250 velCrossLitP10N8 +
      (gramNodeWeight 10 9 : ℤ) * pairsWide1250 velCrossLitP10N9 +
      (gramNodeWeight 10 10 : ℤ) * pairsWide1250 velCrossLitP10N10 +
      (gramNodeWeight 10 11 : ℤ) * pairsWide1250 velCrossLitP10N11 +
      (gramNodeWeight 10 12 : ℤ) * pairsWide1250 velCrossLitP10N12 +
      (gramNodeWeight 10 13 : ℤ) * pairsWide1250 velCrossLitP10N13 +
      (gramNodeWeight 10 14 : ℤ) * pairsWide1250 velCrossLitP10N14 +
      (gramNodeWeight 10 15 : ℤ) * pairsWide1250 velCrossLitP10N15 +
      (gramNodeWeight 10 16 : ℤ) * pairsWide1250 velCrossLitP10N16 +
      (gramNodeWeight 10 17 : ℤ) * pairsWide1250 velCrossLitP10N17 +
      (gramNodeWeight 10 18 : ℤ) * pairsWide1250 velCrossLitP10N18 +
      (gramNodeWeight 10 19 : ℤ) * pairsWide1250 velCrossLitP10N19 +
      (gramNodeWeight 10 20 : ℤ) * pairsWide1250 velCrossLitP10N20 +
      (gramNodeWeight 10 21 : ℤ) * pairsWide1250 velCrossLitP10N21 +
      (gramNodeWeight 10 22 : ℤ) * pairsWide1250 velCrossLitP10N22 +
      (gramNodeWeight 10 23 : ℤ) * pairsWide1250 velCrossLitP10N23 +
      (gramNodeWeight 10 24 : ℤ) * pairsWide1250 velCrossLitP10N24 +
      (gramNodeWeight 10 25 : ℤ) * pairsWide1250 velCrossLitP10N25 +
      (gramNodeWeight 10 26 : ℤ) * pairsWide1250 velCrossLitP10N26 +
      (gramNodeWeight 10 27 : ℤ) * pairsWide1250 velCrossLitP10N27 +
      (gramNodeWeight 10 28 : ℤ) * pairsWide1250 velCrossLitP10N28 +
      (gramNodeWeight 10 29 : ℤ) * pairsWide1250 velCrossLitP10N29 +
      (gramNodeWeight 10 30 : ℤ) * pairsWide1250 velCrossLitP10N30 +
      (gramNodeWeight 10 31 : ℤ) * pairsWide1250 velCrossLitP10N31 +
      zBias 256 1250))

/-- The panel `10` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP10 :
    (velCrossPanelLitP10 : ℤ) = velCrossPanelSum velKernel 10 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP10N0, velCrossP10N1, velCrossP10N2, velCrossP10N3,
    velCrossP10N4, velCrossP10N5, velCrossP10N6, velCrossP10N7,
    velCrossP10N8, velCrossP10N9, velCrossP10N10, velCrossP10N11,
    velCrossP10N12, velCrossP10N13, velCrossP10N14, velCrossP10N15,
    velCrossP10N16, velCrossP10N17, velCrossP10N18, velCrossP10N19,
    velCrossP10N20, velCrossP10N21, velCrossP10N22, velCrossP10N23,
    velCrossP10N24, velCrossP10N25, velCrossP10N26, velCrossP10N27,
    velCrossP10N28, velCrossP10N29, velCrossP10N30, velCrossP10N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
