/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P39G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `39`

The flags of the `32` nodes of panel `39` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `39`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP39 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP39N0, velCrossFlagP39N1, velCrossFlagP39N2, velCrossFlagP39N3,
    velCrossFlagP39N4, velCrossFlagP39N5, velCrossFlagP39N6, velCrossFlagP39N7,
    velCrossFlagP39N8, velCrossFlagP39N9, velCrossFlagP39N10, velCrossFlagP39N11,
    velCrossFlagP39N12, velCrossFlagP39N13, velCrossFlagP39N14, velCrossFlagP39N15,
    velCrossFlagP39N16, velCrossFlagP39N17, velCrossFlagP39N18, velCrossFlagP39N19,
    velCrossFlagP39N20, velCrossFlagP39N21, velCrossFlagP39N22, velCrossFlagP39N23,
    velCrossFlagP39N24, velCrossFlagP39N25, velCrossFlagP39N26, velCrossFlagP39N27,
    velCrossFlagP39N28, velCrossFlagP39N29, velCrossFlagP39N30, velCrossFlagP39N31]

/-- The pair rows of the `32` nodes of panel `39` with the node weights, plus the bias. -/
def velCrossPanelLitP39 : ℕ := precomputed% 40000 0xf78d5f91d67ea9a7
  computed_nat% (Int.toNat (
      (gramNodeWeight 39 0 : ℤ) * pairsWide1250 velCrossLitP39N0 +
      (gramNodeWeight 39 1 : ℤ) * pairsWide1250 velCrossLitP39N1 +
      (gramNodeWeight 39 2 : ℤ) * pairsWide1250 velCrossLitP39N2 +
      (gramNodeWeight 39 3 : ℤ) * pairsWide1250 velCrossLitP39N3 +
      (gramNodeWeight 39 4 : ℤ) * pairsWide1250 velCrossLitP39N4 +
      (gramNodeWeight 39 5 : ℤ) * pairsWide1250 velCrossLitP39N5 +
      (gramNodeWeight 39 6 : ℤ) * pairsWide1250 velCrossLitP39N6 +
      (gramNodeWeight 39 7 : ℤ) * pairsWide1250 velCrossLitP39N7 +
      (gramNodeWeight 39 8 : ℤ) * pairsWide1250 velCrossLitP39N8 +
      (gramNodeWeight 39 9 : ℤ) * pairsWide1250 velCrossLitP39N9 +
      (gramNodeWeight 39 10 : ℤ) * pairsWide1250 velCrossLitP39N10 +
      (gramNodeWeight 39 11 : ℤ) * pairsWide1250 velCrossLitP39N11 +
      (gramNodeWeight 39 12 : ℤ) * pairsWide1250 velCrossLitP39N12 +
      (gramNodeWeight 39 13 : ℤ) * pairsWide1250 velCrossLitP39N13 +
      (gramNodeWeight 39 14 : ℤ) * pairsWide1250 velCrossLitP39N14 +
      (gramNodeWeight 39 15 : ℤ) * pairsWide1250 velCrossLitP39N15 +
      (gramNodeWeight 39 16 : ℤ) * pairsWide1250 velCrossLitP39N16 +
      (gramNodeWeight 39 17 : ℤ) * pairsWide1250 velCrossLitP39N17 +
      (gramNodeWeight 39 18 : ℤ) * pairsWide1250 velCrossLitP39N18 +
      (gramNodeWeight 39 19 : ℤ) * pairsWide1250 velCrossLitP39N19 +
      (gramNodeWeight 39 20 : ℤ) * pairsWide1250 velCrossLitP39N20 +
      (gramNodeWeight 39 21 : ℤ) * pairsWide1250 velCrossLitP39N21 +
      (gramNodeWeight 39 22 : ℤ) * pairsWide1250 velCrossLitP39N22 +
      (gramNodeWeight 39 23 : ℤ) * pairsWide1250 velCrossLitP39N23 +
      (gramNodeWeight 39 24 : ℤ) * pairsWide1250 velCrossLitP39N24 +
      (gramNodeWeight 39 25 : ℤ) * pairsWide1250 velCrossLitP39N25 +
      (gramNodeWeight 39 26 : ℤ) * pairsWide1250 velCrossLitP39N26 +
      (gramNodeWeight 39 27 : ℤ) * pairsWide1250 velCrossLitP39N27 +
      (gramNodeWeight 39 28 : ℤ) * pairsWide1250 velCrossLitP39N28 +
      (gramNodeWeight 39 29 : ℤ) * pairsWide1250 velCrossLitP39N29 +
      (gramNodeWeight 39 30 : ℤ) * pairsWide1250 velCrossLitP39N30 +
      (gramNodeWeight 39 31 : ℤ) * pairsWide1250 velCrossLitP39N31 +
      zBias 256 1250))

/-- The panel `39` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP39 :
    (velCrossPanelLitP39 : ℤ) = velCrossPanelSum velKernel 39 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP39N0, velCrossP39N1, velCrossP39N2, velCrossP39N3,
    velCrossP39N4, velCrossP39N5, velCrossP39N6, velCrossP39N7,
    velCrossP39N8, velCrossP39N9, velCrossP39N10, velCrossP39N11,
    velCrossP39N12, velCrossP39N13, velCrossP39N14, velCrossP39N15,
    velCrossP39N16, velCrossP39N17, velCrossP39N18, velCrossP39N19,
    velCrossP39N20, velCrossP39N21, velCrossP39N22, velCrossP39N23,
    velCrossP39N24, velCrossP39N25, velCrossP39N26, velCrossP39N27,
    velCrossP39N28, velCrossP39N29, velCrossP39N30, velCrossP39N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
