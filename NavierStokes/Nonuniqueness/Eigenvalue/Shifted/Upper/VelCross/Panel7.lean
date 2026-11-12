/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P7G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `7`

The flags of the `32` nodes of panel `7` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `7`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP7 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 7 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP7N0, velCrossFlagP7N1, velCrossFlagP7N2, velCrossFlagP7N3,
    velCrossFlagP7N4, velCrossFlagP7N5, velCrossFlagP7N6, velCrossFlagP7N7,
    velCrossFlagP7N8, velCrossFlagP7N9, velCrossFlagP7N10, velCrossFlagP7N11,
    velCrossFlagP7N12, velCrossFlagP7N13, velCrossFlagP7N14, velCrossFlagP7N15,
    velCrossFlagP7N16, velCrossFlagP7N17, velCrossFlagP7N18, velCrossFlagP7N19,
    velCrossFlagP7N20, velCrossFlagP7N21, velCrossFlagP7N22, velCrossFlagP7N23,
    velCrossFlagP7N24, velCrossFlagP7N25, velCrossFlagP7N26, velCrossFlagP7N27,
    velCrossFlagP7N28, velCrossFlagP7N29, velCrossFlagP7N30, velCrossFlagP7N31]

/-- The pair rows of the `32` nodes of panel `7` with the node weights, plus the bias. -/
def velCrossPanelLitP7 : ℕ := precomputed% 40000 0xb5991a1d8a6ff459
  computed_nat% (Int.toNat (
      (gramNodeWeight 7 0 : ℤ) * pairsWide1250 velCrossLitP7N0 +
      (gramNodeWeight 7 1 : ℤ) * pairsWide1250 velCrossLitP7N1 +
      (gramNodeWeight 7 2 : ℤ) * pairsWide1250 velCrossLitP7N2 +
      (gramNodeWeight 7 3 : ℤ) * pairsWide1250 velCrossLitP7N3 +
      (gramNodeWeight 7 4 : ℤ) * pairsWide1250 velCrossLitP7N4 +
      (gramNodeWeight 7 5 : ℤ) * pairsWide1250 velCrossLitP7N5 +
      (gramNodeWeight 7 6 : ℤ) * pairsWide1250 velCrossLitP7N6 +
      (gramNodeWeight 7 7 : ℤ) * pairsWide1250 velCrossLitP7N7 +
      (gramNodeWeight 7 8 : ℤ) * pairsWide1250 velCrossLitP7N8 +
      (gramNodeWeight 7 9 : ℤ) * pairsWide1250 velCrossLitP7N9 +
      (gramNodeWeight 7 10 : ℤ) * pairsWide1250 velCrossLitP7N10 +
      (gramNodeWeight 7 11 : ℤ) * pairsWide1250 velCrossLitP7N11 +
      (gramNodeWeight 7 12 : ℤ) * pairsWide1250 velCrossLitP7N12 +
      (gramNodeWeight 7 13 : ℤ) * pairsWide1250 velCrossLitP7N13 +
      (gramNodeWeight 7 14 : ℤ) * pairsWide1250 velCrossLitP7N14 +
      (gramNodeWeight 7 15 : ℤ) * pairsWide1250 velCrossLitP7N15 +
      (gramNodeWeight 7 16 : ℤ) * pairsWide1250 velCrossLitP7N16 +
      (gramNodeWeight 7 17 : ℤ) * pairsWide1250 velCrossLitP7N17 +
      (gramNodeWeight 7 18 : ℤ) * pairsWide1250 velCrossLitP7N18 +
      (gramNodeWeight 7 19 : ℤ) * pairsWide1250 velCrossLitP7N19 +
      (gramNodeWeight 7 20 : ℤ) * pairsWide1250 velCrossLitP7N20 +
      (gramNodeWeight 7 21 : ℤ) * pairsWide1250 velCrossLitP7N21 +
      (gramNodeWeight 7 22 : ℤ) * pairsWide1250 velCrossLitP7N22 +
      (gramNodeWeight 7 23 : ℤ) * pairsWide1250 velCrossLitP7N23 +
      (gramNodeWeight 7 24 : ℤ) * pairsWide1250 velCrossLitP7N24 +
      (gramNodeWeight 7 25 : ℤ) * pairsWide1250 velCrossLitP7N25 +
      (gramNodeWeight 7 26 : ℤ) * pairsWide1250 velCrossLitP7N26 +
      (gramNodeWeight 7 27 : ℤ) * pairsWide1250 velCrossLitP7N27 +
      (gramNodeWeight 7 28 : ℤ) * pairsWide1250 velCrossLitP7N28 +
      (gramNodeWeight 7 29 : ℤ) * pairsWide1250 velCrossLitP7N29 +
      (gramNodeWeight 7 30 : ℤ) * pairsWide1250 velCrossLitP7N30 +
      (gramNodeWeight 7 31 : ℤ) * pairsWide1250 velCrossLitP7N31 +
      zBias 256 1250))

/-- The panel `7` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP7 :
    (velCrossPanelLitP7 : ℤ) = velCrossPanelSum velKernel 7 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP7N0, velCrossP7N1, velCrossP7N2, velCrossP7N3,
    velCrossP7N4, velCrossP7N5, velCrossP7N6, velCrossP7N7,
    velCrossP7N8, velCrossP7N9, velCrossP7N10, velCrossP7N11,
    velCrossP7N12, velCrossP7N13, velCrossP7N14, velCrossP7N15,
    velCrossP7N16, velCrossP7N17, velCrossP7N18, velCrossP7N19,
    velCrossP7N20, velCrossP7N21, velCrossP7N22, velCrossP7N23,
    velCrossP7N24, velCrossP7N25, velCrossP7N26, velCrossP7N27,
    velCrossP7N28, velCrossP7N29, velCrossP7N30, velCrossP7N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
