/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P33G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `33`

The flags of the `32` nodes of panel `33` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `33`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP33 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP33N0, velCrossFlagP33N1, velCrossFlagP33N2, velCrossFlagP33N3,
    velCrossFlagP33N4, velCrossFlagP33N5, velCrossFlagP33N6, velCrossFlagP33N7,
    velCrossFlagP33N8, velCrossFlagP33N9, velCrossFlagP33N10, velCrossFlagP33N11,
    velCrossFlagP33N12, velCrossFlagP33N13, velCrossFlagP33N14, velCrossFlagP33N15,
    velCrossFlagP33N16, velCrossFlagP33N17, velCrossFlagP33N18, velCrossFlagP33N19,
    velCrossFlagP33N20, velCrossFlagP33N21, velCrossFlagP33N22, velCrossFlagP33N23,
    velCrossFlagP33N24, velCrossFlagP33N25, velCrossFlagP33N26, velCrossFlagP33N27,
    velCrossFlagP33N28, velCrossFlagP33N29, velCrossFlagP33N30, velCrossFlagP33N31]

/-- The pair rows of the `32` nodes of panel `33` with the node weights, plus the bias. -/
def velCrossPanelLitP33 : ℕ := precomputed% 40000 0x49d4cc76df994bf6
  computed_nat% (Int.toNat (
      (gramNodeWeight 33 0 : ℤ) * pairsWide1250 velCrossLitP33N0 +
      (gramNodeWeight 33 1 : ℤ) * pairsWide1250 velCrossLitP33N1 +
      (gramNodeWeight 33 2 : ℤ) * pairsWide1250 velCrossLitP33N2 +
      (gramNodeWeight 33 3 : ℤ) * pairsWide1250 velCrossLitP33N3 +
      (gramNodeWeight 33 4 : ℤ) * pairsWide1250 velCrossLitP33N4 +
      (gramNodeWeight 33 5 : ℤ) * pairsWide1250 velCrossLitP33N5 +
      (gramNodeWeight 33 6 : ℤ) * pairsWide1250 velCrossLitP33N6 +
      (gramNodeWeight 33 7 : ℤ) * pairsWide1250 velCrossLitP33N7 +
      (gramNodeWeight 33 8 : ℤ) * pairsWide1250 velCrossLitP33N8 +
      (gramNodeWeight 33 9 : ℤ) * pairsWide1250 velCrossLitP33N9 +
      (gramNodeWeight 33 10 : ℤ) * pairsWide1250 velCrossLitP33N10 +
      (gramNodeWeight 33 11 : ℤ) * pairsWide1250 velCrossLitP33N11 +
      (gramNodeWeight 33 12 : ℤ) * pairsWide1250 velCrossLitP33N12 +
      (gramNodeWeight 33 13 : ℤ) * pairsWide1250 velCrossLitP33N13 +
      (gramNodeWeight 33 14 : ℤ) * pairsWide1250 velCrossLitP33N14 +
      (gramNodeWeight 33 15 : ℤ) * pairsWide1250 velCrossLitP33N15 +
      (gramNodeWeight 33 16 : ℤ) * pairsWide1250 velCrossLitP33N16 +
      (gramNodeWeight 33 17 : ℤ) * pairsWide1250 velCrossLitP33N17 +
      (gramNodeWeight 33 18 : ℤ) * pairsWide1250 velCrossLitP33N18 +
      (gramNodeWeight 33 19 : ℤ) * pairsWide1250 velCrossLitP33N19 +
      (gramNodeWeight 33 20 : ℤ) * pairsWide1250 velCrossLitP33N20 +
      (gramNodeWeight 33 21 : ℤ) * pairsWide1250 velCrossLitP33N21 +
      (gramNodeWeight 33 22 : ℤ) * pairsWide1250 velCrossLitP33N22 +
      (gramNodeWeight 33 23 : ℤ) * pairsWide1250 velCrossLitP33N23 +
      (gramNodeWeight 33 24 : ℤ) * pairsWide1250 velCrossLitP33N24 +
      (gramNodeWeight 33 25 : ℤ) * pairsWide1250 velCrossLitP33N25 +
      (gramNodeWeight 33 26 : ℤ) * pairsWide1250 velCrossLitP33N26 +
      (gramNodeWeight 33 27 : ℤ) * pairsWide1250 velCrossLitP33N27 +
      (gramNodeWeight 33 28 : ℤ) * pairsWide1250 velCrossLitP33N28 +
      (gramNodeWeight 33 29 : ℤ) * pairsWide1250 velCrossLitP33N29 +
      (gramNodeWeight 33 30 : ℤ) * pairsWide1250 velCrossLitP33N30 +
      (gramNodeWeight 33 31 : ℤ) * pairsWide1250 velCrossLitP33N31 +
      zBias 256 1250))

/-- The panel `33` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP33 :
    (velCrossPanelLitP33 : ℤ) = velCrossPanelSum velKernel 33 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP33N0, velCrossP33N1, velCrossP33N2, velCrossP33N3,
    velCrossP33N4, velCrossP33N5, velCrossP33N6, velCrossP33N7,
    velCrossP33N8, velCrossP33N9, velCrossP33N10, velCrossP33N11,
    velCrossP33N12, velCrossP33N13, velCrossP33N14, velCrossP33N15,
    velCrossP33N16, velCrossP33N17, velCrossP33N18, velCrossP33N19,
    velCrossP33N20, velCrossP33N21, velCrossP33N22, velCrossP33N23,
    velCrossP33N24, velCrossP33N25, velCrossP33N26, velCrossP33N27,
    velCrossP33N28, velCrossP33N29, velCrossP33N30, velCrossP33N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
