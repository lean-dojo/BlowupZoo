/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P3G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `3`

The flags of the `32` nodes of panel `3` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `3`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP3 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 3 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP3N0, velCrossFlagP3N1, velCrossFlagP3N2, velCrossFlagP3N3,
    velCrossFlagP3N4, velCrossFlagP3N5, velCrossFlagP3N6, velCrossFlagP3N7,
    velCrossFlagP3N8, velCrossFlagP3N9, velCrossFlagP3N10, velCrossFlagP3N11,
    velCrossFlagP3N12, velCrossFlagP3N13, velCrossFlagP3N14, velCrossFlagP3N15,
    velCrossFlagP3N16, velCrossFlagP3N17, velCrossFlagP3N18, velCrossFlagP3N19,
    velCrossFlagP3N20, velCrossFlagP3N21, velCrossFlagP3N22, velCrossFlagP3N23,
    velCrossFlagP3N24, velCrossFlagP3N25, velCrossFlagP3N26, velCrossFlagP3N27,
    velCrossFlagP3N28, velCrossFlagP3N29, velCrossFlagP3N30, velCrossFlagP3N31]

/-- The pair rows of the `32` nodes of panel `3` with the node weights, plus the bias. -/
def velCrossPanelLitP3 : ℕ := precomputed% 40000 0xfd4ed7d46f345f5d
  computed_nat% (Int.toNat (
      (gramNodeWeight 3 0 : ℤ) * pairsWide1250 velCrossLitP3N0 +
      (gramNodeWeight 3 1 : ℤ) * pairsWide1250 velCrossLitP3N1 +
      (gramNodeWeight 3 2 : ℤ) * pairsWide1250 velCrossLitP3N2 +
      (gramNodeWeight 3 3 : ℤ) * pairsWide1250 velCrossLitP3N3 +
      (gramNodeWeight 3 4 : ℤ) * pairsWide1250 velCrossLitP3N4 +
      (gramNodeWeight 3 5 : ℤ) * pairsWide1250 velCrossLitP3N5 +
      (gramNodeWeight 3 6 : ℤ) * pairsWide1250 velCrossLitP3N6 +
      (gramNodeWeight 3 7 : ℤ) * pairsWide1250 velCrossLitP3N7 +
      (gramNodeWeight 3 8 : ℤ) * pairsWide1250 velCrossLitP3N8 +
      (gramNodeWeight 3 9 : ℤ) * pairsWide1250 velCrossLitP3N9 +
      (gramNodeWeight 3 10 : ℤ) * pairsWide1250 velCrossLitP3N10 +
      (gramNodeWeight 3 11 : ℤ) * pairsWide1250 velCrossLitP3N11 +
      (gramNodeWeight 3 12 : ℤ) * pairsWide1250 velCrossLitP3N12 +
      (gramNodeWeight 3 13 : ℤ) * pairsWide1250 velCrossLitP3N13 +
      (gramNodeWeight 3 14 : ℤ) * pairsWide1250 velCrossLitP3N14 +
      (gramNodeWeight 3 15 : ℤ) * pairsWide1250 velCrossLitP3N15 +
      (gramNodeWeight 3 16 : ℤ) * pairsWide1250 velCrossLitP3N16 +
      (gramNodeWeight 3 17 : ℤ) * pairsWide1250 velCrossLitP3N17 +
      (gramNodeWeight 3 18 : ℤ) * pairsWide1250 velCrossLitP3N18 +
      (gramNodeWeight 3 19 : ℤ) * pairsWide1250 velCrossLitP3N19 +
      (gramNodeWeight 3 20 : ℤ) * pairsWide1250 velCrossLitP3N20 +
      (gramNodeWeight 3 21 : ℤ) * pairsWide1250 velCrossLitP3N21 +
      (gramNodeWeight 3 22 : ℤ) * pairsWide1250 velCrossLitP3N22 +
      (gramNodeWeight 3 23 : ℤ) * pairsWide1250 velCrossLitP3N23 +
      (gramNodeWeight 3 24 : ℤ) * pairsWide1250 velCrossLitP3N24 +
      (gramNodeWeight 3 25 : ℤ) * pairsWide1250 velCrossLitP3N25 +
      (gramNodeWeight 3 26 : ℤ) * pairsWide1250 velCrossLitP3N26 +
      (gramNodeWeight 3 27 : ℤ) * pairsWide1250 velCrossLitP3N27 +
      (gramNodeWeight 3 28 : ℤ) * pairsWide1250 velCrossLitP3N28 +
      (gramNodeWeight 3 29 : ℤ) * pairsWide1250 velCrossLitP3N29 +
      (gramNodeWeight 3 30 : ℤ) * pairsWide1250 velCrossLitP3N30 +
      (gramNodeWeight 3 31 : ℤ) * pairsWide1250 velCrossLitP3N31 +
      zBias 256 1250))

/-- The panel `3` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP3 :
    (velCrossPanelLitP3 : ℤ) = velCrossPanelSum velKernel 3 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP3N0, velCrossP3N1, velCrossP3N2, velCrossP3N3,
    velCrossP3N4, velCrossP3N5, velCrossP3N6, velCrossP3N7,
    velCrossP3N8, velCrossP3N9, velCrossP3N10, velCrossP3N11,
    velCrossP3N12, velCrossP3N13, velCrossP3N14, velCrossP3N15,
    velCrossP3N16, velCrossP3N17, velCrossP3N18, velCrossP3N19,
    velCrossP3N20, velCrossP3N21, velCrossP3N22, velCrossP3N23,
    velCrossP3N24, velCrossP3N25, velCrossP3N26, velCrossP3N27,
    velCrossP3N28, velCrossP3N29, velCrossP3N30, velCrossP3N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
