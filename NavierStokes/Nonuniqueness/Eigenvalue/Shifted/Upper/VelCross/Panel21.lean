/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P21G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `21`

The flags of the `32` nodes of panel `21` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `21`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP21 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 21 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP21N0, velCrossFlagP21N1, velCrossFlagP21N2, velCrossFlagP21N3,
    velCrossFlagP21N4, velCrossFlagP21N5, velCrossFlagP21N6, velCrossFlagP21N7,
    velCrossFlagP21N8, velCrossFlagP21N9, velCrossFlagP21N10, velCrossFlagP21N11,
    velCrossFlagP21N12, velCrossFlagP21N13, velCrossFlagP21N14, velCrossFlagP21N15,
    velCrossFlagP21N16, velCrossFlagP21N17, velCrossFlagP21N18, velCrossFlagP21N19,
    velCrossFlagP21N20, velCrossFlagP21N21, velCrossFlagP21N22, velCrossFlagP21N23,
    velCrossFlagP21N24, velCrossFlagP21N25, velCrossFlagP21N26, velCrossFlagP21N27,
    velCrossFlagP21N28, velCrossFlagP21N29, velCrossFlagP21N30, velCrossFlagP21N31]

/-- The pair rows of the `32` nodes of panel `21` with the node weights, plus the bias. -/
def velCrossPanelLitP21 : ℕ := precomputed% 40000 0x1628ecb84e097509
  computed_nat% (Int.toNat (
      (gramNodeWeight 21 0 : ℤ) * pairsWide1250 velCrossLitP21N0 +
      (gramNodeWeight 21 1 : ℤ) * pairsWide1250 velCrossLitP21N1 +
      (gramNodeWeight 21 2 : ℤ) * pairsWide1250 velCrossLitP21N2 +
      (gramNodeWeight 21 3 : ℤ) * pairsWide1250 velCrossLitP21N3 +
      (gramNodeWeight 21 4 : ℤ) * pairsWide1250 velCrossLitP21N4 +
      (gramNodeWeight 21 5 : ℤ) * pairsWide1250 velCrossLitP21N5 +
      (gramNodeWeight 21 6 : ℤ) * pairsWide1250 velCrossLitP21N6 +
      (gramNodeWeight 21 7 : ℤ) * pairsWide1250 velCrossLitP21N7 +
      (gramNodeWeight 21 8 : ℤ) * pairsWide1250 velCrossLitP21N8 +
      (gramNodeWeight 21 9 : ℤ) * pairsWide1250 velCrossLitP21N9 +
      (gramNodeWeight 21 10 : ℤ) * pairsWide1250 velCrossLitP21N10 +
      (gramNodeWeight 21 11 : ℤ) * pairsWide1250 velCrossLitP21N11 +
      (gramNodeWeight 21 12 : ℤ) * pairsWide1250 velCrossLitP21N12 +
      (gramNodeWeight 21 13 : ℤ) * pairsWide1250 velCrossLitP21N13 +
      (gramNodeWeight 21 14 : ℤ) * pairsWide1250 velCrossLitP21N14 +
      (gramNodeWeight 21 15 : ℤ) * pairsWide1250 velCrossLitP21N15 +
      (gramNodeWeight 21 16 : ℤ) * pairsWide1250 velCrossLitP21N16 +
      (gramNodeWeight 21 17 : ℤ) * pairsWide1250 velCrossLitP21N17 +
      (gramNodeWeight 21 18 : ℤ) * pairsWide1250 velCrossLitP21N18 +
      (gramNodeWeight 21 19 : ℤ) * pairsWide1250 velCrossLitP21N19 +
      (gramNodeWeight 21 20 : ℤ) * pairsWide1250 velCrossLitP21N20 +
      (gramNodeWeight 21 21 : ℤ) * pairsWide1250 velCrossLitP21N21 +
      (gramNodeWeight 21 22 : ℤ) * pairsWide1250 velCrossLitP21N22 +
      (gramNodeWeight 21 23 : ℤ) * pairsWide1250 velCrossLitP21N23 +
      (gramNodeWeight 21 24 : ℤ) * pairsWide1250 velCrossLitP21N24 +
      (gramNodeWeight 21 25 : ℤ) * pairsWide1250 velCrossLitP21N25 +
      (gramNodeWeight 21 26 : ℤ) * pairsWide1250 velCrossLitP21N26 +
      (gramNodeWeight 21 27 : ℤ) * pairsWide1250 velCrossLitP21N27 +
      (gramNodeWeight 21 28 : ℤ) * pairsWide1250 velCrossLitP21N28 +
      (gramNodeWeight 21 29 : ℤ) * pairsWide1250 velCrossLitP21N29 +
      (gramNodeWeight 21 30 : ℤ) * pairsWide1250 velCrossLitP21N30 +
      (gramNodeWeight 21 31 : ℤ) * pairsWide1250 velCrossLitP21N31 +
      zBias 256 1250))

/-- The panel `21` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP21 :
    (velCrossPanelLitP21 : ℤ) = velCrossPanelSum velKernel 21 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP21N0, velCrossP21N1, velCrossP21N2, velCrossP21N3,
    velCrossP21N4, velCrossP21N5, velCrossP21N6, velCrossP21N7,
    velCrossP21N8, velCrossP21N9, velCrossP21N10, velCrossP21N11,
    velCrossP21N12, velCrossP21N13, velCrossP21N14, velCrossP21N15,
    velCrossP21N16, velCrossP21N17, velCrossP21N18, velCrossP21N19,
    velCrossP21N20, velCrossP21N21, velCrossP21N22, velCrossP21N23,
    velCrossP21N24, velCrossP21N25, velCrossP21N26, velCrossP21N27,
    velCrossP21N28, velCrossP21N29, velCrossP21N30, velCrossP21N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
