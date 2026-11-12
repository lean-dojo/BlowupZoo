/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P25G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `25`

The flags of the `32` nodes of panel `25` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `25`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP25 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP25N0, velCrossFlagP25N1, velCrossFlagP25N2, velCrossFlagP25N3,
    velCrossFlagP25N4, velCrossFlagP25N5, velCrossFlagP25N6, velCrossFlagP25N7,
    velCrossFlagP25N8, velCrossFlagP25N9, velCrossFlagP25N10, velCrossFlagP25N11,
    velCrossFlagP25N12, velCrossFlagP25N13, velCrossFlagP25N14, velCrossFlagP25N15,
    velCrossFlagP25N16, velCrossFlagP25N17, velCrossFlagP25N18, velCrossFlagP25N19,
    velCrossFlagP25N20, velCrossFlagP25N21, velCrossFlagP25N22, velCrossFlagP25N23,
    velCrossFlagP25N24, velCrossFlagP25N25, velCrossFlagP25N26, velCrossFlagP25N27,
    velCrossFlagP25N28, velCrossFlagP25N29, velCrossFlagP25N30, velCrossFlagP25N31]

/-- The pair rows of the `32` nodes of panel `25` with the node weights, plus the bias. -/
def velCrossPanelLitP25 : ℕ := precomputed% 40000 0x93d8ca800284647d
  computed_nat% (Int.toNat (
      (gramNodeWeight 25 0 : ℤ) * pairsWide1250 velCrossLitP25N0 +
      (gramNodeWeight 25 1 : ℤ) * pairsWide1250 velCrossLitP25N1 +
      (gramNodeWeight 25 2 : ℤ) * pairsWide1250 velCrossLitP25N2 +
      (gramNodeWeight 25 3 : ℤ) * pairsWide1250 velCrossLitP25N3 +
      (gramNodeWeight 25 4 : ℤ) * pairsWide1250 velCrossLitP25N4 +
      (gramNodeWeight 25 5 : ℤ) * pairsWide1250 velCrossLitP25N5 +
      (gramNodeWeight 25 6 : ℤ) * pairsWide1250 velCrossLitP25N6 +
      (gramNodeWeight 25 7 : ℤ) * pairsWide1250 velCrossLitP25N7 +
      (gramNodeWeight 25 8 : ℤ) * pairsWide1250 velCrossLitP25N8 +
      (gramNodeWeight 25 9 : ℤ) * pairsWide1250 velCrossLitP25N9 +
      (gramNodeWeight 25 10 : ℤ) * pairsWide1250 velCrossLitP25N10 +
      (gramNodeWeight 25 11 : ℤ) * pairsWide1250 velCrossLitP25N11 +
      (gramNodeWeight 25 12 : ℤ) * pairsWide1250 velCrossLitP25N12 +
      (gramNodeWeight 25 13 : ℤ) * pairsWide1250 velCrossLitP25N13 +
      (gramNodeWeight 25 14 : ℤ) * pairsWide1250 velCrossLitP25N14 +
      (gramNodeWeight 25 15 : ℤ) * pairsWide1250 velCrossLitP25N15 +
      (gramNodeWeight 25 16 : ℤ) * pairsWide1250 velCrossLitP25N16 +
      (gramNodeWeight 25 17 : ℤ) * pairsWide1250 velCrossLitP25N17 +
      (gramNodeWeight 25 18 : ℤ) * pairsWide1250 velCrossLitP25N18 +
      (gramNodeWeight 25 19 : ℤ) * pairsWide1250 velCrossLitP25N19 +
      (gramNodeWeight 25 20 : ℤ) * pairsWide1250 velCrossLitP25N20 +
      (gramNodeWeight 25 21 : ℤ) * pairsWide1250 velCrossLitP25N21 +
      (gramNodeWeight 25 22 : ℤ) * pairsWide1250 velCrossLitP25N22 +
      (gramNodeWeight 25 23 : ℤ) * pairsWide1250 velCrossLitP25N23 +
      (gramNodeWeight 25 24 : ℤ) * pairsWide1250 velCrossLitP25N24 +
      (gramNodeWeight 25 25 : ℤ) * pairsWide1250 velCrossLitP25N25 +
      (gramNodeWeight 25 26 : ℤ) * pairsWide1250 velCrossLitP25N26 +
      (gramNodeWeight 25 27 : ℤ) * pairsWide1250 velCrossLitP25N27 +
      (gramNodeWeight 25 28 : ℤ) * pairsWide1250 velCrossLitP25N28 +
      (gramNodeWeight 25 29 : ℤ) * pairsWide1250 velCrossLitP25N29 +
      (gramNodeWeight 25 30 : ℤ) * pairsWide1250 velCrossLitP25N30 +
      (gramNodeWeight 25 31 : ℤ) * pairsWide1250 velCrossLitP25N31 +
      zBias 256 1250))

/-- The panel `25` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP25 :
    (velCrossPanelLitP25 : ℤ) = velCrossPanelSum velKernel 25 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP25N0, velCrossP25N1, velCrossP25N2, velCrossP25N3,
    velCrossP25N4, velCrossP25N5, velCrossP25N6, velCrossP25N7,
    velCrossP25N8, velCrossP25N9, velCrossP25N10, velCrossP25N11,
    velCrossP25N12, velCrossP25N13, velCrossP25N14, velCrossP25N15,
    velCrossP25N16, velCrossP25N17, velCrossP25N18, velCrossP25N19,
    velCrossP25N20, velCrossP25N21, velCrossP25N22, velCrossP25N23,
    velCrossP25N24, velCrossP25N25, velCrossP25N26, velCrossP25N27,
    velCrossP25N28, velCrossP25N29, velCrossP25N30, velCrossP25N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
