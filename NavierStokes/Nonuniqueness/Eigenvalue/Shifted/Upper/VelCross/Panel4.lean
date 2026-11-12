/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P4G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `4`

The flags of the `32` nodes of panel `4` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `4`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP4 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 4 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP4N0, velCrossFlagP4N1, velCrossFlagP4N2, velCrossFlagP4N3,
    velCrossFlagP4N4, velCrossFlagP4N5, velCrossFlagP4N6, velCrossFlagP4N7,
    velCrossFlagP4N8, velCrossFlagP4N9, velCrossFlagP4N10, velCrossFlagP4N11,
    velCrossFlagP4N12, velCrossFlagP4N13, velCrossFlagP4N14, velCrossFlagP4N15,
    velCrossFlagP4N16, velCrossFlagP4N17, velCrossFlagP4N18, velCrossFlagP4N19,
    velCrossFlagP4N20, velCrossFlagP4N21, velCrossFlagP4N22, velCrossFlagP4N23,
    velCrossFlagP4N24, velCrossFlagP4N25, velCrossFlagP4N26, velCrossFlagP4N27,
    velCrossFlagP4N28, velCrossFlagP4N29, velCrossFlagP4N30, velCrossFlagP4N31]

/-- The pair rows of the `32` nodes of panel `4` with the node weights, plus the bias. -/
def velCrossPanelLitP4 : ℕ := precomputed% 40000 0x49907ac9127df048
  computed_nat% (Int.toNat (
      (gramNodeWeight 4 0 : ℤ) * pairsWide1250 velCrossLitP4N0 +
      (gramNodeWeight 4 1 : ℤ) * pairsWide1250 velCrossLitP4N1 +
      (gramNodeWeight 4 2 : ℤ) * pairsWide1250 velCrossLitP4N2 +
      (gramNodeWeight 4 3 : ℤ) * pairsWide1250 velCrossLitP4N3 +
      (gramNodeWeight 4 4 : ℤ) * pairsWide1250 velCrossLitP4N4 +
      (gramNodeWeight 4 5 : ℤ) * pairsWide1250 velCrossLitP4N5 +
      (gramNodeWeight 4 6 : ℤ) * pairsWide1250 velCrossLitP4N6 +
      (gramNodeWeight 4 7 : ℤ) * pairsWide1250 velCrossLitP4N7 +
      (gramNodeWeight 4 8 : ℤ) * pairsWide1250 velCrossLitP4N8 +
      (gramNodeWeight 4 9 : ℤ) * pairsWide1250 velCrossLitP4N9 +
      (gramNodeWeight 4 10 : ℤ) * pairsWide1250 velCrossLitP4N10 +
      (gramNodeWeight 4 11 : ℤ) * pairsWide1250 velCrossLitP4N11 +
      (gramNodeWeight 4 12 : ℤ) * pairsWide1250 velCrossLitP4N12 +
      (gramNodeWeight 4 13 : ℤ) * pairsWide1250 velCrossLitP4N13 +
      (gramNodeWeight 4 14 : ℤ) * pairsWide1250 velCrossLitP4N14 +
      (gramNodeWeight 4 15 : ℤ) * pairsWide1250 velCrossLitP4N15 +
      (gramNodeWeight 4 16 : ℤ) * pairsWide1250 velCrossLitP4N16 +
      (gramNodeWeight 4 17 : ℤ) * pairsWide1250 velCrossLitP4N17 +
      (gramNodeWeight 4 18 : ℤ) * pairsWide1250 velCrossLitP4N18 +
      (gramNodeWeight 4 19 : ℤ) * pairsWide1250 velCrossLitP4N19 +
      (gramNodeWeight 4 20 : ℤ) * pairsWide1250 velCrossLitP4N20 +
      (gramNodeWeight 4 21 : ℤ) * pairsWide1250 velCrossLitP4N21 +
      (gramNodeWeight 4 22 : ℤ) * pairsWide1250 velCrossLitP4N22 +
      (gramNodeWeight 4 23 : ℤ) * pairsWide1250 velCrossLitP4N23 +
      (gramNodeWeight 4 24 : ℤ) * pairsWide1250 velCrossLitP4N24 +
      (gramNodeWeight 4 25 : ℤ) * pairsWide1250 velCrossLitP4N25 +
      (gramNodeWeight 4 26 : ℤ) * pairsWide1250 velCrossLitP4N26 +
      (gramNodeWeight 4 27 : ℤ) * pairsWide1250 velCrossLitP4N27 +
      (gramNodeWeight 4 28 : ℤ) * pairsWide1250 velCrossLitP4N28 +
      (gramNodeWeight 4 29 : ℤ) * pairsWide1250 velCrossLitP4N29 +
      (gramNodeWeight 4 30 : ℤ) * pairsWide1250 velCrossLitP4N30 +
      (gramNodeWeight 4 31 : ℤ) * pairsWide1250 velCrossLitP4N31 +
      zBias 256 1250))

/-- The panel `4` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP4 :
    (velCrossPanelLitP4 : ℤ) = velCrossPanelSum velKernel 4 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP4N0, velCrossP4N1, velCrossP4N2, velCrossP4N3,
    velCrossP4N4, velCrossP4N5, velCrossP4N6, velCrossP4N7,
    velCrossP4N8, velCrossP4N9, velCrossP4N10, velCrossP4N11,
    velCrossP4N12, velCrossP4N13, velCrossP4N14, velCrossP4N15,
    velCrossP4N16, velCrossP4N17, velCrossP4N18, velCrossP4N19,
    velCrossP4N20, velCrossP4N21, velCrossP4N22, velCrossP4N23,
    velCrossP4N24, velCrossP4N25, velCrossP4N26, velCrossP4N27,
    velCrossP4N28, velCrossP4N29, velCrossP4N30, velCrossP4N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
