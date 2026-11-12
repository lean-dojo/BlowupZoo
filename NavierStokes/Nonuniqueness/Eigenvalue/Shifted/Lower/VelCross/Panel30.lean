/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P30G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `30`

The flags of the `32` nodes of panel `30` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `30`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP30 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP30N0, velCrossFlagP30N1, velCrossFlagP30N2, velCrossFlagP30N3,
    velCrossFlagP30N4, velCrossFlagP30N5, velCrossFlagP30N6, velCrossFlagP30N7,
    velCrossFlagP30N8, velCrossFlagP30N9, velCrossFlagP30N10, velCrossFlagP30N11,
    velCrossFlagP30N12, velCrossFlagP30N13, velCrossFlagP30N14, velCrossFlagP30N15,
    velCrossFlagP30N16, velCrossFlagP30N17, velCrossFlagP30N18, velCrossFlagP30N19,
    velCrossFlagP30N20, velCrossFlagP30N21, velCrossFlagP30N22, velCrossFlagP30N23,
    velCrossFlagP30N24, velCrossFlagP30N25, velCrossFlagP30N26, velCrossFlagP30N27,
    velCrossFlagP30N28, velCrossFlagP30N29, velCrossFlagP30N30, velCrossFlagP30N31]

/-- The pair rows of the `32` nodes of panel `30` with the node weights, plus the bias. -/
def velCrossPanelLitP30 : ℕ := precomputed% 40000 0x0e66675929c73d8e
  computed_nat% (Int.toNat (
      (gramNodeWeight 30 0 : ℤ) * pairsWide1250 velCrossLitP30N0 +
      (gramNodeWeight 30 1 : ℤ) * pairsWide1250 velCrossLitP30N1 +
      (gramNodeWeight 30 2 : ℤ) * pairsWide1250 velCrossLitP30N2 +
      (gramNodeWeight 30 3 : ℤ) * pairsWide1250 velCrossLitP30N3 +
      (gramNodeWeight 30 4 : ℤ) * pairsWide1250 velCrossLitP30N4 +
      (gramNodeWeight 30 5 : ℤ) * pairsWide1250 velCrossLitP30N5 +
      (gramNodeWeight 30 6 : ℤ) * pairsWide1250 velCrossLitP30N6 +
      (gramNodeWeight 30 7 : ℤ) * pairsWide1250 velCrossLitP30N7 +
      (gramNodeWeight 30 8 : ℤ) * pairsWide1250 velCrossLitP30N8 +
      (gramNodeWeight 30 9 : ℤ) * pairsWide1250 velCrossLitP30N9 +
      (gramNodeWeight 30 10 : ℤ) * pairsWide1250 velCrossLitP30N10 +
      (gramNodeWeight 30 11 : ℤ) * pairsWide1250 velCrossLitP30N11 +
      (gramNodeWeight 30 12 : ℤ) * pairsWide1250 velCrossLitP30N12 +
      (gramNodeWeight 30 13 : ℤ) * pairsWide1250 velCrossLitP30N13 +
      (gramNodeWeight 30 14 : ℤ) * pairsWide1250 velCrossLitP30N14 +
      (gramNodeWeight 30 15 : ℤ) * pairsWide1250 velCrossLitP30N15 +
      (gramNodeWeight 30 16 : ℤ) * pairsWide1250 velCrossLitP30N16 +
      (gramNodeWeight 30 17 : ℤ) * pairsWide1250 velCrossLitP30N17 +
      (gramNodeWeight 30 18 : ℤ) * pairsWide1250 velCrossLitP30N18 +
      (gramNodeWeight 30 19 : ℤ) * pairsWide1250 velCrossLitP30N19 +
      (gramNodeWeight 30 20 : ℤ) * pairsWide1250 velCrossLitP30N20 +
      (gramNodeWeight 30 21 : ℤ) * pairsWide1250 velCrossLitP30N21 +
      (gramNodeWeight 30 22 : ℤ) * pairsWide1250 velCrossLitP30N22 +
      (gramNodeWeight 30 23 : ℤ) * pairsWide1250 velCrossLitP30N23 +
      (gramNodeWeight 30 24 : ℤ) * pairsWide1250 velCrossLitP30N24 +
      (gramNodeWeight 30 25 : ℤ) * pairsWide1250 velCrossLitP30N25 +
      (gramNodeWeight 30 26 : ℤ) * pairsWide1250 velCrossLitP30N26 +
      (gramNodeWeight 30 27 : ℤ) * pairsWide1250 velCrossLitP30N27 +
      (gramNodeWeight 30 28 : ℤ) * pairsWide1250 velCrossLitP30N28 +
      (gramNodeWeight 30 29 : ℤ) * pairsWide1250 velCrossLitP30N29 +
      (gramNodeWeight 30 30 : ℤ) * pairsWide1250 velCrossLitP30N30 +
      (gramNodeWeight 30 31 : ℤ) * pairsWide1250 velCrossLitP30N31 +
      zBias 256 1250))

/-- The panel `30` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP30 :
    (velCrossPanelLitP30 : ℤ) = velCrossPanelSum velKernel 30 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP30N0, velCrossP30N1, velCrossP30N2, velCrossP30N3,
    velCrossP30N4, velCrossP30N5, velCrossP30N6, velCrossP30N7,
    velCrossP30N8, velCrossP30N9, velCrossP30N10, velCrossP30N11,
    velCrossP30N12, velCrossP30N13, velCrossP30N14, velCrossP30N15,
    velCrossP30N16, velCrossP30N17, velCrossP30N18, velCrossP30N19,
    velCrossP30N20, velCrossP30N21, velCrossP30N22, velCrossP30N23,
    velCrossP30N24, velCrossP30N25, velCrossP30N26, velCrossP30N27,
    velCrossP30N28, velCrossP30N29, velCrossP30N30, velCrossP30N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
