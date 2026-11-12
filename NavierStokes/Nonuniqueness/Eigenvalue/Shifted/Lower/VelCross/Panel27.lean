/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P27G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `27`

The flags of the `32` nodes of panel `27` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `27`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP27 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP27N0, velCrossFlagP27N1, velCrossFlagP27N2, velCrossFlagP27N3,
    velCrossFlagP27N4, velCrossFlagP27N5, velCrossFlagP27N6, velCrossFlagP27N7,
    velCrossFlagP27N8, velCrossFlagP27N9, velCrossFlagP27N10, velCrossFlagP27N11,
    velCrossFlagP27N12, velCrossFlagP27N13, velCrossFlagP27N14, velCrossFlagP27N15,
    velCrossFlagP27N16, velCrossFlagP27N17, velCrossFlagP27N18, velCrossFlagP27N19,
    velCrossFlagP27N20, velCrossFlagP27N21, velCrossFlagP27N22, velCrossFlagP27N23,
    velCrossFlagP27N24, velCrossFlagP27N25, velCrossFlagP27N26, velCrossFlagP27N27,
    velCrossFlagP27N28, velCrossFlagP27N29, velCrossFlagP27N30, velCrossFlagP27N31]

/-- The pair rows of the `32` nodes of panel `27` with the node weights, plus the bias. -/
def velCrossPanelLitP27 : ℕ := precomputed% 40000 0xe262249370e8e53f
  computed_nat% (Int.toNat (
      (gramNodeWeight 27 0 : ℤ) * pairsWide1250 velCrossLitP27N0 +
      (gramNodeWeight 27 1 : ℤ) * pairsWide1250 velCrossLitP27N1 +
      (gramNodeWeight 27 2 : ℤ) * pairsWide1250 velCrossLitP27N2 +
      (gramNodeWeight 27 3 : ℤ) * pairsWide1250 velCrossLitP27N3 +
      (gramNodeWeight 27 4 : ℤ) * pairsWide1250 velCrossLitP27N4 +
      (gramNodeWeight 27 5 : ℤ) * pairsWide1250 velCrossLitP27N5 +
      (gramNodeWeight 27 6 : ℤ) * pairsWide1250 velCrossLitP27N6 +
      (gramNodeWeight 27 7 : ℤ) * pairsWide1250 velCrossLitP27N7 +
      (gramNodeWeight 27 8 : ℤ) * pairsWide1250 velCrossLitP27N8 +
      (gramNodeWeight 27 9 : ℤ) * pairsWide1250 velCrossLitP27N9 +
      (gramNodeWeight 27 10 : ℤ) * pairsWide1250 velCrossLitP27N10 +
      (gramNodeWeight 27 11 : ℤ) * pairsWide1250 velCrossLitP27N11 +
      (gramNodeWeight 27 12 : ℤ) * pairsWide1250 velCrossLitP27N12 +
      (gramNodeWeight 27 13 : ℤ) * pairsWide1250 velCrossLitP27N13 +
      (gramNodeWeight 27 14 : ℤ) * pairsWide1250 velCrossLitP27N14 +
      (gramNodeWeight 27 15 : ℤ) * pairsWide1250 velCrossLitP27N15 +
      (gramNodeWeight 27 16 : ℤ) * pairsWide1250 velCrossLitP27N16 +
      (gramNodeWeight 27 17 : ℤ) * pairsWide1250 velCrossLitP27N17 +
      (gramNodeWeight 27 18 : ℤ) * pairsWide1250 velCrossLitP27N18 +
      (gramNodeWeight 27 19 : ℤ) * pairsWide1250 velCrossLitP27N19 +
      (gramNodeWeight 27 20 : ℤ) * pairsWide1250 velCrossLitP27N20 +
      (gramNodeWeight 27 21 : ℤ) * pairsWide1250 velCrossLitP27N21 +
      (gramNodeWeight 27 22 : ℤ) * pairsWide1250 velCrossLitP27N22 +
      (gramNodeWeight 27 23 : ℤ) * pairsWide1250 velCrossLitP27N23 +
      (gramNodeWeight 27 24 : ℤ) * pairsWide1250 velCrossLitP27N24 +
      (gramNodeWeight 27 25 : ℤ) * pairsWide1250 velCrossLitP27N25 +
      (gramNodeWeight 27 26 : ℤ) * pairsWide1250 velCrossLitP27N26 +
      (gramNodeWeight 27 27 : ℤ) * pairsWide1250 velCrossLitP27N27 +
      (gramNodeWeight 27 28 : ℤ) * pairsWide1250 velCrossLitP27N28 +
      (gramNodeWeight 27 29 : ℤ) * pairsWide1250 velCrossLitP27N29 +
      (gramNodeWeight 27 30 : ℤ) * pairsWide1250 velCrossLitP27N30 +
      (gramNodeWeight 27 31 : ℤ) * pairsWide1250 velCrossLitP27N31 +
      zBias 256 1250))

/-- The panel `27` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP27 :
    (velCrossPanelLitP27 : ℤ) = velCrossPanelSum velKernel 27 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP27N0, velCrossP27N1, velCrossP27N2, velCrossP27N3,
    velCrossP27N4, velCrossP27N5, velCrossP27N6, velCrossP27N7,
    velCrossP27N8, velCrossP27N9, velCrossP27N10, velCrossP27N11,
    velCrossP27N12, velCrossP27N13, velCrossP27N14, velCrossP27N15,
    velCrossP27N16, velCrossP27N17, velCrossP27N18, velCrossP27N19,
    velCrossP27N20, velCrossP27N21, velCrossP27N22, velCrossP27N23,
    velCrossP27N24, velCrossP27N25, velCrossP27N26, velCrossP27N27,
    velCrossP27N28, velCrossP27N29, velCrossP27N30, velCrossP27N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
