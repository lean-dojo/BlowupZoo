/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P37G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `37`

The flags of the `32` nodes of panel `37` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `37`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP37 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP37N0, velCrossFlagP37N1, velCrossFlagP37N2, velCrossFlagP37N3,
    velCrossFlagP37N4, velCrossFlagP37N5, velCrossFlagP37N6, velCrossFlagP37N7,
    velCrossFlagP37N8, velCrossFlagP37N9, velCrossFlagP37N10, velCrossFlagP37N11,
    velCrossFlagP37N12, velCrossFlagP37N13, velCrossFlagP37N14, velCrossFlagP37N15,
    velCrossFlagP37N16, velCrossFlagP37N17, velCrossFlagP37N18, velCrossFlagP37N19,
    velCrossFlagP37N20, velCrossFlagP37N21, velCrossFlagP37N22, velCrossFlagP37N23,
    velCrossFlagP37N24, velCrossFlagP37N25, velCrossFlagP37N26, velCrossFlagP37N27,
    velCrossFlagP37N28, velCrossFlagP37N29, velCrossFlagP37N30, velCrossFlagP37N31]

/-- The pair rows of the `32` nodes of panel `37` with the node weights, plus the bias. -/
def velCrossPanelLitP37 : ℕ := precomputed% 40000 0xab89065df8410f1f
  computed_nat% (Int.toNat (
      (gramNodeWeight 37 0 : ℤ) * pairsWide1250 velCrossLitP37N0 +
      (gramNodeWeight 37 1 : ℤ) * pairsWide1250 velCrossLitP37N1 +
      (gramNodeWeight 37 2 : ℤ) * pairsWide1250 velCrossLitP37N2 +
      (gramNodeWeight 37 3 : ℤ) * pairsWide1250 velCrossLitP37N3 +
      (gramNodeWeight 37 4 : ℤ) * pairsWide1250 velCrossLitP37N4 +
      (gramNodeWeight 37 5 : ℤ) * pairsWide1250 velCrossLitP37N5 +
      (gramNodeWeight 37 6 : ℤ) * pairsWide1250 velCrossLitP37N6 +
      (gramNodeWeight 37 7 : ℤ) * pairsWide1250 velCrossLitP37N7 +
      (gramNodeWeight 37 8 : ℤ) * pairsWide1250 velCrossLitP37N8 +
      (gramNodeWeight 37 9 : ℤ) * pairsWide1250 velCrossLitP37N9 +
      (gramNodeWeight 37 10 : ℤ) * pairsWide1250 velCrossLitP37N10 +
      (gramNodeWeight 37 11 : ℤ) * pairsWide1250 velCrossLitP37N11 +
      (gramNodeWeight 37 12 : ℤ) * pairsWide1250 velCrossLitP37N12 +
      (gramNodeWeight 37 13 : ℤ) * pairsWide1250 velCrossLitP37N13 +
      (gramNodeWeight 37 14 : ℤ) * pairsWide1250 velCrossLitP37N14 +
      (gramNodeWeight 37 15 : ℤ) * pairsWide1250 velCrossLitP37N15 +
      (gramNodeWeight 37 16 : ℤ) * pairsWide1250 velCrossLitP37N16 +
      (gramNodeWeight 37 17 : ℤ) * pairsWide1250 velCrossLitP37N17 +
      (gramNodeWeight 37 18 : ℤ) * pairsWide1250 velCrossLitP37N18 +
      (gramNodeWeight 37 19 : ℤ) * pairsWide1250 velCrossLitP37N19 +
      (gramNodeWeight 37 20 : ℤ) * pairsWide1250 velCrossLitP37N20 +
      (gramNodeWeight 37 21 : ℤ) * pairsWide1250 velCrossLitP37N21 +
      (gramNodeWeight 37 22 : ℤ) * pairsWide1250 velCrossLitP37N22 +
      (gramNodeWeight 37 23 : ℤ) * pairsWide1250 velCrossLitP37N23 +
      (gramNodeWeight 37 24 : ℤ) * pairsWide1250 velCrossLitP37N24 +
      (gramNodeWeight 37 25 : ℤ) * pairsWide1250 velCrossLitP37N25 +
      (gramNodeWeight 37 26 : ℤ) * pairsWide1250 velCrossLitP37N26 +
      (gramNodeWeight 37 27 : ℤ) * pairsWide1250 velCrossLitP37N27 +
      (gramNodeWeight 37 28 : ℤ) * pairsWide1250 velCrossLitP37N28 +
      (gramNodeWeight 37 29 : ℤ) * pairsWide1250 velCrossLitP37N29 +
      (gramNodeWeight 37 30 : ℤ) * pairsWide1250 velCrossLitP37N30 +
      (gramNodeWeight 37 31 : ℤ) * pairsWide1250 velCrossLitP37N31 +
      zBias 256 1250))

/-- The panel `37` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP37 :
    (velCrossPanelLitP37 : ℤ) = velCrossPanelSum velKernel 37 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP37N0, velCrossP37N1, velCrossP37N2, velCrossP37N3,
    velCrossP37N4, velCrossP37N5, velCrossP37N6, velCrossP37N7,
    velCrossP37N8, velCrossP37N9, velCrossP37N10, velCrossP37N11,
    velCrossP37N12, velCrossP37N13, velCrossP37N14, velCrossP37N15,
    velCrossP37N16, velCrossP37N17, velCrossP37N18, velCrossP37N19,
    velCrossP37N20, velCrossP37N21, velCrossP37N22, velCrossP37N23,
    velCrossP37N24, velCrossP37N25, velCrossP37N26, velCrossP37N27,
    velCrossP37N28, velCrossP37N29, velCrossP37N30, velCrossP37N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
