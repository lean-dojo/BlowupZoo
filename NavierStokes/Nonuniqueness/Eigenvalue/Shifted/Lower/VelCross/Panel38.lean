/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Lower.VelCross.P38G3

/-!
# The cross kernel against the frozen velocities of the lower family on panel `38`

The flags of the `32` nodes of panel `38` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Lower

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `38`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP38 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP38N0, velCrossFlagP38N1, velCrossFlagP38N2, velCrossFlagP38N3,
    velCrossFlagP38N4, velCrossFlagP38N5, velCrossFlagP38N6, velCrossFlagP38N7,
    velCrossFlagP38N8, velCrossFlagP38N9, velCrossFlagP38N10, velCrossFlagP38N11,
    velCrossFlagP38N12, velCrossFlagP38N13, velCrossFlagP38N14, velCrossFlagP38N15,
    velCrossFlagP38N16, velCrossFlagP38N17, velCrossFlagP38N18, velCrossFlagP38N19,
    velCrossFlagP38N20, velCrossFlagP38N21, velCrossFlagP38N22, velCrossFlagP38N23,
    velCrossFlagP38N24, velCrossFlagP38N25, velCrossFlagP38N26, velCrossFlagP38N27,
    velCrossFlagP38N28, velCrossFlagP38N29, velCrossFlagP38N30, velCrossFlagP38N31]

/-- The pair rows of the `32` nodes of panel `38` with the node weights, plus the bias. -/
def velCrossPanelLitP38 : ℕ := precomputed% 40000 0x0fb7098a3291eb74
  computed_nat% (Int.toNat (
      (gramNodeWeight 38 0 : ℤ) * pairsWide1250 velCrossLitP38N0 +
      (gramNodeWeight 38 1 : ℤ) * pairsWide1250 velCrossLitP38N1 +
      (gramNodeWeight 38 2 : ℤ) * pairsWide1250 velCrossLitP38N2 +
      (gramNodeWeight 38 3 : ℤ) * pairsWide1250 velCrossLitP38N3 +
      (gramNodeWeight 38 4 : ℤ) * pairsWide1250 velCrossLitP38N4 +
      (gramNodeWeight 38 5 : ℤ) * pairsWide1250 velCrossLitP38N5 +
      (gramNodeWeight 38 6 : ℤ) * pairsWide1250 velCrossLitP38N6 +
      (gramNodeWeight 38 7 : ℤ) * pairsWide1250 velCrossLitP38N7 +
      (gramNodeWeight 38 8 : ℤ) * pairsWide1250 velCrossLitP38N8 +
      (gramNodeWeight 38 9 : ℤ) * pairsWide1250 velCrossLitP38N9 +
      (gramNodeWeight 38 10 : ℤ) * pairsWide1250 velCrossLitP38N10 +
      (gramNodeWeight 38 11 : ℤ) * pairsWide1250 velCrossLitP38N11 +
      (gramNodeWeight 38 12 : ℤ) * pairsWide1250 velCrossLitP38N12 +
      (gramNodeWeight 38 13 : ℤ) * pairsWide1250 velCrossLitP38N13 +
      (gramNodeWeight 38 14 : ℤ) * pairsWide1250 velCrossLitP38N14 +
      (gramNodeWeight 38 15 : ℤ) * pairsWide1250 velCrossLitP38N15 +
      (gramNodeWeight 38 16 : ℤ) * pairsWide1250 velCrossLitP38N16 +
      (gramNodeWeight 38 17 : ℤ) * pairsWide1250 velCrossLitP38N17 +
      (gramNodeWeight 38 18 : ℤ) * pairsWide1250 velCrossLitP38N18 +
      (gramNodeWeight 38 19 : ℤ) * pairsWide1250 velCrossLitP38N19 +
      (gramNodeWeight 38 20 : ℤ) * pairsWide1250 velCrossLitP38N20 +
      (gramNodeWeight 38 21 : ℤ) * pairsWide1250 velCrossLitP38N21 +
      (gramNodeWeight 38 22 : ℤ) * pairsWide1250 velCrossLitP38N22 +
      (gramNodeWeight 38 23 : ℤ) * pairsWide1250 velCrossLitP38N23 +
      (gramNodeWeight 38 24 : ℤ) * pairsWide1250 velCrossLitP38N24 +
      (gramNodeWeight 38 25 : ℤ) * pairsWide1250 velCrossLitP38N25 +
      (gramNodeWeight 38 26 : ℤ) * pairsWide1250 velCrossLitP38N26 +
      (gramNodeWeight 38 27 : ℤ) * pairsWide1250 velCrossLitP38N27 +
      (gramNodeWeight 38 28 : ℤ) * pairsWide1250 velCrossLitP38N28 +
      (gramNodeWeight 38 29 : ℤ) * pairsWide1250 velCrossLitP38N29 +
      (gramNodeWeight 38 30 : ℤ) * pairsWide1250 velCrossLitP38N30 +
      (gramNodeWeight 38 31 : ℤ) * pairsWide1250 velCrossLitP38N31 +
      zBias 256 1250))

/-- The panel `38` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP38 :
    (velCrossPanelLitP38 : ℤ) = velCrossPanelSum velKernel 38 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP38N0, velCrossP38N1, velCrossP38N2, velCrossP38N3,
    velCrossP38N4, velCrossP38N5, velCrossP38N6, velCrossP38N7,
    velCrossP38N8, velCrossP38N9, velCrossP38N10, velCrossP38N11,
    velCrossP38N12, velCrossP38N13, velCrossP38N14, velCrossP38N15,
    velCrossP38N16, velCrossP38N17, velCrossP38N18, velCrossP38N19,
    velCrossP38N20, velCrossP38N21, velCrossP38N22, velCrossP38N23,
    velCrossP38N24, velCrossP38N25, velCrossP38N26, velCrossP38N27,
    velCrossP38N28, velCrossP38N29, velCrossP38N30, velCrossP38N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Lower
