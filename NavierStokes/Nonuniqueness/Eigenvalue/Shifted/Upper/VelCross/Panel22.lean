/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P22G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `22`

The flags of the `32` nodes of panel `22` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `22`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP22 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP22N0, velCrossFlagP22N1, velCrossFlagP22N2, velCrossFlagP22N3,
    velCrossFlagP22N4, velCrossFlagP22N5, velCrossFlagP22N6, velCrossFlagP22N7,
    velCrossFlagP22N8, velCrossFlagP22N9, velCrossFlagP22N10, velCrossFlagP22N11,
    velCrossFlagP22N12, velCrossFlagP22N13, velCrossFlagP22N14, velCrossFlagP22N15,
    velCrossFlagP22N16, velCrossFlagP22N17, velCrossFlagP22N18, velCrossFlagP22N19,
    velCrossFlagP22N20, velCrossFlagP22N21, velCrossFlagP22N22, velCrossFlagP22N23,
    velCrossFlagP22N24, velCrossFlagP22N25, velCrossFlagP22N26, velCrossFlagP22N27,
    velCrossFlagP22N28, velCrossFlagP22N29, velCrossFlagP22N30, velCrossFlagP22N31]

/-- The pair rows of the `32` nodes of panel `22` with the node weights, plus the bias. -/
def velCrossPanelLitP22 : ℕ := precomputed% 40000 0xe09d6e4472dac3f9
  computed_nat% (Int.toNat (
      (gramNodeWeight 22 0 : ℤ) * pairsWide1250 velCrossLitP22N0 +
      (gramNodeWeight 22 1 : ℤ) * pairsWide1250 velCrossLitP22N1 +
      (gramNodeWeight 22 2 : ℤ) * pairsWide1250 velCrossLitP22N2 +
      (gramNodeWeight 22 3 : ℤ) * pairsWide1250 velCrossLitP22N3 +
      (gramNodeWeight 22 4 : ℤ) * pairsWide1250 velCrossLitP22N4 +
      (gramNodeWeight 22 5 : ℤ) * pairsWide1250 velCrossLitP22N5 +
      (gramNodeWeight 22 6 : ℤ) * pairsWide1250 velCrossLitP22N6 +
      (gramNodeWeight 22 7 : ℤ) * pairsWide1250 velCrossLitP22N7 +
      (gramNodeWeight 22 8 : ℤ) * pairsWide1250 velCrossLitP22N8 +
      (gramNodeWeight 22 9 : ℤ) * pairsWide1250 velCrossLitP22N9 +
      (gramNodeWeight 22 10 : ℤ) * pairsWide1250 velCrossLitP22N10 +
      (gramNodeWeight 22 11 : ℤ) * pairsWide1250 velCrossLitP22N11 +
      (gramNodeWeight 22 12 : ℤ) * pairsWide1250 velCrossLitP22N12 +
      (gramNodeWeight 22 13 : ℤ) * pairsWide1250 velCrossLitP22N13 +
      (gramNodeWeight 22 14 : ℤ) * pairsWide1250 velCrossLitP22N14 +
      (gramNodeWeight 22 15 : ℤ) * pairsWide1250 velCrossLitP22N15 +
      (gramNodeWeight 22 16 : ℤ) * pairsWide1250 velCrossLitP22N16 +
      (gramNodeWeight 22 17 : ℤ) * pairsWide1250 velCrossLitP22N17 +
      (gramNodeWeight 22 18 : ℤ) * pairsWide1250 velCrossLitP22N18 +
      (gramNodeWeight 22 19 : ℤ) * pairsWide1250 velCrossLitP22N19 +
      (gramNodeWeight 22 20 : ℤ) * pairsWide1250 velCrossLitP22N20 +
      (gramNodeWeight 22 21 : ℤ) * pairsWide1250 velCrossLitP22N21 +
      (gramNodeWeight 22 22 : ℤ) * pairsWide1250 velCrossLitP22N22 +
      (gramNodeWeight 22 23 : ℤ) * pairsWide1250 velCrossLitP22N23 +
      (gramNodeWeight 22 24 : ℤ) * pairsWide1250 velCrossLitP22N24 +
      (gramNodeWeight 22 25 : ℤ) * pairsWide1250 velCrossLitP22N25 +
      (gramNodeWeight 22 26 : ℤ) * pairsWide1250 velCrossLitP22N26 +
      (gramNodeWeight 22 27 : ℤ) * pairsWide1250 velCrossLitP22N27 +
      (gramNodeWeight 22 28 : ℤ) * pairsWide1250 velCrossLitP22N28 +
      (gramNodeWeight 22 29 : ℤ) * pairsWide1250 velCrossLitP22N29 +
      (gramNodeWeight 22 30 : ℤ) * pairsWide1250 velCrossLitP22N30 +
      (gramNodeWeight 22 31 : ℤ) * pairsWide1250 velCrossLitP22N31 +
      zBias 256 1250))

/-- The panel `22` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP22 :
    (velCrossPanelLitP22 : ℤ) = velCrossPanelSum velKernel 22 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP22N0, velCrossP22N1, velCrossP22N2, velCrossP22N3,
    velCrossP22N4, velCrossP22N5, velCrossP22N6, velCrossP22N7,
    velCrossP22N8, velCrossP22N9, velCrossP22N10, velCrossP22N11,
    velCrossP22N12, velCrossP22N13, velCrossP22N14, velCrossP22N15,
    velCrossP22N16, velCrossP22N17, velCrossP22N18, velCrossP22N19,
    velCrossP22N20, velCrossP22N21, velCrossP22N22, velCrossP22N23,
    velCrossP22N24, velCrossP22N25, velCrossP22N26, velCrossP22N27,
    velCrossP22N28, velCrossP22N29, velCrossP22N30, velCrossP22N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
