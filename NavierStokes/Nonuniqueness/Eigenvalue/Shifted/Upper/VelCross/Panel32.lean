/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P32G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `32`

The flags of the `32` nodes of panel `32` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `32`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP32 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP32N0, velCrossFlagP32N1, velCrossFlagP32N2, velCrossFlagP32N3,
    velCrossFlagP32N4, velCrossFlagP32N5, velCrossFlagP32N6, velCrossFlagP32N7,
    velCrossFlagP32N8, velCrossFlagP32N9, velCrossFlagP32N10, velCrossFlagP32N11,
    velCrossFlagP32N12, velCrossFlagP32N13, velCrossFlagP32N14, velCrossFlagP32N15,
    velCrossFlagP32N16, velCrossFlagP32N17, velCrossFlagP32N18, velCrossFlagP32N19,
    velCrossFlagP32N20, velCrossFlagP32N21, velCrossFlagP32N22, velCrossFlagP32N23,
    velCrossFlagP32N24, velCrossFlagP32N25, velCrossFlagP32N26, velCrossFlagP32N27,
    velCrossFlagP32N28, velCrossFlagP32N29, velCrossFlagP32N30, velCrossFlagP32N31]

/-- The pair rows of the `32` nodes of panel `32` with the node weights, plus the bias. -/
def velCrossPanelLitP32 : ℕ := precomputed% 40000 0x3fb3a46195a3cbec
  computed_nat% (Int.toNat (
      (gramNodeWeight 32 0 : ℤ) * pairsWide1250 velCrossLitP32N0 +
      (gramNodeWeight 32 1 : ℤ) * pairsWide1250 velCrossLitP32N1 +
      (gramNodeWeight 32 2 : ℤ) * pairsWide1250 velCrossLitP32N2 +
      (gramNodeWeight 32 3 : ℤ) * pairsWide1250 velCrossLitP32N3 +
      (gramNodeWeight 32 4 : ℤ) * pairsWide1250 velCrossLitP32N4 +
      (gramNodeWeight 32 5 : ℤ) * pairsWide1250 velCrossLitP32N5 +
      (gramNodeWeight 32 6 : ℤ) * pairsWide1250 velCrossLitP32N6 +
      (gramNodeWeight 32 7 : ℤ) * pairsWide1250 velCrossLitP32N7 +
      (gramNodeWeight 32 8 : ℤ) * pairsWide1250 velCrossLitP32N8 +
      (gramNodeWeight 32 9 : ℤ) * pairsWide1250 velCrossLitP32N9 +
      (gramNodeWeight 32 10 : ℤ) * pairsWide1250 velCrossLitP32N10 +
      (gramNodeWeight 32 11 : ℤ) * pairsWide1250 velCrossLitP32N11 +
      (gramNodeWeight 32 12 : ℤ) * pairsWide1250 velCrossLitP32N12 +
      (gramNodeWeight 32 13 : ℤ) * pairsWide1250 velCrossLitP32N13 +
      (gramNodeWeight 32 14 : ℤ) * pairsWide1250 velCrossLitP32N14 +
      (gramNodeWeight 32 15 : ℤ) * pairsWide1250 velCrossLitP32N15 +
      (gramNodeWeight 32 16 : ℤ) * pairsWide1250 velCrossLitP32N16 +
      (gramNodeWeight 32 17 : ℤ) * pairsWide1250 velCrossLitP32N17 +
      (gramNodeWeight 32 18 : ℤ) * pairsWide1250 velCrossLitP32N18 +
      (gramNodeWeight 32 19 : ℤ) * pairsWide1250 velCrossLitP32N19 +
      (gramNodeWeight 32 20 : ℤ) * pairsWide1250 velCrossLitP32N20 +
      (gramNodeWeight 32 21 : ℤ) * pairsWide1250 velCrossLitP32N21 +
      (gramNodeWeight 32 22 : ℤ) * pairsWide1250 velCrossLitP32N22 +
      (gramNodeWeight 32 23 : ℤ) * pairsWide1250 velCrossLitP32N23 +
      (gramNodeWeight 32 24 : ℤ) * pairsWide1250 velCrossLitP32N24 +
      (gramNodeWeight 32 25 : ℤ) * pairsWide1250 velCrossLitP32N25 +
      (gramNodeWeight 32 26 : ℤ) * pairsWide1250 velCrossLitP32N26 +
      (gramNodeWeight 32 27 : ℤ) * pairsWide1250 velCrossLitP32N27 +
      (gramNodeWeight 32 28 : ℤ) * pairsWide1250 velCrossLitP32N28 +
      (gramNodeWeight 32 29 : ℤ) * pairsWide1250 velCrossLitP32N29 +
      (gramNodeWeight 32 30 : ℤ) * pairsWide1250 velCrossLitP32N30 +
      (gramNodeWeight 32 31 : ℤ) * pairsWide1250 velCrossLitP32N31 +
      zBias 256 1250))

/-- The panel `32` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP32 :
    (velCrossPanelLitP32 : ℤ) = velCrossPanelSum velKernel 32 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP32N0, velCrossP32N1, velCrossP32N2, velCrossP32N3,
    velCrossP32N4, velCrossP32N5, velCrossP32N6, velCrossP32N7,
    velCrossP32N8, velCrossP32N9, velCrossP32N10, velCrossP32N11,
    velCrossP32N12, velCrossP32N13, velCrossP32N14, velCrossP32N15,
    velCrossP32N16, velCrossP32N17, velCrossP32N18, velCrossP32N19,
    velCrossP32N20, velCrossP32N21, velCrossP32N22, velCrossP32N23,
    velCrossP32N24, velCrossP32N25, velCrossP32N26, velCrossP32N27,
    velCrossP32N28, velCrossP32N29, velCrossP32N30, velCrossP32N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
