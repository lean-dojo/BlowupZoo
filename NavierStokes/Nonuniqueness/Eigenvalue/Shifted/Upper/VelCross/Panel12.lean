/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P12G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `12`

The flags of the `32` nodes of panel `12` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `12`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP12 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP12N0, velCrossFlagP12N1, velCrossFlagP12N2, velCrossFlagP12N3,
    velCrossFlagP12N4, velCrossFlagP12N5, velCrossFlagP12N6, velCrossFlagP12N7,
    velCrossFlagP12N8, velCrossFlagP12N9, velCrossFlagP12N10, velCrossFlagP12N11,
    velCrossFlagP12N12, velCrossFlagP12N13, velCrossFlagP12N14, velCrossFlagP12N15,
    velCrossFlagP12N16, velCrossFlagP12N17, velCrossFlagP12N18, velCrossFlagP12N19,
    velCrossFlagP12N20, velCrossFlagP12N21, velCrossFlagP12N22, velCrossFlagP12N23,
    velCrossFlagP12N24, velCrossFlagP12N25, velCrossFlagP12N26, velCrossFlagP12N27,
    velCrossFlagP12N28, velCrossFlagP12N29, velCrossFlagP12N30, velCrossFlagP12N31]

/-- The pair rows of the `32` nodes of panel `12` with the node weights, plus the bias. -/
def velCrossPanelLitP12 : ℕ := precomputed% 40000 0x96d27478e0cbb857
  computed_nat% (Int.toNat (
      (gramNodeWeight 12 0 : ℤ) * pairsWide1250 velCrossLitP12N0 +
      (gramNodeWeight 12 1 : ℤ) * pairsWide1250 velCrossLitP12N1 +
      (gramNodeWeight 12 2 : ℤ) * pairsWide1250 velCrossLitP12N2 +
      (gramNodeWeight 12 3 : ℤ) * pairsWide1250 velCrossLitP12N3 +
      (gramNodeWeight 12 4 : ℤ) * pairsWide1250 velCrossLitP12N4 +
      (gramNodeWeight 12 5 : ℤ) * pairsWide1250 velCrossLitP12N5 +
      (gramNodeWeight 12 6 : ℤ) * pairsWide1250 velCrossLitP12N6 +
      (gramNodeWeight 12 7 : ℤ) * pairsWide1250 velCrossLitP12N7 +
      (gramNodeWeight 12 8 : ℤ) * pairsWide1250 velCrossLitP12N8 +
      (gramNodeWeight 12 9 : ℤ) * pairsWide1250 velCrossLitP12N9 +
      (gramNodeWeight 12 10 : ℤ) * pairsWide1250 velCrossLitP12N10 +
      (gramNodeWeight 12 11 : ℤ) * pairsWide1250 velCrossLitP12N11 +
      (gramNodeWeight 12 12 : ℤ) * pairsWide1250 velCrossLitP12N12 +
      (gramNodeWeight 12 13 : ℤ) * pairsWide1250 velCrossLitP12N13 +
      (gramNodeWeight 12 14 : ℤ) * pairsWide1250 velCrossLitP12N14 +
      (gramNodeWeight 12 15 : ℤ) * pairsWide1250 velCrossLitP12N15 +
      (gramNodeWeight 12 16 : ℤ) * pairsWide1250 velCrossLitP12N16 +
      (gramNodeWeight 12 17 : ℤ) * pairsWide1250 velCrossLitP12N17 +
      (gramNodeWeight 12 18 : ℤ) * pairsWide1250 velCrossLitP12N18 +
      (gramNodeWeight 12 19 : ℤ) * pairsWide1250 velCrossLitP12N19 +
      (gramNodeWeight 12 20 : ℤ) * pairsWide1250 velCrossLitP12N20 +
      (gramNodeWeight 12 21 : ℤ) * pairsWide1250 velCrossLitP12N21 +
      (gramNodeWeight 12 22 : ℤ) * pairsWide1250 velCrossLitP12N22 +
      (gramNodeWeight 12 23 : ℤ) * pairsWide1250 velCrossLitP12N23 +
      (gramNodeWeight 12 24 : ℤ) * pairsWide1250 velCrossLitP12N24 +
      (gramNodeWeight 12 25 : ℤ) * pairsWide1250 velCrossLitP12N25 +
      (gramNodeWeight 12 26 : ℤ) * pairsWide1250 velCrossLitP12N26 +
      (gramNodeWeight 12 27 : ℤ) * pairsWide1250 velCrossLitP12N27 +
      (gramNodeWeight 12 28 : ℤ) * pairsWide1250 velCrossLitP12N28 +
      (gramNodeWeight 12 29 : ℤ) * pairsWide1250 velCrossLitP12N29 +
      (gramNodeWeight 12 30 : ℤ) * pairsWide1250 velCrossLitP12N30 +
      (gramNodeWeight 12 31 : ℤ) * pairsWide1250 velCrossLitP12N31 +
      zBias 256 1250))

/-- The panel `12` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP12 :
    (velCrossPanelLitP12 : ℤ) = velCrossPanelSum velKernel 12 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP12N0, velCrossP12N1, velCrossP12N2, velCrossP12N3,
    velCrossP12N4, velCrossP12N5, velCrossP12N6, velCrossP12N7,
    velCrossP12N8, velCrossP12N9, velCrossP12N10, velCrossP12N11,
    velCrossP12N12, velCrossP12N13, velCrossP12N14, velCrossP12N15,
    velCrossP12N16, velCrossP12N17, velCrossP12N18, velCrossP12N19,
    velCrossP12N20, velCrossP12N21, velCrossP12N22, velCrossP12N23,
    velCrossP12N24, velCrossP12N25, velCrossP12N26, velCrossP12N27,
    velCrossP12N28, velCrossP12N29, velCrossP12N30, velCrossP12N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
