/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P31G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `31`

The flags of the `32` nodes of panel `31` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `31`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP31 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP31N0, velCrossFlagP31N1, velCrossFlagP31N2, velCrossFlagP31N3,
    velCrossFlagP31N4, velCrossFlagP31N5, velCrossFlagP31N6, velCrossFlagP31N7,
    velCrossFlagP31N8, velCrossFlagP31N9, velCrossFlagP31N10, velCrossFlagP31N11,
    velCrossFlagP31N12, velCrossFlagP31N13, velCrossFlagP31N14, velCrossFlagP31N15,
    velCrossFlagP31N16, velCrossFlagP31N17, velCrossFlagP31N18, velCrossFlagP31N19,
    velCrossFlagP31N20, velCrossFlagP31N21, velCrossFlagP31N22, velCrossFlagP31N23,
    velCrossFlagP31N24, velCrossFlagP31N25, velCrossFlagP31N26, velCrossFlagP31N27,
    velCrossFlagP31N28, velCrossFlagP31N29, velCrossFlagP31N30, velCrossFlagP31N31]

/-- The pair rows of the `32` nodes of panel `31` with the node weights, plus the bias. -/
def velCrossPanelLitP31 : ℕ := precomputed% 40000 0x61cb9f955900cd8f
  computed_nat% (Int.toNat (
      (gramNodeWeight 31 0 : ℤ) * pairsWide1250 velCrossLitP31N0 +
      (gramNodeWeight 31 1 : ℤ) * pairsWide1250 velCrossLitP31N1 +
      (gramNodeWeight 31 2 : ℤ) * pairsWide1250 velCrossLitP31N2 +
      (gramNodeWeight 31 3 : ℤ) * pairsWide1250 velCrossLitP31N3 +
      (gramNodeWeight 31 4 : ℤ) * pairsWide1250 velCrossLitP31N4 +
      (gramNodeWeight 31 5 : ℤ) * pairsWide1250 velCrossLitP31N5 +
      (gramNodeWeight 31 6 : ℤ) * pairsWide1250 velCrossLitP31N6 +
      (gramNodeWeight 31 7 : ℤ) * pairsWide1250 velCrossLitP31N7 +
      (gramNodeWeight 31 8 : ℤ) * pairsWide1250 velCrossLitP31N8 +
      (gramNodeWeight 31 9 : ℤ) * pairsWide1250 velCrossLitP31N9 +
      (gramNodeWeight 31 10 : ℤ) * pairsWide1250 velCrossLitP31N10 +
      (gramNodeWeight 31 11 : ℤ) * pairsWide1250 velCrossLitP31N11 +
      (gramNodeWeight 31 12 : ℤ) * pairsWide1250 velCrossLitP31N12 +
      (gramNodeWeight 31 13 : ℤ) * pairsWide1250 velCrossLitP31N13 +
      (gramNodeWeight 31 14 : ℤ) * pairsWide1250 velCrossLitP31N14 +
      (gramNodeWeight 31 15 : ℤ) * pairsWide1250 velCrossLitP31N15 +
      (gramNodeWeight 31 16 : ℤ) * pairsWide1250 velCrossLitP31N16 +
      (gramNodeWeight 31 17 : ℤ) * pairsWide1250 velCrossLitP31N17 +
      (gramNodeWeight 31 18 : ℤ) * pairsWide1250 velCrossLitP31N18 +
      (gramNodeWeight 31 19 : ℤ) * pairsWide1250 velCrossLitP31N19 +
      (gramNodeWeight 31 20 : ℤ) * pairsWide1250 velCrossLitP31N20 +
      (gramNodeWeight 31 21 : ℤ) * pairsWide1250 velCrossLitP31N21 +
      (gramNodeWeight 31 22 : ℤ) * pairsWide1250 velCrossLitP31N22 +
      (gramNodeWeight 31 23 : ℤ) * pairsWide1250 velCrossLitP31N23 +
      (gramNodeWeight 31 24 : ℤ) * pairsWide1250 velCrossLitP31N24 +
      (gramNodeWeight 31 25 : ℤ) * pairsWide1250 velCrossLitP31N25 +
      (gramNodeWeight 31 26 : ℤ) * pairsWide1250 velCrossLitP31N26 +
      (gramNodeWeight 31 27 : ℤ) * pairsWide1250 velCrossLitP31N27 +
      (gramNodeWeight 31 28 : ℤ) * pairsWide1250 velCrossLitP31N28 +
      (gramNodeWeight 31 29 : ℤ) * pairsWide1250 velCrossLitP31N29 +
      (gramNodeWeight 31 30 : ℤ) * pairsWide1250 velCrossLitP31N30 +
      (gramNodeWeight 31 31 : ℤ) * pairsWide1250 velCrossLitP31N31 +
      zBias 256 1250))

/-- The panel `31` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP31 :
    (velCrossPanelLitP31 : ℤ) = velCrossPanelSum velKernel 31 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP31N0, velCrossP31N1, velCrossP31N2, velCrossP31N3,
    velCrossP31N4, velCrossP31N5, velCrossP31N6, velCrossP31N7,
    velCrossP31N8, velCrossP31N9, velCrossP31N10, velCrossP31N11,
    velCrossP31N12, velCrossP31N13, velCrossP31N14, velCrossP31N15,
    velCrossP31N16, velCrossP31N17, velCrossP31N18, velCrossP31N19,
    velCrossP31N20, velCrossP31N21, velCrossP31N22, velCrossP31N23,
    velCrossP31N24, velCrossP31N25, velCrossP31N26, velCrossP31N27,
    velCrossP31N28, velCrossP31N29, velCrossP31N30, velCrossP31N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
