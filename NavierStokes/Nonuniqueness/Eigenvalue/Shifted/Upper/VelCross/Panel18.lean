/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P18G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `18`

The flags of the `32` nodes of panel `18` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `18`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP18 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP18N0, velCrossFlagP18N1, velCrossFlagP18N2, velCrossFlagP18N3,
    velCrossFlagP18N4, velCrossFlagP18N5, velCrossFlagP18N6, velCrossFlagP18N7,
    velCrossFlagP18N8, velCrossFlagP18N9, velCrossFlagP18N10, velCrossFlagP18N11,
    velCrossFlagP18N12, velCrossFlagP18N13, velCrossFlagP18N14, velCrossFlagP18N15,
    velCrossFlagP18N16, velCrossFlagP18N17, velCrossFlagP18N18, velCrossFlagP18N19,
    velCrossFlagP18N20, velCrossFlagP18N21, velCrossFlagP18N22, velCrossFlagP18N23,
    velCrossFlagP18N24, velCrossFlagP18N25, velCrossFlagP18N26, velCrossFlagP18N27,
    velCrossFlagP18N28, velCrossFlagP18N29, velCrossFlagP18N30, velCrossFlagP18N31]

/-- The pair rows of the `32` nodes of panel `18` with the node weights, plus the bias. -/
def velCrossPanelLitP18 : ℕ := precomputed% 40000 0x115131fb105f699a
  computed_nat% (Int.toNat (
      (gramNodeWeight 18 0 : ℤ) * pairsWide1250 velCrossLitP18N0 +
      (gramNodeWeight 18 1 : ℤ) * pairsWide1250 velCrossLitP18N1 +
      (gramNodeWeight 18 2 : ℤ) * pairsWide1250 velCrossLitP18N2 +
      (gramNodeWeight 18 3 : ℤ) * pairsWide1250 velCrossLitP18N3 +
      (gramNodeWeight 18 4 : ℤ) * pairsWide1250 velCrossLitP18N4 +
      (gramNodeWeight 18 5 : ℤ) * pairsWide1250 velCrossLitP18N5 +
      (gramNodeWeight 18 6 : ℤ) * pairsWide1250 velCrossLitP18N6 +
      (gramNodeWeight 18 7 : ℤ) * pairsWide1250 velCrossLitP18N7 +
      (gramNodeWeight 18 8 : ℤ) * pairsWide1250 velCrossLitP18N8 +
      (gramNodeWeight 18 9 : ℤ) * pairsWide1250 velCrossLitP18N9 +
      (gramNodeWeight 18 10 : ℤ) * pairsWide1250 velCrossLitP18N10 +
      (gramNodeWeight 18 11 : ℤ) * pairsWide1250 velCrossLitP18N11 +
      (gramNodeWeight 18 12 : ℤ) * pairsWide1250 velCrossLitP18N12 +
      (gramNodeWeight 18 13 : ℤ) * pairsWide1250 velCrossLitP18N13 +
      (gramNodeWeight 18 14 : ℤ) * pairsWide1250 velCrossLitP18N14 +
      (gramNodeWeight 18 15 : ℤ) * pairsWide1250 velCrossLitP18N15 +
      (gramNodeWeight 18 16 : ℤ) * pairsWide1250 velCrossLitP18N16 +
      (gramNodeWeight 18 17 : ℤ) * pairsWide1250 velCrossLitP18N17 +
      (gramNodeWeight 18 18 : ℤ) * pairsWide1250 velCrossLitP18N18 +
      (gramNodeWeight 18 19 : ℤ) * pairsWide1250 velCrossLitP18N19 +
      (gramNodeWeight 18 20 : ℤ) * pairsWide1250 velCrossLitP18N20 +
      (gramNodeWeight 18 21 : ℤ) * pairsWide1250 velCrossLitP18N21 +
      (gramNodeWeight 18 22 : ℤ) * pairsWide1250 velCrossLitP18N22 +
      (gramNodeWeight 18 23 : ℤ) * pairsWide1250 velCrossLitP18N23 +
      (gramNodeWeight 18 24 : ℤ) * pairsWide1250 velCrossLitP18N24 +
      (gramNodeWeight 18 25 : ℤ) * pairsWide1250 velCrossLitP18N25 +
      (gramNodeWeight 18 26 : ℤ) * pairsWide1250 velCrossLitP18N26 +
      (gramNodeWeight 18 27 : ℤ) * pairsWide1250 velCrossLitP18N27 +
      (gramNodeWeight 18 28 : ℤ) * pairsWide1250 velCrossLitP18N28 +
      (gramNodeWeight 18 29 : ℤ) * pairsWide1250 velCrossLitP18N29 +
      (gramNodeWeight 18 30 : ℤ) * pairsWide1250 velCrossLitP18N30 +
      (gramNodeWeight 18 31 : ℤ) * pairsWide1250 velCrossLitP18N31 +
      zBias 256 1250))

/-- The panel `18` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP18 :
    (velCrossPanelLitP18 : ℤ) = velCrossPanelSum velKernel 18 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP18N0, velCrossP18N1, velCrossP18N2, velCrossP18N3,
    velCrossP18N4, velCrossP18N5, velCrossP18N6, velCrossP18N7,
    velCrossP18N8, velCrossP18N9, velCrossP18N10, velCrossP18N11,
    velCrossP18N12, velCrossP18N13, velCrossP18N14, velCrossP18N15,
    velCrossP18N16, velCrossP18N17, velCrossP18N18, velCrossP18N19,
    velCrossP18N20, velCrossP18N21, velCrossP18N22, velCrossP18N23,
    velCrossP18N24, velCrossP18N25, velCrossP18N26, velCrossP18N27,
    velCrossP18N28, velCrossP18N29, velCrossP18N30, velCrossP18N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
