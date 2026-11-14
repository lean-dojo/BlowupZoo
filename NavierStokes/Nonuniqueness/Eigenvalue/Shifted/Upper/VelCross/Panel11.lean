/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P11G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `11`

The flags of the `32` nodes of panel `11` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `11`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP11 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP11N0, velCrossFlagP11N1, velCrossFlagP11N2, velCrossFlagP11N3,
    velCrossFlagP11N4, velCrossFlagP11N5, velCrossFlagP11N6, velCrossFlagP11N7,
    velCrossFlagP11N8, velCrossFlagP11N9, velCrossFlagP11N10, velCrossFlagP11N11,
    velCrossFlagP11N12, velCrossFlagP11N13, velCrossFlagP11N14, velCrossFlagP11N15,
    velCrossFlagP11N16, velCrossFlagP11N17, velCrossFlagP11N18, velCrossFlagP11N19,
    velCrossFlagP11N20, velCrossFlagP11N21, velCrossFlagP11N22, velCrossFlagP11N23,
    velCrossFlagP11N24, velCrossFlagP11N25, velCrossFlagP11N26, velCrossFlagP11N27,
    velCrossFlagP11N28, velCrossFlagP11N29, velCrossFlagP11N30, velCrossFlagP11N31]

/-- The pair rows of the `32` nodes of panel `11` with the node weights, plus the bias. -/
def velCrossPanelLitP11 : ℕ := precomputed% 40000 0x0ce8ec7c44df6b53
  computed_nat% (Int.toNat (
      (gramNodeWeight 11 0 : ℤ) * pairsWide1250 velCrossLitP11N0 +
      (gramNodeWeight 11 1 : ℤ) * pairsWide1250 velCrossLitP11N1 +
      (gramNodeWeight 11 2 : ℤ) * pairsWide1250 velCrossLitP11N2 +
      (gramNodeWeight 11 3 : ℤ) * pairsWide1250 velCrossLitP11N3 +
      (gramNodeWeight 11 4 : ℤ) * pairsWide1250 velCrossLitP11N4 +
      (gramNodeWeight 11 5 : ℤ) * pairsWide1250 velCrossLitP11N5 +
      (gramNodeWeight 11 6 : ℤ) * pairsWide1250 velCrossLitP11N6 +
      (gramNodeWeight 11 7 : ℤ) * pairsWide1250 velCrossLitP11N7 +
      (gramNodeWeight 11 8 : ℤ) * pairsWide1250 velCrossLitP11N8 +
      (gramNodeWeight 11 9 : ℤ) * pairsWide1250 velCrossLitP11N9 +
      (gramNodeWeight 11 10 : ℤ) * pairsWide1250 velCrossLitP11N10 +
      (gramNodeWeight 11 11 : ℤ) * pairsWide1250 velCrossLitP11N11 +
      (gramNodeWeight 11 12 : ℤ) * pairsWide1250 velCrossLitP11N12 +
      (gramNodeWeight 11 13 : ℤ) * pairsWide1250 velCrossLitP11N13 +
      (gramNodeWeight 11 14 : ℤ) * pairsWide1250 velCrossLitP11N14 +
      (gramNodeWeight 11 15 : ℤ) * pairsWide1250 velCrossLitP11N15 +
      (gramNodeWeight 11 16 : ℤ) * pairsWide1250 velCrossLitP11N16 +
      (gramNodeWeight 11 17 : ℤ) * pairsWide1250 velCrossLitP11N17 +
      (gramNodeWeight 11 18 : ℤ) * pairsWide1250 velCrossLitP11N18 +
      (gramNodeWeight 11 19 : ℤ) * pairsWide1250 velCrossLitP11N19 +
      (gramNodeWeight 11 20 : ℤ) * pairsWide1250 velCrossLitP11N20 +
      (gramNodeWeight 11 21 : ℤ) * pairsWide1250 velCrossLitP11N21 +
      (gramNodeWeight 11 22 : ℤ) * pairsWide1250 velCrossLitP11N22 +
      (gramNodeWeight 11 23 : ℤ) * pairsWide1250 velCrossLitP11N23 +
      (gramNodeWeight 11 24 : ℤ) * pairsWide1250 velCrossLitP11N24 +
      (gramNodeWeight 11 25 : ℤ) * pairsWide1250 velCrossLitP11N25 +
      (gramNodeWeight 11 26 : ℤ) * pairsWide1250 velCrossLitP11N26 +
      (gramNodeWeight 11 27 : ℤ) * pairsWide1250 velCrossLitP11N27 +
      (gramNodeWeight 11 28 : ℤ) * pairsWide1250 velCrossLitP11N28 +
      (gramNodeWeight 11 29 : ℤ) * pairsWide1250 velCrossLitP11N29 +
      (gramNodeWeight 11 30 : ℤ) * pairsWide1250 velCrossLitP11N30 +
      (gramNodeWeight 11 31 : ℤ) * pairsWide1250 velCrossLitP11N31 +
      zBias 256 1250))

/-- The panel `11` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP11 :
    (velCrossPanelLitP11 : ℤ) = velCrossPanelSum velKernel 11 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP11N0, velCrossP11N1, velCrossP11N2, velCrossP11N3,
    velCrossP11N4, velCrossP11N5, velCrossP11N6, velCrossP11N7,
    velCrossP11N8, velCrossP11N9, velCrossP11N10, velCrossP11N11,
    velCrossP11N12, velCrossP11N13, velCrossP11N14, velCrossP11N15,
    velCrossP11N16, velCrossP11N17, velCrossP11N18, velCrossP11N19,
    velCrossP11N20, velCrossP11N21, velCrossP11N22, velCrossP11N23,
    velCrossP11N24, velCrossP11N25, velCrossP11N26, velCrossP11N27,
    velCrossP11N28, velCrossP11N29, velCrossP11N30, velCrossP11N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
