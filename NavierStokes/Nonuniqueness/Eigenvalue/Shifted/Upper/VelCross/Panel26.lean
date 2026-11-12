/-
Copyright (c) 2026 LeanPDE Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanPDE Team
-/

module

public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G0
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G1
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G2
public import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G0
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G1
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G2
public meta import NavierStokes.Nonuniqueness.Eigenvalue.Shifted.Upper.VelCross.P26G3

/-!
# The cross kernel against the frozen velocities of the upper family on panel `26`

The flags of the `32` nodes of panel `26` and the sum of their pair rows
with the node weights.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Shifted.Upper

open CAS.Numerics Finset
open NavierStokes.Nonuniqueness.Ball

/-- At all `32` nodes of panel `26`, the output of `velCrossOut velKernel` has `1` in its
`128`-bit flag slot `1250`, certifying the packed row guards and the caps on sums of
absolute values. -/
theorem velCrossFlagsP26 : ∀ i < 32, slot 128 (2 * (25 * 25)) (velCrossOut velKernel 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [velCrossFlagP26N0, velCrossFlagP26N1, velCrossFlagP26N2, velCrossFlagP26N3,
    velCrossFlagP26N4, velCrossFlagP26N5, velCrossFlagP26N6, velCrossFlagP26N7,
    velCrossFlagP26N8, velCrossFlagP26N9, velCrossFlagP26N10, velCrossFlagP26N11,
    velCrossFlagP26N12, velCrossFlagP26N13, velCrossFlagP26N14, velCrossFlagP26N15,
    velCrossFlagP26N16, velCrossFlagP26N17, velCrossFlagP26N18, velCrossFlagP26N19,
    velCrossFlagP26N20, velCrossFlagP26N21, velCrossFlagP26N22, velCrossFlagP26N23,
    velCrossFlagP26N24, velCrossFlagP26N25, velCrossFlagP26N26, velCrossFlagP26N27,
    velCrossFlagP26N28, velCrossFlagP26N29, velCrossFlagP26N30, velCrossFlagP26N31]

/-- The pair rows of the `32` nodes of panel `26` with the node weights, plus the bias. -/
def velCrossPanelLitP26 : ℕ := precomputed% 40000 0x327177997e22cf00
  computed_nat% (Int.toNat (
      (gramNodeWeight 26 0 : ℤ) * pairsWide1250 velCrossLitP26N0 +
      (gramNodeWeight 26 1 : ℤ) * pairsWide1250 velCrossLitP26N1 +
      (gramNodeWeight 26 2 : ℤ) * pairsWide1250 velCrossLitP26N2 +
      (gramNodeWeight 26 3 : ℤ) * pairsWide1250 velCrossLitP26N3 +
      (gramNodeWeight 26 4 : ℤ) * pairsWide1250 velCrossLitP26N4 +
      (gramNodeWeight 26 5 : ℤ) * pairsWide1250 velCrossLitP26N5 +
      (gramNodeWeight 26 6 : ℤ) * pairsWide1250 velCrossLitP26N6 +
      (gramNodeWeight 26 7 : ℤ) * pairsWide1250 velCrossLitP26N7 +
      (gramNodeWeight 26 8 : ℤ) * pairsWide1250 velCrossLitP26N8 +
      (gramNodeWeight 26 9 : ℤ) * pairsWide1250 velCrossLitP26N9 +
      (gramNodeWeight 26 10 : ℤ) * pairsWide1250 velCrossLitP26N10 +
      (gramNodeWeight 26 11 : ℤ) * pairsWide1250 velCrossLitP26N11 +
      (gramNodeWeight 26 12 : ℤ) * pairsWide1250 velCrossLitP26N12 +
      (gramNodeWeight 26 13 : ℤ) * pairsWide1250 velCrossLitP26N13 +
      (gramNodeWeight 26 14 : ℤ) * pairsWide1250 velCrossLitP26N14 +
      (gramNodeWeight 26 15 : ℤ) * pairsWide1250 velCrossLitP26N15 +
      (gramNodeWeight 26 16 : ℤ) * pairsWide1250 velCrossLitP26N16 +
      (gramNodeWeight 26 17 : ℤ) * pairsWide1250 velCrossLitP26N17 +
      (gramNodeWeight 26 18 : ℤ) * pairsWide1250 velCrossLitP26N18 +
      (gramNodeWeight 26 19 : ℤ) * pairsWide1250 velCrossLitP26N19 +
      (gramNodeWeight 26 20 : ℤ) * pairsWide1250 velCrossLitP26N20 +
      (gramNodeWeight 26 21 : ℤ) * pairsWide1250 velCrossLitP26N21 +
      (gramNodeWeight 26 22 : ℤ) * pairsWide1250 velCrossLitP26N22 +
      (gramNodeWeight 26 23 : ℤ) * pairsWide1250 velCrossLitP26N23 +
      (gramNodeWeight 26 24 : ℤ) * pairsWide1250 velCrossLitP26N24 +
      (gramNodeWeight 26 25 : ℤ) * pairsWide1250 velCrossLitP26N25 +
      (gramNodeWeight 26 26 : ℤ) * pairsWide1250 velCrossLitP26N26 +
      (gramNodeWeight 26 27 : ℤ) * pairsWide1250 velCrossLitP26N27 +
      (gramNodeWeight 26 28 : ℤ) * pairsWide1250 velCrossLitP26N28 +
      (gramNodeWeight 26 29 : ℤ) * pairsWide1250 velCrossLitP26N29 +
      (gramNodeWeight 26 30 : ℤ) * pairsWide1250 velCrossLitP26N30 +
      (gramNodeWeight 26 31 : ℤ) * pairsWide1250 velCrossLitP26N31 +
      zBias 256 1250))

/-- The panel `26` literal for `velCrossOut velKernel`, cast to `ℤ`, equals the sum of its
`32` pair rows with integer weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 1250`.
`pairsWide1250` widens the `1250` signed pair slots from `128` to `256` bits before weighting. -/
theorem velCrossPanelP26 :
    (velCrossPanelLitP26 : ℤ) = velCrossPanelSum velKernel 26 + zBias 256 1250 := by
  unfold velCrossPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [velCrossP26N0, velCrossP26N1, velCrossP26N2, velCrossP26N3,
    velCrossP26N4, velCrossP26N5, velCrossP26N6, velCrossP26N7,
    velCrossP26N8, velCrossP26N9, velCrossP26N10, velCrossP26N11,
    velCrossP26N12, velCrossP26N13, velCrossP26N14, velCrossP26N15,
    velCrossP26N16, velCrossP26N17, velCrossP26N18, velCrossP26N19,
    velCrossP26N20, velCrossP26N21, velCrossP26N22, velCrossP26N23,
    velCrossP26N24, velCrossP26N25, velCrossP26N26, velCrossP26N27,
    velCrossP26N28, velCrossP26N29, velCrossP26N30, velCrossP26N31]
  decide +kernel

end NavierStokes.Nonuniqueness.Shifted.Upper
