/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P30G3

/-!
# The Gram kernel on panel `30`

The flags of the `32` nodes of panel `30` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `30` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP30 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP30N0.1, gramFlagsP30N1.1, gramFlagsP30N2.1, gramFlagsP30N3.1,
      gramFlagsP30N4.1, gramFlagsP30N5.1, gramFlagsP30N6.1, gramFlagsP30N7.1,
      gramFlagsP30N8.1, gramFlagsP30N9.1, gramFlagsP30N10.1, gramFlagsP30N11.1,
      gramFlagsP30N12.1, gramFlagsP30N13.1, gramFlagsP30N14.1, gramFlagsP30N15.1,
      gramFlagsP30N16.1, gramFlagsP30N17.1, gramFlagsP30N18.1, gramFlagsP30N19.1,
      gramFlagsP30N20.1, gramFlagsP30N21.1, gramFlagsP30N22.1, gramFlagsP30N23.1,
      gramFlagsP30N24.1, gramFlagsP30N25.1, gramFlagsP30N26.1, gramFlagsP30N27.1,
      gramFlagsP30N28.1, gramFlagsP30N29.1, gramFlagsP30N30.1, gramFlagsP30N31.1]

/-- The weighted pair rows of the `32` nodes of panel `30`, odd sector, plus the bias. -/
def oddPanelLitP30 : ℕ := precomputed% 20800 0xf290872cb99812d6
  computed_nat% (Int.toNat (
      ((oddSumLitP30B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `30`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP30 : (oddPanelLitP30 : ℤ) = oddPanelSum 30 + zBias 256 650 := by
  have hlit : (oddPanelLitP30 : ℤ) =
      ((oddSumLitP30B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP30B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP30B0
  have h1 := oddSumP30B1
  have h2 := oddSumP30B2
  have h3 := oddSumP30B3
  have h4 := oddSumP30B4
  have h5 := oddSumP30B5
  have h6 := oddSumP30B6
  have h7 := oddSumP30B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `30` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP30 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 30 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP30N0.2, gramFlagsP30N1.2, gramFlagsP30N2.2, gramFlagsP30N3.2,
      gramFlagsP30N4.2, gramFlagsP30N5.2, gramFlagsP30N6.2, gramFlagsP30N7.2,
      gramFlagsP30N8.2, gramFlagsP30N9.2, gramFlagsP30N10.2, gramFlagsP30N11.2,
      gramFlagsP30N12.2, gramFlagsP30N13.2, gramFlagsP30N14.2, gramFlagsP30N15.2,
      gramFlagsP30N16.2, gramFlagsP30N17.2, gramFlagsP30N18.2, gramFlagsP30N19.2,
      gramFlagsP30N20.2, gramFlagsP30N21.2, gramFlagsP30N22.2, gramFlagsP30N23.2,
      gramFlagsP30N24.2, gramFlagsP30N25.2, gramFlagsP30N26.2, gramFlagsP30N27.2,
      gramFlagsP30N28.2, gramFlagsP30N29.2, gramFlagsP30N30.2, gramFlagsP30N31.2]

/-- The weighted pair rows of the `32` nodes of panel `30`, even sector, plus the bias. -/
def evenPanelLitP30 : ℕ := precomputed% 12160 0xed481872d5998a7b
  computed_nat% (Int.toNat (
      ((evenSumLitP30B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `30`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP30 : (evenPanelLitP30 : ℤ) = evenPanelSum 30 + zBias 256 380 := by
  have hlit : (evenPanelLitP30 : ℤ) =
      ((evenSumLitP30B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP30B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP30B0
  have h1 := evenSumP30B1
  have h2 := evenSumP30B2
  have h3 := evenSumP30B3
  have h4 := evenSumP30B4
  have h5 := evenSumP30B5
  have h6 := evenSumP30B6
  have h7 := evenSumP30B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
