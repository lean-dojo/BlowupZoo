/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P20G3

/-!
# The Gram kernel on panel `20`

The flags of the `32` nodes of panel `20` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `20` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP20 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP20N0.1, gramFlagsP20N1.1, gramFlagsP20N2.1, gramFlagsP20N3.1,
      gramFlagsP20N4.1, gramFlagsP20N5.1, gramFlagsP20N6.1, gramFlagsP20N7.1,
      gramFlagsP20N8.1, gramFlagsP20N9.1, gramFlagsP20N10.1, gramFlagsP20N11.1,
      gramFlagsP20N12.1, gramFlagsP20N13.1, gramFlagsP20N14.1, gramFlagsP20N15.1,
      gramFlagsP20N16.1, gramFlagsP20N17.1, gramFlagsP20N18.1, gramFlagsP20N19.1,
      gramFlagsP20N20.1, gramFlagsP20N21.1, gramFlagsP20N22.1, gramFlagsP20N23.1,
      gramFlagsP20N24.1, gramFlagsP20N25.1, gramFlagsP20N26.1, gramFlagsP20N27.1,
      gramFlagsP20N28.1, gramFlagsP20N29.1, gramFlagsP20N30.1, gramFlagsP20N31.1]

/-- The weighted pair rows of the `32` nodes of panel `20`, odd sector, plus the bias. -/
def oddPanelLitP20 : ℕ := precomputed% 20800 0x13c32f3b37b658e3
  computed_nat% (Int.toNat (
      ((oddSumLitP20B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `20`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP20 : (oddPanelLitP20 : ℤ) = oddPanelSum 20 + zBias 256 650 := by
  have hlit : (oddPanelLitP20 : ℤ) =
      ((oddSumLitP20B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP20B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP20B0
  have h1 := oddSumP20B1
  have h2 := oddSumP20B2
  have h3 := oddSumP20B3
  have h4 := oddSumP20B4
  have h5 := oddSumP20B5
  have h6 := oddSumP20B6
  have h7 := oddSumP20B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `20` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP20 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 20 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP20N0.2, gramFlagsP20N1.2, gramFlagsP20N2.2, gramFlagsP20N3.2,
      gramFlagsP20N4.2, gramFlagsP20N5.2, gramFlagsP20N6.2, gramFlagsP20N7.2,
      gramFlagsP20N8.2, gramFlagsP20N9.2, gramFlagsP20N10.2, gramFlagsP20N11.2,
      gramFlagsP20N12.2, gramFlagsP20N13.2, gramFlagsP20N14.2, gramFlagsP20N15.2,
      gramFlagsP20N16.2, gramFlagsP20N17.2, gramFlagsP20N18.2, gramFlagsP20N19.2,
      gramFlagsP20N20.2, gramFlagsP20N21.2, gramFlagsP20N22.2, gramFlagsP20N23.2,
      gramFlagsP20N24.2, gramFlagsP20N25.2, gramFlagsP20N26.2, gramFlagsP20N27.2,
      gramFlagsP20N28.2, gramFlagsP20N29.2, gramFlagsP20N30.2, gramFlagsP20N31.2]

/-- The weighted pair rows of the `32` nodes of panel `20`, even sector, plus the bias. -/
def evenPanelLitP20 : ℕ := precomputed% 12160 0x3184dcfc8c237f4b
  computed_nat% (Int.toNat (
      ((evenSumLitP20B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `20`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP20 : (evenPanelLitP20 : ℤ) = evenPanelSum 20 + zBias 256 380 := by
  have hlit : (evenPanelLitP20 : ℤ) =
      ((evenSumLitP20B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP20B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP20B0
  have h1 := evenSumP20B1
  have h2 := evenSumP20B2
  have h3 := evenSumP20B3
  have h4 := evenSumP20B4
  have h5 := evenSumP20B5
  have h6 := evenSumP20B6
  have h7 := evenSumP20B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
