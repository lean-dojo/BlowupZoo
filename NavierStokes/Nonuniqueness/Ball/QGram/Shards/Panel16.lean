/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P16G3

/-!
# The Gram kernel on panel `16`

The flags of the `32` nodes of panel `16` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `16` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP16 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP16N0.1, gramFlagsP16N1.1, gramFlagsP16N2.1, gramFlagsP16N3.1,
      gramFlagsP16N4.1, gramFlagsP16N5.1, gramFlagsP16N6.1, gramFlagsP16N7.1,
      gramFlagsP16N8.1, gramFlagsP16N9.1, gramFlagsP16N10.1, gramFlagsP16N11.1,
      gramFlagsP16N12.1, gramFlagsP16N13.1, gramFlagsP16N14.1, gramFlagsP16N15.1,
      gramFlagsP16N16.1, gramFlagsP16N17.1, gramFlagsP16N18.1, gramFlagsP16N19.1,
      gramFlagsP16N20.1, gramFlagsP16N21.1, gramFlagsP16N22.1, gramFlagsP16N23.1,
      gramFlagsP16N24.1, gramFlagsP16N25.1, gramFlagsP16N26.1, gramFlagsP16N27.1,
      gramFlagsP16N28.1, gramFlagsP16N29.1, gramFlagsP16N30.1, gramFlagsP16N31.1]

/-- The weighted pair rows of the `32` nodes of panel `16`, odd sector, plus the bias. -/
def oddPanelLitP16 : ℕ := precomputed% 20800 0x9adc00f273a8a2de
  computed_nat% (Int.toNat (
      ((oddSumLitP16B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `16`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP16 : (oddPanelLitP16 : ℤ) = oddPanelSum 16 + zBias 256 650 := by
  have hlit : (oddPanelLitP16 : ℤ) =
      ((oddSumLitP16B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP16B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP16B0
  have h1 := oddSumP16B1
  have h2 := oddSumP16B2
  have h3 := oddSumP16B3
  have h4 := oddSumP16B4
  have h5 := oddSumP16B5
  have h6 := oddSumP16B6
  have h7 := oddSumP16B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `16` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP16 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 16 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP16N0.2, gramFlagsP16N1.2, gramFlagsP16N2.2, gramFlagsP16N3.2,
      gramFlagsP16N4.2, gramFlagsP16N5.2, gramFlagsP16N6.2, gramFlagsP16N7.2,
      gramFlagsP16N8.2, gramFlagsP16N9.2, gramFlagsP16N10.2, gramFlagsP16N11.2,
      gramFlagsP16N12.2, gramFlagsP16N13.2, gramFlagsP16N14.2, gramFlagsP16N15.2,
      gramFlagsP16N16.2, gramFlagsP16N17.2, gramFlagsP16N18.2, gramFlagsP16N19.2,
      gramFlagsP16N20.2, gramFlagsP16N21.2, gramFlagsP16N22.2, gramFlagsP16N23.2,
      gramFlagsP16N24.2, gramFlagsP16N25.2, gramFlagsP16N26.2, gramFlagsP16N27.2,
      gramFlagsP16N28.2, gramFlagsP16N29.2, gramFlagsP16N30.2, gramFlagsP16N31.2]

/-- The weighted pair rows of the `32` nodes of panel `16`, even sector, plus the bias. -/
def evenPanelLitP16 : ℕ := precomputed% 12160 0x69f72ace1044ecbc
  computed_nat% (Int.toNat (
      ((evenSumLitP16B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `16`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP16 : (evenPanelLitP16 : ℤ) = evenPanelSum 16 + zBias 256 380 := by
  have hlit : (evenPanelLitP16 : ℤ) =
      ((evenSumLitP16B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP16B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP16B0
  have h1 := evenSumP16B1
  have h2 := evenSumP16B2
  have h3 := evenSumP16B3
  have h4 := evenSumP16B4
  have h5 := evenSumP16B5
  have h6 := evenSumP16B6
  have h7 := evenSumP16B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
