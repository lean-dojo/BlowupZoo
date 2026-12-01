/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P6G3

/-!
# The Gram kernel on panel `6`

The flags of the `32` nodes of panel `6` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `6` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP6 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP6N0.1, gramFlagsP6N1.1, gramFlagsP6N2.1, gramFlagsP6N3.1,
      gramFlagsP6N4.1, gramFlagsP6N5.1, gramFlagsP6N6.1, gramFlagsP6N7.1,
      gramFlagsP6N8.1, gramFlagsP6N9.1, gramFlagsP6N10.1, gramFlagsP6N11.1,
      gramFlagsP6N12.1, gramFlagsP6N13.1, gramFlagsP6N14.1, gramFlagsP6N15.1,
      gramFlagsP6N16.1, gramFlagsP6N17.1, gramFlagsP6N18.1, gramFlagsP6N19.1,
      gramFlagsP6N20.1, gramFlagsP6N21.1, gramFlagsP6N22.1, gramFlagsP6N23.1,
      gramFlagsP6N24.1, gramFlagsP6N25.1, gramFlagsP6N26.1, gramFlagsP6N27.1,
      gramFlagsP6N28.1, gramFlagsP6N29.1, gramFlagsP6N30.1, gramFlagsP6N31.1]

/-- The weighted pair rows of the `32` nodes of panel `6`, odd sector, plus the bias. -/
def oddPanelLitP6 : ℕ := precomputed% 20800 0x74dc94de90cf7bb3
  computed_nat% (Int.toNat (
      ((oddSumLitP6B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `6`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP6 : (oddPanelLitP6 : ℤ) = oddPanelSum 6 + zBias 256 650 := by
  have hlit : (oddPanelLitP6 : ℤ) =
      ((oddSumLitP6B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP6B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP6B0
  have h1 := oddSumP6B1
  have h2 := oddSumP6B2
  have h3 := oddSumP6B3
  have h4 := oddSumP6B4
  have h5 := oddSumP6B5
  have h6 := oddSumP6B6
  have h7 := oddSumP6B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `6` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP6 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 6 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP6N0.2, gramFlagsP6N1.2, gramFlagsP6N2.2, gramFlagsP6N3.2,
      gramFlagsP6N4.2, gramFlagsP6N5.2, gramFlagsP6N6.2, gramFlagsP6N7.2,
      gramFlagsP6N8.2, gramFlagsP6N9.2, gramFlagsP6N10.2, gramFlagsP6N11.2,
      gramFlagsP6N12.2, gramFlagsP6N13.2, gramFlagsP6N14.2, gramFlagsP6N15.2,
      gramFlagsP6N16.2, gramFlagsP6N17.2, gramFlagsP6N18.2, gramFlagsP6N19.2,
      gramFlagsP6N20.2, gramFlagsP6N21.2, gramFlagsP6N22.2, gramFlagsP6N23.2,
      gramFlagsP6N24.2, gramFlagsP6N25.2, gramFlagsP6N26.2, gramFlagsP6N27.2,
      gramFlagsP6N28.2, gramFlagsP6N29.2, gramFlagsP6N30.2, gramFlagsP6N31.2]

/-- The weighted pair rows of the `32` nodes of panel `6`, even sector, plus the bias. -/
def evenPanelLitP6 : ℕ := precomputed% 12160 0xcc76b9fa9507a6cd
  computed_nat% (Int.toNat (
      ((evenSumLitP6B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `6`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP6 : (evenPanelLitP6 : ℤ) = evenPanelSum 6 + zBias 256 380 := by
  have hlit : (evenPanelLitP6 : ℤ) =
      ((evenSumLitP6B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP6B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP6B0
  have h1 := evenSumP6B1
  have h2 := evenSumP6B2
  have h3 := evenSumP6B3
  have h4 := evenSumP6B4
  have h5 := evenSumP6B5
  have h6 := evenSumP6B6
  have h7 := evenSumP6B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
