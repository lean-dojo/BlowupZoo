/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P33G3

/-!
# The Gram kernel on panel `33`

The flags of the `32` nodes of panel `33` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `33` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP33 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP33N0.1, gramFlagsP33N1.1, gramFlagsP33N2.1, gramFlagsP33N3.1,
      gramFlagsP33N4.1, gramFlagsP33N5.1, gramFlagsP33N6.1, gramFlagsP33N7.1,
      gramFlagsP33N8.1, gramFlagsP33N9.1, gramFlagsP33N10.1, gramFlagsP33N11.1,
      gramFlagsP33N12.1, gramFlagsP33N13.1, gramFlagsP33N14.1, gramFlagsP33N15.1,
      gramFlagsP33N16.1, gramFlagsP33N17.1, gramFlagsP33N18.1, gramFlagsP33N19.1,
      gramFlagsP33N20.1, gramFlagsP33N21.1, gramFlagsP33N22.1, gramFlagsP33N23.1,
      gramFlagsP33N24.1, gramFlagsP33N25.1, gramFlagsP33N26.1, gramFlagsP33N27.1,
      gramFlagsP33N28.1, gramFlagsP33N29.1, gramFlagsP33N30.1, gramFlagsP33N31.1]

/-- The weighted pair rows of the `32` nodes of panel `33`, odd sector, plus the bias. -/
def oddPanelLitP33 : ℕ := precomputed% 20800 0x82edceaaa0f71320
  computed_nat% (Int.toNat (
      ((oddSumLitP33B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `33`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP33 : (oddPanelLitP33 : ℤ) = oddPanelSum 33 + zBias 256 650 := by
  have hlit : (oddPanelLitP33 : ℤ) =
      ((oddSumLitP33B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP33B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP33B0
  have h1 := oddSumP33B1
  have h2 := oddSumP33B2
  have h3 := oddSumP33B3
  have h4 := oddSumP33B4
  have h5 := oddSumP33B5
  have h6 := oddSumP33B6
  have h7 := oddSumP33B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `33` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP33 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 33 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP33N0.2, gramFlagsP33N1.2, gramFlagsP33N2.2, gramFlagsP33N3.2,
      gramFlagsP33N4.2, gramFlagsP33N5.2, gramFlagsP33N6.2, gramFlagsP33N7.2,
      gramFlagsP33N8.2, gramFlagsP33N9.2, gramFlagsP33N10.2, gramFlagsP33N11.2,
      gramFlagsP33N12.2, gramFlagsP33N13.2, gramFlagsP33N14.2, gramFlagsP33N15.2,
      gramFlagsP33N16.2, gramFlagsP33N17.2, gramFlagsP33N18.2, gramFlagsP33N19.2,
      gramFlagsP33N20.2, gramFlagsP33N21.2, gramFlagsP33N22.2, gramFlagsP33N23.2,
      gramFlagsP33N24.2, gramFlagsP33N25.2, gramFlagsP33N26.2, gramFlagsP33N27.2,
      gramFlagsP33N28.2, gramFlagsP33N29.2, gramFlagsP33N30.2, gramFlagsP33N31.2]

/-- The weighted pair rows of the `32` nodes of panel `33`, even sector, plus the bias. -/
def evenPanelLitP33 : ℕ := precomputed% 12160 0x30e3f0c3d364a291
  computed_nat% (Int.toNat (
      ((evenSumLitP33B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `33`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP33 : (evenPanelLitP33 : ℤ) = evenPanelSum 33 + zBias 256 380 := by
  have hlit : (evenPanelLitP33 : ℤ) =
      ((evenSumLitP33B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP33B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP33B0
  have h1 := evenSumP33B1
  have h2 := evenSumP33B2
  have h3 := evenSumP33B3
  have h4 := evenSumP33B4
  have h5 := evenSumP33B5
  have h6 := evenSumP33B6
  have h7 := evenSumP33B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
