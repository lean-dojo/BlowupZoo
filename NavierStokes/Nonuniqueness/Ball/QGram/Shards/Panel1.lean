/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P1G3

/-!
# The Gram kernel on panel `1`

The flags of the `32` nodes of panel `1` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `1` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP1 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP1N0.1, gramFlagsP1N1.1, gramFlagsP1N2.1, gramFlagsP1N3.1,
      gramFlagsP1N4.1, gramFlagsP1N5.1, gramFlagsP1N6.1, gramFlagsP1N7.1,
      gramFlagsP1N8.1, gramFlagsP1N9.1, gramFlagsP1N10.1, gramFlagsP1N11.1,
      gramFlagsP1N12.1, gramFlagsP1N13.1, gramFlagsP1N14.1, gramFlagsP1N15.1,
      gramFlagsP1N16.1, gramFlagsP1N17.1, gramFlagsP1N18.1, gramFlagsP1N19.1,
      gramFlagsP1N20.1, gramFlagsP1N21.1, gramFlagsP1N22.1, gramFlagsP1N23.1,
      gramFlagsP1N24.1, gramFlagsP1N25.1, gramFlagsP1N26.1, gramFlagsP1N27.1,
      gramFlagsP1N28.1, gramFlagsP1N29.1, gramFlagsP1N30.1, gramFlagsP1N31.1]

/-- The weighted pair rows of the `32` nodes of panel `1`, odd sector, plus the bias. -/
def oddPanelLitP1 : ℕ := precomputed% 20800 0x93f5a0c7bb33f6db
  computed_nat% (Int.toNat (
      ((oddSumLitP1B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `1`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP1 : (oddPanelLitP1 : ℤ) = oddPanelSum 1 + zBias 256 650 := by
  have hlit : (oddPanelLitP1 : ℤ) =
      ((oddSumLitP1B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP1B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP1B0
  have h1 := oddSumP1B1
  have h2 := oddSumP1B2
  have h3 := oddSumP1B3
  have h4 := oddSumP1B4
  have h5 := oddSumP1B5
  have h6 := oddSumP1B6
  have h7 := oddSumP1B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `1` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP1 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 1 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP1N0.2, gramFlagsP1N1.2, gramFlagsP1N2.2, gramFlagsP1N3.2,
      gramFlagsP1N4.2, gramFlagsP1N5.2, gramFlagsP1N6.2, gramFlagsP1N7.2,
      gramFlagsP1N8.2, gramFlagsP1N9.2, gramFlagsP1N10.2, gramFlagsP1N11.2,
      gramFlagsP1N12.2, gramFlagsP1N13.2, gramFlagsP1N14.2, gramFlagsP1N15.2,
      gramFlagsP1N16.2, gramFlagsP1N17.2, gramFlagsP1N18.2, gramFlagsP1N19.2,
      gramFlagsP1N20.2, gramFlagsP1N21.2, gramFlagsP1N22.2, gramFlagsP1N23.2,
      gramFlagsP1N24.2, gramFlagsP1N25.2, gramFlagsP1N26.2, gramFlagsP1N27.2,
      gramFlagsP1N28.2, gramFlagsP1N29.2, gramFlagsP1N30.2, gramFlagsP1N31.2]

/-- The weighted pair rows of the `32` nodes of panel `1`, even sector, plus the bias. -/
def evenPanelLitP1 : ℕ := precomputed% 12160 0x4aae5d92bd71c7a9
  computed_nat% (Int.toNat (
      ((evenSumLitP1B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `1`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP1 : (evenPanelLitP1 : ℤ) = evenPanelSum 1 + zBias 256 380 := by
  have hlit : (evenPanelLitP1 : ℤ) =
      ((evenSumLitP1B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP1B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP1B0
  have h1 := evenSumP1B1
  have h2 := evenSumP1B2
  have h3 := evenSumP1B3
  have h4 := evenSumP1B4
  have h5 := evenSumP1B5
  have h6 := evenSumP1B6
  have h7 := evenSumP1B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
