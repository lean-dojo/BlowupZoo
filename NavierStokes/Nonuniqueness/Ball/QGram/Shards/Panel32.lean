/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P32G3

/-!
# The Gram kernel on panel `32`

The flags of the `32` nodes of panel `32` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `32` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP32 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP32N0.1, gramFlagsP32N1.1, gramFlagsP32N2.1, gramFlagsP32N3.1,
      gramFlagsP32N4.1, gramFlagsP32N5.1, gramFlagsP32N6.1, gramFlagsP32N7.1,
      gramFlagsP32N8.1, gramFlagsP32N9.1, gramFlagsP32N10.1, gramFlagsP32N11.1,
      gramFlagsP32N12.1, gramFlagsP32N13.1, gramFlagsP32N14.1, gramFlagsP32N15.1,
      gramFlagsP32N16.1, gramFlagsP32N17.1, gramFlagsP32N18.1, gramFlagsP32N19.1,
      gramFlagsP32N20.1, gramFlagsP32N21.1, gramFlagsP32N22.1, gramFlagsP32N23.1,
      gramFlagsP32N24.1, gramFlagsP32N25.1, gramFlagsP32N26.1, gramFlagsP32N27.1,
      gramFlagsP32N28.1, gramFlagsP32N29.1, gramFlagsP32N30.1, gramFlagsP32N31.1]

/-- The weighted pair rows of the `32` nodes of panel `32`, odd sector, plus the bias. -/
def oddPanelLitP32 : ℕ := precomputed% 20800 0x373e57e152b76aa8
  computed_nat% (Int.toNat (
      ((oddSumLitP32B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `32`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP32 : (oddPanelLitP32 : ℤ) = oddPanelSum 32 + zBias 256 650 := by
  have hlit : (oddPanelLitP32 : ℤ) =
      ((oddSumLitP32B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP32B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP32B0
  have h1 := oddSumP32B1
  have h2 := oddSumP32B2
  have h3 := oddSumP32B3
  have h4 := oddSumP32B4
  have h5 := oddSumP32B5
  have h6 := oddSumP32B6
  have h7 := oddSumP32B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `32` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP32 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 32 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP32N0.2, gramFlagsP32N1.2, gramFlagsP32N2.2, gramFlagsP32N3.2,
      gramFlagsP32N4.2, gramFlagsP32N5.2, gramFlagsP32N6.2, gramFlagsP32N7.2,
      gramFlagsP32N8.2, gramFlagsP32N9.2, gramFlagsP32N10.2, gramFlagsP32N11.2,
      gramFlagsP32N12.2, gramFlagsP32N13.2, gramFlagsP32N14.2, gramFlagsP32N15.2,
      gramFlagsP32N16.2, gramFlagsP32N17.2, gramFlagsP32N18.2, gramFlagsP32N19.2,
      gramFlagsP32N20.2, gramFlagsP32N21.2, gramFlagsP32N22.2, gramFlagsP32N23.2,
      gramFlagsP32N24.2, gramFlagsP32N25.2, gramFlagsP32N26.2, gramFlagsP32N27.2,
      gramFlagsP32N28.2, gramFlagsP32N29.2, gramFlagsP32N30.2, gramFlagsP32N31.2]

/-- The weighted pair rows of the `32` nodes of panel `32`, even sector, plus the bias. -/
def evenPanelLitP32 : ℕ := precomputed% 12160 0xb377fcd6b4e1b2d9
  computed_nat% (Int.toNat (
      ((evenSumLitP32B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `32`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP32 : (evenPanelLitP32 : ℤ) = evenPanelSum 32 + zBias 256 380 := by
  have hlit : (evenPanelLitP32 : ℤ) =
      ((evenSumLitP32B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP32B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP32B0
  have h1 := evenSumP32B1
  have h2 := evenSumP32B2
  have h3 := evenSumP32B3
  have h4 := evenSumP32B4
  have h5 := evenSumP32B5
  have h6 := evenSumP32B6
  have h7 := evenSumP32B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
