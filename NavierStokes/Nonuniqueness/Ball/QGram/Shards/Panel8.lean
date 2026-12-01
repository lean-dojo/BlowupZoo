/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P8G3

/-!
# The Gram kernel on panel `8`

The flags of the `32` nodes of panel `8` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `8` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP8 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP8N0.1, gramFlagsP8N1.1, gramFlagsP8N2.1, gramFlagsP8N3.1,
      gramFlagsP8N4.1, gramFlagsP8N5.1, gramFlagsP8N6.1, gramFlagsP8N7.1,
      gramFlagsP8N8.1, gramFlagsP8N9.1, gramFlagsP8N10.1, gramFlagsP8N11.1,
      gramFlagsP8N12.1, gramFlagsP8N13.1, gramFlagsP8N14.1, gramFlagsP8N15.1,
      gramFlagsP8N16.1, gramFlagsP8N17.1, gramFlagsP8N18.1, gramFlagsP8N19.1,
      gramFlagsP8N20.1, gramFlagsP8N21.1, gramFlagsP8N22.1, gramFlagsP8N23.1,
      gramFlagsP8N24.1, gramFlagsP8N25.1, gramFlagsP8N26.1, gramFlagsP8N27.1,
      gramFlagsP8N28.1, gramFlagsP8N29.1, gramFlagsP8N30.1, gramFlagsP8N31.1]

/-- The weighted pair rows of the `32` nodes of panel `8`, odd sector, plus the bias. -/
def oddPanelLitP8 : ℕ := precomputed% 20800 0xf2790d6eb5ea8264
  computed_nat% (Int.toNat (
      ((oddSumLitP8B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `8`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP8 : (oddPanelLitP8 : ℤ) = oddPanelSum 8 + zBias 256 650 := by
  have hlit : (oddPanelLitP8 : ℤ) =
      ((oddSumLitP8B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP8B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP8B0
  have h1 := oddSumP8B1
  have h2 := oddSumP8B2
  have h3 := oddSumP8B3
  have h4 := oddSumP8B4
  have h5 := oddSumP8B5
  have h6 := oddSumP8B6
  have h7 := oddSumP8B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `8` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP8 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 8 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP8N0.2, gramFlagsP8N1.2, gramFlagsP8N2.2, gramFlagsP8N3.2,
      gramFlagsP8N4.2, gramFlagsP8N5.2, gramFlagsP8N6.2, gramFlagsP8N7.2,
      gramFlagsP8N8.2, gramFlagsP8N9.2, gramFlagsP8N10.2, gramFlagsP8N11.2,
      gramFlagsP8N12.2, gramFlagsP8N13.2, gramFlagsP8N14.2, gramFlagsP8N15.2,
      gramFlagsP8N16.2, gramFlagsP8N17.2, gramFlagsP8N18.2, gramFlagsP8N19.2,
      gramFlagsP8N20.2, gramFlagsP8N21.2, gramFlagsP8N22.2, gramFlagsP8N23.2,
      gramFlagsP8N24.2, gramFlagsP8N25.2, gramFlagsP8N26.2, gramFlagsP8N27.2,
      gramFlagsP8N28.2, gramFlagsP8N29.2, gramFlagsP8N30.2, gramFlagsP8N31.2]

/-- The weighted pair rows of the `32` nodes of panel `8`, even sector, plus the bias. -/
def evenPanelLitP8 : ℕ := precomputed% 12160 0x1c4921e33d2bd070
  computed_nat% (Int.toNat (
      ((evenSumLitP8B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `8`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP8 : (evenPanelLitP8 : ℤ) = evenPanelSum 8 + zBias 256 380 := by
  have hlit : (evenPanelLitP8 : ℤ) =
      ((evenSumLitP8B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP8B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP8B0
  have h1 := evenSumP8B1
  have h2 := evenSumP8B2
  have h3 := evenSumP8B3
  have h4 := evenSumP8B4
  have h5 := evenSumP8B5
  have h6 := evenSumP8B6
  have h7 := evenSumP8B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
