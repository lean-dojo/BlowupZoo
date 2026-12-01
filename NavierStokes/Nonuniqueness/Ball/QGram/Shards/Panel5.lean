/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P5G3

/-!
# The Gram kernel on panel `5`

The flags of the `32` nodes of panel `5` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `5` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP5 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP5N0.1, gramFlagsP5N1.1, gramFlagsP5N2.1, gramFlagsP5N3.1,
      gramFlagsP5N4.1, gramFlagsP5N5.1, gramFlagsP5N6.1, gramFlagsP5N7.1,
      gramFlagsP5N8.1, gramFlagsP5N9.1, gramFlagsP5N10.1, gramFlagsP5N11.1,
      gramFlagsP5N12.1, gramFlagsP5N13.1, gramFlagsP5N14.1, gramFlagsP5N15.1,
      gramFlagsP5N16.1, gramFlagsP5N17.1, gramFlagsP5N18.1, gramFlagsP5N19.1,
      gramFlagsP5N20.1, gramFlagsP5N21.1, gramFlagsP5N22.1, gramFlagsP5N23.1,
      gramFlagsP5N24.1, gramFlagsP5N25.1, gramFlagsP5N26.1, gramFlagsP5N27.1,
      gramFlagsP5N28.1, gramFlagsP5N29.1, gramFlagsP5N30.1, gramFlagsP5N31.1]

/-- The weighted pair rows of the `32` nodes of panel `5`, odd sector, plus the bias. -/
def oddPanelLitP5 : ℕ := precomputed% 20800 0xc701916c72948e5f
  computed_nat% (Int.toNat (
      ((oddSumLitP5B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `5`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP5 : (oddPanelLitP5 : ℤ) = oddPanelSum 5 + zBias 256 650 := by
  have hlit : (oddPanelLitP5 : ℤ) =
      ((oddSumLitP5B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP5B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP5B0
  have h1 := oddSumP5B1
  have h2 := oddSumP5B2
  have h3 := oddSumP5B3
  have h4 := oddSumP5B4
  have h5 := oddSumP5B5
  have h6 := oddSumP5B6
  have h7 := oddSumP5B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `5` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP5 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 5 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP5N0.2, gramFlagsP5N1.2, gramFlagsP5N2.2, gramFlagsP5N3.2,
      gramFlagsP5N4.2, gramFlagsP5N5.2, gramFlagsP5N6.2, gramFlagsP5N7.2,
      gramFlagsP5N8.2, gramFlagsP5N9.2, gramFlagsP5N10.2, gramFlagsP5N11.2,
      gramFlagsP5N12.2, gramFlagsP5N13.2, gramFlagsP5N14.2, gramFlagsP5N15.2,
      gramFlagsP5N16.2, gramFlagsP5N17.2, gramFlagsP5N18.2, gramFlagsP5N19.2,
      gramFlagsP5N20.2, gramFlagsP5N21.2, gramFlagsP5N22.2, gramFlagsP5N23.2,
      gramFlagsP5N24.2, gramFlagsP5N25.2, gramFlagsP5N26.2, gramFlagsP5N27.2,
      gramFlagsP5N28.2, gramFlagsP5N29.2, gramFlagsP5N30.2, gramFlagsP5N31.2]

/-- The weighted pair rows of the `32` nodes of panel `5`, even sector, plus the bias. -/
def evenPanelLitP5 : ℕ := precomputed% 12160 0x812dd4b943766f8a
  computed_nat% (Int.toNat (
      ((evenSumLitP5B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `5`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP5 : (evenPanelLitP5 : ℤ) = evenPanelSum 5 + zBias 256 380 := by
  have hlit : (evenPanelLitP5 : ℤ) =
      ((evenSumLitP5B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP5B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP5B0
  have h1 := evenSumP5B1
  have h2 := evenSumP5B2
  have h3 := evenSumP5B3
  have h4 := evenSumP5B4
  have h5 := evenSumP5B5
  have h6 := evenSumP5B6
  have h7 := evenSumP5B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
