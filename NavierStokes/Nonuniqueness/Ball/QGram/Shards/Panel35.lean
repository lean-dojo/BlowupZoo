/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P35G3

/-!
# The Gram kernel on panel `35`

The flags of the `32` nodes of panel `35` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `35` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP35 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP35N0.1, gramFlagsP35N1.1, gramFlagsP35N2.1, gramFlagsP35N3.1,
      gramFlagsP35N4.1, gramFlagsP35N5.1, gramFlagsP35N6.1, gramFlagsP35N7.1,
      gramFlagsP35N8.1, gramFlagsP35N9.1, gramFlagsP35N10.1, gramFlagsP35N11.1,
      gramFlagsP35N12.1, gramFlagsP35N13.1, gramFlagsP35N14.1, gramFlagsP35N15.1,
      gramFlagsP35N16.1, gramFlagsP35N17.1, gramFlagsP35N18.1, gramFlagsP35N19.1,
      gramFlagsP35N20.1, gramFlagsP35N21.1, gramFlagsP35N22.1, gramFlagsP35N23.1,
      gramFlagsP35N24.1, gramFlagsP35N25.1, gramFlagsP35N26.1, gramFlagsP35N27.1,
      gramFlagsP35N28.1, gramFlagsP35N29.1, gramFlagsP35N30.1, gramFlagsP35N31.1]

/-- The weighted pair rows of the `32` nodes of panel `35`, odd sector, plus the bias. -/
def oddPanelLitP35 : ℕ := precomputed% 20800 0x5407307600ebc8ca
  computed_nat% (Int.toNat (
      ((oddSumLitP35B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `35`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP35 : (oddPanelLitP35 : ℤ) = oddPanelSum 35 + zBias 256 650 := by
  have hlit : (oddPanelLitP35 : ℤ) =
      ((oddSumLitP35B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP35B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP35B0
  have h1 := oddSumP35B1
  have h2 := oddSumP35B2
  have h3 := oddSumP35B3
  have h4 := oddSumP35B4
  have h5 := oddSumP35B5
  have h6 := oddSumP35B6
  have h7 := oddSumP35B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `35` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP35 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 35 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP35N0.2, gramFlagsP35N1.2, gramFlagsP35N2.2, gramFlagsP35N3.2,
      gramFlagsP35N4.2, gramFlagsP35N5.2, gramFlagsP35N6.2, gramFlagsP35N7.2,
      gramFlagsP35N8.2, gramFlagsP35N9.2, gramFlagsP35N10.2, gramFlagsP35N11.2,
      gramFlagsP35N12.2, gramFlagsP35N13.2, gramFlagsP35N14.2, gramFlagsP35N15.2,
      gramFlagsP35N16.2, gramFlagsP35N17.2, gramFlagsP35N18.2, gramFlagsP35N19.2,
      gramFlagsP35N20.2, gramFlagsP35N21.2, gramFlagsP35N22.2, gramFlagsP35N23.2,
      gramFlagsP35N24.2, gramFlagsP35N25.2, gramFlagsP35N26.2, gramFlagsP35N27.2,
      gramFlagsP35N28.2, gramFlagsP35N29.2, gramFlagsP35N30.2, gramFlagsP35N31.2]

/-- The weighted pair rows of the `32` nodes of panel `35`, even sector, plus the bias. -/
def evenPanelLitP35 : ℕ := precomputed% 12160 0xc5be352c1ebf72a2
  computed_nat% (Int.toNat (
      ((evenSumLitP35B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `35`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP35 : (evenPanelLitP35 : ℤ) = evenPanelSum 35 + zBias 256 380 := by
  have hlit : (evenPanelLitP35 : ℤ) =
      ((evenSumLitP35B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP35B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP35B0
  have h1 := evenSumP35B1
  have h2 := evenSumP35B2
  have h3 := evenSumP35B3
  have h4 := evenSumP35B4
  have h5 := evenSumP35B5
  have h6 := evenSumP35B6
  have h7 := evenSumP35B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
