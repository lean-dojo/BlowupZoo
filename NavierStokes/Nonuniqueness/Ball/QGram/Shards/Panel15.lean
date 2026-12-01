/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P15G3

/-!
# The Gram kernel on panel `15`

The flags of the `32` nodes of panel `15` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `15` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP15 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP15N0.1, gramFlagsP15N1.1, gramFlagsP15N2.1, gramFlagsP15N3.1,
      gramFlagsP15N4.1, gramFlagsP15N5.1, gramFlagsP15N6.1, gramFlagsP15N7.1,
      gramFlagsP15N8.1, gramFlagsP15N9.1, gramFlagsP15N10.1, gramFlagsP15N11.1,
      gramFlagsP15N12.1, gramFlagsP15N13.1, gramFlagsP15N14.1, gramFlagsP15N15.1,
      gramFlagsP15N16.1, gramFlagsP15N17.1, gramFlagsP15N18.1, gramFlagsP15N19.1,
      gramFlagsP15N20.1, gramFlagsP15N21.1, gramFlagsP15N22.1, gramFlagsP15N23.1,
      gramFlagsP15N24.1, gramFlagsP15N25.1, gramFlagsP15N26.1, gramFlagsP15N27.1,
      gramFlagsP15N28.1, gramFlagsP15N29.1, gramFlagsP15N30.1, gramFlagsP15N31.1]

/-- The weighted pair rows of the `32` nodes of panel `15`, odd sector, plus the bias. -/
def oddPanelLitP15 : ℕ := precomputed% 20800 0x849c5f1b08d4563f
  computed_nat% (Int.toNat (
      ((oddSumLitP15B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `15`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP15 : (oddPanelLitP15 : ℤ) = oddPanelSum 15 + zBias 256 650 := by
  have hlit : (oddPanelLitP15 : ℤ) =
      ((oddSumLitP15B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP15B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP15B0
  have h1 := oddSumP15B1
  have h2 := oddSumP15B2
  have h3 := oddSumP15B3
  have h4 := oddSumP15B4
  have h5 := oddSumP15B5
  have h6 := oddSumP15B6
  have h7 := oddSumP15B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `15` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP15 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 15 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP15N0.2, gramFlagsP15N1.2, gramFlagsP15N2.2, gramFlagsP15N3.2,
      gramFlagsP15N4.2, gramFlagsP15N5.2, gramFlagsP15N6.2, gramFlagsP15N7.2,
      gramFlagsP15N8.2, gramFlagsP15N9.2, gramFlagsP15N10.2, gramFlagsP15N11.2,
      gramFlagsP15N12.2, gramFlagsP15N13.2, gramFlagsP15N14.2, gramFlagsP15N15.2,
      gramFlagsP15N16.2, gramFlagsP15N17.2, gramFlagsP15N18.2, gramFlagsP15N19.2,
      gramFlagsP15N20.2, gramFlagsP15N21.2, gramFlagsP15N22.2, gramFlagsP15N23.2,
      gramFlagsP15N24.2, gramFlagsP15N25.2, gramFlagsP15N26.2, gramFlagsP15N27.2,
      gramFlagsP15N28.2, gramFlagsP15N29.2, gramFlagsP15N30.2, gramFlagsP15N31.2]

/-- The weighted pair rows of the `32` nodes of panel `15`, even sector, plus the bias. -/
def evenPanelLitP15 : ℕ := precomputed% 12160 0xf29f08ad8751a534
  computed_nat% (Int.toNat (
      ((evenSumLitP15B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `15`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP15 : (evenPanelLitP15 : ℤ) = evenPanelSum 15 + zBias 256 380 := by
  have hlit : (evenPanelLitP15 : ℤ) =
      ((evenSumLitP15B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP15B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP15B0
  have h1 := evenSumP15B1
  have h2 := evenSumP15B2
  have h3 := evenSumP15B3
  have h4 := evenSumP15B4
  have h5 := evenSumP15B5
  have h6 := evenSumP15B6
  have h7 := evenSumP15B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
