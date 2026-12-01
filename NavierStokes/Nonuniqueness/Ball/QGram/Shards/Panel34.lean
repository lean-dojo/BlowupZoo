/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P34G3

/-!
# The Gram kernel on panel `34`

The flags of the `32` nodes of panel `34` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `34` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP34 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP34N0.1, gramFlagsP34N1.1, gramFlagsP34N2.1, gramFlagsP34N3.1,
      gramFlagsP34N4.1, gramFlagsP34N5.1, gramFlagsP34N6.1, gramFlagsP34N7.1,
      gramFlagsP34N8.1, gramFlagsP34N9.1, gramFlagsP34N10.1, gramFlagsP34N11.1,
      gramFlagsP34N12.1, gramFlagsP34N13.1, gramFlagsP34N14.1, gramFlagsP34N15.1,
      gramFlagsP34N16.1, gramFlagsP34N17.1, gramFlagsP34N18.1, gramFlagsP34N19.1,
      gramFlagsP34N20.1, gramFlagsP34N21.1, gramFlagsP34N22.1, gramFlagsP34N23.1,
      gramFlagsP34N24.1, gramFlagsP34N25.1, gramFlagsP34N26.1, gramFlagsP34N27.1,
      gramFlagsP34N28.1, gramFlagsP34N29.1, gramFlagsP34N30.1, gramFlagsP34N31.1]

/-- The weighted pair rows of the `32` nodes of panel `34`, odd sector, plus the bias. -/
def oddPanelLitP34 : ℕ := precomputed% 20800 0x5df1dc1e135fd3a9
  computed_nat% (Int.toNat (
      ((oddSumLitP34B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `34`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP34 : (oddPanelLitP34 : ℤ) = oddPanelSum 34 + zBias 256 650 := by
  have hlit : (oddPanelLitP34 : ℤ) =
      ((oddSumLitP34B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP34B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP34B0
  have h1 := oddSumP34B1
  have h2 := oddSumP34B2
  have h3 := oddSumP34B3
  have h4 := oddSumP34B4
  have h5 := oddSumP34B5
  have h6 := oddSumP34B6
  have h7 := oddSumP34B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `34` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP34 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 34 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP34N0.2, gramFlagsP34N1.2, gramFlagsP34N2.2, gramFlagsP34N3.2,
      gramFlagsP34N4.2, gramFlagsP34N5.2, gramFlagsP34N6.2, gramFlagsP34N7.2,
      gramFlagsP34N8.2, gramFlagsP34N9.2, gramFlagsP34N10.2, gramFlagsP34N11.2,
      gramFlagsP34N12.2, gramFlagsP34N13.2, gramFlagsP34N14.2, gramFlagsP34N15.2,
      gramFlagsP34N16.2, gramFlagsP34N17.2, gramFlagsP34N18.2, gramFlagsP34N19.2,
      gramFlagsP34N20.2, gramFlagsP34N21.2, gramFlagsP34N22.2, gramFlagsP34N23.2,
      gramFlagsP34N24.2, gramFlagsP34N25.2, gramFlagsP34N26.2, gramFlagsP34N27.2,
      gramFlagsP34N28.2, gramFlagsP34N29.2, gramFlagsP34N30.2, gramFlagsP34N31.2]

/-- The weighted pair rows of the `32` nodes of panel `34`, even sector, plus the bias. -/
def evenPanelLitP34 : ℕ := precomputed% 12160 0x7ee7acd89f9b9a6c
  computed_nat% (Int.toNat (
      ((evenSumLitP34B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `34`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP34 : (evenPanelLitP34 : ℤ) = evenPanelSum 34 + zBias 256 380 := by
  have hlit : (evenPanelLitP34 : ℤ) =
      ((evenSumLitP34B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP34B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP34B0
  have h1 := evenSumP34B1
  have h2 := evenSumP34B2
  have h3 := evenSumP34B3
  have h4 := evenSumP34B4
  have h5 := evenSumP34B5
  have h6 := evenSumP34B6
  have h7 := evenSumP34B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
