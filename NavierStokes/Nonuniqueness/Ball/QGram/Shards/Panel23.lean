/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P23G3

/-!
# The Gram kernel on panel `23`

The flags of the `32` nodes of panel `23` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `23` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP23 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP23N0.1, gramFlagsP23N1.1, gramFlagsP23N2.1, gramFlagsP23N3.1,
      gramFlagsP23N4.1, gramFlagsP23N5.1, gramFlagsP23N6.1, gramFlagsP23N7.1,
      gramFlagsP23N8.1, gramFlagsP23N9.1, gramFlagsP23N10.1, gramFlagsP23N11.1,
      gramFlagsP23N12.1, gramFlagsP23N13.1, gramFlagsP23N14.1, gramFlagsP23N15.1,
      gramFlagsP23N16.1, gramFlagsP23N17.1, gramFlagsP23N18.1, gramFlagsP23N19.1,
      gramFlagsP23N20.1, gramFlagsP23N21.1, gramFlagsP23N22.1, gramFlagsP23N23.1,
      gramFlagsP23N24.1, gramFlagsP23N25.1, gramFlagsP23N26.1, gramFlagsP23N27.1,
      gramFlagsP23N28.1, gramFlagsP23N29.1, gramFlagsP23N30.1, gramFlagsP23N31.1]

/-- The weighted pair rows of the `32` nodes of panel `23`, odd sector, plus the bias. -/
def oddPanelLitP23 : ℕ := precomputed% 20800 0x73c4670714497b93
  computed_nat% (Int.toNat (
      ((oddSumLitP23B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `23`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP23 : (oddPanelLitP23 : ℤ) = oddPanelSum 23 + zBias 256 650 := by
  have hlit : (oddPanelLitP23 : ℤ) =
      ((oddSumLitP23B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP23B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP23B0
  have h1 := oddSumP23B1
  have h2 := oddSumP23B2
  have h3 := oddSumP23B3
  have h4 := oddSumP23B4
  have h5 := oddSumP23B5
  have h6 := oddSumP23B6
  have h7 := oddSumP23B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `23` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP23 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 23 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP23N0.2, gramFlagsP23N1.2, gramFlagsP23N2.2, gramFlagsP23N3.2,
      gramFlagsP23N4.2, gramFlagsP23N5.2, gramFlagsP23N6.2, gramFlagsP23N7.2,
      gramFlagsP23N8.2, gramFlagsP23N9.2, gramFlagsP23N10.2, gramFlagsP23N11.2,
      gramFlagsP23N12.2, gramFlagsP23N13.2, gramFlagsP23N14.2, gramFlagsP23N15.2,
      gramFlagsP23N16.2, gramFlagsP23N17.2, gramFlagsP23N18.2, gramFlagsP23N19.2,
      gramFlagsP23N20.2, gramFlagsP23N21.2, gramFlagsP23N22.2, gramFlagsP23N23.2,
      gramFlagsP23N24.2, gramFlagsP23N25.2, gramFlagsP23N26.2, gramFlagsP23N27.2,
      gramFlagsP23N28.2, gramFlagsP23N29.2, gramFlagsP23N30.2, gramFlagsP23N31.2]

/-- The weighted pair rows of the `32` nodes of panel `23`, even sector, plus the bias. -/
def evenPanelLitP23 : ℕ := precomputed% 12160 0x028a4cd135c50882
  computed_nat% (Int.toNat (
      ((evenSumLitP23B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `23`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP23 : (evenPanelLitP23 : ℤ) = evenPanelSum 23 + zBias 256 380 := by
  have hlit : (evenPanelLitP23 : ℤ) =
      ((evenSumLitP23B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP23B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP23B0
  have h1 := evenSumP23B1
  have h2 := evenSumP23B2
  have h3 := evenSumP23B3
  have h4 := evenSumP23B4
  have h5 := evenSumP23B5
  have h6 := evenSumP23B6
  have h7 := evenSumP23B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
