/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P36G3

/-!
# The Gram kernel on panel `36`

The flags of the `32` nodes of panel `36` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `36` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP36 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP36N0.1, gramFlagsP36N1.1, gramFlagsP36N2.1, gramFlagsP36N3.1,
      gramFlagsP36N4.1, gramFlagsP36N5.1, gramFlagsP36N6.1, gramFlagsP36N7.1,
      gramFlagsP36N8.1, gramFlagsP36N9.1, gramFlagsP36N10.1, gramFlagsP36N11.1,
      gramFlagsP36N12.1, gramFlagsP36N13.1, gramFlagsP36N14.1, gramFlagsP36N15.1,
      gramFlagsP36N16.1, gramFlagsP36N17.1, gramFlagsP36N18.1, gramFlagsP36N19.1,
      gramFlagsP36N20.1, gramFlagsP36N21.1, gramFlagsP36N22.1, gramFlagsP36N23.1,
      gramFlagsP36N24.1, gramFlagsP36N25.1, gramFlagsP36N26.1, gramFlagsP36N27.1,
      gramFlagsP36N28.1, gramFlagsP36N29.1, gramFlagsP36N30.1, gramFlagsP36N31.1]

/-- The weighted pair rows of the `32` nodes of panel `36`, odd sector, plus the bias. -/
def oddPanelLitP36 : ℕ := precomputed% 20800 0xf3ff40acc0cd18ba
  computed_nat% (Int.toNat (
      ((oddSumLitP36B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `36`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP36 : (oddPanelLitP36 : ℤ) = oddPanelSum 36 + zBias 256 650 := by
  have hlit : (oddPanelLitP36 : ℤ) =
      ((oddSumLitP36B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP36B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP36B0
  have h1 := oddSumP36B1
  have h2 := oddSumP36B2
  have h3 := oddSumP36B3
  have h4 := oddSumP36B4
  have h5 := oddSumP36B5
  have h6 := oddSumP36B6
  have h7 := oddSumP36B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `36` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP36 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 36 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP36N0.2, gramFlagsP36N1.2, gramFlagsP36N2.2, gramFlagsP36N3.2,
      gramFlagsP36N4.2, gramFlagsP36N5.2, gramFlagsP36N6.2, gramFlagsP36N7.2,
      gramFlagsP36N8.2, gramFlagsP36N9.2, gramFlagsP36N10.2, gramFlagsP36N11.2,
      gramFlagsP36N12.2, gramFlagsP36N13.2, gramFlagsP36N14.2, gramFlagsP36N15.2,
      gramFlagsP36N16.2, gramFlagsP36N17.2, gramFlagsP36N18.2, gramFlagsP36N19.2,
      gramFlagsP36N20.2, gramFlagsP36N21.2, gramFlagsP36N22.2, gramFlagsP36N23.2,
      gramFlagsP36N24.2, gramFlagsP36N25.2, gramFlagsP36N26.2, gramFlagsP36N27.2,
      gramFlagsP36N28.2, gramFlagsP36N29.2, gramFlagsP36N30.2, gramFlagsP36N31.2]

/-- The weighted pair rows of the `32` nodes of panel `36`, even sector, plus the bias. -/
def evenPanelLitP36 : ℕ := precomputed% 12160 0x7d57c0dfa4671211
  computed_nat% (Int.toNat (
      ((evenSumLitP36B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `36`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP36 : (evenPanelLitP36 : ℤ) = evenPanelSum 36 + zBias 256 380 := by
  have hlit : (evenPanelLitP36 : ℤ) =
      ((evenSumLitP36B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP36B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP36B0
  have h1 := evenSumP36B1
  have h2 := evenSumP36B2
  have h3 := evenSumP36B3
  have h4 := evenSumP36B4
  have h5 := evenSumP36B5
  have h6 := evenSumP36B6
  have h7 := evenSumP36B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
