/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P9G3

/-!
# The Gram kernel on panel `9`

The flags of the `32` nodes of panel `9` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `9` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP9 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP9N0.1, gramFlagsP9N1.1, gramFlagsP9N2.1, gramFlagsP9N3.1,
      gramFlagsP9N4.1, gramFlagsP9N5.1, gramFlagsP9N6.1, gramFlagsP9N7.1,
      gramFlagsP9N8.1, gramFlagsP9N9.1, gramFlagsP9N10.1, gramFlagsP9N11.1,
      gramFlagsP9N12.1, gramFlagsP9N13.1, gramFlagsP9N14.1, gramFlagsP9N15.1,
      gramFlagsP9N16.1, gramFlagsP9N17.1, gramFlagsP9N18.1, gramFlagsP9N19.1,
      gramFlagsP9N20.1, gramFlagsP9N21.1, gramFlagsP9N22.1, gramFlagsP9N23.1,
      gramFlagsP9N24.1, gramFlagsP9N25.1, gramFlagsP9N26.1, gramFlagsP9N27.1,
      gramFlagsP9N28.1, gramFlagsP9N29.1, gramFlagsP9N30.1, gramFlagsP9N31.1]

/-- The weighted pair rows of the `32` nodes of panel `9`, odd sector, plus the bias. -/
def oddPanelLitP9 : ℕ := precomputed% 20800 0xc690c6a7264b6778
  computed_nat% (Int.toNat (
      ((oddSumLitP9B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `9`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP9 : (oddPanelLitP9 : ℤ) = oddPanelSum 9 + zBias 256 650 := by
  have hlit : (oddPanelLitP9 : ℤ) =
      ((oddSumLitP9B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP9B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP9B0
  have h1 := oddSumP9B1
  have h2 := oddSumP9B2
  have h3 := oddSumP9B3
  have h4 := oddSumP9B4
  have h5 := oddSumP9B5
  have h6 := oddSumP9B6
  have h7 := oddSumP9B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `9` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP9 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 9 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP9N0.2, gramFlagsP9N1.2, gramFlagsP9N2.2, gramFlagsP9N3.2,
      gramFlagsP9N4.2, gramFlagsP9N5.2, gramFlagsP9N6.2, gramFlagsP9N7.2,
      gramFlagsP9N8.2, gramFlagsP9N9.2, gramFlagsP9N10.2, gramFlagsP9N11.2,
      gramFlagsP9N12.2, gramFlagsP9N13.2, gramFlagsP9N14.2, gramFlagsP9N15.2,
      gramFlagsP9N16.2, gramFlagsP9N17.2, gramFlagsP9N18.2, gramFlagsP9N19.2,
      gramFlagsP9N20.2, gramFlagsP9N21.2, gramFlagsP9N22.2, gramFlagsP9N23.2,
      gramFlagsP9N24.2, gramFlagsP9N25.2, gramFlagsP9N26.2, gramFlagsP9N27.2,
      gramFlagsP9N28.2, gramFlagsP9N29.2, gramFlagsP9N30.2, gramFlagsP9N31.2]

/-- The weighted pair rows of the `32` nodes of panel `9`, even sector, plus the bias. -/
def evenPanelLitP9 : ℕ := precomputed% 12160 0x1e353cc547db5a1d
  computed_nat% (Int.toNat (
      ((evenSumLitP9B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `9`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP9 : (evenPanelLitP9 : ℤ) = evenPanelSum 9 + zBias 256 380 := by
  have hlit : (evenPanelLitP9 : ℤ) =
      ((evenSumLitP9B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP9B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP9B0
  have h1 := evenSumP9B1
  have h2 := evenSumP9B2
  have h3 := evenSumP9B3
  have h4 := evenSumP9B4
  have h5 := evenSumP9B5
  have h6 := evenSumP9B6
  have h7 := evenSumP9B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
