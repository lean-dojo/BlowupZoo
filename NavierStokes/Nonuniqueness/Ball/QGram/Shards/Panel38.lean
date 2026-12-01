/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P38G3

/-!
# The Gram kernel on panel `38`

The flags of the `32` nodes of panel `38` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `38` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP38 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP38N0.1, gramFlagsP38N1.1, gramFlagsP38N2.1, gramFlagsP38N3.1,
      gramFlagsP38N4.1, gramFlagsP38N5.1, gramFlagsP38N6.1, gramFlagsP38N7.1,
      gramFlagsP38N8.1, gramFlagsP38N9.1, gramFlagsP38N10.1, gramFlagsP38N11.1,
      gramFlagsP38N12.1, gramFlagsP38N13.1, gramFlagsP38N14.1, gramFlagsP38N15.1,
      gramFlagsP38N16.1, gramFlagsP38N17.1, gramFlagsP38N18.1, gramFlagsP38N19.1,
      gramFlagsP38N20.1, gramFlagsP38N21.1, gramFlagsP38N22.1, gramFlagsP38N23.1,
      gramFlagsP38N24.1, gramFlagsP38N25.1, gramFlagsP38N26.1, gramFlagsP38N27.1,
      gramFlagsP38N28.1, gramFlagsP38N29.1, gramFlagsP38N30.1, gramFlagsP38N31.1]

/-- The weighted pair rows of the `32` nodes of panel `38`, odd sector, plus the bias. -/
def oddPanelLitP38 : ℕ := precomputed% 20800 0x0110c7e45ab208ad
  computed_nat% (Int.toNat (
      ((oddSumLitP38B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `38`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP38 : (oddPanelLitP38 : ℤ) = oddPanelSum 38 + zBias 256 650 := by
  have hlit : (oddPanelLitP38 : ℤ) =
      ((oddSumLitP38B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP38B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP38B0
  have h1 := oddSumP38B1
  have h2 := oddSumP38B2
  have h3 := oddSumP38B3
  have h4 := oddSumP38B4
  have h5 := oddSumP38B5
  have h6 := oddSumP38B6
  have h7 := oddSumP38B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `38` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP38 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 38 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP38N0.2, gramFlagsP38N1.2, gramFlagsP38N2.2, gramFlagsP38N3.2,
      gramFlagsP38N4.2, gramFlagsP38N5.2, gramFlagsP38N6.2, gramFlagsP38N7.2,
      gramFlagsP38N8.2, gramFlagsP38N9.2, gramFlagsP38N10.2, gramFlagsP38N11.2,
      gramFlagsP38N12.2, gramFlagsP38N13.2, gramFlagsP38N14.2, gramFlagsP38N15.2,
      gramFlagsP38N16.2, gramFlagsP38N17.2, gramFlagsP38N18.2, gramFlagsP38N19.2,
      gramFlagsP38N20.2, gramFlagsP38N21.2, gramFlagsP38N22.2, gramFlagsP38N23.2,
      gramFlagsP38N24.2, gramFlagsP38N25.2, gramFlagsP38N26.2, gramFlagsP38N27.2,
      gramFlagsP38N28.2, gramFlagsP38N29.2, gramFlagsP38N30.2, gramFlagsP38N31.2]

/-- The weighted pair rows of the `32` nodes of panel `38`, even sector, plus the bias. -/
def evenPanelLitP38 : ℕ := precomputed% 12160 0x22566710ee31d9d4
  computed_nat% (Int.toNat (
      ((evenSumLitP38B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `38`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP38 : (evenPanelLitP38 : ℤ) = evenPanelSum 38 + zBias 256 380 := by
  have hlit : (evenPanelLitP38 : ℤ) =
      ((evenSumLitP38B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP38B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP38B0
  have h1 := evenSumP38B1
  have h2 := evenSumP38B2
  have h3 := evenSumP38B3
  have h4 := evenSumP38B4
  have h5 := evenSumP38B5
  have h6 := evenSumP38B6
  have h7 := evenSumP38B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
