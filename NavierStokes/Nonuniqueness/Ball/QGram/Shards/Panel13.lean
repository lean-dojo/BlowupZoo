/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P13G3

/-!
# The Gram kernel on panel `13`

The flags of the `32` nodes of panel `13` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `13` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP13 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP13N0.1, gramFlagsP13N1.1, gramFlagsP13N2.1, gramFlagsP13N3.1,
      gramFlagsP13N4.1, gramFlagsP13N5.1, gramFlagsP13N6.1, gramFlagsP13N7.1,
      gramFlagsP13N8.1, gramFlagsP13N9.1, gramFlagsP13N10.1, gramFlagsP13N11.1,
      gramFlagsP13N12.1, gramFlagsP13N13.1, gramFlagsP13N14.1, gramFlagsP13N15.1,
      gramFlagsP13N16.1, gramFlagsP13N17.1, gramFlagsP13N18.1, gramFlagsP13N19.1,
      gramFlagsP13N20.1, gramFlagsP13N21.1, gramFlagsP13N22.1, gramFlagsP13N23.1,
      gramFlagsP13N24.1, gramFlagsP13N25.1, gramFlagsP13N26.1, gramFlagsP13N27.1,
      gramFlagsP13N28.1, gramFlagsP13N29.1, gramFlagsP13N30.1, gramFlagsP13N31.1]

/-- The weighted pair rows of the `32` nodes of panel `13`, odd sector, plus the bias. -/
def oddPanelLitP13 : ℕ := precomputed% 20800 0xb409b9fa38f2ec6b
  computed_nat% (Int.toNat (
      ((oddSumLitP13B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `13`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP13 : (oddPanelLitP13 : ℤ) = oddPanelSum 13 + zBias 256 650 := by
  have hlit : (oddPanelLitP13 : ℤ) =
      ((oddSumLitP13B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP13B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP13B0
  have h1 := oddSumP13B1
  have h2 := oddSumP13B2
  have h3 := oddSumP13B3
  have h4 := oddSumP13B4
  have h5 := oddSumP13B5
  have h6 := oddSumP13B6
  have h7 := oddSumP13B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `13` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP13 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 13 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP13N0.2, gramFlagsP13N1.2, gramFlagsP13N2.2, gramFlagsP13N3.2,
      gramFlagsP13N4.2, gramFlagsP13N5.2, gramFlagsP13N6.2, gramFlagsP13N7.2,
      gramFlagsP13N8.2, gramFlagsP13N9.2, gramFlagsP13N10.2, gramFlagsP13N11.2,
      gramFlagsP13N12.2, gramFlagsP13N13.2, gramFlagsP13N14.2, gramFlagsP13N15.2,
      gramFlagsP13N16.2, gramFlagsP13N17.2, gramFlagsP13N18.2, gramFlagsP13N19.2,
      gramFlagsP13N20.2, gramFlagsP13N21.2, gramFlagsP13N22.2, gramFlagsP13N23.2,
      gramFlagsP13N24.2, gramFlagsP13N25.2, gramFlagsP13N26.2, gramFlagsP13N27.2,
      gramFlagsP13N28.2, gramFlagsP13N29.2, gramFlagsP13N30.2, gramFlagsP13N31.2]

/-- The weighted pair rows of the `32` nodes of panel `13`, even sector, plus the bias. -/
def evenPanelLitP13 : ℕ := precomputed% 12160 0x46526a7286884134
  computed_nat% (Int.toNat (
      ((evenSumLitP13B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `13`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP13 : (evenPanelLitP13 : ℤ) = evenPanelSum 13 + zBias 256 380 := by
  have hlit : (evenPanelLitP13 : ℤ) =
      ((evenSumLitP13B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP13B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP13B0
  have h1 := evenSumP13B1
  have h2 := evenSumP13B2
  have h3 := evenSumP13B3
  have h4 := evenSumP13B4
  have h5 := evenSumP13B5
  have h6 := evenSumP13B6
  have h7 := evenSumP13B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
