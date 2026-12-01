/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P24G3

/-!
# The Gram kernel on panel `24`

The flags of the `32` nodes of panel `24` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `24` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP24 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP24N0.1, gramFlagsP24N1.1, gramFlagsP24N2.1, gramFlagsP24N3.1,
      gramFlagsP24N4.1, gramFlagsP24N5.1, gramFlagsP24N6.1, gramFlagsP24N7.1,
      gramFlagsP24N8.1, gramFlagsP24N9.1, gramFlagsP24N10.1, gramFlagsP24N11.1,
      gramFlagsP24N12.1, gramFlagsP24N13.1, gramFlagsP24N14.1, gramFlagsP24N15.1,
      gramFlagsP24N16.1, gramFlagsP24N17.1, gramFlagsP24N18.1, gramFlagsP24N19.1,
      gramFlagsP24N20.1, gramFlagsP24N21.1, gramFlagsP24N22.1, gramFlagsP24N23.1,
      gramFlagsP24N24.1, gramFlagsP24N25.1, gramFlagsP24N26.1, gramFlagsP24N27.1,
      gramFlagsP24N28.1, gramFlagsP24N29.1, gramFlagsP24N30.1, gramFlagsP24N31.1]

/-- The weighted pair rows of the `32` nodes of panel `24`, odd sector, plus the bias. -/
def oddPanelLitP24 : ℕ := precomputed% 20800 0x84f3c6ab94273896
  computed_nat% (Int.toNat (
      ((oddSumLitP24B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `24`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP24 : (oddPanelLitP24 : ℤ) = oddPanelSum 24 + zBias 256 650 := by
  have hlit : (oddPanelLitP24 : ℤ) =
      ((oddSumLitP24B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP24B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP24B0
  have h1 := oddSumP24B1
  have h2 := oddSumP24B2
  have h3 := oddSumP24B3
  have h4 := oddSumP24B4
  have h5 := oddSumP24B5
  have h6 := oddSumP24B6
  have h7 := oddSumP24B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `24` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP24 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 24 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP24N0.2, gramFlagsP24N1.2, gramFlagsP24N2.2, gramFlagsP24N3.2,
      gramFlagsP24N4.2, gramFlagsP24N5.2, gramFlagsP24N6.2, gramFlagsP24N7.2,
      gramFlagsP24N8.2, gramFlagsP24N9.2, gramFlagsP24N10.2, gramFlagsP24N11.2,
      gramFlagsP24N12.2, gramFlagsP24N13.2, gramFlagsP24N14.2, gramFlagsP24N15.2,
      gramFlagsP24N16.2, gramFlagsP24N17.2, gramFlagsP24N18.2, gramFlagsP24N19.2,
      gramFlagsP24N20.2, gramFlagsP24N21.2, gramFlagsP24N22.2, gramFlagsP24N23.2,
      gramFlagsP24N24.2, gramFlagsP24N25.2, gramFlagsP24N26.2, gramFlagsP24N27.2,
      gramFlagsP24N28.2, gramFlagsP24N29.2, gramFlagsP24N30.2, gramFlagsP24N31.2]

/-- The weighted pair rows of the `32` nodes of panel `24`, even sector, plus the bias. -/
def evenPanelLitP24 : ℕ := precomputed% 12160 0x863031b2d126accc
  computed_nat% (Int.toNat (
      ((evenSumLitP24B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `24`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP24 : (evenPanelLitP24 : ℤ) = evenPanelSum 24 + zBias 256 380 := by
  have hlit : (evenPanelLitP24 : ℤ) =
      ((evenSumLitP24B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP24B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP24B0
  have h1 := evenSumP24B1
  have h2 := evenSumP24B2
  have h3 := evenSumP24B3
  have h4 := evenSumP24B4
  have h5 := evenSumP24B5
  have h6 := evenSumP24B6
  have h7 := evenSumP24B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
