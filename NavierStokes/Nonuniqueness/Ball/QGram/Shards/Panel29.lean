/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P29G3

/-!
# The Gram kernel on panel `29`

The flags of the `32` nodes of panel `29` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `29` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP29 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP29N0.1, gramFlagsP29N1.1, gramFlagsP29N2.1, gramFlagsP29N3.1,
      gramFlagsP29N4.1, gramFlagsP29N5.1, gramFlagsP29N6.1, gramFlagsP29N7.1,
      gramFlagsP29N8.1, gramFlagsP29N9.1, gramFlagsP29N10.1, gramFlagsP29N11.1,
      gramFlagsP29N12.1, gramFlagsP29N13.1, gramFlagsP29N14.1, gramFlagsP29N15.1,
      gramFlagsP29N16.1, gramFlagsP29N17.1, gramFlagsP29N18.1, gramFlagsP29N19.1,
      gramFlagsP29N20.1, gramFlagsP29N21.1, gramFlagsP29N22.1, gramFlagsP29N23.1,
      gramFlagsP29N24.1, gramFlagsP29N25.1, gramFlagsP29N26.1, gramFlagsP29N27.1,
      gramFlagsP29N28.1, gramFlagsP29N29.1, gramFlagsP29N30.1, gramFlagsP29N31.1]

/-- The weighted pair rows of the `32` nodes of panel `29`, odd sector, plus the bias. -/
def oddPanelLitP29 : ℕ := precomputed% 20800 0x68c4ffa4425b60ec
  computed_nat% (Int.toNat (
      ((oddSumLitP29B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `29`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP29 : (oddPanelLitP29 : ℤ) = oddPanelSum 29 + zBias 256 650 := by
  have hlit : (oddPanelLitP29 : ℤ) =
      ((oddSumLitP29B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP29B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP29B0
  have h1 := oddSumP29B1
  have h2 := oddSumP29B2
  have h3 := oddSumP29B3
  have h4 := oddSumP29B4
  have h5 := oddSumP29B5
  have h6 := oddSumP29B6
  have h7 := oddSumP29B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `29` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP29 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 29 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP29N0.2, gramFlagsP29N1.2, gramFlagsP29N2.2, gramFlagsP29N3.2,
      gramFlagsP29N4.2, gramFlagsP29N5.2, gramFlagsP29N6.2, gramFlagsP29N7.2,
      gramFlagsP29N8.2, gramFlagsP29N9.2, gramFlagsP29N10.2, gramFlagsP29N11.2,
      gramFlagsP29N12.2, gramFlagsP29N13.2, gramFlagsP29N14.2, gramFlagsP29N15.2,
      gramFlagsP29N16.2, gramFlagsP29N17.2, gramFlagsP29N18.2, gramFlagsP29N19.2,
      gramFlagsP29N20.2, gramFlagsP29N21.2, gramFlagsP29N22.2, gramFlagsP29N23.2,
      gramFlagsP29N24.2, gramFlagsP29N25.2, gramFlagsP29N26.2, gramFlagsP29N27.2,
      gramFlagsP29N28.2, gramFlagsP29N29.2, gramFlagsP29N30.2, gramFlagsP29N31.2]

/-- The weighted pair rows of the `32` nodes of panel `29`, even sector, plus the bias. -/
def evenPanelLitP29 : ℕ := precomputed% 12160 0x7fa6026063f84405
  computed_nat% (Int.toNat (
      ((evenSumLitP29B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `29`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP29 : (evenPanelLitP29 : ℤ) = evenPanelSum 29 + zBias 256 380 := by
  have hlit : (evenPanelLitP29 : ℤ) =
      ((evenSumLitP29B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP29B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP29B0
  have h1 := evenSumP29B1
  have h2 := evenSumP29B2
  have h3 := evenSumP29B3
  have h4 := evenSumP29B4
  have h5 := evenSumP29B5
  have h6 := evenSumP29B6
  have h7 := evenSumP29B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
