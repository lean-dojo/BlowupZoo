/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P27G3

/-!
# The Gram kernel on panel `27`

The flags of the `32` nodes of panel `27` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `27` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP27 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP27N0.1, gramFlagsP27N1.1, gramFlagsP27N2.1, gramFlagsP27N3.1,
      gramFlagsP27N4.1, gramFlagsP27N5.1, gramFlagsP27N6.1, gramFlagsP27N7.1,
      gramFlagsP27N8.1, gramFlagsP27N9.1, gramFlagsP27N10.1, gramFlagsP27N11.1,
      gramFlagsP27N12.1, gramFlagsP27N13.1, gramFlagsP27N14.1, gramFlagsP27N15.1,
      gramFlagsP27N16.1, gramFlagsP27N17.1, gramFlagsP27N18.1, gramFlagsP27N19.1,
      gramFlagsP27N20.1, gramFlagsP27N21.1, gramFlagsP27N22.1, gramFlagsP27N23.1,
      gramFlagsP27N24.1, gramFlagsP27N25.1, gramFlagsP27N26.1, gramFlagsP27N27.1,
      gramFlagsP27N28.1, gramFlagsP27N29.1, gramFlagsP27N30.1, gramFlagsP27N31.1]

/-- The weighted pair rows of the `32` nodes of panel `27`, odd sector, plus the bias. -/
def oddPanelLitP27 : ℕ := precomputed% 20800 0xe7b611e7ad50649c
  computed_nat% (Int.toNat (
      ((oddSumLitP27B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `27`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP27 : (oddPanelLitP27 : ℤ) = oddPanelSum 27 + zBias 256 650 := by
  have hlit : (oddPanelLitP27 : ℤ) =
      ((oddSumLitP27B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP27B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP27B0
  have h1 := oddSumP27B1
  have h2 := oddSumP27B2
  have h3 := oddSumP27B3
  have h4 := oddSumP27B4
  have h5 := oddSumP27B5
  have h6 := oddSumP27B6
  have h7 := oddSumP27B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `27` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP27 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 27 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP27N0.2, gramFlagsP27N1.2, gramFlagsP27N2.2, gramFlagsP27N3.2,
      gramFlagsP27N4.2, gramFlagsP27N5.2, gramFlagsP27N6.2, gramFlagsP27N7.2,
      gramFlagsP27N8.2, gramFlagsP27N9.2, gramFlagsP27N10.2, gramFlagsP27N11.2,
      gramFlagsP27N12.2, gramFlagsP27N13.2, gramFlagsP27N14.2, gramFlagsP27N15.2,
      gramFlagsP27N16.2, gramFlagsP27N17.2, gramFlagsP27N18.2, gramFlagsP27N19.2,
      gramFlagsP27N20.2, gramFlagsP27N21.2, gramFlagsP27N22.2, gramFlagsP27N23.2,
      gramFlagsP27N24.2, gramFlagsP27N25.2, gramFlagsP27N26.2, gramFlagsP27N27.2,
      gramFlagsP27N28.2, gramFlagsP27N29.2, gramFlagsP27N30.2, gramFlagsP27N31.2]

/-- The weighted pair rows of the `32` nodes of panel `27`, even sector, plus the bias. -/
def evenPanelLitP27 : ℕ := precomputed% 12160 0x8a68afe25202744b
  computed_nat% (Int.toNat (
      ((evenSumLitP27B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `27`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP27 : (evenPanelLitP27 : ℤ) = evenPanelSum 27 + zBias 256 380 := by
  have hlit : (evenPanelLitP27 : ℤ) =
      ((evenSumLitP27B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP27B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP27B0
  have h1 := evenSumP27B1
  have h2 := evenSumP27B2
  have h3 := evenSumP27B3
  have h4 := evenSumP27B4
  have h5 := evenSumP27B5
  have h6 := evenSumP27B6
  have h7 := evenSumP27B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
