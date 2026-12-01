/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P19G3

/-!
# The Gram kernel on panel `19`

The flags of the `32` nodes of panel `19` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `19` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP19 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP19N0.1, gramFlagsP19N1.1, gramFlagsP19N2.1, gramFlagsP19N3.1,
      gramFlagsP19N4.1, gramFlagsP19N5.1, gramFlagsP19N6.1, gramFlagsP19N7.1,
      gramFlagsP19N8.1, gramFlagsP19N9.1, gramFlagsP19N10.1, gramFlagsP19N11.1,
      gramFlagsP19N12.1, gramFlagsP19N13.1, gramFlagsP19N14.1, gramFlagsP19N15.1,
      gramFlagsP19N16.1, gramFlagsP19N17.1, gramFlagsP19N18.1, gramFlagsP19N19.1,
      gramFlagsP19N20.1, gramFlagsP19N21.1, gramFlagsP19N22.1, gramFlagsP19N23.1,
      gramFlagsP19N24.1, gramFlagsP19N25.1, gramFlagsP19N26.1, gramFlagsP19N27.1,
      gramFlagsP19N28.1, gramFlagsP19N29.1, gramFlagsP19N30.1, gramFlagsP19N31.1]

/-- The weighted pair rows of the `32` nodes of panel `19`, odd sector, plus the bias. -/
def oddPanelLitP19 : ℕ := precomputed% 20800 0x33a21ad36fbe4e6a
  computed_nat% (Int.toNat (
      ((oddSumLitP19B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `19`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP19 : (oddPanelLitP19 : ℤ) = oddPanelSum 19 + zBias 256 650 := by
  have hlit : (oddPanelLitP19 : ℤ) =
      ((oddSumLitP19B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP19B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP19B0
  have h1 := oddSumP19B1
  have h2 := oddSumP19B2
  have h3 := oddSumP19B3
  have h4 := oddSumP19B4
  have h5 := oddSumP19B5
  have h6 := oddSumP19B6
  have h7 := oddSumP19B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `19` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP19 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 19 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP19N0.2, gramFlagsP19N1.2, gramFlagsP19N2.2, gramFlagsP19N3.2,
      gramFlagsP19N4.2, gramFlagsP19N5.2, gramFlagsP19N6.2, gramFlagsP19N7.2,
      gramFlagsP19N8.2, gramFlagsP19N9.2, gramFlagsP19N10.2, gramFlagsP19N11.2,
      gramFlagsP19N12.2, gramFlagsP19N13.2, gramFlagsP19N14.2, gramFlagsP19N15.2,
      gramFlagsP19N16.2, gramFlagsP19N17.2, gramFlagsP19N18.2, gramFlagsP19N19.2,
      gramFlagsP19N20.2, gramFlagsP19N21.2, gramFlagsP19N22.2, gramFlagsP19N23.2,
      gramFlagsP19N24.2, gramFlagsP19N25.2, gramFlagsP19N26.2, gramFlagsP19N27.2,
      gramFlagsP19N28.2, gramFlagsP19N29.2, gramFlagsP19N30.2, gramFlagsP19N31.2]

/-- The weighted pair rows of the `32` nodes of panel `19`, even sector, plus the bias. -/
def evenPanelLitP19 : ℕ := precomputed% 12160 0xe002d8779c0b9e4f
  computed_nat% (Int.toNat (
      ((evenSumLitP19B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `19`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP19 : (evenPanelLitP19 : ℤ) = evenPanelSum 19 + zBias 256 380 := by
  have hlit : (evenPanelLitP19 : ℤ) =
      ((evenSumLitP19B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP19B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP19B0
  have h1 := evenSumP19B1
  have h2 := evenSumP19B2
  have h3 := evenSumP19B3
  have h4 := evenSumP19B4
  have h5 := evenSumP19B5
  have h6 := evenSumP19B6
  have h7 := evenSumP19B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
