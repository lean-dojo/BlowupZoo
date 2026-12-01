/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P28G3

/-!
# The Gram kernel on panel `28`

The flags of the `32` nodes of panel `28` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `28` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP28 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP28N0.1, gramFlagsP28N1.1, gramFlagsP28N2.1, gramFlagsP28N3.1,
      gramFlagsP28N4.1, gramFlagsP28N5.1, gramFlagsP28N6.1, gramFlagsP28N7.1,
      gramFlagsP28N8.1, gramFlagsP28N9.1, gramFlagsP28N10.1, gramFlagsP28N11.1,
      gramFlagsP28N12.1, gramFlagsP28N13.1, gramFlagsP28N14.1, gramFlagsP28N15.1,
      gramFlagsP28N16.1, gramFlagsP28N17.1, gramFlagsP28N18.1, gramFlagsP28N19.1,
      gramFlagsP28N20.1, gramFlagsP28N21.1, gramFlagsP28N22.1, gramFlagsP28N23.1,
      gramFlagsP28N24.1, gramFlagsP28N25.1, gramFlagsP28N26.1, gramFlagsP28N27.1,
      gramFlagsP28N28.1, gramFlagsP28N29.1, gramFlagsP28N30.1, gramFlagsP28N31.1]

/-- The weighted pair rows of the `32` nodes of panel `28`, odd sector, plus the bias. -/
def oddPanelLitP28 : ℕ := precomputed% 20800 0x7ffd3ede7190b79f
  computed_nat% (Int.toNat (
      ((oddSumLitP28B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `28`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP28 : (oddPanelLitP28 : ℤ) = oddPanelSum 28 + zBias 256 650 := by
  have hlit : (oddPanelLitP28 : ℤ) =
      ((oddSumLitP28B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP28B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP28B0
  have h1 := oddSumP28B1
  have h2 := oddSumP28B2
  have h3 := oddSumP28B3
  have h4 := oddSumP28B4
  have h5 := oddSumP28B5
  have h6 := oddSumP28B6
  have h7 := oddSumP28B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `28` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP28 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 28 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP28N0.2, gramFlagsP28N1.2, gramFlagsP28N2.2, gramFlagsP28N3.2,
      gramFlagsP28N4.2, gramFlagsP28N5.2, gramFlagsP28N6.2, gramFlagsP28N7.2,
      gramFlagsP28N8.2, gramFlagsP28N9.2, gramFlagsP28N10.2, gramFlagsP28N11.2,
      gramFlagsP28N12.2, gramFlagsP28N13.2, gramFlagsP28N14.2, gramFlagsP28N15.2,
      gramFlagsP28N16.2, gramFlagsP28N17.2, gramFlagsP28N18.2, gramFlagsP28N19.2,
      gramFlagsP28N20.2, gramFlagsP28N21.2, gramFlagsP28N22.2, gramFlagsP28N23.2,
      gramFlagsP28N24.2, gramFlagsP28N25.2, gramFlagsP28N26.2, gramFlagsP28N27.2,
      gramFlagsP28N28.2, gramFlagsP28N29.2, gramFlagsP28N30.2, gramFlagsP28N31.2]

/-- The weighted pair rows of the `32` nodes of panel `28`, even sector, plus the bias. -/
def evenPanelLitP28 : ℕ := precomputed% 12160 0xf25ef462a0cbcf66
  computed_nat% (Int.toNat (
      ((evenSumLitP28B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `28`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP28 : (evenPanelLitP28 : ℤ) = evenPanelSum 28 + zBias 256 380 := by
  have hlit : (evenPanelLitP28 : ℤ) =
      ((evenSumLitP28B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP28B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP28B0
  have h1 := evenSumP28B1
  have h2 := evenSumP28B2
  have h3 := evenSumP28B3
  have h4 := evenSumP28B4
  have h5 := evenSumP28B5
  have h6 := evenSumP28B6
  have h7 := evenSumP28B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
