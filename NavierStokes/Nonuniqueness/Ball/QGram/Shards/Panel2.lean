/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P2G3

/-!
# The Gram kernel on panel `2`

The flags of the `32` nodes of panel `2` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `2` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP2 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP2N0.1, gramFlagsP2N1.1, gramFlagsP2N2.1, gramFlagsP2N3.1,
      gramFlagsP2N4.1, gramFlagsP2N5.1, gramFlagsP2N6.1, gramFlagsP2N7.1,
      gramFlagsP2N8.1, gramFlagsP2N9.1, gramFlagsP2N10.1, gramFlagsP2N11.1,
      gramFlagsP2N12.1, gramFlagsP2N13.1, gramFlagsP2N14.1, gramFlagsP2N15.1,
      gramFlagsP2N16.1, gramFlagsP2N17.1, gramFlagsP2N18.1, gramFlagsP2N19.1,
      gramFlagsP2N20.1, gramFlagsP2N21.1, gramFlagsP2N22.1, gramFlagsP2N23.1,
      gramFlagsP2N24.1, gramFlagsP2N25.1, gramFlagsP2N26.1, gramFlagsP2N27.1,
      gramFlagsP2N28.1, gramFlagsP2N29.1, gramFlagsP2N30.1, gramFlagsP2N31.1]

/-- The weighted pair rows of the `32` nodes of panel `2`, odd sector, plus the bias. -/
def oddPanelLitP2 : ℕ := precomputed% 20800 0x2e3de7531a145492
  computed_nat% (Int.toNat (
      ((oddSumLitP2B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `2`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP2 : (oddPanelLitP2 : ℤ) = oddPanelSum 2 + zBias 256 650 := by
  have hlit : (oddPanelLitP2 : ℤ) =
      ((oddSumLitP2B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP2B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP2B0
  have h1 := oddSumP2B1
  have h2 := oddSumP2B2
  have h3 := oddSumP2B3
  have h4 := oddSumP2B4
  have h5 := oddSumP2B5
  have h6 := oddSumP2B6
  have h7 := oddSumP2B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `2` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP2 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 2 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP2N0.2, gramFlagsP2N1.2, gramFlagsP2N2.2, gramFlagsP2N3.2,
      gramFlagsP2N4.2, gramFlagsP2N5.2, gramFlagsP2N6.2, gramFlagsP2N7.2,
      gramFlagsP2N8.2, gramFlagsP2N9.2, gramFlagsP2N10.2, gramFlagsP2N11.2,
      gramFlagsP2N12.2, gramFlagsP2N13.2, gramFlagsP2N14.2, gramFlagsP2N15.2,
      gramFlagsP2N16.2, gramFlagsP2N17.2, gramFlagsP2N18.2, gramFlagsP2N19.2,
      gramFlagsP2N20.2, gramFlagsP2N21.2, gramFlagsP2N22.2, gramFlagsP2N23.2,
      gramFlagsP2N24.2, gramFlagsP2N25.2, gramFlagsP2N26.2, gramFlagsP2N27.2,
      gramFlagsP2N28.2, gramFlagsP2N29.2, gramFlagsP2N30.2, gramFlagsP2N31.2]

/-- The weighted pair rows of the `32` nodes of panel `2`, even sector, plus the bias. -/
def evenPanelLitP2 : ℕ := precomputed% 12160 0xeeb26d748e6c3c40
  computed_nat% (Int.toNat (
      ((evenSumLitP2B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `2`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP2 : (evenPanelLitP2 : ℤ) = evenPanelSum 2 + zBias 256 380 := by
  have hlit : (evenPanelLitP2 : ℤ) =
      ((evenSumLitP2B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP2B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP2B0
  have h1 := evenSumP2B1
  have h2 := evenSumP2B2
  have h3 := evenSumP2B3
  have h4 := evenSumP2B4
  have h5 := evenSumP2B5
  have h6 := evenSumP2B6
  have h7 := evenSumP2B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
