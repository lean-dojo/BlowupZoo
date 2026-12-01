/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P26G3

/-!
# The Gram kernel on panel `26`

The flags of the `32` nodes of panel `26` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `26` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP26 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP26N0.1, gramFlagsP26N1.1, gramFlagsP26N2.1, gramFlagsP26N3.1,
      gramFlagsP26N4.1, gramFlagsP26N5.1, gramFlagsP26N6.1, gramFlagsP26N7.1,
      gramFlagsP26N8.1, gramFlagsP26N9.1, gramFlagsP26N10.1, gramFlagsP26N11.1,
      gramFlagsP26N12.1, gramFlagsP26N13.1, gramFlagsP26N14.1, gramFlagsP26N15.1,
      gramFlagsP26N16.1, gramFlagsP26N17.1, gramFlagsP26N18.1, gramFlagsP26N19.1,
      gramFlagsP26N20.1, gramFlagsP26N21.1, gramFlagsP26N22.1, gramFlagsP26N23.1,
      gramFlagsP26N24.1, gramFlagsP26N25.1, gramFlagsP26N26.1, gramFlagsP26N27.1,
      gramFlagsP26N28.1, gramFlagsP26N29.1, gramFlagsP26N30.1, gramFlagsP26N31.1]

/-- The weighted pair rows of the `32` nodes of panel `26`, odd sector, plus the bias. -/
def oddPanelLitP26 : ℕ := precomputed% 20800 0x19d181cf108adb47
  computed_nat% (Int.toNat (
      ((oddSumLitP26B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `26`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP26 : (oddPanelLitP26 : ℤ) = oddPanelSum 26 + zBias 256 650 := by
  have hlit : (oddPanelLitP26 : ℤ) =
      ((oddSumLitP26B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP26B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP26B0
  have h1 := oddSumP26B1
  have h2 := oddSumP26B2
  have h3 := oddSumP26B3
  have h4 := oddSumP26B4
  have h5 := oddSumP26B5
  have h6 := oddSumP26B6
  have h7 := oddSumP26B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `26` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP26 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 26 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP26N0.2, gramFlagsP26N1.2, gramFlagsP26N2.2, gramFlagsP26N3.2,
      gramFlagsP26N4.2, gramFlagsP26N5.2, gramFlagsP26N6.2, gramFlagsP26N7.2,
      gramFlagsP26N8.2, gramFlagsP26N9.2, gramFlagsP26N10.2, gramFlagsP26N11.2,
      gramFlagsP26N12.2, gramFlagsP26N13.2, gramFlagsP26N14.2, gramFlagsP26N15.2,
      gramFlagsP26N16.2, gramFlagsP26N17.2, gramFlagsP26N18.2, gramFlagsP26N19.2,
      gramFlagsP26N20.2, gramFlagsP26N21.2, gramFlagsP26N22.2, gramFlagsP26N23.2,
      gramFlagsP26N24.2, gramFlagsP26N25.2, gramFlagsP26N26.2, gramFlagsP26N27.2,
      gramFlagsP26N28.2, gramFlagsP26N29.2, gramFlagsP26N30.2, gramFlagsP26N31.2]

/-- The weighted pair rows of the `32` nodes of panel `26`, even sector, plus the bias. -/
def evenPanelLitP26 : ℕ := precomputed% 12160 0xba4b4899cbe26909
  computed_nat% (Int.toNat (
      ((evenSumLitP26B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `26`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP26 : (evenPanelLitP26 : ℤ) = evenPanelSum 26 + zBias 256 380 := by
  have hlit : (evenPanelLitP26 : ℤ) =
      ((evenSumLitP26B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP26B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP26B0
  have h1 := evenSumP26B1
  have h2 := evenSumP26B2
  have h3 := evenSumP26B3
  have h4 := evenSumP26B4
  have h5 := evenSumP26B5
  have h6 := evenSumP26B6
  have h7 := evenSumP26B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
