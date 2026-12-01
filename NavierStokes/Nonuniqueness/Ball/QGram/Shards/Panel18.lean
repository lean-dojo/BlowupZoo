/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P18G3

/-!
# The Gram kernel on panel `18`

The flags of the `32` nodes of panel `18` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `18` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP18 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP18N0.1, gramFlagsP18N1.1, gramFlagsP18N2.1, gramFlagsP18N3.1,
      gramFlagsP18N4.1, gramFlagsP18N5.1, gramFlagsP18N6.1, gramFlagsP18N7.1,
      gramFlagsP18N8.1, gramFlagsP18N9.1, gramFlagsP18N10.1, gramFlagsP18N11.1,
      gramFlagsP18N12.1, gramFlagsP18N13.1, gramFlagsP18N14.1, gramFlagsP18N15.1,
      gramFlagsP18N16.1, gramFlagsP18N17.1, gramFlagsP18N18.1, gramFlagsP18N19.1,
      gramFlagsP18N20.1, gramFlagsP18N21.1, gramFlagsP18N22.1, gramFlagsP18N23.1,
      gramFlagsP18N24.1, gramFlagsP18N25.1, gramFlagsP18N26.1, gramFlagsP18N27.1,
      gramFlagsP18N28.1, gramFlagsP18N29.1, gramFlagsP18N30.1, gramFlagsP18N31.1]

/-- The weighted pair rows of the `32` nodes of panel `18`, odd sector, plus the bias. -/
def oddPanelLitP18 : ℕ := precomputed% 20800 0x1768788fe7b34106
  computed_nat% (Int.toNat (
      ((oddSumLitP18B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `18`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP18 : (oddPanelLitP18 : ℤ) = oddPanelSum 18 + zBias 256 650 := by
  have hlit : (oddPanelLitP18 : ℤ) =
      ((oddSumLitP18B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP18B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP18B0
  have h1 := oddSumP18B1
  have h2 := oddSumP18B2
  have h3 := oddSumP18B3
  have h4 := oddSumP18B4
  have h5 := oddSumP18B5
  have h6 := oddSumP18B6
  have h7 := oddSumP18B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `18` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP18 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 18 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP18N0.2, gramFlagsP18N1.2, gramFlagsP18N2.2, gramFlagsP18N3.2,
      gramFlagsP18N4.2, gramFlagsP18N5.2, gramFlagsP18N6.2, gramFlagsP18N7.2,
      gramFlagsP18N8.2, gramFlagsP18N9.2, gramFlagsP18N10.2, gramFlagsP18N11.2,
      gramFlagsP18N12.2, gramFlagsP18N13.2, gramFlagsP18N14.2, gramFlagsP18N15.2,
      gramFlagsP18N16.2, gramFlagsP18N17.2, gramFlagsP18N18.2, gramFlagsP18N19.2,
      gramFlagsP18N20.2, gramFlagsP18N21.2, gramFlagsP18N22.2, gramFlagsP18N23.2,
      gramFlagsP18N24.2, gramFlagsP18N25.2, gramFlagsP18N26.2, gramFlagsP18N27.2,
      gramFlagsP18N28.2, gramFlagsP18N29.2, gramFlagsP18N30.2, gramFlagsP18N31.2]

/-- The weighted pair rows of the `32` nodes of panel `18`, even sector, plus the bias. -/
def evenPanelLitP18 : ℕ := precomputed% 12160 0x8510989e793a85b1
  computed_nat% (Int.toNat (
      ((evenSumLitP18B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `18`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP18 : (evenPanelLitP18 : ℤ) = evenPanelSum 18 + zBias 256 380 := by
  have hlit : (evenPanelLitP18 : ℤ) =
      ((evenSumLitP18B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP18B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP18B0
  have h1 := evenSumP18B1
  have h2 := evenSumP18B2
  have h3 := evenSumP18B3
  have h4 := evenSumP18B4
  have h5 := evenSumP18B5
  have h6 := evenSumP18B6
  have h7 := evenSumP18B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
