/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P10G3

/-!
# The Gram kernel on panel `10`

The flags of the `32` nodes of panel `10` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `10` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP10 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP10N0.1, gramFlagsP10N1.1, gramFlagsP10N2.1, gramFlagsP10N3.1,
      gramFlagsP10N4.1, gramFlagsP10N5.1, gramFlagsP10N6.1, gramFlagsP10N7.1,
      gramFlagsP10N8.1, gramFlagsP10N9.1, gramFlagsP10N10.1, gramFlagsP10N11.1,
      gramFlagsP10N12.1, gramFlagsP10N13.1, gramFlagsP10N14.1, gramFlagsP10N15.1,
      gramFlagsP10N16.1, gramFlagsP10N17.1, gramFlagsP10N18.1, gramFlagsP10N19.1,
      gramFlagsP10N20.1, gramFlagsP10N21.1, gramFlagsP10N22.1, gramFlagsP10N23.1,
      gramFlagsP10N24.1, gramFlagsP10N25.1, gramFlagsP10N26.1, gramFlagsP10N27.1,
      gramFlagsP10N28.1, gramFlagsP10N29.1, gramFlagsP10N30.1, gramFlagsP10N31.1]

/-- The weighted pair rows of the `32` nodes of panel `10`, odd sector, plus the bias. -/
def oddPanelLitP10 : ℕ := precomputed% 20800 0x6bbe44c301950566
  computed_nat% (Int.toNat (
      ((oddSumLitP10B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `10`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP10 : (oddPanelLitP10 : ℤ) = oddPanelSum 10 + zBias 256 650 := by
  have hlit : (oddPanelLitP10 : ℤ) =
      ((oddSumLitP10B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP10B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP10B0
  have h1 := oddSumP10B1
  have h2 := oddSumP10B2
  have h3 := oddSumP10B3
  have h4 := oddSumP10B4
  have h5 := oddSumP10B5
  have h6 := oddSumP10B6
  have h7 := oddSumP10B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `10` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP10 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 10 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP10N0.2, gramFlagsP10N1.2, gramFlagsP10N2.2, gramFlagsP10N3.2,
      gramFlagsP10N4.2, gramFlagsP10N5.2, gramFlagsP10N6.2, gramFlagsP10N7.2,
      gramFlagsP10N8.2, gramFlagsP10N9.2, gramFlagsP10N10.2, gramFlagsP10N11.2,
      gramFlagsP10N12.2, gramFlagsP10N13.2, gramFlagsP10N14.2, gramFlagsP10N15.2,
      gramFlagsP10N16.2, gramFlagsP10N17.2, gramFlagsP10N18.2, gramFlagsP10N19.2,
      gramFlagsP10N20.2, gramFlagsP10N21.2, gramFlagsP10N22.2, gramFlagsP10N23.2,
      gramFlagsP10N24.2, gramFlagsP10N25.2, gramFlagsP10N26.2, gramFlagsP10N27.2,
      gramFlagsP10N28.2, gramFlagsP10N29.2, gramFlagsP10N30.2, gramFlagsP10N31.2]

/-- The weighted pair rows of the `32` nodes of panel `10`, even sector, plus the bias. -/
def evenPanelLitP10 : ℕ := precomputed% 12160 0xd49592bdcb9ab2e1
  computed_nat% (Int.toNat (
      ((evenSumLitP10B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `10`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP10 : (evenPanelLitP10 : ℤ) = evenPanelSum 10 + zBias 256 380 := by
  have hlit : (evenPanelLitP10 : ℤ) =
      ((evenSumLitP10B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP10B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP10B0
  have h1 := evenSumP10B1
  have h2 := evenSumP10B2
  have h3 := evenSumP10B3
  have h4 := evenSumP10B4
  have h5 := evenSumP10B5
  have h6 := evenSumP10B6
  have h7 := evenSumP10B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
