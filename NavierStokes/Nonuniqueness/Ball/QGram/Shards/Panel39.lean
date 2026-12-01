/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P39G3

/-!
# The Gram kernel on panel `39`

The flags of the `32` nodes of panel `39` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `39` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP39 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP39N0.1, gramFlagsP39N1.1, gramFlagsP39N2.1, gramFlagsP39N3.1,
      gramFlagsP39N4.1, gramFlagsP39N5.1, gramFlagsP39N6.1, gramFlagsP39N7.1,
      gramFlagsP39N8.1, gramFlagsP39N9.1, gramFlagsP39N10.1, gramFlagsP39N11.1,
      gramFlagsP39N12.1, gramFlagsP39N13.1, gramFlagsP39N14.1, gramFlagsP39N15.1,
      gramFlagsP39N16.1, gramFlagsP39N17.1, gramFlagsP39N18.1, gramFlagsP39N19.1,
      gramFlagsP39N20.1, gramFlagsP39N21.1, gramFlagsP39N22.1, gramFlagsP39N23.1,
      gramFlagsP39N24.1, gramFlagsP39N25.1, gramFlagsP39N26.1, gramFlagsP39N27.1,
      gramFlagsP39N28.1, gramFlagsP39N29.1, gramFlagsP39N30.1, gramFlagsP39N31.1]

/-- The weighted pair rows of the `32` nodes of panel `39`, odd sector, plus the bias. -/
def oddPanelLitP39 : ℕ := precomputed% 20800 0xad7de85da3b0b2a1
  computed_nat% (Int.toNat (
      ((oddSumLitP39B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `39`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP39 : (oddPanelLitP39 : ℤ) = oddPanelSum 39 + zBias 256 650 := by
  have hlit : (oddPanelLitP39 : ℤ) =
      ((oddSumLitP39B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP39B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP39B0
  have h1 := oddSumP39B1
  have h2 := oddSumP39B2
  have h3 := oddSumP39B3
  have h4 := oddSumP39B4
  have h5 := oddSumP39B5
  have h6 := oddSumP39B6
  have h7 := oddSumP39B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `39` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP39 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 39 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP39N0.2, gramFlagsP39N1.2, gramFlagsP39N2.2, gramFlagsP39N3.2,
      gramFlagsP39N4.2, gramFlagsP39N5.2, gramFlagsP39N6.2, gramFlagsP39N7.2,
      gramFlagsP39N8.2, gramFlagsP39N9.2, gramFlagsP39N10.2, gramFlagsP39N11.2,
      gramFlagsP39N12.2, gramFlagsP39N13.2, gramFlagsP39N14.2, gramFlagsP39N15.2,
      gramFlagsP39N16.2, gramFlagsP39N17.2, gramFlagsP39N18.2, gramFlagsP39N19.2,
      gramFlagsP39N20.2, gramFlagsP39N21.2, gramFlagsP39N22.2, gramFlagsP39N23.2,
      gramFlagsP39N24.2, gramFlagsP39N25.2, gramFlagsP39N26.2, gramFlagsP39N27.2,
      gramFlagsP39N28.2, gramFlagsP39N29.2, gramFlagsP39N30.2, gramFlagsP39N31.2]

/-- The weighted pair rows of the `32` nodes of panel `39`, even sector, plus the bias. -/
def evenPanelLitP39 : ℕ := precomputed% 12160 0x99285e8809c56382
  computed_nat% (Int.toNat (
      ((evenSumLitP39B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `39`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP39 : (evenPanelLitP39 : ℤ) = evenPanelSum 39 + zBias 256 380 := by
  have hlit : (evenPanelLitP39 : ℤ) =
      ((evenSumLitP39B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP39B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP39B0
  have h1 := evenSumP39B1
  have h2 := evenSumP39B2
  have h3 := evenSumP39B3
  have h4 := evenSumP39B4
  have h5 := evenSumP39B5
  have h6 := evenSumP39B6
  have h7 := evenSumP39B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
