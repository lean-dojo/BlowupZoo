/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P14G3

/-!
# The Gram kernel on panel `14`

The flags of the `32` nodes of panel `14` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `14` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP14 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP14N0.1, gramFlagsP14N1.1, gramFlagsP14N2.1, gramFlagsP14N3.1,
      gramFlagsP14N4.1, gramFlagsP14N5.1, gramFlagsP14N6.1, gramFlagsP14N7.1,
      gramFlagsP14N8.1, gramFlagsP14N9.1, gramFlagsP14N10.1, gramFlagsP14N11.1,
      gramFlagsP14N12.1, gramFlagsP14N13.1, gramFlagsP14N14.1, gramFlagsP14N15.1,
      gramFlagsP14N16.1, gramFlagsP14N17.1, gramFlagsP14N18.1, gramFlagsP14N19.1,
      gramFlagsP14N20.1, gramFlagsP14N21.1, gramFlagsP14N22.1, gramFlagsP14N23.1,
      gramFlagsP14N24.1, gramFlagsP14N25.1, gramFlagsP14N26.1, gramFlagsP14N27.1,
      gramFlagsP14N28.1, gramFlagsP14N29.1, gramFlagsP14N30.1, gramFlagsP14N31.1]

/-- The weighted pair rows of the `32` nodes of panel `14`, odd sector, plus the bias. -/
def oddPanelLitP14 : ℕ := precomputed% 20800 0x1ea167f48519d333
  computed_nat% (Int.toNat (
      ((oddSumLitP14B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `14`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP14 : (oddPanelLitP14 : ℤ) = oddPanelSum 14 + zBias 256 650 := by
  have hlit : (oddPanelLitP14 : ℤ) =
      ((oddSumLitP14B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP14B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP14B0
  have h1 := oddSumP14B1
  have h2 := oddSumP14B2
  have h3 := oddSumP14B3
  have h4 := oddSumP14B4
  have h5 := oddSumP14B5
  have h6 := oddSumP14B6
  have h7 := oddSumP14B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `14` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP14 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 14 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP14N0.2, gramFlagsP14N1.2, gramFlagsP14N2.2, gramFlagsP14N3.2,
      gramFlagsP14N4.2, gramFlagsP14N5.2, gramFlagsP14N6.2, gramFlagsP14N7.2,
      gramFlagsP14N8.2, gramFlagsP14N9.2, gramFlagsP14N10.2, gramFlagsP14N11.2,
      gramFlagsP14N12.2, gramFlagsP14N13.2, gramFlagsP14N14.2, gramFlagsP14N15.2,
      gramFlagsP14N16.2, gramFlagsP14N17.2, gramFlagsP14N18.2, gramFlagsP14N19.2,
      gramFlagsP14N20.2, gramFlagsP14N21.2, gramFlagsP14N22.2, gramFlagsP14N23.2,
      gramFlagsP14N24.2, gramFlagsP14N25.2, gramFlagsP14N26.2, gramFlagsP14N27.2,
      gramFlagsP14N28.2, gramFlagsP14N29.2, gramFlagsP14N30.2, gramFlagsP14N31.2]

/-- The weighted pair rows of the `32` nodes of panel `14`, even sector, plus the bias. -/
def evenPanelLitP14 : ℕ := precomputed% 12160 0x3a1f809e674dc472
  computed_nat% (Int.toNat (
      ((evenSumLitP14B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `14`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP14 : (evenPanelLitP14 : ℤ) = evenPanelSum 14 + zBias 256 380 := by
  have hlit : (evenPanelLitP14 : ℤ) =
      ((evenSumLitP14B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP14B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP14B0
  have h1 := evenSumP14B1
  have h2 := evenSumP14B2
  have h3 := evenSumP14B3
  have h4 := evenSumP14B4
  have h5 := evenSumP14B5
  have h6 := evenSumP14B6
  have h7 := evenSumP14B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
