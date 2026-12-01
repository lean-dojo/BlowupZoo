/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P25G3

/-!
# The Gram kernel on panel `25`

The flags of the `32` nodes of panel `25` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `25` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP25 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP25N0.1, gramFlagsP25N1.1, gramFlagsP25N2.1, gramFlagsP25N3.1,
      gramFlagsP25N4.1, gramFlagsP25N5.1, gramFlagsP25N6.1, gramFlagsP25N7.1,
      gramFlagsP25N8.1, gramFlagsP25N9.1, gramFlagsP25N10.1, gramFlagsP25N11.1,
      gramFlagsP25N12.1, gramFlagsP25N13.1, gramFlagsP25N14.1, gramFlagsP25N15.1,
      gramFlagsP25N16.1, gramFlagsP25N17.1, gramFlagsP25N18.1, gramFlagsP25N19.1,
      gramFlagsP25N20.1, gramFlagsP25N21.1, gramFlagsP25N22.1, gramFlagsP25N23.1,
      gramFlagsP25N24.1, gramFlagsP25N25.1, gramFlagsP25N26.1, gramFlagsP25N27.1,
      gramFlagsP25N28.1, gramFlagsP25N29.1, gramFlagsP25N30.1, gramFlagsP25N31.1]

/-- The weighted pair rows of the `32` nodes of panel `25`, odd sector, plus the bias. -/
def oddPanelLitP25 : ℕ := precomputed% 20800 0x34f8886895529112
  computed_nat% (Int.toNat (
      ((oddSumLitP25B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `25`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP25 : (oddPanelLitP25 : ℤ) = oddPanelSum 25 + zBias 256 650 := by
  have hlit : (oddPanelLitP25 : ℤ) =
      ((oddSumLitP25B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP25B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP25B0
  have h1 := oddSumP25B1
  have h2 := oddSumP25B2
  have h3 := oddSumP25B3
  have h4 := oddSumP25B4
  have h5 := oddSumP25B5
  have h6 := oddSumP25B6
  have h7 := oddSumP25B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `25` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP25 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 25 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP25N0.2, gramFlagsP25N1.2, gramFlagsP25N2.2, gramFlagsP25N3.2,
      gramFlagsP25N4.2, gramFlagsP25N5.2, gramFlagsP25N6.2, gramFlagsP25N7.2,
      gramFlagsP25N8.2, gramFlagsP25N9.2, gramFlagsP25N10.2, gramFlagsP25N11.2,
      gramFlagsP25N12.2, gramFlagsP25N13.2, gramFlagsP25N14.2, gramFlagsP25N15.2,
      gramFlagsP25N16.2, gramFlagsP25N17.2, gramFlagsP25N18.2, gramFlagsP25N19.2,
      gramFlagsP25N20.2, gramFlagsP25N21.2, gramFlagsP25N22.2, gramFlagsP25N23.2,
      gramFlagsP25N24.2, gramFlagsP25N25.2, gramFlagsP25N26.2, gramFlagsP25N27.2,
      gramFlagsP25N28.2, gramFlagsP25N29.2, gramFlagsP25N30.2, gramFlagsP25N31.2]

/-- The weighted pair rows of the `32` nodes of panel `25`, even sector, plus the bias. -/
def evenPanelLitP25 : ℕ := precomputed% 12160 0x403004c5bb829d48
  computed_nat% (Int.toNat (
      ((evenSumLitP25B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `25`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP25 : (evenPanelLitP25 : ℤ) = evenPanelSum 25 + zBias 256 380 := by
  have hlit : (evenPanelLitP25 : ℤ) =
      ((evenSumLitP25B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP25B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP25B0
  have h1 := evenSumP25B1
  have h2 := evenSumP25B2
  have h3 := evenSumP25B3
  have h4 := evenSumP25B4
  have h5 := evenSumP25B5
  have h6 := evenSumP25B6
  have h7 := evenSumP25B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
