/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P17G3

/-!
# The Gram kernel on panel `17`

The flags of the `32` nodes of panel `17` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `17` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP17 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP17N0.1, gramFlagsP17N1.1, gramFlagsP17N2.1, gramFlagsP17N3.1,
      gramFlagsP17N4.1, gramFlagsP17N5.1, gramFlagsP17N6.1, gramFlagsP17N7.1,
      gramFlagsP17N8.1, gramFlagsP17N9.1, gramFlagsP17N10.1, gramFlagsP17N11.1,
      gramFlagsP17N12.1, gramFlagsP17N13.1, gramFlagsP17N14.1, gramFlagsP17N15.1,
      gramFlagsP17N16.1, gramFlagsP17N17.1, gramFlagsP17N18.1, gramFlagsP17N19.1,
      gramFlagsP17N20.1, gramFlagsP17N21.1, gramFlagsP17N22.1, gramFlagsP17N23.1,
      gramFlagsP17N24.1, gramFlagsP17N25.1, gramFlagsP17N26.1, gramFlagsP17N27.1,
      gramFlagsP17N28.1, gramFlagsP17N29.1, gramFlagsP17N30.1, gramFlagsP17N31.1]

/-- The weighted pair rows of the `32` nodes of panel `17`, odd sector, plus the bias. -/
def oddPanelLitP17 : ℕ := precomputed% 20800 0x34a0efab42be587d
  computed_nat% (Int.toNat (
      ((oddSumLitP17B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `17`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP17 : (oddPanelLitP17 : ℤ) = oddPanelSum 17 + zBias 256 650 := by
  have hlit : (oddPanelLitP17 : ℤ) =
      ((oddSumLitP17B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP17B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP17B0
  have h1 := oddSumP17B1
  have h2 := oddSumP17B2
  have h3 := oddSumP17B3
  have h4 := oddSumP17B4
  have h5 := oddSumP17B5
  have h6 := oddSumP17B6
  have h7 := oddSumP17B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `17` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP17 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 17 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP17N0.2, gramFlagsP17N1.2, gramFlagsP17N2.2, gramFlagsP17N3.2,
      gramFlagsP17N4.2, gramFlagsP17N5.2, gramFlagsP17N6.2, gramFlagsP17N7.2,
      gramFlagsP17N8.2, gramFlagsP17N9.2, gramFlagsP17N10.2, gramFlagsP17N11.2,
      gramFlagsP17N12.2, gramFlagsP17N13.2, gramFlagsP17N14.2, gramFlagsP17N15.2,
      gramFlagsP17N16.2, gramFlagsP17N17.2, gramFlagsP17N18.2, gramFlagsP17N19.2,
      gramFlagsP17N20.2, gramFlagsP17N21.2, gramFlagsP17N22.2, gramFlagsP17N23.2,
      gramFlagsP17N24.2, gramFlagsP17N25.2, gramFlagsP17N26.2, gramFlagsP17N27.2,
      gramFlagsP17N28.2, gramFlagsP17N29.2, gramFlagsP17N30.2, gramFlagsP17N31.2]

/-- The weighted pair rows of the `32` nodes of panel `17`, even sector, plus the bias. -/
def evenPanelLitP17 : ℕ := precomputed% 12160 0xe4365c6b197dec1f
  computed_nat% (Int.toNat (
      ((evenSumLitP17B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `17`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP17 : (evenPanelLitP17 : ℤ) = evenPanelSum 17 + zBias 256 380 := by
  have hlit : (evenPanelLitP17 : ℤ) =
      ((evenSumLitP17B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP17B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP17B0
  have h1 := evenSumP17B1
  have h2 := evenSumP17B2
  have h3 := evenSumP17B3
  have h4 := evenSumP17B4
  have h5 := evenSumP17B5
  have h6 := evenSumP17B6
  have h7 := evenSumP17B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
