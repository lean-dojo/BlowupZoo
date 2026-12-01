/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P31G3

/-!
# The Gram kernel on panel `31`

The flags of the `32` nodes of panel `31` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `31` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP31 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP31N0.1, gramFlagsP31N1.1, gramFlagsP31N2.1, gramFlagsP31N3.1,
      gramFlagsP31N4.1, gramFlagsP31N5.1, gramFlagsP31N6.1, gramFlagsP31N7.1,
      gramFlagsP31N8.1, gramFlagsP31N9.1, gramFlagsP31N10.1, gramFlagsP31N11.1,
      gramFlagsP31N12.1, gramFlagsP31N13.1, gramFlagsP31N14.1, gramFlagsP31N15.1,
      gramFlagsP31N16.1, gramFlagsP31N17.1, gramFlagsP31N18.1, gramFlagsP31N19.1,
      gramFlagsP31N20.1, gramFlagsP31N21.1, gramFlagsP31N22.1, gramFlagsP31N23.1,
      gramFlagsP31N24.1, gramFlagsP31N25.1, gramFlagsP31N26.1, gramFlagsP31N27.1,
      gramFlagsP31N28.1, gramFlagsP31N29.1, gramFlagsP31N30.1, gramFlagsP31N31.1]

/-- The weighted pair rows of the `32` nodes of panel `31`, odd sector, plus the bias. -/
def oddPanelLitP31 : ℕ := precomputed% 20800 0xe63e7d96de86d980
  computed_nat% (Int.toNat (
      ((oddSumLitP31B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `31`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP31 : (oddPanelLitP31 : ℤ) = oddPanelSum 31 + zBias 256 650 := by
  have hlit : (oddPanelLitP31 : ℤ) =
      ((oddSumLitP31B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP31B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP31B0
  have h1 := oddSumP31B1
  have h2 := oddSumP31B2
  have h3 := oddSumP31B3
  have h4 := oddSumP31B4
  have h5 := oddSumP31B5
  have h6 := oddSumP31B6
  have h7 := oddSumP31B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `31` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP31 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 31 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP31N0.2, gramFlagsP31N1.2, gramFlagsP31N2.2, gramFlagsP31N3.2,
      gramFlagsP31N4.2, gramFlagsP31N5.2, gramFlagsP31N6.2, gramFlagsP31N7.2,
      gramFlagsP31N8.2, gramFlagsP31N9.2, gramFlagsP31N10.2, gramFlagsP31N11.2,
      gramFlagsP31N12.2, gramFlagsP31N13.2, gramFlagsP31N14.2, gramFlagsP31N15.2,
      gramFlagsP31N16.2, gramFlagsP31N17.2, gramFlagsP31N18.2, gramFlagsP31N19.2,
      gramFlagsP31N20.2, gramFlagsP31N21.2, gramFlagsP31N22.2, gramFlagsP31N23.2,
      gramFlagsP31N24.2, gramFlagsP31N25.2, gramFlagsP31N26.2, gramFlagsP31N27.2,
      gramFlagsP31N28.2, gramFlagsP31N29.2, gramFlagsP31N30.2, gramFlagsP31N31.2]

/-- The weighted pair rows of the `32` nodes of panel `31`, even sector, plus the bias. -/
def evenPanelLitP31 : ℕ := precomputed% 12160 0xb615c153f7d13f1d
  computed_nat% (Int.toNat (
      ((evenSumLitP31B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `31`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP31 : (evenPanelLitP31 : ℤ) = evenPanelSum 31 + zBias 256 380 := by
  have hlit : (evenPanelLitP31 : ℤ) =
      ((evenSumLitP31B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP31B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP31B0
  have h1 := evenSumP31B1
  have h2 := evenSumP31B2
  have h3 := evenSumP31B3
  have h4 := evenSumP31B4
  have h5 := evenSumP31B5
  have h6 := evenSumP31B6
  have h7 := evenSumP31B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
