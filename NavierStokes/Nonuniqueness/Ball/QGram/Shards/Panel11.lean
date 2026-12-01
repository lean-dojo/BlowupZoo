/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P11G3

/-!
# The Gram kernel on panel `11`

The flags of the `32` nodes of panel `11` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `11` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP11 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP11N0.1, gramFlagsP11N1.1, gramFlagsP11N2.1, gramFlagsP11N3.1,
      gramFlagsP11N4.1, gramFlagsP11N5.1, gramFlagsP11N6.1, gramFlagsP11N7.1,
      gramFlagsP11N8.1, gramFlagsP11N9.1, gramFlagsP11N10.1, gramFlagsP11N11.1,
      gramFlagsP11N12.1, gramFlagsP11N13.1, gramFlagsP11N14.1, gramFlagsP11N15.1,
      gramFlagsP11N16.1, gramFlagsP11N17.1, gramFlagsP11N18.1, gramFlagsP11N19.1,
      gramFlagsP11N20.1, gramFlagsP11N21.1, gramFlagsP11N22.1, gramFlagsP11N23.1,
      gramFlagsP11N24.1, gramFlagsP11N25.1, gramFlagsP11N26.1, gramFlagsP11N27.1,
      gramFlagsP11N28.1, gramFlagsP11N29.1, gramFlagsP11N30.1, gramFlagsP11N31.1]

/-- The weighted pair rows of the `32` nodes of panel `11`, odd sector, plus the bias. -/
def oddPanelLitP11 : ℕ := precomputed% 20800 0x0f4efb6c0cc15e15
  computed_nat% (Int.toNat (
      ((oddSumLitP11B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `11`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP11 : (oddPanelLitP11 : ℤ) = oddPanelSum 11 + zBias 256 650 := by
  have hlit : (oddPanelLitP11 : ℤ) =
      ((oddSumLitP11B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP11B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP11B0
  have h1 := oddSumP11B1
  have h2 := oddSumP11B2
  have h3 := oddSumP11B3
  have h4 := oddSumP11B4
  have h5 := oddSumP11B5
  have h6 := oddSumP11B6
  have h7 := oddSumP11B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `11` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP11 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 11 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP11N0.2, gramFlagsP11N1.2, gramFlagsP11N2.2, gramFlagsP11N3.2,
      gramFlagsP11N4.2, gramFlagsP11N5.2, gramFlagsP11N6.2, gramFlagsP11N7.2,
      gramFlagsP11N8.2, gramFlagsP11N9.2, gramFlagsP11N10.2, gramFlagsP11N11.2,
      gramFlagsP11N12.2, gramFlagsP11N13.2, gramFlagsP11N14.2, gramFlagsP11N15.2,
      gramFlagsP11N16.2, gramFlagsP11N17.2, gramFlagsP11N18.2, gramFlagsP11N19.2,
      gramFlagsP11N20.2, gramFlagsP11N21.2, gramFlagsP11N22.2, gramFlagsP11N23.2,
      gramFlagsP11N24.2, gramFlagsP11N25.2, gramFlagsP11N26.2, gramFlagsP11N27.2,
      gramFlagsP11N28.2, gramFlagsP11N29.2, gramFlagsP11N30.2, gramFlagsP11N31.2]

/-- The weighted pair rows of the `32` nodes of panel `11`, even sector, plus the bias. -/
def evenPanelLitP11 : ℕ := precomputed% 12160 0xb1f5e744a2fc2bc5
  computed_nat% (Int.toNat (
      ((evenSumLitP11B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `11`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP11 : (evenPanelLitP11 : ℤ) = evenPanelSum 11 + zBias 256 380 := by
  have hlit : (evenPanelLitP11 : ℤ) =
      ((evenSumLitP11B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP11B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP11B0
  have h1 := evenSumP11B1
  have h2 := evenSumP11B2
  have h3 := evenSumP11B3
  have h4 := evenSumP11B4
  have h5 := evenSumP11B5
  have h6 := evenSumP11B6
  have h7 := evenSumP11B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
