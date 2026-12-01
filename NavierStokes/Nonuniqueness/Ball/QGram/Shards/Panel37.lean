/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P37G3

/-!
# The Gram kernel on panel `37`

The flags of the `32` nodes of panel `37` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `37` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP37 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP37N0.1, gramFlagsP37N1.1, gramFlagsP37N2.1, gramFlagsP37N3.1,
      gramFlagsP37N4.1, gramFlagsP37N5.1, gramFlagsP37N6.1, gramFlagsP37N7.1,
      gramFlagsP37N8.1, gramFlagsP37N9.1, gramFlagsP37N10.1, gramFlagsP37N11.1,
      gramFlagsP37N12.1, gramFlagsP37N13.1, gramFlagsP37N14.1, gramFlagsP37N15.1,
      gramFlagsP37N16.1, gramFlagsP37N17.1, gramFlagsP37N18.1, gramFlagsP37N19.1,
      gramFlagsP37N20.1, gramFlagsP37N21.1, gramFlagsP37N22.1, gramFlagsP37N23.1,
      gramFlagsP37N24.1, gramFlagsP37N25.1, gramFlagsP37N26.1, gramFlagsP37N27.1,
      gramFlagsP37N28.1, gramFlagsP37N29.1, gramFlagsP37N30.1, gramFlagsP37N31.1]

/-- The weighted pair rows of the `32` nodes of panel `37`, odd sector, plus the bias. -/
def oddPanelLitP37 : ℕ := precomputed% 20800 0x2f7b84c5bc779a19
  computed_nat% (Int.toNat (
      ((oddSumLitP37B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `37`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP37 : (oddPanelLitP37 : ℤ) = oddPanelSum 37 + zBias 256 650 := by
  have hlit : (oddPanelLitP37 : ℤ) =
      ((oddSumLitP37B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP37B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP37B0
  have h1 := oddSumP37B1
  have h2 := oddSumP37B2
  have h3 := oddSumP37B3
  have h4 := oddSumP37B4
  have h5 := oddSumP37B5
  have h6 := oddSumP37B6
  have h7 := oddSumP37B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `37` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP37 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 37 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP37N0.2, gramFlagsP37N1.2, gramFlagsP37N2.2, gramFlagsP37N3.2,
      gramFlagsP37N4.2, gramFlagsP37N5.2, gramFlagsP37N6.2, gramFlagsP37N7.2,
      gramFlagsP37N8.2, gramFlagsP37N9.2, gramFlagsP37N10.2, gramFlagsP37N11.2,
      gramFlagsP37N12.2, gramFlagsP37N13.2, gramFlagsP37N14.2, gramFlagsP37N15.2,
      gramFlagsP37N16.2, gramFlagsP37N17.2, gramFlagsP37N18.2, gramFlagsP37N19.2,
      gramFlagsP37N20.2, gramFlagsP37N21.2, gramFlagsP37N22.2, gramFlagsP37N23.2,
      gramFlagsP37N24.2, gramFlagsP37N25.2, gramFlagsP37N26.2, gramFlagsP37N27.2,
      gramFlagsP37N28.2, gramFlagsP37N29.2, gramFlagsP37N30.2, gramFlagsP37N31.2]

/-- The weighted pair rows of the `32` nodes of panel `37`, even sector, plus the bias. -/
def evenPanelLitP37 : ℕ := precomputed% 12160 0xa359f048bca74361
  computed_nat% (Int.toNat (
      ((evenSumLitP37B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `37`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP37 : (evenPanelLitP37 : ℤ) = evenPanelSum 37 + zBias 256 380 := by
  have hlit : (evenPanelLitP37 : ℤ) =
      ((evenSumLitP37B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP37B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP37B0
  have h1 := evenSumP37B1
  have h2 := evenSumP37B2
  have h3 := evenSumP37B3
  have h4 := evenSumP37B4
  have h5 := evenSumP37B5
  have h6 := evenSumP37B6
  have h7 := evenSumP37B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
