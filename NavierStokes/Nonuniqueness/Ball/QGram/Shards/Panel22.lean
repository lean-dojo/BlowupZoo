/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P22G3

/-!
# The Gram kernel on panel `22`

The flags of the `32` nodes of panel `22` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `22` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP22 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP22N0.1, gramFlagsP22N1.1, gramFlagsP22N2.1, gramFlagsP22N3.1,
      gramFlagsP22N4.1, gramFlagsP22N5.1, gramFlagsP22N6.1, gramFlagsP22N7.1,
      gramFlagsP22N8.1, gramFlagsP22N9.1, gramFlagsP22N10.1, gramFlagsP22N11.1,
      gramFlagsP22N12.1, gramFlagsP22N13.1, gramFlagsP22N14.1, gramFlagsP22N15.1,
      gramFlagsP22N16.1, gramFlagsP22N17.1, gramFlagsP22N18.1, gramFlagsP22N19.1,
      gramFlagsP22N20.1, gramFlagsP22N21.1, gramFlagsP22N22.1, gramFlagsP22N23.1,
      gramFlagsP22N24.1, gramFlagsP22N25.1, gramFlagsP22N26.1, gramFlagsP22N27.1,
      gramFlagsP22N28.1, gramFlagsP22N29.1, gramFlagsP22N30.1, gramFlagsP22N31.1]

/-- The weighted pair rows of the `32` nodes of panel `22`, odd sector, plus the bias. -/
def oddPanelLitP22 : ℕ := precomputed% 20800 0xd3ed6ee9853b5b47
  computed_nat% (Int.toNat (
      ((oddSumLitP22B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `22`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP22 : (oddPanelLitP22 : ℤ) = oddPanelSum 22 + zBias 256 650 := by
  have hlit : (oddPanelLitP22 : ℤ) =
      ((oddSumLitP22B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP22B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP22B0
  have h1 := oddSumP22B1
  have h2 := oddSumP22B2
  have h3 := oddSumP22B3
  have h4 := oddSumP22B4
  have h5 := oddSumP22B5
  have h6 := oddSumP22B6
  have h7 := oddSumP22B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `22` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP22 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 22 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP22N0.2, gramFlagsP22N1.2, gramFlagsP22N2.2, gramFlagsP22N3.2,
      gramFlagsP22N4.2, gramFlagsP22N5.2, gramFlagsP22N6.2, gramFlagsP22N7.2,
      gramFlagsP22N8.2, gramFlagsP22N9.2, gramFlagsP22N10.2, gramFlagsP22N11.2,
      gramFlagsP22N12.2, gramFlagsP22N13.2, gramFlagsP22N14.2, gramFlagsP22N15.2,
      gramFlagsP22N16.2, gramFlagsP22N17.2, gramFlagsP22N18.2, gramFlagsP22N19.2,
      gramFlagsP22N20.2, gramFlagsP22N21.2, gramFlagsP22N22.2, gramFlagsP22N23.2,
      gramFlagsP22N24.2, gramFlagsP22N25.2, gramFlagsP22N26.2, gramFlagsP22N27.2,
      gramFlagsP22N28.2, gramFlagsP22N29.2, gramFlagsP22N30.2, gramFlagsP22N31.2]

/-- The weighted pair rows of the `32` nodes of panel `22`, even sector, plus the bias. -/
def evenPanelLitP22 : ℕ := precomputed% 12160 0xeb9a7084854cc8b2
  computed_nat% (Int.toNat (
      ((evenSumLitP22B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `22`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP22 : (evenPanelLitP22 : ℤ) = evenPanelSum 22 + zBias 256 380 := by
  have hlit : (evenPanelLitP22 : ℤ) =
      ((evenSumLitP22B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP22B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP22B0
  have h1 := evenSumP22B1
  have h2 := evenSumP22B2
  have h3 := evenSumP22B3
  have h4 := evenSumP22B4
  have h5 := evenSumP22B5
  have h6 := evenSumP22B6
  have h7 := evenSumP22B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
