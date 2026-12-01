/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G0
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G1
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G2
public import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G3
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G0
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G1
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G2
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Shards.P12G3

/-!
# The Gram kernel on panel `12`

The flags of the `32` nodes of panel `12` and the sums of their weighted pair rows, both sectors,
from the four shards of the panel.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics Finset

/-- At every node `i < 32` of panel `12` in the odd sector, the `128`-bit flag slot `650`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem oddFlagsP12 : ∀ i < 32, slot 128 (25 * (25 + 1)) (oddOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP12N0.1, gramFlagsP12N1.1, gramFlagsP12N2.1, gramFlagsP12N3.1,
      gramFlagsP12N4.1, gramFlagsP12N5.1, gramFlagsP12N6.1, gramFlagsP12N7.1,
      gramFlagsP12N8.1, gramFlagsP12N9.1, gramFlagsP12N10.1, gramFlagsP12N11.1,
      gramFlagsP12N12.1, gramFlagsP12N13.1, gramFlagsP12N14.1, gramFlagsP12N15.1,
      gramFlagsP12N16.1, gramFlagsP12N17.1, gramFlagsP12N18.1, gramFlagsP12N19.1,
      gramFlagsP12N20.1, gramFlagsP12N21.1, gramFlagsP12N22.1, gramFlagsP12N23.1,
      gramFlagsP12N24.1, gramFlagsP12N25.1, gramFlagsP12N26.1, gramFlagsP12N27.1,
      gramFlagsP12N28.1, gramFlagsP12N29.1, gramFlagsP12N30.1, gramFlagsP12N31.1]

/-- The weighted pair rows of the `32` nodes of panel `12`, odd sector, plus the bias. -/
def oddPanelLitP12 : ℕ := precomputed% 20800 0x79b05bb4c396f8ee
  computed_nat% (Int.toNat (
      ((oddSumLitP12B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B7 : ℤ) - zBias 256 650) +
      zBias 256 650))

/-- The stored odd literal on panel `12`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 650`. Each row has `650`
signed pair slots, widened from `128` to `256` bits by `pairsWide 650` before weighting. -/
theorem oddPanelP12 : (oddPanelLitP12 : ℤ) = oddPanelSum 12 + zBias 256 650 := by
  have hlit : (oddPanelLitP12 : ℤ) =
      ((oddSumLitP12B0 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B1 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B2 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B3 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B4 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B5 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B6 : ℤ) - zBias 256 650) +
      ((oddSumLitP12B7 : ℤ) - zBias 256 650) +
      zBias 256 650 := by decide +kernel
  have h0 := oddSumP12B0
  have h1 := oddSumP12B1
  have h2 := oddSumP12B2
  have h3 := oddSumP12B3
  have h4 := oddSumP12B4
  have h5 := oddSumP12B5
  have h6 := oddSumP12B6
  have h7 := oddSumP12B7
  unfold oddPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

/-- At every node `i < 32` of panel `12` in the even sector, the `128`-bit flag slot `380`
is `1`, certifying the packed row guards and the caps on sums of absolute values. -/
theorem evenFlagsP12 : ∀ i < 32, slot 128 (19 * (19 + 1)) (evenOut 12 i) = 1 := by
  intro i hi
  interval_cases i
  exacts [gramFlagsP12N0.2, gramFlagsP12N1.2, gramFlagsP12N2.2, gramFlagsP12N3.2,
      gramFlagsP12N4.2, gramFlagsP12N5.2, gramFlagsP12N6.2, gramFlagsP12N7.2,
      gramFlagsP12N8.2, gramFlagsP12N9.2, gramFlagsP12N10.2, gramFlagsP12N11.2,
      gramFlagsP12N12.2, gramFlagsP12N13.2, gramFlagsP12N14.2, gramFlagsP12N15.2,
      gramFlagsP12N16.2, gramFlagsP12N17.2, gramFlagsP12N18.2, gramFlagsP12N19.2,
      gramFlagsP12N20.2, gramFlagsP12N21.2, gramFlagsP12N22.2, gramFlagsP12N23.2,
      gramFlagsP12N24.2, gramFlagsP12N25.2, gramFlagsP12N26.2, gramFlagsP12N27.2,
      gramFlagsP12N28.2, gramFlagsP12N29.2, gramFlagsP12N30.2, gramFlagsP12N31.2]

/-- The weighted pair rows of the `32` nodes of panel `12`, even sector, plus the bias. -/
def evenPanelLitP12 : ℕ := precomputed% 12160 0x97ee768c72a18d44
  computed_nat% (Int.toNat (
      ((evenSumLitP12B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B7 : ℤ) - zBias 256 380) +
      zBias 256 380))

/-- The stored even literal on panel `12`, cast to `ℤ`, equals the sum of all `32` node pair
rows with weights `gramNodeWeight` at scale `2^64`, plus `zBias 256 380`. Each row has `380`
signed pair slots, widened from `128` to `256` bits by `pairsWide 380` before weighting. -/
theorem evenPanelP12 : (evenPanelLitP12 : ℤ) = evenPanelSum 12 + zBias 256 380 := by
  have hlit : (evenPanelLitP12 : ℤ) =
      ((evenSumLitP12B0 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B1 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B2 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B3 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B4 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B5 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B6 : ℤ) - zBias 256 380) +
      ((evenSumLitP12B7 : ℤ) - zBias 256 380) +
      zBias 256 380 := by decide +kernel
  have h0 := evenSumP12B0
  have h1 := evenSumP12B1
  have h2 := evenSumP12B2
  have h3 := evenSumP12B3
  have h4 := evenSumP12B4
  have h5 := evenSumP12B5
  have h6 := evenSumP12B6
  have h7 := evenSumP12B7
  unfold evenPanelSum
  simp only [sum_range_succ, sum_range_zero, zero_add]
  linear_combination hlit + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7

end NavierStokes.Nonuniqueness.Ball
