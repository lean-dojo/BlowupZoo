/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP16
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP16

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `16`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `16`, odd sector. -/
def oddOutLitP16N0 : ℕ := precomputed% 10816 0x50b2d3ce6ba3662a
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP16) (slot (80 * 1260) 1 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `16`, even sector. -/
def evenOutLitP16N0 : ℕ := precomputed% 6400 0x6f50ecdd16424aaa
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP16) (slot (80 * 1257) 1 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N0 : oddOut 16 0 = oddOutLitP16N0 ∧
    evenOut 16 0 = evenOutLitP16N0 := by
  have h0 := oddGramNodesP16_spec 0
  have h1 := oddGramNodesP16_spec 1
  have h2 := evenGramNodesP16_spec 0
  have h3 := evenGramNodesP16_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N0 : slot 128 (25 * (25 + 1)) (oddOut 16 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 0) = 1 := by
  rw [gramOutP16N0.1, gramOutP16N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `16`, odd sector. -/
def oddOutLitP16N1 : ℕ := precomputed% 10816 0x49823b0ae63a9057
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP16) (slot (80 * 1260) 3 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `16`, even sector. -/
def evenOutLitP16N1 : ℕ := precomputed% 6400 0xf6ee52fc581006d1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP16) (slot (80 * 1257) 3 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N1 : oddOut 16 1 = oddOutLitP16N1 ∧
    evenOut 16 1 = evenOutLitP16N1 := by
  have h0 := oddGramNodesP16_spec 2
  have h1 := oddGramNodesP16_spec 3
  have h2 := evenGramNodesP16_spec 2
  have h3 := evenGramNodesP16_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N1 : slot 128 (25 * (25 + 1)) (oddOut 16 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 1) = 1 := by
  rw [gramOutP16N1.1, gramOutP16N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `16`, odd sector. -/
def oddOutLitP16N2 : ℕ := precomputed% 10816 0x644274ba82e4c5cd
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP16) (slot (80 * 1260) 5 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `16`, even sector. -/
def evenOutLitP16N2 : ℕ := precomputed% 6400 0x0cf3a5fc839501b0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP16) (slot (80 * 1257) 5 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N2 : oddOut 16 2 = oddOutLitP16N2 ∧
    evenOut 16 2 = evenOutLitP16N2 := by
  have h0 := oddGramNodesP16_spec 4
  have h1 := oddGramNodesP16_spec 5
  have h2 := evenGramNodesP16_spec 4
  have h3 := evenGramNodesP16_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N2 : slot 128 (25 * (25 + 1)) (oddOut 16 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 2) = 1 := by
  rw [gramOutP16N2.1, gramOutP16N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `16`, odd sector. -/
def oddOutLitP16N3 : ℕ := precomputed% 10816 0x3c8430ca552b0d5d
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP16) (slot (80 * 1260) 7 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `16`, even sector. -/
def evenOutLitP16N3 : ℕ := precomputed% 6400 0xccebc8dd3eb0ec6f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP16) (slot (80 * 1257) 7 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N3 : oddOut 16 3 = oddOutLitP16N3 ∧
    evenOut 16 3 = evenOutLitP16N3 := by
  have h0 := oddGramNodesP16_spec 6
  have h1 := oddGramNodesP16_spec 7
  have h2 := evenGramNodesP16_spec 6
  have h3 := evenGramNodesP16_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N3 : slot 128 (25 * (25 + 1)) (oddOut 16 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 3) = 1 := by
  rw [gramOutP16N3.1, gramOutP16N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B0 : ℕ := precomputed% 20800 0x6ded6267acb55ccd
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 0 : ℤ) * pairsWide 650 oddOutLitP16N0)
      ((gramNodeWeight 16 1 : ℤ) * pairsWide 650 oddOutLitP16N1))
      ((gramNodeWeight 16 2 : ℤ) * pairsWide 650 oddOutLitP16N2))
      ((gramNodeWeight 16 3 : ℤ) * pairsWide 650 oddOutLitP16N3))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B0 : (oddSumLitP16B0 : ℤ) =
    (gramNodeWeight 16 0 : ℤ) * pairsWide 650 (oddOut 16 0) +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 650 (oddOut 16 1) +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 650 (oddOut 16 2) +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 650 (oddOut 16 3) + zBias 256 650 := by
  rw [gramOutP16N0.1, gramOutP16N1.1, gramOutP16N2.1, gramOutP16N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B0 : ℕ := precomputed% 12160 0xc57e4d9bdb1044f6
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 0 : ℤ) * pairsWide 380 evenOutLitP16N0)
      ((gramNodeWeight 16 1 : ℤ) * pairsWide 380 evenOutLitP16N1))
      ((gramNodeWeight 16 2 : ℤ) * pairsWide 380 evenOutLitP16N2))
      ((gramNodeWeight 16 3 : ℤ) * pairsWide 380 evenOutLitP16N3))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B0 : (evenSumLitP16B0 : ℤ) =
    (gramNodeWeight 16 0 : ℤ) * pairsWide 380 (evenOut 16 0) +
      (gramNodeWeight 16 1 : ℤ) * pairsWide 380 (evenOut 16 1) +
      (gramNodeWeight 16 2 : ℤ) * pairsWide 380 (evenOut 16 2) +
      (gramNodeWeight 16 3 : ℤ) * pairsWide 380 (evenOut 16 3) + zBias 256 380 := by
  rw [gramOutP16N0.2, gramOutP16N1.2, gramOutP16N2.2, gramOutP16N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `16`, odd sector. -/
def oddOutLitP16N4 : ℕ := precomputed% 10816 0x36b11a6674fa030c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP16) (slot (80 * 1260) 9 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `16`, even sector. -/
def evenOutLitP16N4 : ℕ := precomputed% 6400 0xb6eb969f42146194
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP16) (slot (80 * 1257) 9 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N4 : oddOut 16 4 = oddOutLitP16N4 ∧
    evenOut 16 4 = evenOutLitP16N4 := by
  have h0 := oddGramNodesP16_spec 8
  have h1 := oddGramNodesP16_spec 9
  have h2 := evenGramNodesP16_spec 8
  have h3 := evenGramNodesP16_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N4 : slot 128 (25 * (25 + 1)) (oddOut 16 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 4) = 1 := by
  rw [gramOutP16N4.1, gramOutP16N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `16`, odd sector. -/
def oddOutLitP16N5 : ℕ := precomputed% 10816 0xb1120cc40f160773
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP16) (slot (80 * 1260) 11 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `16`, even sector. -/
def evenOutLitP16N5 : ℕ := precomputed% 6400 0x369958dbf6e15c30
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP16) (slot (80 * 1257) 11 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N5 : oddOut 16 5 = oddOutLitP16N5 ∧
    evenOut 16 5 = evenOutLitP16N5 := by
  have h0 := oddGramNodesP16_spec 10
  have h1 := oddGramNodesP16_spec 11
  have h2 := evenGramNodesP16_spec 10
  have h3 := evenGramNodesP16_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N5 : slot 128 (25 * (25 + 1)) (oddOut 16 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 5) = 1 := by
  rw [gramOutP16N5.1, gramOutP16N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `16`, odd sector. -/
def oddOutLitP16N6 : ℕ := precomputed% 10816 0x33414e7d3352334b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP16) (slot (80 * 1260) 13 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `16`, even sector. -/
def evenOutLitP16N6 : ℕ := precomputed% 6400 0x7b36bd66c18eacfe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP16) (slot (80 * 1257) 13 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N6 : oddOut 16 6 = oddOutLitP16N6 ∧
    evenOut 16 6 = evenOutLitP16N6 := by
  have h0 := oddGramNodesP16_spec 12
  have h1 := oddGramNodesP16_spec 13
  have h2 := evenGramNodesP16_spec 12
  have h3 := evenGramNodesP16_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N6 : slot 128 (25 * (25 + 1)) (oddOut 16 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 6) = 1 := by
  rw [gramOutP16N6.1, gramOutP16N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `16`, odd sector. -/
def oddOutLitP16N7 : ℕ := precomputed% 10816 0xbf31c7d028252c2e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 16 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP16) (slot (80 * 1260) 15 oddGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `16`, even sector. -/
def evenOutLitP16N7 : ℕ := precomputed% 6400 0xa74387398b869816
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 16 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP16) (slot (80 * 1257) 15 evenGramNodesP16)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `16` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 16 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP16N7 : oddOut 16 7 = oddOutLitP16N7 ∧
    evenOut 16 7 = evenOutLitP16N7 := by
  have h0 := oddGramNodesP16_spec 14
  have h1 := oddGramNodesP16_spec 15
  have h2 := evenGramNodesP16_spec 14
  have h3 := evenGramNodesP16_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `16`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP16N7 : slot 128 (25 * (25 + 1)) (oddOut 16 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 16 7) = 1 := by
  rw [gramOutP16N7.1, gramOutP16N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `16`, odd sector, plus the
bias. -/
def oddSumLitP16B1 : ℕ := precomputed% 20800 0xcbc7c09360223da0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 4 : ℤ) * pairsWide 650 oddOutLitP16N4)
      ((gramNodeWeight 16 5 : ℤ) * pairsWide 650 oddOutLitP16N5))
      ((gramNodeWeight 16 6 : ℤ) * pairsWide 650 oddOutLitP16N6))
      ((gramNodeWeight 16 7 : ℤ) * pairsWide 650 oddOutLitP16N7))
    (zBias 256 650)))

/-- On panel `16`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP16B1 : (oddSumLitP16B1 : ℤ) =
    (gramNodeWeight 16 4 : ℤ) * pairsWide 650 (oddOut 16 4) +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 650 (oddOut 16 5) +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 650 (oddOut 16 6) +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 650 (oddOut 16 7) + zBias 256 650 := by
  rw [gramOutP16N4.1, gramOutP16N5.1, gramOutP16N6.1, gramOutP16N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `16`, even sector, plus the
bias. -/
def evenSumLitP16B1 : ℕ := precomputed% 12160 0x312f2cde546941c7
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 16 4 : ℤ) * pairsWide 380 evenOutLitP16N4)
      ((gramNodeWeight 16 5 : ℤ) * pairsWide 380 evenOutLitP16N5))
      ((gramNodeWeight 16 6 : ℤ) * pairsWide 380 evenOutLitP16N6))
      ((gramNodeWeight 16 7 : ℤ) * pairsWide 380 evenOutLitP16N7))
    (zBias 256 380)))

/-- On panel `16`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP16B1 : (evenSumLitP16B1 : ℤ) =
    (gramNodeWeight 16 4 : ℤ) * pairsWide 380 (evenOut 16 4) +
      (gramNodeWeight 16 5 : ℤ) * pairsWide 380 (evenOut 16 5) +
      (gramNodeWeight 16 6 : ℤ) * pairsWide 380 (evenOut 16 6) +
      (gramNodeWeight 16 7 : ℤ) * pairsWide 380 (evenOut 16 7) + zBias 256 380 := by
  rw [gramOutP16N4.2, gramOutP16N5.2, gramOutP16N6.2, gramOutP16N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
