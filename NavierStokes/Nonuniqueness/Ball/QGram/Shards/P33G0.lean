/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP33
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP33

/-!
# The Gram kernel at nodes `0`, …, `7` of panel `33`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `0` and `1`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `0` of panel `33`, odd sector. -/
def oddOutLitP33N0 : ℕ := precomputed% 10816 0x65aeb3497c141a03
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1260) 0 oddGramNodesP33) (slot (80 * 1260) 1 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `0` of panel `33`, even sector. -/
def evenOutLitP33N0 : ℕ := precomputed% 6400 0x070e8185eb10ad89
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 0) (gramNodeV 40 0)) gramMomentZ
    (slot (80 * 1257) 0 evenGramNodesP33) (slot (80 * 1257) 1 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `0` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 0 / gramNodeV 40 0`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N0 : oddOut 33 0 = oddOutLitP33N0 ∧
    evenOut 33 0 = evenOutLitP33N0 := by
  have h0 := oddGramNodesP33_spec 0
  have h1 := oddGramNodesP33_spec 1
  have h2 := evenGramNodesP33_spec 0
  have h3 := evenGramNodesP33_spec 1
  rw [show ((0 : Fin 64) : ℕ) = 0 from rfl, show (0 : ℕ) % 2 = 0 from rfl,
    show (0 : ℕ) / 2 = 0 from rfl] at h0 h2
  rw [show ((1 : Fin 64) : ℕ) = 1 from rfl, show (1 : ℕ) % 2 = 1 from rfl,
    show (1 : ℕ) / 2 = 0 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `0` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N0 : slot 128 (25 * (25 + 1)) (oddOut 33 0) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 0) = 1 := by
  rw [gramOutP33N0.1, gramOutP33N0.2]
  decide +kernel

/-- The output of the kernel at node `1` of panel `33`, odd sector. -/
def oddOutLitP33N1 : ℕ := precomputed% 10816 0x564285fa3e434cdb
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1260) 2 oddGramNodesP33) (slot (80 * 1260) 3 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `1` of panel `33`, even sector. -/
def evenOutLitP33N1 : ℕ := precomputed% 6400 0x097fa78dcb878916
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 1) (gramNodeV 40 1)) gramMomentZ
    (slot (80 * 1257) 2 evenGramNodesP33) (slot (80 * 1257) 3 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `1` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 1 / gramNodeV 40 1`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N1 : oddOut 33 1 = oddOutLitP33N1 ∧
    evenOut 33 1 = evenOutLitP33N1 := by
  have h0 := oddGramNodesP33_spec 2
  have h1 := oddGramNodesP33_spec 3
  have h2 := evenGramNodesP33_spec 2
  have h3 := evenGramNodesP33_spec 3
  rw [show ((2 : Fin 64) : ℕ) = 2 from rfl, show (2 : ℕ) % 2 = 0 from rfl,
    show (2 : ℕ) / 2 = 1 from rfl] at h0 h2
  rw [show ((3 : Fin 64) : ℕ) = 3 from rfl, show (3 : ℕ) % 2 = 1 from rfl,
    show (3 : ℕ) / 2 = 1 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `1` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N1 : slot 128 (25 * (25 + 1)) (oddOut 33 1) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 1) = 1 := by
  rw [gramOutP33N1.1, gramOutP33N1.2]
  decide +kernel

/-- The output of the kernel at node `2` of panel `33`, odd sector. -/
def oddOutLitP33N2 : ℕ := precomputed% 10816 0x572ddd141abbf879
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1260) 4 oddGramNodesP33) (slot (80 * 1260) 5 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `2` of panel `33`, even sector. -/
def evenOutLitP33N2 : ℕ := precomputed% 6400 0xeb11b46075d5ccd0
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 2) (gramNodeV 40 2)) gramMomentZ
    (slot (80 * 1257) 4 evenGramNodesP33) (slot (80 * 1257) 5 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `2` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 2 / gramNodeV 40 2`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N2 : oddOut 33 2 = oddOutLitP33N2 ∧
    evenOut 33 2 = evenOutLitP33N2 := by
  have h0 := oddGramNodesP33_spec 4
  have h1 := oddGramNodesP33_spec 5
  have h2 := evenGramNodesP33_spec 4
  have h3 := evenGramNodesP33_spec 5
  rw [show ((4 : Fin 64) : ℕ) = 4 from rfl, show (4 : ℕ) % 2 = 0 from rfl,
    show (4 : ℕ) / 2 = 2 from rfl] at h0 h2
  rw [show ((5 : Fin 64) : ℕ) = 5 from rfl, show (5 : ℕ) % 2 = 1 from rfl,
    show (5 : ℕ) / 2 = 2 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `2` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N2 : slot 128 (25 * (25 + 1)) (oddOut 33 2) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 2) = 1 := by
  rw [gramOutP33N2.1, gramOutP33N2.2]
  decide +kernel

/-- The output of the kernel at node `3` of panel `33`, odd sector. -/
def oddOutLitP33N3 : ℕ := precomputed% 10816 0xfd068be6ba68d66e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1260) 6 oddGramNodesP33) (slot (80 * 1260) 7 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `3` of panel `33`, even sector. -/
def evenOutLitP33N3 : ℕ := precomputed% 6400 0xb4399bcb91755b4e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 3) (gramNodeV 40 3)) gramMomentZ
    (slot (80 * 1257) 6 evenGramNodesP33) (slot (80 * 1257) 7 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `3` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 3 / gramNodeV 40 3`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N3 : oddOut 33 3 = oddOutLitP33N3 ∧
    evenOut 33 3 = evenOutLitP33N3 := by
  have h0 := oddGramNodesP33_spec 6
  have h1 := oddGramNodesP33_spec 7
  have h2 := evenGramNodesP33_spec 6
  have h3 := evenGramNodesP33_spec 7
  rw [show ((6 : Fin 64) : ℕ) = 6 from rfl, show (6 : ℕ) % 2 = 0 from rfl,
    show (6 : ℕ) / 2 = 3 from rfl] at h0 h2
  rw [show ((7 : Fin 64) : ℕ) = 7 from rfl, show (7 : ℕ) % 2 = 1 from rfl,
    show (7 : ℕ) / 2 = 3 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `3` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N3 : slot 128 (25 * (25 + 1)) (oddOut 33 3) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 3) = 1 := by
  rw [gramOutP33N3.1, gramOutP33N3.2]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B0 : ℕ := precomputed% 20800 0xfbe4716d736302b5
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 0 : ℤ) * pairsWide 650 oddOutLitP33N0)
      ((gramNodeWeight 33 1 : ℤ) * pairsWide 650 oddOutLitP33N1))
      ((gramNodeWeight 33 2 : ℤ) * pairsWide 650 oddOutLitP33N2))
      ((gramNodeWeight 33 3 : ℤ) * pairsWide 650 oddOutLitP33N3))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B0 : (oddSumLitP33B0 : ℤ) =
    (gramNodeWeight 33 0 : ℤ) * pairsWide 650 (oddOut 33 0) +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 650 (oddOut 33 1) +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 650 (oddOut 33 2) +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 650 (oddOut 33 3) + zBias 256 650 := by
  rw [gramOutP33N0.1, gramOutP33N1.1, gramOutP33N2.1, gramOutP33N3.1]
  decide +kernel

/-- The weighted pair rows of the nodes `0`, …, `3` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B0 : ℕ := precomputed% 12160 0x795f6bfb3cc4c229
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 0 : ℤ) * pairsWide 380 evenOutLitP33N0)
      ((gramNodeWeight 33 1 : ℤ) * pairsWide 380 evenOutLitP33N1))
      ((gramNodeWeight 33 2 : ℤ) * pairsWide 380 evenOutLitP33N2))
      ((gramNodeWeight 33 3 : ℤ) * pairsWide 380 evenOutLitP33N3))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `0 ≤ i < 4`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B0 : (evenSumLitP33B0 : ℤ) =
    (gramNodeWeight 33 0 : ℤ) * pairsWide 380 (evenOut 33 0) +
      (gramNodeWeight 33 1 : ℤ) * pairsWide 380 (evenOut 33 1) +
      (gramNodeWeight 33 2 : ℤ) * pairsWide 380 (evenOut 33 2) +
      (gramNodeWeight 33 3 : ℤ) * pairsWide 380 (evenOut 33 3) + zBias 256 380 := by
  rw [gramOutP33N0.2, gramOutP33N1.2, gramOutP33N2.2, gramOutP33N3.2]
  decide +kernel

/-- The output of the kernel at node `4` of panel `33`, odd sector. -/
def oddOutLitP33N4 : ℕ := precomputed% 10816 0x554983bcd0b32272
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1260) 8 oddGramNodesP33) (slot (80 * 1260) 9 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `4` of panel `33`, even sector. -/
def evenOutLitP33N4 : ℕ := precomputed% 6400 0x242797910ac167cb
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 4) (gramNodeV 40 4)) gramMomentZ
    (slot (80 * 1257) 8 evenGramNodesP33) (slot (80 * 1257) 9 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `4` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 4 / gramNodeV 40 4`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N4 : oddOut 33 4 = oddOutLitP33N4 ∧
    evenOut 33 4 = evenOutLitP33N4 := by
  have h0 := oddGramNodesP33_spec 8
  have h1 := oddGramNodesP33_spec 9
  have h2 := evenGramNodesP33_spec 8
  have h3 := evenGramNodesP33_spec 9
  rw [show ((8 : Fin 64) : ℕ) = 8 from rfl, show (8 : ℕ) % 2 = 0 from rfl,
    show (8 : ℕ) / 2 = 4 from rfl] at h0 h2
  rw [show ((9 : Fin 64) : ℕ) = 9 from rfl, show (9 : ℕ) % 2 = 1 from rfl,
    show (9 : ℕ) / 2 = 4 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `4` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N4 : slot 128 (25 * (25 + 1)) (oddOut 33 4) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 4) = 1 := by
  rw [gramOutP33N4.1, gramOutP33N4.2]
  decide +kernel

/-- The output of the kernel at node `5` of panel `33`, odd sector. -/
def oddOutLitP33N5 : ℕ := precomputed% 10816 0x5e361e84d8b76ea8
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1260) 10 oddGramNodesP33) (slot (80 * 1260) 11 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `5` of panel `33`, even sector. -/
def evenOutLitP33N5 : ℕ := precomputed% 6400 0xd0ee073588a79e9f
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 5) (gramNodeV 40 5)) gramMomentZ
    (slot (80 * 1257) 10 evenGramNodesP33) (slot (80 * 1257) 11 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `5` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 5 / gramNodeV 40 5`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N5 : oddOut 33 5 = oddOutLitP33N5 ∧
    evenOut 33 5 = evenOutLitP33N5 := by
  have h0 := oddGramNodesP33_spec 10
  have h1 := oddGramNodesP33_spec 11
  have h2 := evenGramNodesP33_spec 10
  have h3 := evenGramNodesP33_spec 11
  rw [show ((10 : Fin 64) : ℕ) = 10 from rfl, show (10 : ℕ) % 2 = 0 from rfl,
    show (10 : ℕ) / 2 = 5 from rfl] at h0 h2
  rw [show ((11 : Fin 64) : ℕ) = 11 from rfl, show (11 : ℕ) % 2 = 1 from rfl,
    show (11 : ℕ) / 2 = 5 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `5` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N5 : slot 128 (25 * (25 + 1)) (oddOut 33 5) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 5) = 1 := by
  rw [gramOutP33N5.1, gramOutP33N5.2]
  decide +kernel

/-- The output of the kernel at node `6` of panel `33`, odd sector. -/
def oddOutLitP33N6 : ℕ := precomputed% 10816 0x88d5133ff8a6a312
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1260) 12 oddGramNodesP33) (slot (80 * 1260) 13 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `6` of panel `33`, even sector. -/
def evenOutLitP33N6 : ℕ := precomputed% 6400 0x6e93694c65854abe
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 6) (gramNodeV 40 6)) gramMomentZ
    (slot (80 * 1257) 12 evenGramNodesP33) (slot (80 * 1257) 13 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `6` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 6 / gramNodeV 40 6`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N6 : oddOut 33 6 = oddOutLitP33N6 ∧
    evenOut 33 6 = evenOutLitP33N6 := by
  have h0 := oddGramNodesP33_spec 12
  have h1 := oddGramNodesP33_spec 13
  have h2 := evenGramNodesP33_spec 12
  have h3 := evenGramNodesP33_spec 13
  rw [show ((12 : Fin 64) : ℕ) = 12 from rfl, show (12 : ℕ) % 2 = 0 from rfl,
    show (12 : ℕ) / 2 = 6 from rfl] at h0 h2
  rw [show ((13 : Fin 64) : ℕ) = 13 from rfl, show (13 : ℕ) % 2 = 1 from rfl,
    show (13 : ℕ) / 2 = 6 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `6` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N6 : slot 128 (25 * (25 + 1)) (oddOut 33 6) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 6) = 1 := by
  rw [gramOutP33N6.1, gramOutP33N6.2]
  decide +kernel

/-- The output of the kernel at node `7` of panel `33`, odd sector. -/
def oddOutLitP33N7 : ℕ := precomputed% 10816 0x6993de210e3a7b3e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 33 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1260) 14 oddGramNodesP33) (slot (80 * 1260) 15 oddGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `7` of panel `33`, even sector. -/
def evenOutLitP33N7 : ℕ := precomputed% 6400 0x10630d6c04515a81
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 33 7) (gramNodeV 40 7)) gramMomentZ
    (slot (80 * 1257) 14 evenGramNodesP33) (slot (80 * 1257) 15 evenGramNodesP33)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `7` of panel `33` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 33 7 / gramNodeV 40 7`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP33N7 : oddOut 33 7 = oddOutLitP33N7 ∧
    evenOut 33 7 = evenOutLitP33N7 := by
  have h0 := oddGramNodesP33_spec 14
  have h1 := oddGramNodesP33_spec 15
  have h2 := evenGramNodesP33_spec 14
  have h3 := evenGramNodesP33_spec 15
  rw [show ((14 : Fin 64) : ℕ) = 14 from rfl, show (14 : ℕ) % 2 = 0 from rfl,
    show (14 : ℕ) / 2 = 7 from rfl] at h0 h2
  rw [show ((15 : Fin 64) : ℕ) = 15 from rfl, show (15 : ℕ) % 2 = 1 from rfl,
    show (15 : ℕ) / 2 = 7 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `7` of panel `33`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP33N7 : slot 128 (25 * (25 + 1)) (oddOut 33 7) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 33 7) = 1 := by
  rw [gramOutP33N7.1, gramOutP33N7.2]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `33`, odd sector, plus the
bias. -/
def oddSumLitP33B1 : ℕ := precomputed% 20800 0x1ea6328fa2d50a7b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 4 : ℤ) * pairsWide 650 oddOutLitP33N4)
      ((gramNodeWeight 33 5 : ℤ) * pairsWide 650 oddOutLitP33N5))
      ((gramNodeWeight 33 6 : ℤ) * pairsWide 650 oddOutLitP33N6))
      ((gramNodeWeight 33 7 : ℤ) * pairsWide 650 oddOutLitP33N7))
    (zBias 256 650)))

/-- On panel `33`, the stored odd sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP33B1 : (oddSumLitP33B1 : ℤ) =
    (gramNodeWeight 33 4 : ℤ) * pairsWide 650 (oddOut 33 4) +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 650 (oddOut 33 5) +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 650 (oddOut 33 6) +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 650 (oddOut 33 7) + zBias 256 650 := by
  rw [gramOutP33N4.1, gramOutP33N5.1, gramOutP33N6.1, gramOutP33N7.1]
  decide +kernel

/-- The weighted pair rows of the nodes `4`, …, `7` of panel `33`, even sector, plus the
bias. -/
def evenSumLitP33B1 : ℕ := precomputed% 12160 0x43a7d980a9d58201
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 33 4 : ℤ) * pairsWide 380 evenOutLitP33N4)
      ((gramNodeWeight 33 5 : ℤ) * pairsWide 380 evenOutLitP33N5))
      ((gramNodeWeight 33 6 : ℤ) * pairsWide 380 evenOutLitP33N6))
      ((gramNodeWeight 33 7 : ℤ) * pairsWide 380 evenOutLitP33N7))
    (zBias 256 380)))

/-- On panel `33`, the stored even sum over nodes `4 ≤ i < 8`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP33B1 : (evenSumLitP33B1 : ℤ) =
    (gramNodeWeight 33 4 : ℤ) * pairsWide 380 (evenOut 33 4) +
      (gramNodeWeight 33 5 : ℤ) * pairsWide 380 (evenOut 33 5) +
      (gramNodeWeight 33 6 : ℤ) * pairsWide 380 (evenOut 33 6) +
      (gramNodeWeight 33 7 : ℤ) * pairsWide 380 (evenOut 33 7) + zBias 256 380 := by
  rw [gramOutP33N4.2, gramOutP33N5.2, gramOutP33N6.2, gramOutP33N7.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
