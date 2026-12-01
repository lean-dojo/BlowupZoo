/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP35
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP35

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `35`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `35`, odd sector. -/
def oddOutLitP35N8 : ℕ := precomputed% 10816 0xd5233957c4eaff13
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP35) (slot (80 * 1260) 17 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `35`, even sector. -/
def evenOutLitP35N8 : ℕ := precomputed% 6400 0xe5165cc95cae1511
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP35) (slot (80 * 1257) 17 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N8 : oddOut 35 8 = oddOutLitP35N8 ∧
    evenOut 35 8 = evenOutLitP35N8 := by
  have h0 := oddGramNodesP35_spec 16
  have h1 := oddGramNodesP35_spec 17
  have h2 := evenGramNodesP35_spec 16
  have h3 := evenGramNodesP35_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N8 : slot 128 (25 * (25 + 1)) (oddOut 35 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 8) = 1 := by
  rw [gramOutP35N8.1, gramOutP35N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `35`, odd sector. -/
def oddOutLitP35N9 : ℕ := precomputed% 10816 0xa9599e1fc0fe251c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP35) (slot (80 * 1260) 19 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `35`, even sector. -/
def evenOutLitP35N9 : ℕ := precomputed% 6400 0x76e97f71004f3df1
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP35) (slot (80 * 1257) 19 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N9 : oddOut 35 9 = oddOutLitP35N9 ∧
    evenOut 35 9 = evenOutLitP35N9 := by
  have h0 := oddGramNodesP35_spec 18
  have h1 := oddGramNodesP35_spec 19
  have h2 := evenGramNodesP35_spec 18
  have h3 := evenGramNodesP35_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N9 : slot 128 (25 * (25 + 1)) (oddOut 35 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 9) = 1 := by
  rw [gramOutP35N9.1, gramOutP35N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `35`, odd sector. -/
def oddOutLitP35N10 : ℕ := precomputed% 10816 0x2c0358e97c56b5a5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP35) (slot (80 * 1260) 21 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `35`, even sector. -/
def evenOutLitP35N10 : ℕ := precomputed% 6400 0x0d0b5468a0e83071
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP35) (slot (80 * 1257) 21 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N10 : oddOut 35 10 = oddOutLitP35N10 ∧
    evenOut 35 10 = evenOutLitP35N10 := by
  have h0 := oddGramNodesP35_spec 20
  have h1 := oddGramNodesP35_spec 21
  have h2 := evenGramNodesP35_spec 20
  have h3 := evenGramNodesP35_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N10 : slot 128 (25 * (25 + 1)) (oddOut 35 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 10) = 1 := by
  rw [gramOutP35N10.1, gramOutP35N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `35`, odd sector. -/
def oddOutLitP35N11 : ℕ := precomputed% 10816 0x1a33c648ca15500b
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP35) (slot (80 * 1260) 23 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `35`, even sector. -/
def evenOutLitP35N11 : ℕ := precomputed% 6400 0xdd49363eb5408706
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP35) (slot (80 * 1257) 23 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N11 : oddOut 35 11 = oddOutLitP35N11 ∧
    evenOut 35 11 = evenOutLitP35N11 := by
  have h0 := oddGramNodesP35_spec 22
  have h1 := oddGramNodesP35_spec 23
  have h2 := evenGramNodesP35_spec 22
  have h3 := evenGramNodesP35_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N11 : slot 128 (25 * (25 + 1)) (oddOut 35 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 11) = 1 := by
  rw [gramOutP35N11.1, gramOutP35N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B2 : ℕ := precomputed% 20800 0xdf1ef6ffae468429
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 8 : ℤ) * pairsWide 650 oddOutLitP35N8)
      ((gramNodeWeight 35 9 : ℤ) * pairsWide 650 oddOutLitP35N9))
      ((gramNodeWeight 35 10 : ℤ) * pairsWide 650 oddOutLitP35N10))
      ((gramNodeWeight 35 11 : ℤ) * pairsWide 650 oddOutLitP35N11))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B2 : (oddSumLitP35B2 : ℤ) =
    (gramNodeWeight 35 8 : ℤ) * pairsWide 650 (oddOut 35 8) +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 650 (oddOut 35 9) +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 650 (oddOut 35 10) +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 650 (oddOut 35 11) + zBias 256 650 := by
  rw [gramOutP35N8.1, gramOutP35N9.1, gramOutP35N10.1, gramOutP35N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B2 : ℕ := precomputed% 12160 0x8b59b0dd9caa532a
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 8 : ℤ) * pairsWide 380 evenOutLitP35N8)
      ((gramNodeWeight 35 9 : ℤ) * pairsWide 380 evenOutLitP35N9))
      ((gramNodeWeight 35 10 : ℤ) * pairsWide 380 evenOutLitP35N10))
      ((gramNodeWeight 35 11 : ℤ) * pairsWide 380 evenOutLitP35N11))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B2 : (evenSumLitP35B2 : ℤ) =
    (gramNodeWeight 35 8 : ℤ) * pairsWide 380 (evenOut 35 8) +
      (gramNodeWeight 35 9 : ℤ) * pairsWide 380 (evenOut 35 9) +
      (gramNodeWeight 35 10 : ℤ) * pairsWide 380 (evenOut 35 10) +
      (gramNodeWeight 35 11 : ℤ) * pairsWide 380 (evenOut 35 11) + zBias 256 380 := by
  rw [gramOutP35N8.2, gramOutP35N9.2, gramOutP35N10.2, gramOutP35N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `35`, odd sector. -/
def oddOutLitP35N12 : ℕ := precomputed% 10816 0xe0d95240d42d7557
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP35) (slot (80 * 1260) 25 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `35`, even sector. -/
def evenOutLitP35N12 : ℕ := precomputed% 6400 0x2d0d76d59dcb0625
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP35) (slot (80 * 1257) 25 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N12 : oddOut 35 12 = oddOutLitP35N12 ∧
    evenOut 35 12 = evenOutLitP35N12 := by
  have h0 := oddGramNodesP35_spec 24
  have h1 := oddGramNodesP35_spec 25
  have h2 := evenGramNodesP35_spec 24
  have h3 := evenGramNodesP35_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N12 : slot 128 (25 * (25 + 1)) (oddOut 35 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 12) = 1 := by
  rw [gramOutP35N12.1, gramOutP35N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `35`, odd sector. -/
def oddOutLitP35N13 : ℕ := precomputed% 10816 0xe0e4a775a6a9aac4
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP35) (slot (80 * 1260) 27 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `35`, even sector. -/
def evenOutLitP35N13 : ℕ := precomputed% 6400 0x322e64668256cb0c
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP35) (slot (80 * 1257) 27 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N13 : oddOut 35 13 = oddOutLitP35N13 ∧
    evenOut 35 13 = evenOutLitP35N13 := by
  have h0 := oddGramNodesP35_spec 26
  have h1 := oddGramNodesP35_spec 27
  have h2 := evenGramNodesP35_spec 26
  have h3 := evenGramNodesP35_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N13 : slot 128 (25 * (25 + 1)) (oddOut 35 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 13) = 1 := by
  rw [gramOutP35N13.1, gramOutP35N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `35`, odd sector. -/
def oddOutLitP35N14 : ℕ := precomputed% 10816 0x5153ddb8b420a450
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP35) (slot (80 * 1260) 29 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `35`, even sector. -/
def evenOutLitP35N14 : ℕ := precomputed% 6400 0x3b8af84722756983
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP35) (slot (80 * 1257) 29 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N14 : oddOut 35 14 = oddOutLitP35N14 ∧
    evenOut 35 14 = evenOutLitP35N14 := by
  have h0 := oddGramNodesP35_spec 28
  have h1 := oddGramNodesP35_spec 29
  have h2 := evenGramNodesP35_spec 28
  have h3 := evenGramNodesP35_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N14 : slot 128 (25 * (25 + 1)) (oddOut 35 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 14) = 1 := by
  rw [gramOutP35N14.1, gramOutP35N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `35`, odd sector. -/
def oddOutLitP35N15 : ℕ := precomputed% 10816 0xb81ce545c2ff7a0e
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 35 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP35) (slot (80 * 1260) 31 oddGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `35`, even sector. -/
def evenOutLitP35N15 : ℕ := precomputed% 6400 0x839287d3af84a43e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 35 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP35) (slot (80 * 1257) 31 evenGramNodesP35)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `35` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 35 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP35N15 : oddOut 35 15 = oddOutLitP35N15 ∧
    evenOut 35 15 = evenOutLitP35N15 := by
  have h0 := oddGramNodesP35_spec 30
  have h1 := oddGramNodesP35_spec 31
  have h2 := evenGramNodesP35_spec 30
  have h3 := evenGramNodesP35_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `35`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP35N15 : slot 128 (25 * (25 + 1)) (oddOut 35 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 35 15) = 1 := by
  rw [gramOutP35N15.1, gramOutP35N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `35`, odd sector, plus the
bias. -/
def oddSumLitP35B3 : ℕ := precomputed% 20800 0xb24c5ff155b869b9
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 12 : ℤ) * pairsWide 650 oddOutLitP35N12)
      ((gramNodeWeight 35 13 : ℤ) * pairsWide 650 oddOutLitP35N13))
      ((gramNodeWeight 35 14 : ℤ) * pairsWide 650 oddOutLitP35N14))
      ((gramNodeWeight 35 15 : ℤ) * pairsWide 650 oddOutLitP35N15))
    (zBias 256 650)))

/-- On panel `35`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP35B3 : (oddSumLitP35B3 : ℤ) =
    (gramNodeWeight 35 12 : ℤ) * pairsWide 650 (oddOut 35 12) +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 650 (oddOut 35 13) +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 650 (oddOut 35 14) +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 650 (oddOut 35 15) + zBias 256 650 := by
  rw [gramOutP35N12.1, gramOutP35N13.1, gramOutP35N14.1, gramOutP35N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `35`, even sector, plus the
bias. -/
def evenSumLitP35B3 : ℕ := precomputed% 12160 0xfdcd57411a575ddf
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 35 12 : ℤ) * pairsWide 380 evenOutLitP35N12)
      ((gramNodeWeight 35 13 : ℤ) * pairsWide 380 evenOutLitP35N13))
      ((gramNodeWeight 35 14 : ℤ) * pairsWide 380 evenOutLitP35N14))
      ((gramNodeWeight 35 15 : ℤ) * pairsWide 380 evenOutLitP35N15))
    (zBias 256 380)))

/-- On panel `35`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP35B3 : (evenSumLitP35B3 : ℤ) =
    (gramNodeWeight 35 12 : ℤ) * pairsWide 380 (evenOut 35 12) +
      (gramNodeWeight 35 13 : ℤ) * pairsWide 380 (evenOut 35 13) +
      (gramNodeWeight 35 14 : ℤ) * pairsWide 380 (evenOut 35 14) +
      (gramNodeWeight 35 15 : ℤ) * pairsWide 380 (evenOut 35 15) + zBias 256 380 := by
  rw [gramOutP35N12.2, gramOutP35N13.2, gramOutP35N14.2, gramOutP35N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
