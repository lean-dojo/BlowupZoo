/-
Copyright (c) 2026 BlowupZoo Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BlowupZoo Team
-/

module

public import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15
public import CAS.Numerics.ComputedLiteral
public import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Precomputed
public meta import NavierStokes.Nonuniqueness.Ball.QGram.GramNodes
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.OddP15
public meta import NavierStokes.Nonuniqueness.Ball.QGram.Nodes.EvenP15

/-!
# The Gram kernel at nodes `8`, …, `15` of panel `15`

The outputs of the Gram kernel of both sectors at eight nodes of the rule with `40` panels, as
precomputed literals (`precomputed%`) checked by the kernel against `oddOut` and `evenOut`
(one check per node, the entry rows shared by the two sectors), their flags, and the sums of their
pair rows with the node weights over the blocks of four nodes `2` and `3`.
-/

@[expose] public section

set_option Elab.async false

namespace NavierStokes.Nonuniqueness.Ball

open CAS.Numerics

/-- The output of the kernel at node `8` of panel `15`, odd sector. -/
def oddOutLitP15N8 : ℕ := precomputed% 10816 0x0628467f606d72c0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1260) 16 oddGramNodesP15) (slot (80 * 1260) 17 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `8` of panel `15`, even sector. -/
def evenOutLitP15N8 : ℕ := precomputed% 6400 0x8fb138c0712409a5
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 8) (gramNodeV 40 8)) gramMomentZ
    (slot (80 * 1257) 16 evenGramNodesP15) (slot (80 * 1257) 17 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `8` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 8 / gramNodeV 40 8`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N8 : oddOut 15 8 = oddOutLitP15N8 ∧
    evenOut 15 8 = evenOutLitP15N8 := by
  have h0 := oddGramNodesP15_spec 16
  have h1 := oddGramNodesP15_spec 17
  have h2 := evenGramNodesP15_spec 16
  have h3 := evenGramNodesP15_spec 17
  rw [show ((16 : Fin 64) : ℕ) = 16 from rfl, show (16 : ℕ) % 2 = 0 from rfl,
    show (16 : ℕ) / 2 = 8 from rfl] at h0 h2
  rw [show ((17 : Fin 64) : ℕ) = 17 from rfl, show (17 : ℕ) % 2 = 1 from rfl,
    show (17 : ℕ) / 2 = 8 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `8` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N8 : slot 128 (25 * (25 + 1)) (oddOut 15 8) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 8) = 1 := by
  rw [gramOutP15N8.1, gramOutP15N8.2]
  decide +kernel

/-- The output of the kernel at node `9` of panel `15`, odd sector. -/
def oddOutLitP15N9 : ℕ := precomputed% 10816 0x4ffb8742c010e5c3
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1260) 18 oddGramNodesP15) (slot (80 * 1260) 19 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `9` of panel `15`, even sector. -/
def evenOutLitP15N9 : ℕ := precomputed% 6400 0x3ce31dcf1811eb34
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 9) (gramNodeV 40 9)) gramMomentZ
    (slot (80 * 1257) 18 evenGramNodesP15) (slot (80 * 1257) 19 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `9` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 9 / gramNodeV 40 9`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N9 : oddOut 15 9 = oddOutLitP15N9 ∧
    evenOut 15 9 = evenOutLitP15N9 := by
  have h0 := oddGramNodesP15_spec 18
  have h1 := oddGramNodesP15_spec 19
  have h2 := evenGramNodesP15_spec 18
  have h3 := evenGramNodesP15_spec 19
  rw [show ((18 : Fin 64) : ℕ) = 18 from rfl, show (18 : ℕ) % 2 = 0 from rfl,
    show (18 : ℕ) / 2 = 9 from rfl] at h0 h2
  rw [show ((19 : Fin 64) : ℕ) = 19 from rfl, show (19 : ℕ) % 2 = 1 from rfl,
    show (19 : ℕ) / 2 = 9 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `9` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N9 : slot 128 (25 * (25 + 1)) (oddOut 15 9) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 9) = 1 := by
  rw [gramOutP15N9.1, gramOutP15N9.2]
  decide +kernel

/-- The output of the kernel at node `10` of panel `15`, odd sector. -/
def oddOutLitP15N10 : ℕ := precomputed% 10816 0x5700ad87afecf809
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1260) 20 oddGramNodesP15) (slot (80 * 1260) 21 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `10` of panel `15`, even sector. -/
def evenOutLitP15N10 : ℕ := precomputed% 6400 0xde39d0c77a86984e
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 10) (gramNodeV 40 10)) gramMomentZ
    (slot (80 * 1257) 20 evenGramNodesP15) (slot (80 * 1257) 21 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `10` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 10 / gramNodeV 40 10`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N10 : oddOut 15 10 = oddOutLitP15N10 ∧
    evenOut 15 10 = evenOutLitP15N10 := by
  have h0 := oddGramNodesP15_spec 20
  have h1 := oddGramNodesP15_spec 21
  have h2 := evenGramNodesP15_spec 20
  have h3 := evenGramNodesP15_spec 21
  rw [show ((20 : Fin 64) : ℕ) = 20 from rfl, show (20 : ℕ) % 2 = 0 from rfl,
    show (20 : ℕ) / 2 = 10 from rfl] at h0 h2
  rw [show ((21 : Fin 64) : ℕ) = 21 from rfl, show (21 : ℕ) % 2 = 1 from rfl,
    show (21 : ℕ) / 2 = 10 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `10` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N10 : slot 128 (25 * (25 + 1)) (oddOut 15 10) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 10) = 1 := by
  rw [gramOutP15N10.1, gramOutP15N10.2]
  decide +kernel

/-- The output of the kernel at node `11` of panel `15`, odd sector. -/
def oddOutLitP15N11 : ℕ := precomputed% 10816 0xaea7e8f45a7eab57
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1260) 22 oddGramNodesP15) (slot (80 * 1260) 23 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `11` of panel `15`, even sector. -/
def evenOutLitP15N11 : ℕ := precomputed% 6400 0xb9fe9e04be963d94
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 11) (gramNodeV 40 11)) gramMomentZ
    (slot (80 * 1257) 22 evenGramNodesP15) (slot (80 * 1257) 23 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `11` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 11 / gramNodeV 40 11`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N11 : oddOut 15 11 = oddOutLitP15N11 ∧
    evenOut 15 11 = evenOutLitP15N11 := by
  have h0 := oddGramNodesP15_spec 22
  have h1 := oddGramNodesP15_spec 23
  have h2 := evenGramNodesP15_spec 22
  have h3 := evenGramNodesP15_spec 23
  rw [show ((22 : Fin 64) : ℕ) = 22 from rfl, show (22 : ℕ) % 2 = 0 from rfl,
    show (22 : ℕ) / 2 = 11 from rfl] at h0 h2
  rw [show ((23 : Fin 64) : ℕ) = 23 from rfl, show (23 : ℕ) % 2 = 1 from rfl,
    show (23 : ℕ) / 2 = 11 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `11` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N11 : slot 128 (25 * (25 + 1)) (oddOut 15 11) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 11) = 1 := by
  rw [gramOutP15N11.1, gramOutP15N11.2]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B2 : ℕ := precomputed% 20800 0x1889d9d49f699c7b
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 8 : ℤ) * pairsWide 650 oddOutLitP15N8)
      ((gramNodeWeight 15 9 : ℤ) * pairsWide 650 oddOutLitP15N9))
      ((gramNodeWeight 15 10 : ℤ) * pairsWide 650 oddOutLitP15N10))
      ((gramNodeWeight 15 11 : ℤ) * pairsWide 650 oddOutLitP15N11))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B2 : (oddSumLitP15B2 : ℤ) =
    (gramNodeWeight 15 8 : ℤ) * pairsWide 650 (oddOut 15 8) +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 650 (oddOut 15 9) +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 650 (oddOut 15 10) +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 650 (oddOut 15 11) + zBias 256 650 := by
  rw [gramOutP15N8.1, gramOutP15N9.1, gramOutP15N10.1, gramOutP15N11.1]
  decide +kernel

/-- The weighted pair rows of the nodes `8`, …, `11` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B2 : ℕ := precomputed% 12160 0xee867d6a0ef2b440
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 8 : ℤ) * pairsWide 380 evenOutLitP15N8)
      ((gramNodeWeight 15 9 : ℤ) * pairsWide 380 evenOutLitP15N9))
      ((gramNodeWeight 15 10 : ℤ) * pairsWide 380 evenOutLitP15N10))
      ((gramNodeWeight 15 11 : ℤ) * pairsWide 380 evenOutLitP15N11))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `8 ≤ i < 12`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B2 : (evenSumLitP15B2 : ℤ) =
    (gramNodeWeight 15 8 : ℤ) * pairsWide 380 (evenOut 15 8) +
      (gramNodeWeight 15 9 : ℤ) * pairsWide 380 (evenOut 15 9) +
      (gramNodeWeight 15 10 : ℤ) * pairsWide 380 (evenOut 15 10) +
      (gramNodeWeight 15 11 : ℤ) * pairsWide 380 (evenOut 15 11) + zBias 256 380 := by
  rw [gramOutP15N8.2, gramOutP15N9.2, gramOutP15N10.2, gramOutP15N11.2]
  decide +kernel

/-- The output of the kernel at node `12` of panel `15`, odd sector. -/
def oddOutLitP15N12 : ℕ := precomputed% 10816 0x6379d28bf067fc5c
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1260) 24 oddGramNodesP15) (slot (80 * 1260) 25 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `12` of panel `15`, even sector. -/
def evenOutLitP15N12 : ℕ := precomputed% 6400 0x755da85bdee14b4d
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 12) (gramNodeV 40 12)) gramMomentZ
    (slot (80 * 1257) 24 evenGramNodesP15) (slot (80 * 1257) 25 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `12` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 12 / gramNodeV 40 12`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N12 : oddOut 15 12 = oddOutLitP15N12 ∧
    evenOut 15 12 = evenOutLitP15N12 := by
  have h0 := oddGramNodesP15_spec 24
  have h1 := oddGramNodesP15_spec 25
  have h2 := evenGramNodesP15_spec 24
  have h3 := evenGramNodesP15_spec 25
  rw [show ((24 : Fin 64) : ℕ) = 24 from rfl, show (24 : ℕ) % 2 = 0 from rfl,
    show (24 : ℕ) / 2 = 12 from rfl] at h0 h2
  rw [show ((25 : Fin 64) : ℕ) = 25 from rfl, show (25 : ℕ) % 2 = 1 from rfl,
    show (25 : ℕ) / 2 = 12 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `12` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N12 : slot 128 (25 * (25 + 1)) (oddOut 15 12) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 12) = 1 := by
  rw [gramOutP15N12.1, gramOutP15N12.2]
  decide +kernel

/-- The output of the kernel at node `13` of panel `15`, odd sector. -/
def oddOutLitP15N13 : ℕ := precomputed% 10816 0x65ec1aece02d1dc5
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1260) 26 oddGramNodesP15) (slot (80 * 1260) 27 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `13` of panel `15`, even sector. -/
def evenOutLitP15N13 : ℕ := precomputed% 6400 0x64601d4c2d2c86d3
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 13) (gramNodeV 40 13)) gramMomentZ
    (slot (80 * 1257) 26 evenGramNodesP15) (slot (80 * 1257) 27 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `13` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 13 / gramNodeV 40 13`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N13 : oddOut 15 13 = oddOutLitP15N13 ∧
    evenOut 15 13 = evenOutLitP15N13 := by
  have h0 := oddGramNodesP15_spec 26
  have h1 := oddGramNodesP15_spec 27
  have h2 := evenGramNodesP15_spec 26
  have h3 := evenGramNodesP15_spec 27
  rw [show ((26 : Fin 64) : ℕ) = 26 from rfl, show (26 : ℕ) % 2 = 0 from rfl,
    show (26 : ℕ) / 2 = 13 from rfl] at h0 h2
  rw [show ((27 : Fin 64) : ℕ) = 27 from rfl, show (27 : ℕ) % 2 = 1 from rfl,
    show (27 : ℕ) / 2 = 13 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `13` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N13 : slot 128 (25 * (25 + 1)) (oddOut 15 13) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 13) = 1 := by
  rw [gramOutP15N13.1, gramOutP15N13.2]
  decide +kernel

/-- The output of the kernel at node `14` of panel `15`, odd sector. -/
def oddOutLitP15N14 : ℕ := precomputed% 10816 0x5601e8c9ffc87ff0
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1260) 28 oddGramNodesP15) (slot (80 * 1260) 29 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `14` of panel `15`, even sector. -/
def evenOutLitP15N14 : ℕ := precomputed% 6400 0xda972d35df0034bc
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 14) (gramNodeV 40 14)) gramMomentZ
    (slot (80 * 1257) 28 evenGramNodesP15) (slot (80 * 1257) 29 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `14` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 14 / gramNodeV 40 14`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N14 : oddOut 15 14 = oddOutLitP15N14 ∧
    evenOut 15 14 = evenOutLitP15N14 := by
  have h0 := oddGramNodesP15_spec 28
  have h1 := oddGramNodesP15_spec 29
  have h2 := evenGramNodesP15_spec 28
  have h3 := evenGramNodesP15_spec 29
  rw [show ((28 : Fin 64) : ℕ) = 28 from rfl, show (28 : ℕ) % 2 = 0 from rfl,
    show (28 : ℕ) / 2 = 14 from rfl] at h0 h2
  rw [show ((29 : Fin 64) : ℕ) = 29 from rfl, show (29 : ℕ) % 2 = 1 from rfl,
    show (29 : ℕ) / 2 = 14 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `14` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N14 : slot 128 (25 * (25 + 1)) (oddOut 15 14) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 14) = 1 := by
  rw [gramOutP15N14.1, gramOutP15N14.2]
  decide +kernel

/-- The output of the kernel at node `15` of panel `15`, odd sector. -/
def oddOutLitP15N15 : ℕ := precomputed% 10816 0x5d38c962f313bfef
  computed_nat% (gramNodeOut oddGramData
    (gramQRows qMatLit (gramNodeU 15 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1260) 30 oddGramNodesP15) (slot (80 * 1260) 31 oddGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The output of the kernel at node `15` of panel `15`, even sector. -/
def evenOutLitP15N15 : ℕ := precomputed% 6400 0x7bc7b6afcecb1b59
  computed_nat% (gramNodeOut evenGramData
    (gramQRows qMatLit (gramNodeU 15 15) (gramNodeV 40 15)) gramMomentZ
    (slot (80 * 1257) 30 evenGramNodesP15) (slot (80 * 1257) 31 evenGramNodesP15)
    (2 ^ 57) (12 * 2 ^ 52))

/-- The odd and even Gram outputs at node `15` of panel `15` in the `40`-panel rule equal
their stored literals. The normalized radius is `s = gramNodeU 15 15 / gramNodeV 40 15`.
Their field-row and entry-row caps are `2^57` and `12 * 2^52`, for `25` odd and `19` even fields. -/
theorem gramOutP15N15 : oddOut 15 15 = oddOutLitP15N15 ∧
    evenOut 15 15 = evenOutLitP15N15 := by
  have h0 := oddGramNodesP15_spec 30
  have h1 := oddGramNodesP15_spec 31
  have h2 := evenGramNodesP15_spec 30
  have h3 := evenGramNodesP15_spec 31
  rw [show ((30 : Fin 64) : ℕ) = 30 from rfl, show (30 : ℕ) % 2 = 0 from rfl,
    show (30 : ℕ) / 2 = 15 from rfl] at h0 h2
  rw [show ((31 : Fin 64) : ℕ) = 31 from rfl, show (31 : ℕ) % 2 = 1 from rfl,
    show (31 : ℕ) / 2 = 15 from rfl] at h1 h3
  unfold oddOut evenOut
  rw [← h0, ← h1, ← h2, ← h3]
  decide +kernel

/-- At node `15` of panel `15`, the `128`-bit flag slots `650` (odd) and `380` (even) are `1`.
The flags certify the packed row guards and the caps on sums of absolute values in `gramNodeOut`. -/
theorem gramFlagsP15N15 : slot 128 (25 * (25 + 1)) (oddOut 15 15) = 1 ∧
    slot 128 (19 * (19 + 1)) (evenOut 15 15) = 1 := by
  rw [gramOutP15N15.1, gramOutP15N15.2]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `15`, odd sector, plus the
bias. -/
def oddSumLitP15B3 : ℕ := precomputed% 20800 0x301fc4180d8bed1d
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 12 : ℤ) * pairsWide 650 oddOutLitP15N12)
      ((gramNodeWeight 15 13 : ℤ) * pairsWide 650 oddOutLitP15N13))
      ((gramNodeWeight 15 14 : ℤ) * pairsWide 650 oddOutLitP15N14))
      ((gramNodeWeight 15 15 : ℤ) * pairsWide 650 oddOutLitP15N15))
    (zBias 256 650)))

/-- On panel `15`, the stored odd sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 650` rows with weights `gramNodeWeight` plus `zBias 256 650`.
The weights use scale `2^64`; the `650` signed pair slots are widened from `128` to `256` bits. -/
theorem oddSumP15B3 : (oddSumLitP15B3 : ℤ) =
    (gramNodeWeight 15 12 : ℤ) * pairsWide 650 (oddOut 15 12) +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 650 (oddOut 15 13) +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 650 (oddOut 15 14) +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 650 (oddOut 15 15) + zBias 256 650 := by
  rw [gramOutP15N12.1, gramOutP15N13.1, gramOutP15N14.1, gramOutP15N15.1]
  decide +kernel

/-- The weighted pair rows of the nodes `12`, …, `15` of panel `15`, even sector, plus the
bias. -/
def evenSumLitP15B3 : ℕ := precomputed% 12160 0xac30198c9e02c9e0
  computed_nat% (Int.toNat (Int.add (Int.add (Int.add (Int.add
      ((gramNodeWeight 15 12 : ℤ) * pairsWide 380 evenOutLitP15N12)
      ((gramNodeWeight 15 13 : ℤ) * pairsWide 380 evenOutLitP15N13))
      ((gramNodeWeight 15 14 : ℤ) * pairsWide 380 evenOutLitP15N14))
      ((gramNodeWeight 15 15 : ℤ) * pairsWide 380 evenOutLitP15N15))
    (zBias 256 380)))

/-- On panel `15`, the stored even sum over nodes `12 ≤ i < 16`, cast to `ℤ`, equals
the sum of their `pairsWide 380` rows with weights `gramNodeWeight` plus `zBias 256 380`.
The weights use scale `2^64`; the `380` signed pair slots are widened from `128` to `256` bits. -/
theorem evenSumP15B3 : (evenSumLitP15B3 : ℤ) =
    (gramNodeWeight 15 12 : ℤ) * pairsWide 380 (evenOut 15 12) +
      (gramNodeWeight 15 13 : ℤ) * pairsWide 380 (evenOut 15 13) +
      (gramNodeWeight 15 14 : ℤ) * pairsWide 380 (evenOut 15 14) +
      (gramNodeWeight 15 15 : ℤ) * pairsWide 380 (evenOut 15 15) + zBias 256 380 := by
  rw [gramOutP15N12.2, gramOutP15N13.2, gramOutP15N14.2, gramOutP15N15.2]
  decide +kernel

end NavierStokes.Nonuniqueness.Ball
